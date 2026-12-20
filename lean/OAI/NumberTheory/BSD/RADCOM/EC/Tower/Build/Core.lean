module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Raw

/-!
# Core bridge and seeds from raw model

The level inverse is defined by linear extension; its choice will not
matter as we use it on appropriate level sections.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction.Raw

open CategoryTheory AG AG.Space Filter

variable {T : Tower} (R : Raw T) {D D' n : ℕ} {W : HMat ℕ} {L M : Line T.X}
  {s t : T.X.Fn}

private lemma one (hD : 0 < D) : R.send D 0 1 = 1 := by
  apply R.inj
  rw [R.send_eq hD .zero Line.one_mem, map_one R.view, emb_one hD]

private lemma mul (hD : 0 < D) (hL : T.Strict L) (hM : T.Strict M)
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    R.send D (L + M) (s*t) = R.send D L s * R.send D M t := by
  apply R.inj
  rw [R.send_eq hD (hL.add hM) (Line.mul_mem hs ht), map_mul R.view, R.send_eq hD hL hs,
    R.send_eq hD hM ht, emb_mul hD]

private lemma canon (hD : 0 < D) (hL : T.Strict L) (hM : T.Strict M)
    (e : L.pic = M.pic) (hs : s ∈ L.sects) :
    R.send D M ((M-L).canon 0 * s) = R.send D L s := by
  have h := hL.ready hM e
  have ht := Line.mul_mem h.rigid.mem hs
  rw [sub_add_cancel] at ht
  apply R.inj
  rw [R.send_eq hD hM ht, R.send_eq hD hL hs, emb_canon hD h]

private lemma send_inj [UnaryCover] (hD : 0 < D) (hL : T.Strict L) :
    Set.InjOn (R.send D L) L.sects := by
  intro s hs t ht e
  apply emb_inj hD L hs ht
  rw [← R.send_eq hD hL hs, ← R.send_eq hD hL ht, e]

private lemma bpf [UnaryCover] (hD : 0 < D) (hL : T.Strict L) (hM : T.Strict M)
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    T.Bpf (R.send D L s) (R.send D M t) ↔ AG.Bpf s t := by
  rw [Tower.Bpf, R.pts, Set.forall_mem_range, ← emb_bpf hD hs ht, ← R.send_eq hD hL hs,
    ← R.send_eq hD hM ht]
  rfl

variable [CubeLaw]

private lemma transition (hD : 0 < D) (hn : 0 < n) (hL : T.Strict L)
    (hs : s ∈ L.sects) :
    R.send (D*n) (L.pull (n • 𝟙 T.X)) (Hom.comap (n • 𝟙 T.X) s) = R.send D L s := by
  apply R.inj
  rw [R.send_eq (Nat.mul_pos hD hn) (hL.pull_nsmul n) (L.comap_mem _ hs),
    R.send_eq hD hL hs, emb_transition hD hn]

private lemma pull {P B : QMat ℕ ℕ} (hD : 0 < D) (hD' : 0 < D') (hL : T.Strict L)
    (hB : B.Integral True color color) (e : D' • P = D • B) (hs : s ∈ L.sects) :
    T.pull P (R.send D L s) =
      R.send D' (L.pull (T.E.lin kbI color color B)) ((T.E.lin kbI color color B).comap s) := by
  have hP : P.Allowed := by
    have h := (hB.coeff.nsmul D).rat_smul (D':ℚ)⁻¹
    rwa [← e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul] at h
  apply R.inj
  rw [R.pre_eq hP, R.send_eq hD hL hs, R.send_eq hD' (hL.pull hB) (L.comap_mem _ hs),
    pre_emb hP hD hD' hB e]

private lemma valid_strict (T : Tower) (h : Valid D W) : T.Strict (T.levelLine D W) :=
  ⟨_, T.E.strictWidth kbI h.2⟩

private lemma send_at (hD : 0 < D) (hL : T.E.StrictWidth kbI color L (D^2 • W))
    (v : Valid (D*n) W) (he : 2 ∣ n) (hs : s ∈ L.sects) :
    R.send D L s ∈ T.level (D*n) W := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left v.1
  have hp := (Line.ready_sub.mp (hL.ready_nsmul he)).2
  rw [← scale] at hp
  rw [R.level_eq v, ← R.transition hD hn ⟨_,hL⟩ hs]
  exact ⟨_, R.canon v.1 ⟨_,hL.pull_nsmul n⟩ (valid_strict T v) hp (L.comap_mem _ hs)⟩

private lemma send_mem (hD : 0 < D) (hL : T.E.StrictWidth kbI color L (D^2 • W)) (s) :
    R.send D L s ∈ T.H W := by
  have hW : W.Allowed := HMat.graded_of_nsmul (pow_pos hD 2) hL.integral.coeff
  obtain ⟨t,ht,e⟩ := R.send_repr D L s
  rw [← e, R.mem]
  refine ((divFilter.eventually_dvd (Nat.mul_pos hD (by decide : 0 < 2))).and
    (eventually_valid hW)).mono ?_
  rintro _ ⟨⟨m,rfl⟩,v⟩
  rw [mul_assoc] at v ⊢
  exact R.send_at hD hL v (dvd_mul_right ..) ht

private abbrev incl (T : Tower) (D : ℕ) (W : HMat ℕ) :=
  ((T.levelLine D W).sects.restrictScalars KB).subtype

private def inverse (D : ℕ) (W : HMat ℕ) : T.A →ₗ[KB] T.X.Fn :=
  incl T D W ∘ₗ (R.send D (T.levelLine D W) ∘ₗ incl T D W).leftInverse

omit [CubeLaw] in
private lemma inverse_mem (D W a) : R.inverse D W a ∈ (T.levelLine D W).sects := by
  rw [inverse, LinearMap.comp_apply]
  exact Subtype.property _

variable [UnaryCover]

private lemma inverse_send (h : Valid D W) (hs : s ∈ (T.levelLine D W).sects) :
    R.inverse D W (R.send D (T.levelLine D W) s) = s := by
  have hi : Function.Injective (R.send D (T.levelLine D W) ∘ₗ incl T D W) :=
    fun x y e => Subtype.ext (R.send_inj h.1 (valid_strict T h) x.property y.property e)
  exact congrArg Subtype.val
    (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) ⟨s,hs⟩)

private lemma send_inverse {a} (ha : a ∈ T.level D W) :
    R.send D (T.levelLine D W) (R.inverse D W a) = a := by
  by_cases h : Valid D W
  · rw [R.level_eq h] at ha
    obtain ⟨s,rfl⟩ := ha
    obtain ⟨t,ht,e⟩ := R.send_repr D (T.levelLine D W) s
    rw [← e, R.inverse_send h ht]
  · rw [R.level_bot h, Submodule.mem_bot] at ha
    rw [ha, map_zero, map_zero]

private abbrev core : T.CoreBridge where
  ofSection := R.send
  ofSection_mem := R.send_mem
  ofSection_inj := R.send_inj
  ofSection_one := R.one
  ofSection_mul := R.mul
  ofSection_bpf := R.bpf
  ofSection_canon := R.canon
  ofSection_transition := R.transition
  pull_ofSection := R.pull
  levelLine_strictWidth := T.E.strictWidth kbI
  levelLine_zero _ := by rw [Tower.levelLine, smul_zero, Curve.width_zero]
  levelLine_add _ h := by unfold Tower.levelLine; rw [smul_add, T.E.width_add kbI h]
  levelSection := R.inverse
  levelSection_mem := R.inverse_mem
  ofSection_level_mem hD h s := by rw [R.level_eq ⟨hD,h⟩]; exact ⟨s,rfl⟩
  levelSection_ofSection hD h := R.inverse_send ⟨hD,h⟩
  ofSection_levelSection := R.send_inverse

private lemma seeds : @Seeds T R.core :=
  let := R.core
  {
    valid hs hn := by
      by_contra h
      rw [R.level_bot h, Submodule.mem_bot] at hs
      exact hn hs
    mem := R.mem
    pts_ext h := R.inj <| by
      rw [R.pts, Set.forall_mem_range] at h
      exact funext h
    pull_pts hP hp := by
      rw [R.pts] at hp ⊢
      obtain ⟨p,rfl⟩ := hp
      refine ⟨subPoint hP p, AlgHom.ext fun s => ?_⟩
      exact ((congrFun (R.pre_eq hP s) p).trans (pre_apply ..)).symm
    pull_pull hQ hP s := R.inj <| by
      rw [R.pre_eq hQ, R.pre_eq hP, R.pre_eq (hP.mul hQ), pre_comp]
    sx := R.sx
    sy := R.sy
    sz := R.sz }

public lemma exists_seeds [Curve.WidthRank] (E : Curve) :
    ∃ T : Tower, T.E = E ∧ ∃ c : T.CoreBridge, @Seeds T c := by
  obtain ⟨T,hE,⟨r⟩⟩ := exists_raw E
  exact ⟨T,hE,r.core,r.seeds⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction.Raw
