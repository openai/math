module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestThin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Specialize runs and shadows to one parameter. -/
lemma exists_shadowRuns {J K : Type} [Finite J] [Finite K] {p : K → Seam}
    (hp : ∀ k, 0 ≤ p k) {ε : ℝ} (hε : 0 < ε) (T : ℝ) (M : J → ℝ) :
    Nonempty (ShadowRuns p ε T M) := by
  obtain ⟨s,_⟩ := exists_shadowRuns_controlled (u := fun _ : Unit => 0)
    (p := fun _ => p) (ε := fun _ => ε) (M := fun _ => M)
    (fun _ => hp) (fun _ => .const ..) (fun _ => hε)
    (.const ..) (.const _ T) (fun _ => .const ..)
  exact ⟨s ()⟩

namespace Profile
variable {p q : Profile} {A B G : Pole}

lemma Smooth.thin' (hp : p.Smooth) (hn : 0 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (R : ℝ) (δ : ℝ), 0 < δ ∧ 0 < R ∧
      ∀ x : Tick, F ≤ x.cell.F → x.Thin δ →
      ∃ B : Pole, 0 ≤ B ∧ p.Covers x.pole B ∧ B.width = (p.nu - ε)⁺ ∧
        ∀ v, B (.inr v) ≠ 0 → |v.t - x.cell.mid| ≤ R := by
  obtain ⟨F,R,δ,hd,hr,h⟩ := hp.transpose.thin (by simpa) hε
  simp only [mu_transpose] at h
  refine ⟨F,R,δ,hd,hr,fun x hF hx => ?_⟩
  obtain ⟨B,hB,hcov,rest⟩ := h x hF hx
  exact ⟨B,hB,by simpa using hcov.transpose,rest⟩

lemma Side.shrink (h : p.Side A G) (hg : 0 ≤ G)
    (x : Tick) (hx : x.pole ≤ A)
    (hb : B.IsAnchor)
    (cover : ∀ u v, 0 < x.pole.thick u → 0 < B.thick v →
      B.thick v ≤ p.thick u v) :
    B ≤ G ∧ ∀ t : ℝ, 0 ≤ t → p.Covers (t • x.pole) (B - t • (G - B))⁺ := by
  have key u v hu hv : B.thick v + x.pole.thick u ≤ G.thick v :=
    let hx' := Pole.thick_mono u hx
    let hB := cover u v hu hv
    (add_le_add hB hx').trans (h.bound u v (hv.trans_le hB) (hu.trans_le hx'))
  have hle : B ≤ G := by
    rintro (w|v)
    · rw [hb w, h.right w]
    by_cases e : 0 < B (.inr v)
    · apply le_of_mul_le_mul_left _ v.R_pos
      have hc := Tick.thick_pos.mpr x.center_mem
      exact le_trans (le_add_of_nonneg_right hc.le)
        (key _ _ hc ((Pole.thick_pos _ _).mpr e))
    · exact (not_lt.mp e).trans (hg _)
  refine ⟨hle, fun t ht => ⟨x.isAnchor.smul _,
    (hb.sub ((h.right.sub hb).smul _)).sup .zero, ?_⟩⟩
  simp only [Pole.thick_smul, posPart, Pole.thick_sup, Pole.thick_zero, Pole.thick_sub]
  intro u v hu hv
  have hu' := pos_of_mul_pos_right hu ht
  have hv' := lt_of_lt_of_le ((lt_max_iff.mp hv).resolve_right (lt_irrefl _))
    (sub_le_self _ (mul_nonneg ht (sub_nonneg.mpr (Pole.thick_mono v hle))))
  rw [max_eq_left ((lt_max_iff.mp hv).resolve_right (lt_irrefl _)).le]
  have e := mul_le_mul_of_nonneg_left (key u v hu' hv') ht
  linarith only [e,cover u v hu' hv']

/-- For any short tick through the first anchor of a side, there is a vertical
anchor B of nearly full mass that interpolates the depth staircase.
In particular, writing `X(s)=(1−s)•(G−B)`, `Y(s)=X(s)+B`, this gives
coverage of `(s'-s)•x` and `(Y(s')−X(s))⁺`. -/
lemma Side.thin (h : p.Side A G) (hg : 0 ≤ G) (hp : p.Smooth) (hn : 0 ≤ p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧
      ∀ x : Tick, F ≤ x.cell.F → x.cell.dur ≤ δ → x.pole ≤ A →
      ∃ B : Pole, 0 ≤ B ∧ B.IsAnchor ∧ B.width = (p.nu - ε)⁺ ∧ B ≤ G ∧
        ∀ t : ℝ, 0 ≤ t → p.Covers (t • x.pole) (B - t • (G - B))⁺ := by
  obtain ⟨F,_,δ,hδ,_,hh⟩ := hp.thin' hn hε
  refine ⟨F,δ,hδ,fun x hF hd hx => ?_⟩
  let y : Tick := ⟨x.cell,δ,hδ⟩
  obtain ⟨B,hB,hc,hw,_⟩ := hh y hF ⟨hd,le_rfl⟩
  refine ⟨B,hB,hc.right,hw,h.shrink hg x hx hc.right ?_⟩
  intro u v hu hv
  have hu' : 0 < y.pole.thick u := Tick.thick_pos.mpr ((Tick.thick_pos (x := x)).mp hu)
  exact (le_add_of_nonneg_left hu'.le).trans (hc.bound u v hu' hv)

lemma Covers.raw (h : p.Covers A B) (hp : 0 ≤ p) {v}
    (hv : 0 < B.thick v) (u) :
    A (.inr u) ≤ p (u/v) := by
  by_cases hu : 0 < A (.inr u)
  · apply le_of_mul_le_mul_left _ u.R_pos
    exact le_trans (le_add_of_nonneg_right hv.le) (h.bound u v ((Pole.thick_pos _ _).mpr hu) hv)
  · exact (not_lt.mp hu).trans (hp _)

lemma Covers.width_le_mu (h : p.Covers A B) (hp : 0 ≤ p) (hb : 0 < B) :
    A.width ≤ p.mu := by
  obtain ⟨v,hv⟩ : ∃ v, 0 < B.thick v := by
    by_contra! e
    apply hb.not_ge
    rintro (w|v)
    · exact (h.right _).le
    · exact not_lt.mp fun hv => (e v).not_gt ((Pole.thick_pos _ _).mpr hv)
  rw [← h.left.anchor_eq, Pole.anchor_width, ← p.mu_right v]
  refine MeasureTheory.integral_mono A.integrable_inr (p.right v).integrable (fun u => ?_)
  simpa only [right_apply,div_eq_mul_inv] using h.raw hp hv u

lemma Covers.width_le_nu (h : p.Covers A B) (hp : 0 ≤ p) (ha : 0 < A) :
    B.width ≤ p.nu := by
  simpa only [mu_transpose] using h.transpose.width_le_mu (by simpa) ha

variable {A' B' : Pole}

lemma Covers.inf (h : p.Covers A B) (h' : q.Covers A' B') :
    (p ⊓ q).Covers (A ⊓ A') (B ⊓ B') := by
  have ha := h.left.inf h'.left
  have hb := h.right.inf h'.right
  have h₁ := h.mono le_rfl inf_le_left inf_le_left ha hb
  have h₂ := h'.mono le_rfl inf_le_right inf_le_right ha hb
  refine ⟨ha,hb,fun u v hu hv => ?_⟩
  rw [thick_inf]
  exact le_min (h₁.bound _ _ hu hv) (h₂.bound _ _ hu hv)

lemma Covers.sup_width_gap (h : p.Covers A B) (h' : q.Covers A' B)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 < B) :
    (p ⊔ q).mu - (A ⊔ A').width ≤ (p.mu - A.width) + (q.mu - A'.width) := by
  have h₁ := congr_arg mu (inf_add_sup p q)
  have h₂ := congr_arg Pole.width (inf_add_sup A A')
  rw [mu_add,mu_add] at h₁
  rw [Pole.width_add,Pole.width_add] at h₂
  linarith [(h.inf h').width_le_mu (le_inf hp hq) (by rwa [inf_idem])]

lemma Covers.sup_left (h : p.Covers A B) (h' : q.Covers A' B) :
    (p ⊔ q).Covers (A ⊔ A') B := by
  refine ⟨h.left.sup h'.left, h.right, ?_⟩
  intro u v hu hv
  rw [Pole.thick_sup] at hu ⊢
  rw [thick_sup]
  rcases max_choice (A.thick u) (A'.thick u) with e|e
  · rw [e] at hu ⊢
    exact (h.bound _ _ hu hv).trans (le_max_left ..)
  · rw [e] at hu ⊢
    exact (h'.bound _ _ hu hv).trans (le_max_right ..)

lemma Smooth.thin_pair (hp : p.Smooth) (hq : q.Smooth)
    (hn : 0 ≤ p) (hn' : 0 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧
      ∀ y : Tick, F ≤ y.cell.F → y.Thin δ →
      ∃ A A' : Pole, 0 ≤ A ∧ 0 ≤ A' ∧ p.Covers A y.pole ∧ q.Covers A' y.pole ∧
        (p ⊔ q).mu - ε ≤ (A ⊔ A').width := by
  obtain ⟨F,_,δ,hd,_,h⟩ := hp.thin hn (half_pos hε)
  obtain ⟨F',_,δ',hd',_,h'⟩ := hq.thin hn' (half_pos hε)
  refine ⟨F ⊔ F', min δ δ', lt_min hd hd', fun y hy ht => ?_⟩
  rw [sup_le_iff] at hy
  rw [Tick.Thin, le_min_iff, le_min_iff] at ht
  obtain ⟨A,hA,hc,hw,_⟩ := h y hy.1 ⟨ht.1.1,ht.2.1⟩
  obtain ⟨A',hA',hc',hw',_⟩ := h' y hy.2 ⟨ht.1.2,ht.2.2⟩
  refine ⟨A,A',hA,hA',hc,hc',?_⟩
  linarith only [hc.sup_width_gap hc' hn hn' y.pole_pos,
    (le_posPart _).trans_eq hw.symm, (le_posPart _).trans_eq hw'.symm]

lemma Smooth.thin_pair' (hp : p.Smooth) (hq : q.Smooth)
    (hn : 0 ≤ p) (hn' : 0 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧
      ∀ x : Tick, F ≤ x.cell.F → x.Thin δ →
      ∃ B B' : Pole, 0 ≤ B ∧ 0 ≤ B' ∧ p.Covers x.pole B ∧ q.Covers x.pole B' ∧
        (p ⊔ q).nu - ε ≤ (B ⊔ B').width := by
  obtain ⟨F,δ,hd,h⟩ := hp.transpose.thin_pair hq.transpose
    ((transpose_nonneg _).mpr hn) ((transpose_nonneg _).mpr hn') hε
  refine ⟨F,δ,hd, fun x hF ht => ?_⟩
  obtain ⟨B,B',hB,hB',hc,hc',hw⟩ := h x hF ht
  refine ⟨B,B',hB,hB',?_,?_,?_⟩
  · simpa using hc.transpose
  · simpa using hc'.transpose
  · rwa [← mu_transpose, transpose_sup]

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
