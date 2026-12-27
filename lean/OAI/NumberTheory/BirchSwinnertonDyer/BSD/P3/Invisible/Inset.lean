module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Dyad


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

open Vol SharedCat

variable {T : Probe} [T.Saturated] {X W : Lat T}

/-- Explicit rational inverse in a subring (with membership of
the element itself separate). -/
def Change {A : Type*} [Ring A] (L : Subring A) (x : A) : Prop :=
  ∃ y ∈ L, ∃ m : ℕ, 0 < m ∧ x * y = m ∧ y * x = m

lemma Change.one {A : Type*} [Ring A] (L : Subring A) : Change L 1 :=
  ⟨1,L.one_mem,1,by simp⟩

lemma Change.nil {A : Type*} [Ring A] {L : Subring A} {x : A} {a n : ℕ}
    (hx : x ∈ L) (hn : x ^ n = 0) (ha : 0 < a) :
    Change L (a - x) := by
  have h := Nat.cast_commute a x
  refine ⟨∑ i ∈ Finset.range n, a ^ i * x ^ (n - 1 - i), ?_, a^n, pow_pos ha n, ?_, ?_⟩
  · exact L.sum_mem fun _ _ => L.mul_mem (L.pow_mem (natCast_mem L _) _) (L.pow_mem hx _)
  · rw [h.mul_geom_sum₂, hn, sub_zero, Nat.cast_pow]
  · rw [h.geom_sum₂_mul, hn, sub_zero, Nat.cast_pow]

structure Inset (X W : Lat T) where
  i : X ⟶ W
  p : W ⟶ X
  ip : i ≫ p = 𝟙 X
  ii : i.Integral
  pi : p.Integral
  it : i.IsTame
  pt : p.IsTame

attribute [reassoc (attr := simp)] Inset.ip

namespace Inset

variable (s : Inset X W)

def put : X.A →ₙ+* W.A where
  toFun x := W.mkA (s.p ≫ run x ≫ s.i)
    (s.pt.comp ((X.isTame_actA x).comp s.it))
    (s.pi.comp ((integral_run x).comp s.ii))
  map_zero' := by apply run_injective; simp [run]
  map_add' _ _ := by apply run_injective; simp [run]
  map_mul' _ _ := by apply run_injective; simp [run]

lemma run_put (x) : run (s.put x) = s.p ≫ run x ≫ s.i := rfl

def fill (x : X.A) : W.A := 1 + s.put (x - 1)

lemma run_fill (x) : run (s.fill x) = 𝟙 W + s.p ≫ (run x - 𝟙 X) ≫ s.i := by
  simp [fill, run_put]

lemma span (x) : (run (s.fill x) - 𝟙 W).rank ≤ X.dim := by
  rw [run_fill, add_sub_cancel_left]
  exact (Lat.rank_comp_le_left ..).trans (Lat.Hom.rank_le_target _)

lemma converges {f : ℕ → X.A} {x : X.A} (h : Lat.Converges (fun j => run (f j)) (run x)) :
    Lat.Converges (fun j => run (s.fill (f j))) (run (s.fill x)) := by
  simp only [run_fill]
  exact (Lat.Converges.const _).add (.comp (.const _) ((h.sub (.const _)).comp (.const _)))

lemma change {L : Subring X.A} {M : Subring W.A} (hm : ∀ x ∈ L, s.put x ∈ M)
    {x : X.A} (h : Change L x) : Change M (s.fill x) := by
  obtain ⟨y,hy,n,hn,e,e'⟩ := h
  refine ⟨n + s.put (y - n), M.add_mem (natCast_mem M _) (hm _ (L.sub_mem hy (natCast_mem L _))),
    n, hn, ?_, ?_⟩
  · rw [fill, add_mul, one_mul, mul_add, ← map_mul,
      ← nsmul_eq_mul', ← map_nsmul, nsmul_eq_mul', ← map_add, ← mul_add, add_sub_cancel,
      add_assoc, ← map_add, sub_mul, one_mul, e, sub_add_sub_cancel, sub_self, map_zero, add_zero]
  · rw [fill, mul_add, mul_one, add_mul, ← map_mul,
      ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, ← map_add, ← add_mul, add_sub_cancel,
      add_assoc, ← map_add, mul_sub, mul_one, e', sub_add_sub_cancel, sub_self, map_zero, add_zero]

private def inF := s.i.form s.ii
private def outF := s.p.form s.pi

private lemma f_ip : s.inF ≫ s.outF = 𝟙 _ := by
  apply Lat.form_ext
  simpa [inF, outF, -Inset.ip] using congrArg (fun v => v.arch.hom) s.ip

private lemma arrow_fill (x) :
    arrow (s.fill x) = 𝟙 _ + s.outF ≫ (arrow x - 𝟙 _) ≫ s.inF := by
  apply Lat.form_ext
  simpa [run,arrow_eq,outF,inF] using congrArg (fun v => v.arch.hom) (s.run_fill x)

section
variable {C : Type*} [Category* C] [Abelian C] {A B : C} (a : A ⟶ B) (b : B ⟶ A)

private lemma sylvester_mono [Mono (𝟙 A + a ≫ b)] : Mono (𝟙 B + b ≫ a) := by
  refine Preadditive.mono_of_cancel_zero _ fun h e => ?_
  have k : h ≫ b = 0 := by
    rw [← cancel_mono (𝟙 A + a ≫ b)]
    simpa using congrArg (· ≫ b) e
  simpa [← Category.assoc, k] using e

private lemma sylvester_ck :
    Nonempty (cokernel (𝟙 A + a ≫ b) ≅ cokernel (𝟙 B + b ≫ a)) := by
  have ab : (𝟙 A + a ≫ b) ≫ a = a ≫ (𝟙 B + b ≫ a) := by simp
  have ba : (𝟙 B + b ≫ a) ≫ b = b ≫ (𝟙 A + a ≫ b) := by simp
  refine ⟨⟨cokernel.map _ _ a a ab, -cokernel.map _ _ b b ba, ?_, ?_⟩⟩
  · rw [← cancel_epi (cokernel.π _)]
    simp
    rw [neg_eq_iff_add_eq_zero, add_comm _ (cokernel.π _)]
    simpa [-cokernel.condition] using cokernel.condition (𝟙 A + a ≫ b)
  · rw [← cancel_epi (cokernel.π _)]
    simp
    rw [neg_eq_iff_add_eq_zero, add_comm _ (cokernel.π _)]
    simpa [-cokernel.condition] using cokernel.condition (𝟙 B + b ≫ a)

end

private lemma inner (x) :
    (𝟙 _ + ((arrow x - 𝟙 _) ≫ s.inF) ≫ s.outF) = arrow x := by
  rw [Category.assoc, f_ip, Category.comp_id, add_sub_cancel]

lemma cokernel_fill (x) :
    Nonempty (cokernel (arrow x) ≅ cokernel (arrow (s.fill x))) := by
  rw [← s.inner x, arrow_fill]
  exact sylvester_ck ..

lemma bill {x : X.A} {a b} (h : Bill x a b) : Bill (s.fill x) a b where
  mono := by
    rw [arrow_fill]
    have : Mono (𝟙 _ + ((arrow x - 𝟙 _) ≫ s.inF) ≫ s.outF) :=
      (s.inner x).symm ▸ h.mono
    exact sylvester_mono _ _
  profile := h.profile.iso (s.cokernel_fill x).some

end Inset

open P2 Box

variable {R : Realization} {D : R.Rect}

namespace MonoBox

variable (b : MonoBox R D)

include b in
lemma one_index : Fintype.card D.Index = 1 := by
  rw [Index.card D {b.i} (by simpa using b.live), Finset.prod_singleton, Box.count]
  rw [Nat.ceil_eq_iff (by decide), Nat.sub_self, Nat.cast_zero, Nat.cast_one]
  exact ⟨div_pos b.pos (ref_pos _), (div_le_one (ref_pos _)).mpr b.bound⟩

def key := (Fintype.card_eq_one_iff.mp b.one_index).choose

def inset : Inset (R.V D) R.W where
  i := c R.VDiagram D b.key
  p := d R.VDiagram D b.key
  ii := R.integral_eval _
  pi := R.integral_eval _
  it := R.tame_eval _
  pt := R.tame_eval _
  ip := by
    have k := sum_cd R.VDiagram (𝟙 (R.VDiagram.obj D)) (𝟙 _)
    rw [Finset.sum_eq_single b.key] at k
    · simp at k; exact k
    · exact fun i _ h => (h ((Fintype.card_eq_one_iff.mp b.one_index).choose_spec i)).elim
    · simp

end MonoBox

def OnPath {E : R.Rect} (f : R.V D ⟶ R.V E) (S : Set ℝ) : Prop :=
  ∃ u : Route ℝ Pole, ∃ h : u.Valid D E, u.live ⊆ S ∧ f = h.eval R.VDiagram

def Inset.OnTrack (s : Inset (R.V D) R.W) (S : Set ℝ) : Prop :=
  OnPath s.i S ∧ OnPath s.p S

theorem MonoBox.onTrack (b : MonoBox R D) : b.inset.OnTrack {b.i} :=
  ⟨⟨_, valid_c D b.key, (cpath_live ..).trans b.live, rfl⟩,
    ⟨_, valid_d D b.key, (dpath_live ..).trans b.live, rfl⟩⟩

lemma OnPath.comp {E F : R.Rect} {f : R.V D ⟶ R.V E} {g : R.V E ⟶ R.V F} {S : Set ℝ}
    (hf : OnPath f S) (hg : OnPath g S) : OnPath (f ≫ g) S := by
  obtain ⟨u,h,hu,rfl⟩ := hf
  obtain ⟨v,k,hv,rfl⟩ := hg
  exact ⟨_, h.append k, by rw [live_append]; exact Set.union_subset hu hv, Valid.eval_eval ..⟩

namespace Inset.OnTrack

variable {s : Inset (R.V D) R.W} {S : Set ℝ}

theorem put_hatch (h : s.OnTrack S) (x) (hx : x ∈ hatch R D S) :
    s.put x ∈ hatch R .base S := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    apply Subring.subset_closure
    change OnPath (run (s.put x)) S
    exact h.2.comp (OnPath.comp hx h.1)
  | one =>
    apply Subring.subset_closure
    change OnPath (run (s.put 1)) S
    rw [run_put, run_one, Category.id_comp]
    exact h.2.comp h.1
  | zero => simp
  | neg _ _ hx => simpa
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem put_edge (h : s.OnTrack S) (x) (hx : x ∈ edge (hatch R D S)) :
    s.put x ∈ edge (hatch R .base S) := by
  obtain ⟨f,hf,a⟩ := hx
  exact ⟨_, fun j => h.put_hatch _ (hf j), (Lat.Converges.const _).comp (a.comp (.const _))⟩

end Inset.OnTrack

theorem Change.unit {A B : Type*} [Ring A] [Ring B] [Algebra ℚ B]
    {L : Subring A} {x : A} (h : Change L x) (hx : x ∈ L)
    (f : L →+* B) : IsUnit (f ⟨x,hx⟩) := by
  obtain ⟨y,hy,n,hn,e,e'⟩ := h
  have e1 : (⟨x,hx⟩ : L) * ⟨y,hy⟩ = n := Subtype.ext (by simpa using e)
  have e2 : (⟨y,hy⟩ : L) * ⟨x,hx⟩ = n := Subtype.ext (by simpa using e')
  have hn' : IsUnit (n : B) := by
    simpa using ((isUnit_iff_ne_zero.mpr (by positivity) : IsUnit (n : ℚ)).map (algebraMap ℚ B))
  have c : Commute (f ⟨x,hx⟩) (f ⟨y,hy⟩) := by
    unfold Commute SemiconjBy; rw [← map_mul, ← map_mul, e1, e2]
  exact (c.isUnit_mul_iff.mp (by rwa [← map_mul, e1, map_natCast])).1

lemma Change.unitΛ {L : Subring X.A} {x} (h : Change L x) (hx : x ∈ L) :
    IsUnit (X.toΛ x) :=
  h.unit hx (X.toΛ.comp L.subtype)

lemma Change.iso {L : Subring X.A} {x} (h : Change L x) (hx : x ∈ L) :
    IsIso (run x) :=
  End.isUnit_iff _ |>.mp ((h.unitΛ hx).map X.act)

lemma scalar_mono {n : ℕ} (hn : 0 < n) : Mono (n • 𝟙 X.form) := by
  apply (Form.srcFunctor T).mono_of_mono_map
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact X.isLatticeMap.mono_nat _ hn

lemma Change.mono {L : Subring X.A} {x} (h : Change L x) :
    Mono (arrow x) := by
  obtain ⟨y,hy,n,hn,e,e'⟩ := h
  have : Mono (arrow x ≫ arrow y) := by
    rw [← arrow_mul, e', arrow_natCast]
    exact scalar_mono hn
  exact mono_of_mono _ (arrow y)

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
