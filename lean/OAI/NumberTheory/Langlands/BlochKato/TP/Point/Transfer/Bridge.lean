module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.DC

/-!
# Cofunctoriality and cohomology of batch transfer

A `Bridge` certifies identification with transferred rows. Every cochain or
cohomology class has representatives, and we give some support for computing
on these.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer

open Filter Function DC
open scoped ENNReal

variable {Ω : Type} {E : Ω → Point} {s : Ω → ℝ≥0∞} {κ : Ω → Cardinal.{0}} {u : Ultrafilter Ω}
  (T : Transfer E u s κ) {I : Ω → Type}
  {X Y Z : ∀ n, I n → DC (E n).R}


section LaneCross

variable {M : ∀ n, I n → Type} [∀ n i, AddCommGroup (M n i)] [∀ n i, Module (E n).R (M n i)]

lemma flock_subtype_range (A : ∀ n i, Submodule (E n).R (M n i)) :
    (T.flock (fun n i => (A n i).subtype)).range = T.lane A := by
  simp only [← lane_range, Submodule.range_subtype]

@[no_expose]
def lanesIn (A : ∀ n i, Submodule (E n).R (M n i))
    {B : Submodule T.target.R (T.lanes M)} (h : B = T.lane A) :
    B ≃ₗ[T.target.R] T.lanes (fun n i => A n i) :=
  ((LinearEquiv.ofInjective _
    (T.flock_injective _ (.of_forall fun n i => (A n i).subtype_injective))).trans
      (.ofEq _ _ ((T.flock_subtype_range A).trans h.symm))).symm

lemma flock_lanesIn (A : ∀ n i, Submodule (E n).R (M n i))
    {B : Submodule T.target.R (T.lanes M)} (h : B = T.lane A) (x : B) :
    T.flock (fun n i => (A n i).subtype) (T.lanesIn A h x) = x :=
  congrArg Subtype.val ((T.lanesIn A h).symm_apply_apply x)

lemma rep_lanesIn (A : ∀ n i, Submodule (E n).R (M n i))
    {B : Submodule T.target.R (T.lanes M)} (h : B = T.lane A) (x : B) :
    ∀ᶠ ω in T.env, ∀ i, (T.rep (T.lanesIn A h x) ω i).val = T.rep x.val ω i := by
  have h := T.rep_flock (fun n i => (A n i).subtype) (T.lanesIn A h x)
  rw [flock_lanesIn] at h
  exact h.mono fun _ e i => (e i).symm

lemma lanes_eq_iff (x y : T.lanes M) :
    x = y ↔ ∀ᶠ ω in T.env, ∀ i, T.rep x ω i = T.rep y ω i :=
  ⟨by rintro rfl; simp, T.lanes_ext⟩

lemma lanes_zero_iff (x : T.lanes M) :
    x = 0 ↔ ∀ᶠ ω in T.env, ∀ i, T.rep x ω i = 0 := by
  rw [lanes_eq_iff]
  apply eventually_congr
  filter_upwards [T.lanes_zero M] with ω h
  simp only [h]

end LaneCross

section Cohom

variable (X)

private def onCycles (j : ℤ) : (T.dc X).cycles j →ₗ[T.target.R] T.lanes (fun n i => (X n i).H j) :=
  (T.flock (fun n i => (X n i).mkH j)).comp
    (T.lanesIn _ (T.dc_cycles X j)).toLinearMap

private lemma onCycles_surj (j : ℤ) : Surjective (T.onCycles X j) :=
  (T.flock_surjective _ (.of_forall fun n i => (X n i).mkH_surjective j)).comp
    (T.lanesIn _ (T.dc_cycles X j)).surjective

private lemma onCycles_zero (j : ℤ) (x : (T.dc X).cycles j) :
    T.onCycles X j x = 0 ↔ x ∈ (T.dc X).boundaries j := by
  rw [lanes_zero_iff]
  change _ ↔ x.val ∈ (T.flock (fun n i => (X n i).d)).range
  rw [← lane_range, mem_lane]
  apply eventually_congr
  filter_upwards [T.rep_flock (fun n i => (X n i).mkH j) (T.lanesIn _ (T.dc_cycles X j) x),
    T.rep_lanesIn _ (T.dc_cycles X j) x] with ω f e
  apply forall_congr'
  intro i
  simp only [onCycles, LinearMap.comp_apply, LinearEquiv.coe_coe, f,
    mkH_eq_zero, mem_boundaries, e, LinearMap.mem_range]

private def onClass (j : ℤ) : (T.dc X).H j →ₗ[T.target.R] T.lanes (fun n i => (X n i).H j) :=
  (T.dc X).liftH _ (T.onCycles X j) fun x hx => (T.onCycles_zero X j x).mpr hx

@[no_expose]
def dcH (j : ℤ) : (T.dc X).H j ≃ₗ[T.target.R] T.lanes (fun n i => (X n i).H j) :=
  LinearEquiv.ofBijective (T.onClass X j) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro y
      obtain ⟨x, rfl⟩ := (T.dc X).mkH_surjective _ y
      rw [mkH_eq_zero]
      exact (T.onCycles_zero X j x).mp
    · intro y
      obtain ⟨x, rfl⟩ := T.onCycles_surj X j y
      exact ⟨(T.dc X).mkH j x, rfl⟩)

lemma rep_dcH_mkH (j : ℤ) (x : (T.dc X).cycles j) : ∀ᶠ ω in T.env, ∀ i,
    T.rep (T.dcH X j ((T.dc X).mkH j x)) ω i = (X _ i).cls j (T.rep x.val ω i) := by
  filter_upwards [T.rep_flock (fun n i => (X n i).mkH j) (T.lanesIn _ (T.dc_cycles X j) x),
    T.rep_lanesIn _ (T.dc_cycles X j) x] with ω f e i
  exact (f i).trans (by rw [← e, cls_val])

lemma rep_dcH_cls (j : ℤ) {x : T.dc X} (hx : (T.dc X).d x = 0) : ∀ᶠ ω in T.env, ∀ i,
    T.rep (T.dcH X j ((T.dc X).cls j x)) ω i = (X _ i).cls j (T.rep x ω i) := by
  let y : (T.dc X).cycles j := ⟨_, (T.dc X).pp_self j x, (T.dc X).p_cycle j hx⟩
  filter_upwards [T.rep_dcH_mkH X j y, T.rep_dc_p X j x,
    (T.dc_d_zero_iff x).mp hx] with ω h p d i
  rw [cls_of _ _ hx]
  exact (h i).trans (by simpa only [y, p] using (X _ i).cls_p j (d i))

end Cohom

lemma dcMap_H (f : ∀ n i, X n i ⟶d Y n i) (j) (x : (T.dc X).H j) :
    T.dcH Y j ((T.dcMap f).H j x) =
      T.flock (fun n i => (f n i).H j) (T.dcH X j x) := by
  obtain ⟨x, _, d, rfl⟩ := (T.dc X).exists_cls x
  symm
  apply T.flock_eq
  rw [Hom.H_cls _ _ d]
  filter_upwards [T.rep_dcH_cls X j d, T.rep_dcH_cls Y j ((T.dcMap f).cycle d),
    (T.dc_d_zero_iff x).mp d, T.rep_dcMap f x] with ω hx hy d f i
  rw [hx, hy, Hom.H_cls _ _ (d i), f]

structure Bridge (A : DC T.target.R) (X : ∀ n, I n → DC (E n).R) where
  cross : A ⟶d T.dc X
  bij : Bijective cross.f

namespace Bridge

variable {T} {A B C : DC T.target.R} (p : T.Bridge A X) (q : T.Bridge B Y) (r : T.Bridge C Z)

def rep (x : A) (ω : T.Ω) (i) : X (T.idx ω) i := T.rep (p.cross.f x) ω i

def H (j) : A.H j ≃ₗ[T.target.R] T.lanes (fun n i => (X n i).H j) :=
  (LinearEquiv.ofBijective _ (p.cross.quasi_of_bijective p.bij j)).trans (T.dcH X j)

def repH (j) (x : A.H j) (ω : T.Ω) (i) : (X (T.idx ω) i).H j := T.rep (p.H j x) ω i

lemma eq_iff (x y : A) :
    x = y ↔ ∀ᶠ ω in T.env, ∀ i, p.rep x ω i = p.rep y ω i :=
  p.bij.1.eq_iff.symm.trans (T.lanes_eq_iff _ _)

lemma eqH_iff (j) (x y : A.H j) :
    x = y ↔ ∀ᶠ ω in T.env, ∀ i, p.repH j x ω i = p.repH j y ω i :=
  (p.H j).injective.eq_iff.symm.trans (T.lanes_eq_iff _ _)

lemma repH_cls (j) {x : A} (d : A.d x = 0) :
    ∀ᶠ ω in T.env, ∀ i, p.repH j (A.cls j x) ω i = (X _ i).cls j (p.rep x ω i) := by
  change ∀ᶠ ω in T.env, ∀ i, T.rep (T.dcH X j (p.cross.H j (A.cls j x))) ω i = _
  rw [Hom.H_cls _ _ d]
  exact T.rep_dcH_cls _ _ (p.cross.cycle d)

include p in
lemma van (j) (h : ∀ᶠ n in u, ∀ i, (X n i).Van j) : A.Van j := by
  refine ⟨fun x y => (p.eqH_iff j x y).mpr ?_⟩
  filter_upwards [T.eventually h] with ω h i
  exact (h i).allEq _ _

/-- Transfer of a row family of maps via bridges. -/
def push (g : ∀ n i, X n i ⟶d Y n i) : A ⟶d B :=
  (q.cross.inv q.bij).comp ((T.dcMap g).comp p.cross)

def Zoom (f : A ⟶d B) (g : ∀ n i, X n i ⟶d Y n i) : Prop :=
  ∀ x, ∀ᶠ ω in T.env, ∀ i, q.rep (f.f x) ω i = (g _ i).f (p.rep x ω i)

lemma push_zoom (g : ∀ n i, X n i ⟶d Y n i) : p.Zoom q (p.push q g) g := by
  intro x
  simp only [push, rep, Hom.comp_f, LinearMap.comp_apply, Hom.f_inv_f]
  exact T.rep_dcMap g _

variable {p q r} {f : A ⟶d B} {g : ∀ n i, X n i ⟶d Y n i}

lemma Zoom.eq {f' : A ⟶d B} (h : p.Zoom q f g) (k : p.Zoom q f' g) : f = f' := by
  ext x
  apply (q.eq_iff _ _).mpr
  filter_upwards [h x, k x] with ω h k i
  rw [h, k]

lemma Zoom.repH (h : p.Zoom q f g) (j) (x : A.H j) :
    ∀ᶠ ω in T.env, ∀ i, q.repH j (f.H j x) ω i = (g _ i).H j (p.repH j x ω i) := by
  obtain ⟨x, _, d, rfl⟩ := A.exists_cls x
  filter_upwards [h x, p.repH_cls j d, q.repH_cls j (f.cycle d),
    (T.dc_d_zero_iff _).mp (p.cross.cycle d)] with ω h a b dx i
  rw [f.H_cls _ d, a, b, h]
  exact ((g _ i).H_cls _ (dx i)).symm

lemma Zoom.H (h : p.Zoom q f g) (j) (x : A.H j) :
    q.H j (f.H j x) = T.flock (fun n i => (g n i).H j) (p.H j x) :=
  (T.flock_eq _ ((h.repH j x).mono fun _ e i => (e i).symm)).symm

end Bridge
end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
