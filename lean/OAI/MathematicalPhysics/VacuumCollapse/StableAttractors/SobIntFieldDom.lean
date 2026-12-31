module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.RDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set MeasureTheory Filter
open scoped ContDiff Topology

/-!
# Field estimate wrappers

`RDom` for `HOn` and periodic `Torus.Has`.
Methods on `RDom` named `h...`, `t...` respectively, usable also after
general raw operations such as `add`, `congr`, `trans`.
-/

open Torus Gauge

variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Raw space of continuous periodic fields. -/
def Torus.tRaw (s : ℝ) : RawSpace (X d → E) where
  Has := Has s
  size := hnorm s
  zero := has_zero s
  add := Has.add
  smul c _ h := h.smul c
  nonneg _ := hnorm_nonneg ..
  add_le := Has.hnorm_add_le
  size_smul c _ h := h.hnorm_smul c

/-- Periodic Sobolev estimate: membership and a bound uniform up to constant,
along our ultrafilter. -/
abbrev TDom (s : ℝ) (f : ℋ (X d → E)) (r : ℋ ℝ) : Prop :=
  RDom (tRaw s) f r

/-- Integer Sobolev estimate. -/
abbrev HDom [CompleteSpace E] (n : ℕ) (f : ℋ (X d → E))
    (U : ℋ (Set (X d))) (r : ℋ ℝ) : Prop :=
  RDom (hOnSpace n U E) f r

namespace RDom

variable {s t : ℝ} {f : ℋ (X d → E)} {g : ℋ (X d → F)} {r : ℋ ℝ} {ι : Type}

lemma tHas (h : TDom s f r) : Ev (Has s f) := h.has

lemma tNorm (h : TDom s f r) : ordinary.Dom (hnorm s f) r := h.dom

lemma tSelf (h : Ev (Has s f)) : TDom s f (hnorm s f) := self h

lemma tConst {f : X d → E} (h : Has s f) : TDom s f 1 := const h

lemma tOfBd (h : Ev (Bd s f r)) : TDom s f r := by
  apply of_bd
  evt [h]; exact ⟨h.has, h.le⟩

lemma tMap {C : ℝ} (h : TDom s f r)
    (he : Ev (Has s f → Bd t g (C * hnorm s f))) : TDom t g r := by
  apply h.map_const (C := C)
  evt [he]
  exact fun hf => ⟨(he hf).has, (he hf).le⟩

lemma tLower (h : TDom s f r) (ht : t ≤ s) : TDom t f r := by
  apply h.map_le
  evt []
  intro hf
  change Has s _ at hf
  exact ⟨hf.lower ht, (hf.bd.lower ht).le⟩

lemma tClm (h : TDom s f r) (L : E →L[ℝ] F) : TDom s (fun x => L (f x)) r := by
  apply h.tMap (C := ‖L‖)
  evt []
  exact fun hf => hf.bd.clm L

lemma tSum (J : Finset ι) {f : ℋ (ι → X d → E)} (h : ∀ i ∈ J, TDom s (f i) r) :
    TDom s (fun x => ∑ i ∈ J, f i x) r := by
  apply (sum J h).congr
  evt []; ext; simp

lemma tPair (h : TDom s f r) (k : TDom s g r) : TDom s (fun x => (f x, g x)) r := by
  apply ((h.tClm (.inl ℝ E F)).add (k.tClm (.inr ℝ E F))).congr
  evt []; ext <;> simp

lemma tPi [Fintype ι] {f : ℋ (ι → X d → E)} (h : ∀ i, TDom s (f i) r) :
    TDom s (fun x i => f i x) r := by
  classical
  apply (tSum Finset.univ fun i _ => (h i).tClm (.single ℝ (fun _ => E) i)).congr
  evt []; ext x i; simp [Pi.single_apply]

variable [CompleteSpace E] [CompleteSpace F] {U V : ℋ (Set (X d))} {n m : ℕ}

lemma hHas (h : HDom n f U r) : Ev (HOn n f U) := h.has

lemma hNormDom (h : HDom n f U r) : ordinary.Dom (hNorm n f U) r := h.dom

lemma hSelf (h : Ev (HOn n f U)) : HDom n f U (hNorm n f U) := self h

lemma hConst {f : X d → E} {U : Set (X d)} (h : HOn n f U) : HDom n f U 1 := const h

lemma hMap {C : ℝ} (h : HDom n f U r)
    (he : Ev (HOn n f U → HOn m g V ∧ hNorm m g V ≤ C * hNorm n f U)) :
    HDom m g V r := by
  apply h.map_const (C := C)
  evt [he]
  exact fun hf => ⟨(he hf).1, (he hf).2⟩

lemma hMapLe (h : HDom n f U r)
    (he : Ev (HOn n f U → HOn m g V ∧ hNorm m g V ≤ hNorm n f U)) :
    HDom m g V r := h.hMap (C := 1) (by simpa only [one_mul])

lemma hLower (h : HDom n f U r) (hm : m ≤ n) : HDom m f U r := by
  apply h.hMapLe
  evt []
  exact fun hf => ⟨hf.of_le hm, hNorm_of_le _ _ hm⟩

lemma hMono (h : HDom n f U r) (hs : Ev (V ⊆ U)) : HDom n f V r := by
  apply h.hMapLe
  evt [hs]
  exact fun hf => ⟨hf.mono hs, hf.mem.norm_mono hs⟩

lemma hEq {g : ℋ (X d → E)} (h : HDom n f U r) (he : Ev (EqOn f g U)) : HDom n g U r := by
  apply h.hMapLe
  evt [he]
  intro hf
  refine ⟨hf.congr he, le_of_eq (hf.mem.norm_congr ?_).symm⟩
  exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hx => he (interior_subset hx)

lemma hClm (h : HDom n f U r) (L : E →L[ℝ] F) : HDom n (fun x => L (f x)) U r := by
  apply h.hMap (C := ‖L‖)
  evt []
  exact fun hf => ⟨hf.clm L, hf.mem.norm_clm L⟩

lemma hPd (h : HDom (n+1) f U r) (hc : Ev (COn 1 f U)) (i : Fin d) : HDom n (pd i f) U r := by
  apply h.hMapLe
  evt [hc]
  intro hf
  refine ⟨hf.pder hc i, ?_⟩
  rw [← hf.mem.pd_eq (fun x hx => hc x (interior_subset hx)) i]
  exact hNorm_wpd_le ..

lemma hSum (J : Finset ι) {f : ℋ (ι → X d → E)} (h : ∀ i ∈ J, HDom n (f i) U r) :
    HDom n (fun x => ∑ i ∈ J, f i x) U r := by
  apply (sum J h).congr
  evt []; ext; simp

lemma hPair (h : HDom n f U r) (k : HDom n g U r) : HDom n (fun x => (f x, g x)) U r := by
  apply ((h.hClm (.inl ℝ E F)).add (k.hClm (.inr ℝ E F))).congr
  evt []; ext <;> simp

lemma hPi [Fintype ι] {f : ℋ (ι → X d → E)} (h : ∀ i, HDom n (f i) U r) :
    HDom n (fun x i => f i x) U r := by
  classical
  apply (hSum Finset.univ fun i _ => (h i).hClm (.single ℝ (fun _ => E) i)).congr
  evt []; ext x i; simp [Pi.single_apply]

end RDom

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
