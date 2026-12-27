module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Cert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Ramp.Goods
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Into
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.UltraComplete

/-!
# Landing an approximate License

Pass from room approximations to a License using an exact diagonal comparison
after taking a rank ultrapower.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter BSD.SharedCat
open scoped Topology

namespace BSD.P3.Timepiece.Escapement.Ramp

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {P : Type*} [PartialOrder P] [AddCommGroup P] [IsOrderedAddMonoid P] [Module ℝ P]

public structure Flight (W : WSys C) (d : ℝ) (m : Market P) (I : P → W.Ink) where
  U : ℕ → Room P C
  mount (n R) : ((U n).atTwist 0).obj R ⟶ W.obj R
  iso (n R) : IsIso (mount n R)
  natural n {R S} (h : S ≤ R) :
    ((U n).atTwist 0).arr h ≫ mount n S = mount n R ≫ W.arr h
  identify {p} : 0 ≤ p → ∀ R,
    Tendsto (fun n => ((U n).ink 0 p R).push (mount n R)) atTop (𝓝 (I p R))
  exact (n t) : ((U n).atTwist t).Exact d
  mass_nonneg {p : P} : 0 ≤ p → 0 ≤ m.mass p
  mass_smul (a : ℝ) (p : P) : m.mass (a • p) = a * m.mass p
  tall {p : P} : 0 ≤ p → ∀ (t : P) (R : Quad), R.Tall (m.mass p) →
    Tendsto (fun n => cost ((U n).ink t p R)) atTop (𝓝 (d * R.x.w * m.mass p))
  tall_swap {p : P} : 0 ≤ p → ∀ (t : P) (R : Quad), R.swap.Tall (m.mass p) →
    Tendsto (fun n => cost ((U n).ink t p R)) atTop (𝓝 (d * R.y.w * m.mass p))
  wide {p q : P} {M E : ℝ} : 0 ≤ p → 0 ≤ q → 1 ≤ M → m.touch p q M E →
    ∀ a : ℝ, 0 ≤ a → ∀ (t : P) (R : Quad), R.Wide (M * (m.mass (a • p) + m.mass q)) →
    Tendsto (fun n => cost ((U n).ink t (a • p) R ⊔ (U n).ink t q R))
      atTop (𝓝 (d * (a * E)))

variable {W : WSys C} {d : ℝ} {m : Market P} {I : P → W.Ink}
namespace Flight
variable (a : Flight W d m I)

def u : Ultrafilter ℕ := Ultrafilter.of atTop
lemma u_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
/- The ultrapower is gap-complete by countable incompleteness. -/
local notation "T" => Ultra.const C u
local notation "D" => Ultra.diagonal C u

@[instance_reducible] def window (t : P) : WSys (T).UL where
  obj R := ⟨fun n => ((a.U n).atTwist t).obj R,
    Ultra.std_bounded (.of_forall fun n => ((a.exact n t).length R).le)⟩
  arr h := (T).arrow _ _ fun n => ((a.U n).atTwist t).arr h
  arr_id _ := by
    rw [← (T).arrow_id]
    exact (T).arrow_congr _ _ (.of_forall fun n => ((a.U n).atTwist t).arr_id _)
  arr_comp _ _ := by
    rw [(T).arrow_comp_arrow]
    exact (T).arrow_congr _ _ (.of_forall fun n => ((a.U n).atTwist t).arr_comp ..)

lemma exact_window (t) : (a.window t).Exact d where
  nonneg := (a.exact 0 t).nonneg
  length R := tendsto_nhds_unique_of_eventuallyEq
    (Ultra.std_tendsto_len _) tendsto_const_nhds (.of_forall fun n => (a.exact n t).length R)
  pre h := (T).epi_arrow _ _ (.of_forall fun n => (a.exact n t).pre h)
  suf h := (T).mono_arrow _ _ (.of_forall fun n => (a.exact n t).suf h)

@[instance_reducible] def lounge : Room P (T).UL where
  atTwist := a.window
  grow h R := (T).arrow _ _ fun n => (a.U n).grow h R
  grow_id _ _ := by
    rw [← (T).arrow_id]
    exact (T).arrow_congr _ _ (.of_forall fun n => (a.U n).grow_id ..)
  grow_comp _ _ _ := by
    rw [(T).arrow_comp_arrow]
    exact (T).arrow_congr _ _ (.of_forall fun n => (a.U n).grow_comp ..)
  natural {_ _} _ {_ _} _ := by
    simp only [window,(T).arrow_comp_arrow]
    exact (T).arrow_congr _ _ (.of_forall fun n => (a.U n).natural ..)

lemma ink (t) {p} (hp : 0 ≤ p) (R) :
    a.lounge.ink t p R = (T).cut _ fun n => (a.U n).ink t p R := by
  simp only [Room.ink_eq _ _ hp, lounge]
  rw [← (T).cut_image]

lemma cost_cut {X : (T).UL} {S : ∀ i, Subobject (X.rep i)} {b : ℝ}
    (h : Tendsto (fun n => cost (S n)) atTop (𝓝 b)) :
    cost ((T).cut X S) = b := by
  have := Ultra.std_tendsto_dirDist X (fun _ => ⊤) S
  rw [Ultra.cut_top] at this
  exact tendsto_nhds_unique this (h.mono_left u_le)

variable [PosSMulMono ℝ P]

lemma fair : a.lounge.Fair d m where
  exact := a.exact_window
  mass_nonneg := a.mass_nonneg
  mass_smul := a.mass_smul
  tall hp t R h := by rw [ink _ _ hp]; exact cost_cut (a.tall hp t R h)
  tall_swap hp t R h := by rw [ink _ _ hp]; exact cost_cut (a.tall_swap hp t R h)
  wide hp hq hm he r hr t R h := by
    rw [ink _ _ hq, ink _ _ (smul_nonneg hr hp), ← (T).cut_sup]
    exact cost_cut (a.wide hp hq hm he r hr t R h)

omit [PosSMulMono ℝ P] in
lemma iso_cut (R) :
    IsIso ((T).arrow ((a.window 0).obj R) ((D).obj (W.obj R)) fun n => a.mount n R) :=
  (T).isIso_arrow _ _ (.of_forall fun n => a.iso n R)

attribute [local instance] iso_cut

def comp : W.Comparison (a.lounge.atTwist 0) D where
  length := Ultra.diagonal_lenPres _ _
  iso R := (asIso ((T).arrow ((a.window 0).obj R) ((D).obj (W.obj R))
    fun n => a.mount n R)).symm
  natural h := by
    rw [Iso.symm_hom,Iso.symm_hom,Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
    simp only [Ultra.diagonal_map, asIso_hom, lounge, window, Ultra.arrow_comp_arrow]
    exact ((T).arrow_congr _ _ (.of_forall fun n => a.natural n h)).symm

omit [PosSMulMono ℝ P] in
lemma compare_cut {p} (hp : 0 ≤ p) (R) :
    a.comp.map (I p R) = a.lounge.ink 0 p R := by
  apply Subobject.push_injective (a.comp.iso R).inv
  rw [ink _ _ hp]
  simp only [WSys.Comparison.map, ← Subobject.push_comp,Iso.hom_inv_id,Subobject.push_id]
  simp only [Ultra.fmap_diagonal,comp,Iso.symm_inv,asIso_hom]
  erw [← (T).cut_push]
  symm
  refine dist_eq_zero.mp (tendsto_nhds_unique (Ultra.std_tendsto_dist ..) ?_)
  exact (tendsto_iff_dist_tendsto_zero.mp (a.identify hp R)).mono_left u_le

end Flight
variable [PosSMulMono ℝ P] [Length.Complete C]

public theorem Flight.license (a : Flight W d m I) : W.License d m I := by
  have : CountablyIncomplete Flight.u := .of_le_atTop Flight.u_le
  exact (a.fair.license 0).desc a.comp fun _ hp R => a.compare_cut hp R

end BSD.P3.Timepiece.Escapement.Ramp

end OAI.NumberTheory.BirchSwinnertonDyer
