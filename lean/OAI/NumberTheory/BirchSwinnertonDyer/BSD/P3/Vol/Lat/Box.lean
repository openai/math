module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.FormAbelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Lattice


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Filter Topology

namespace Lat

variable {P : Probe.{u}}

variable [P.Saturated] {A : Type}

theorem boxLattice (X : A → Lat P) (hx : HasBox X) :
    IsLatticeMap (BoxData.incl X) := by
  exact hx.lattice

/-- The box. Its archimedean component is `Ban.bpi` of the archimedean
components. Its discrete component is the sheaf direct sum of the discrete
components. -/
@[instance_reducible] def box (X : A → Lat P) (hx : HasBox X) : Lat P where
  arch := Ban.bpi (fun j ↦ (X j).arch)
  disc := ∐ (fun j ↦ (X j).disc)
  incl := BoxData.incl X
  isLatticeMap := boxLattice X hx

section

variable (X : A → Lat P) (hx : HasBox X)

theorem box_arch : (box X hx).arch = Ban.bpi (fun j ↦ (X j).arch) := rfl
theorem box_disc : (box X hx).disc = ∐ (fun j ↦ (X j).disc) := rfl

@[reassoc] theorem ι_box_incl (j : A) :
    Sigma.ι (fun j ↦ (X j).disc) j ≫ (box X hx).incl =
      (X j).incl ≫ (Ban.bι (fun k ↦ (X k).arch) j).hom :=
  BoxData.ι_incl X j

@[reassoc] theorem box_incl_π [DecidableEq A] (j : A) :
    (box X hx).incl ≫ (Ban.bπ (fun k ↦ (X k).arch) j).hom =
      Sigma.π (fun j ↦ (X j).disc) j ≫ (X j).incl :=
  BoxData.incl_π X j

theorem box_L : (box X hx).L = BoxData.H X :=
  hx.image

theorem box_L_iff {U : P.C} (x : (box X hx).arch.obj U) :
    (box X hx).L x ↔ ∀ j, (X j).L (x.val j) := by
  rw [box_L]
  exact BoxData.H_iff X x

theorem dcost_box (r : ℝ) :
    (box X hx).dcost r = ∑' j, (X j).dcost r := by
  have := hx.countable
  rw [dcost,box_L]
  exact BoxData.dcost_H X r

theorem ccost_box_le (r : ℝ) :
    (box X hx).ccost r ≤ ∑' j, (X j).ccost r := by
  have := hx.countable
  rw [ccost,box_L]
  exact BoxData.ccost_H X r

theorem lcost_box_le (t : ℝ) :
    (box X hx).lcost t ≤ ∑' j, (X j).lcost t := by
  rw [lcost,dcost_box]
  exact sup_le (ENNReal.tsum_le_tsum fun _ ↦ le_sup_left)
    ((ccost_box_le ..).trans (ENNReal.tsum_le_tsum fun _ ↦ le_sup_right))

theorem dim_box :
    (box X hx).dim = ∑' j, (X j).dim := by
  have := hx.countable
  exact Ban.dim_bpi fun j ↦ (X j).finite

def boxι (j : A) : X j ⟶ box X hx :=
  ofDisc _ _ _ _ (ι_box_incl X hx j)

open Classical in
def boxπ (j : A) : box X hx ⟶ X j :=
  ofDisc _ _ _ _ (box_incl_π X hx j).symm

@[simp] theorem boxι_arch (j : A) :
    (boxι X hx j).arch = Ban.bι (fun k ↦ (X k).arch) j := rfl
@[simp] theorem boxπ_arch (j : A) :
    (boxπ X hx j).arch = Ban.bπ (fun k ↦ (X k).arch) j := rfl

@[simp] theorem integral_boxι (j : A) : (boxι X hx j).Integral := integral_ofDisc ..
@[simp] theorem integral_boxπ (j : A) : (boxπ X hx j).Integral := integral_ofDisc ..

@[simp] theorem boxι_disc (j : A) :
    (boxι X hx j).disc (integral_boxι ..) = Sigma.ι (fun j ↦ (X j).disc) j :=
  ofDisc_disc ..

theorem boxπ_disc [DecidableEq A] (j : A) :
    (boxπ X hx j).disc (integral_boxπ ..) = Sigma.π (fun j ↦ (X j).disc) j :=
  Hom.disc_eq _ (box_incl_π X hx j).symm

@[reassoc (attr := simp)] theorem boxι_boxπ_self (j : A) :
    boxι X hx j ≫ boxπ X hx j = 𝟙 _ :=
  hom_ext (Ban.bι_bπ_self _ j)

@[reassoc (attr := simp)] theorem boxι_boxπ_ne {i j : A} (h : i ≠ j) :
    boxι X hx i ≫ boxπ X hx j = 0 :=
  hom_ext (Ban.bι_bπ_ne _ h)

@[reassoc] theorem boxι_boxπ [DecidableEq A] (i j : A) :
    boxι X hx i ≫ boxπ X hx j = if h : i = j then eqToHom (congrArg X h) else 0 := by
  split
  · subst j
    exact boxι_boxπ_self ..
  · exact boxι_boxπ_ne _ _ ‹_›

@[simp] theorem ocost_boxι (j : A) : ocost (boxι X hx j).arch 0 = 0 := Ban.ocost_bι _ j
@[simp] theorem ocost_boxπ (j : A) : ocost (boxπ X hx j).arch 0 = 0 := Ban.ocost_bπ _ j

end

theorem incl_ext {X Y : Lat P} {f g : X.arch.obj ⟶ Y.arch.obj}
    (e : X.incl ≫ f = X.incl ≫ g) : f = g := by
  have h : X.incl ≫ (f - g) = 0 := by rw [Preadditive.comp_sub,e,sub_self]
  let k : Form.of _ X.isForm ⟶ Form.of _ Y.isForm :=
    Form.homMk 0 (f - g) (h.trans (zero_comp ..).symm)
  have hk : k = 0 := Form.srcMap_injective rfl
  exact sub_eq_zero.mp (congrArg Form.tgtMap hk)

section

variable {X : A → Lat P} {hx : HasBox X} {Y : Lat P}

theorem boxι_arch_ext {f g : (box X hx).arch.obj ⟶ Y.arch.obj}
    (e : ∀ j, (boxι X hx j).arch.hom ≫ f = (boxι X hx j).arch.hom ≫ g) : f = g := by
  apply incl_ext
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  rw [ι_box_incl_assoc, ι_box_incl_assoc]
  exact congrArg (_ ≫ ·) (e j)

theorem boxι_ext {f g : box X hx ⟶ Y}
    (e : ∀ j, boxι X hx j ≫ f = boxι X hx j ≫ g) : f = g :=
  hom_ext (Ban.hom_ext (boxι_arch_ext fun j ↦ by
    rw [← Ban.comp_hom, ← comp_arch, e]; rfl))

theorem boxπ_ext {f g : Y ⟶ box X hx}
    (e : ∀ j, f ≫ boxπ X hx j = g ≫ boxπ X hx j) : f = g :=
  hom_ext (Ban.bpi_ext fun j ↦ congrArg Hom.arch (e j))

theorem integral_box_iff (f : Y ⟶ box X hx) :
    f.Integral ↔ ∀ j, (f ≫ boxπ X hx j).Integral := by
  refine ⟨fun h j ↦ h.comp (integral_boxπ ..), fun h ↦ f.integral_iff_le.mpr ?_⟩
  intro U x hmem
  exact (box_L_iff X hx _).mpr fun j ↦ (h j).maps hmem

theorem integral_box_iff' (f : box X hx ⟶ Y) :
    f.Integral ↔ ∀ j, (boxι X hx j ≫ f).Integral := by
  refine ⟨fun h j ↦ (integral_boxι ..).comp h, fun h ↦ ⟨Sigma.desc (fun j ↦
    (boxι X hx j ≫ f).disc (h j)), ?_⟩⟩
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, Hom.disc_incl, ι_box_incl_assoc]
  rfl

theorem integral_box_box_iff {B : Type} {Y : B → Lat P} {hy : HasBox Y}
    (f : box X hx ⟶ box Y hy) :
    f.Integral ↔ ∀ a b, (boxι X hx a ≫ f ≫ boxπ Y hy b).Integral := by
  rw [integral_box_iff']
  simp only [integral_box_iff,Category.assoc]

end

variable {I : Type*} {u : I → ℝ} {J : I → Type}

theorem tame_boxι (X : ∀ i, J i → Lat P) (hx : ∀ i, HasBox (X i))
    (j : ∀ i, J i) : Tame u (fun i ↦ boxι (X i) (hx i) (j i)) :=
  .of_integral (ScaledWeight.of_ocost_zero fun _ ↦ ocost_boxι ..) fun _ ↦ integral_boxι ..

theorem tame_boxπ (X : ∀ i, J i → Lat P) (hx : ∀ i, HasBox (X i))
    (j : ∀ i, J i) : Tame u (fun i ↦ boxπ (X i) (hx i) (j i)) :=
  .of_integral (ScaledWeight.of_ocost_zero fun _ ↦ ocost_boxπ ..) fun _ ↦ integral_boxπ ..

attribute [simp] box_arch box_disc

namespace GoodBox

variable {G : Grading u J} {X : ∀ i, J i → Lat P} (hx : GoodBox G X)

abbrev box (i : I) : Lat P := Lat.box (X i) (hx.single i)

abbrev ι (i : I) (a : J i) : X i a ⟶ hx.box i := boxι (X i) (hx.single i) a

abbrev π (i : I) (a : J i) : hx.box i ⟶ X i a := boxπ (X i) (hx.single i) a

theorem controlled_box : Controlled u hx.box := by
  obtain ⟨Q,h⟩ := hx.sum_lcost
  exact controlled_iff_lcost.mpr ⟨Q,fun t ht i hi ↦ (lcost_box_le ..).trans (h t ht i hi)⟩

theorem tame_ι {v : Sigma J → ℝ} : Tame v (fun p ↦ hx.ι p.1 p.2) :=
  tame_boxι _ _ _

theorem tame_π {v : Sigma J → ℝ} : Tame v (fun p ↦ hx.π p.1 p.2) :=
  tame_boxπ _ _ _

end GoodBox

theorem isControlled_box (X : A → Lat P) (hx : HasBox X) :
    (box X hx).IsControlled :=
  hx.choose_spec.controlled_box.single ()


section
variable (X : A → Lat P) (hx : HasBox X)

/-- Finite partial identity of the box. -/
def boxCut (s : Finset A) : box X hx ⟶ box X hx :=
  ∑ j ∈ s, boxπ X hx j ≫ boxι X hx j

@[reassoc] theorem boxι_boxCut [DecidableEq A] (s : Finset A) (j : A) :
    boxι X hx j ≫ boxCut X hx s = if j ∈ s then boxι X hx j else 0 := by
  rw [boxCut, Preadditive.comp_sum]
  by_cases h : j ∈ s
  · rw [_root_.ite_eq_left h, Finset.sum_eq_single_of_mem j h]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
  · rw [_root_.ite_eq_right h]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [(ne_of_mem_of_not_mem hk h).symm]

@[reassoc] theorem boxCut_boxπ [DecidableEq A] (s : Finset A) (j : A) :
    boxCut X hx s ≫ boxπ X hx j = if j ∈ s then boxπ X hx j else 0 := by
  rw [boxCut, Preadditive.sum_comp]
  by_cases h : j ∈ s
  · rw [_root_.ite_eq_left h, Finset.sum_eq_single_of_mem j h]
    · simp
    · intro k _ hk; simp [hk]
  · rw [_root_.ite_eq_right h]
    exact Finset.sum_eq_zero fun k hk ↦ by simp [ne_of_mem_of_not_mem hk h]

@[simp] theorem integral_boxCut (s : Finset A) : (boxCut X hx s).Integral :=
  integral_sum fun _ _ ↦ (integral_boxπ ..).comp (integral_boxι ..)

@[simp] theorem ocost_boxCut (s : Finset A) : ocost (boxCut X hx s).arch 0 = 0 := by
  classical
  refine (Ban.ocost_bpi_eq_zero_iff ..).mpr fun j ↦ ?_
  change ocost (boxCut X hx s ≫ boxπ X hx j).arch 0 = 0
  rw [boxCut_boxπ]
  split <;> simp

theorem boxCut_disc [DecidableEq A] (s : Finset A) :
    (boxCut X hx s).disc (integral_boxCut ..) =
    ∑ j ∈ s, Sigma.π (fun k ↦ (X k).disc) j ≫ Sigma.ι (fun k ↦ (X k).disc) j := by
  unfold boxCut
  rw [sum_disc _ _ (fun _ ↦ (integral_boxπ ..).comp (integral_boxι ..))]
  apply Finset.sum_congr rfl
  intro j _
  rw [comp_disc (integral_boxπ ..) (integral_boxι ..), boxπ_disc, boxι_disc]

end

theorem tame_boxCut (X : ∀ i, J i → Lat P) (hx : ∀ i, HasBox (X i))
    (s : ∀ i, Finset (J i)) : Tame u (fun i ↦ boxCut (X i) (hx i) (s i)) :=
  .of_integral (ScaledWeight.of_ocost_zero fun _ ↦ ocost_boxCut ..) fun _ ↦ integral_boxCut ..

namespace GoodBox

variable {G : Grading u J} {X : ∀ i, J i → Lat P} (hx : GoodBox G X)

abbrev trunc (i : I) (n : ℕ) : hx.box i ⟶ hx.box i :=
  boxCut (X i) (hx.single i) (G.cut i n)

@[reassoc] theorem ι_trunc (i : I) (n : ℕ) (j : J i) :
    hx.ι i j ≫ hx.trunc i n = if G.deg i j < n then hx.ι i j else 0 := by
  classical
  simp only [ι,trunc,boxι_boxCut,G.mem_cut]

@[reassoc] theorem trunc_π (i : I) (n : ℕ) (j : J i) :
    hx.trunc i n ≫ hx.π i j = if G.deg i j < n then hx.π i j else 0 := by
  classical
  simp only [π,trunc,boxCut_boxπ,G.mem_cut]

end GoodBox
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
