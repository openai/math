module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Cubes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fork

/-!
# Trimming and subdividing

Ribbon cube geometries supplied by the nominal star tests:
* shrinking test gives squeeze;
* subdivision gives fenced fork.

Criteria for families. The clearance sufficient for subdivision is
purely nominal.

The resulting diagrams live in the fast category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open P3.Stars P4 Real

namespace Epoch

variable {s J : Finset ℝ} {I : Type}

/-- Shrinking family geometry. -/
structure Prune (e : Epoch) (b : Bgt I) (k : I → Docking) (q : I → ℝ)
    {s J : Finset ℝ} (E : I → Shrinking (short s) J) : Prop where
  good (t : Ribbon.Corners J) : e.Good b k q (fun i => (E i).stars.obj t)

lemma squeeze (e : Epoch) (k : Docking) (q : ℝ) (E : Shrinking (short s) J) :
    Ribbon.Squeeze (fun t => e.ribbon s k q (E.stars.obj t)) id := by
  let T := e.ribbon s k q E.base
  have p := T.plain_shrink (J := J) (E.base.scale k.logLen)
    (scaleAll E.w E.base.root k.logLen) E.leaf (scaleAll_mono E.le _ _)
  have eq (t : Ribbon.Corners J) :
      e.ribbon s k q (E.stars.obj t) =
        T.plain ((E.base.scale k.logLen).shrink (scaleAll E.w E.base.root k.logLen) t.val) := by
    rw [← Aster.shrink_scale,← k.physical_eq]
    rfl
  rw [show (fun t => e.ribbon s k q (E.stars.obj t)) = _ from funext eq]
  exact p

/-- Admissible binary cut. -/
structure Petal (s : Finset ℝ) extends BinaryCut ℝ Unit where
  within : toBinaryCut.Within (short s)

namespace Petal

variable (a : Petal s)

/-- Four corners in Short. -/
abbrev top : Short s := ⟨a.parent,a.within.parent⟩
abbrev lhs : Short s := ⟨a.left,a.within.left⟩
abbrev rhs : Short s := ⟨a.right,a.within.right⟩
abbrev low : Short s := ⟨a.meet,a.within.meet⟩

abbrev high : ℝ := (Docking.spoke none a.parent a.i).height

lemma high_nonneg : 0 ≤ a.high := (Docking.spoke_valid ..).height_nonneg

/-- Pays the guard in nominal units. -/
def Clears (C : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ a.toBinaryCut.Slit δ ∧ a.high * (1 + log (1 + δ⁻¹)) ≤ C

lemma clears_mono {C C'} (h : a.Clears C) (le : C ≤ C') : a.Clears C' :=
  let ⟨_,d,p,h⟩ := h; ⟨_,d,p,h.trans le⟩

lemma clears {C δ : ℝ} (d : 0 < δ) (p : a.toBinaryCut.Slit δ)
    (h : a.high * (1 + δ⁻¹) ≤ C) : a.Clears C := by
  refine ⟨_,d,p,(mul_le_mul_of_nonneg_left ?_ a.high_nonneg).trans h⟩
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + δ⁻¹ by positivity)]

private lemma scale_slit (μ : ℝ → ℝ) {δ} (p : a.toBinaryCut.Slit δ) :
    (a.scale μ).Slit δ := by
  intro g t s x y
  simp only [BinaryCut.scale, scaleWind_apply, Window.scale_apply,
    mul_lt_mul_iff_right₀ (exp_pos _)] at x y
  simpa using p _ _ _ x y

private lemma pay (k : Docking) {δ C} (d : 0 < δ)
    (h : a.high * (1 + log (1 + δ⁻¹)) ≤ C) :
    (k.spoke a.parent a.i).wire δ ≤ C * k.scale a.parent.root := by
  have h0 := (k.spoke_valid a.parent a.i).span_nonneg
  have h1 := span_lt k a.within.parent a.leaf
  rw [Spoke.wire,k.height,mul_assoc,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (k.scale_pos _).le
  refine (mul_le_mul_of_nonneg_left ?_ a.high_nonneg).trans h
  refine add_le_add (h1.trans horizon_lt_one).le (Real.log_le_log (by positivity) ?_)
  rw [← one_div]
  gcongr
  unfold horizon at h1
  linarith

lemma exists_clears : ∃ c, 0 < c ∧ a.Clears c := by
  obtain ⟨δ,d,p⟩ := a.sep
  exact ⟨_,zero_lt_one.trans_le (le_max_right ..), a.clears d p (le_max_left ..)⟩

def Safe (e : Epoch) (k : Docking) (q C : ℝ) : Prop :=
  Ribbon.Fenced (e.ribbon s k q a.top) (e.ribbon s k q a.lhs)
    (e.ribbon s k q a.rhs) (e.ribbon s k q a.low)
    a.i (Finsupp.single (.infinite ()) (C * k.scale a.parent.root))

lemma fenced (e : Epoch) (k : Docking) (q : ℝ) {C} (h : a.Clears C) :
    a.Safe e k q C := by
  have h2 : horizon ≤ Real.log 2 := by
    have z := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at z
    unfold horizon; linarith
  obtain ⟨δ,d,p,h⟩ := h
  have f := (a.scale k.logLen).fenced_short (e.ribbon s k q a.top) d (a.scale_slit _ p)
  rw [BinaryCut.scale_parent, BinaryCut.scale_left,BinaryCut.scale_right,BinaryCut.scale_meet,
    ← k.physical_eq,← k.physical_eq,← k.physical_eq,← k.physical_eq] at f
  exact f ((span_lt k a.within.parent a.leaf).trans_le h2) (a.pay k d h)

end Petal

/-- Admissible family of subdivisions. -/
structure Calix (e : Epoch) (b : Bgt I) (k : I → Docking) (q : I → ℝ)
    {s : Finset ℝ} (A : I → Petal s) : Prop where
  top : e.Good b k q (fun i => (A i).top)
  lhs : e.Good b k q (fun i => (A i).lhs)
  rhs : e.Good b k q (fun i => (A i).rhs)
  low : e.Good b k q (fun i => (A i).low)
  clear : ∃ c, 0 < c ∧ ∀ i, (A i).Safe e (k i) (q i) (c * b.rate i)

end Epoch

namespace Bgt.Orb

open Epoch

variable {I : Type} {b : Bgt I} {k : I → Docking} {s J : Finset ℝ}
    (hk : b.Orb k) (e : Epoch) (q : ℝ)
include hk

lemma prune (E : Shrinking (short s) J) :
    e.Prune b k (fun _ => q) (fun _ => E) :=
  ⟨fun _ => hk.good ..⟩

lemma calix (a : Petal s) :
    e.Calix b k (fun _ => q) (fun _ => a) where
  top := hk.good ..
  lhs := hk.good ..
  rhs := hk.good ..
  low := hk.good ..
  clear := by
    obtain ⟨c,hc,z⟩ := a.exists_clears
    exact ⟨c,hc,fun i => a.fenced _ _ _ (a.clears_mono z
      (le_mul_of_one_le_right hc.le (b.one_le_rate i)))⟩

end Bgt.Orb


namespace Epoch

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {s J : Finset ℝ} {I : Type} {e : Epoch} {b : Bgt I} {k : I → Docking}
  {q r t : I → ℝ}

namespace Good

variable {A B C : I → Short s}
    (hA : e.Good b k q A) (hB : e.Good b k r B) (hs : e.Zone s)
    (le : A ≤ B) (root : ∀ i, (A i).val.root = (B i).val.root) (cut : q ≤ r)

abbrev fast : Fast (PCat (e.base s b)) := ⟨hA.y hs⟩

/-- Monotone map in the fast category. -/
def frost : hA.fast hs ⟶ hB.fast hs := ⟨_, hA.mono_del hB hs le root cut⟩

@[simp]
lemma frost_f : (hA.frost hB hs le root cut).f = hA.mono hB hs le root cut := rfl

@[simp] lemma frost_id : hA.frost hA hs le_rfl (fun _ => rfl) le_rfl = 𝟙 _ :=
  Fast.hom_ext (hA.mono_id hs)

lemma frost_comp (hC : e.Good b k t C)
    (le' root' cut') :
    hA.frost hB hs le root cut ≫ hB.frost hC hs le' root' cut' =
      hA.frost hC hs (le.trans le') (fun i => (root i).trans (root' i)) (cut.trans cut') :=
  Fast.hom_ext (hA.mono_comp hB hs le root cut hC le' root' cut')

lemma fast_dead (h : ∀ i, (A i).val.mask = ∅) : IsZero (hA.fast hs) :=
  (IsZero.iff_id_eq_zero _).mpr (Fast.hom_ext ((hA.dead hs h).eq_of_src _ _))

end Good

namespace Prune

variable {E : I → Shrinking (short s) J}
  (h : e.Prune b k q E) (hs : e.Zone s)

/-- The cube of a shrinking family, in the fast category. -/
@[instance_reducible]
def cube : Subsets J ⥤ Fast (PCat (e.base s b)) where
  obj t := (h.good t).fast hs
  map {r t} f := (h.good r).frost (h.good t) hs
    (fun i => leOfHom ((E i).stars.map f)) (fun _ => rfl) le_rfl
  map_id _ := Good.frost_id ..
  map_comp _ _ := (Good.frost_comp ..).symm

lemma cube_map {r t : Subsets J} (f : r ⟶ t) :
    (h.cube hs).map f = (h.good r).frost (h.good t) hs
      (fun i => leOfHom ((E i).stars.map f)) (fun _ => rfl) le_rfl := rfl

end Prune

namespace Calix
variable {A : I → Petal s}
  (h : e.Calix b k q A) (hs : e.Zone s)

abbrev L : h.top.fast hs ⟶ h.lhs.fast hs :=
  h.top.frost h.lhs hs (fun i => (A i).toLeft) (fun _ => rfl) le_rfl

abbrev R : h.top.fast hs ⟶ h.rhs.fast hs :=
  h.top.frost h.rhs hs (fun i => (A i).toRight) (fun _ => rfl) le_rfl

abbrev LM : h.lhs.fast hs ⟶ h.low.fast hs :=
  h.lhs.frost h.low hs (fun i => (A i).leftMeet) (fun _ => rfl) le_rfl

abbrev RM : h.rhs.fast hs ⟶ h.low.fast hs :=
  h.rhs.frost h.low hs (fun i => (A i).rightMeet) (fun _ => rfl) le_rfl

lemma square : h.L hs ≫ h.LM hs = h.R hs ≫ h.RM hs := by
  rw [L, R, LM, RM,Good.frost_comp,Good.frost_comp]

end Calix
end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
