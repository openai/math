module
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Homeomorph.TransferInstance

/-! The time/colour axis ℝ × G with direct-product group law,
and measure dt × dg (Haar probability on compact G). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P2

@[ext]
structure TimeType (G : Type*) where
  t : ℝ
  g : G
  deriving Inhabited

namespace TimeType

variable {G : Type*}

def equivProd : TimeType G ≃ ℝ × G :=
  ⟨fun z => (z.t, z.g), fun x => ⟨x.1,x.2⟩, fun _ => rfl, fun _ => rfl⟩


section Group
variable [Group G]

instance : Group (TimeType G) where
  one := ⟨0,1⟩
  mul x y := ⟨x.t+y.t,x.g*y.g⟩
  inv x := ⟨-x.t,x.g⁻¹⟩
  div x y := ⟨x.t-y.t,x.g/y.g⟩
  npow n x := ⟨n • x.t,x.g^n⟩
  zpow n x := ⟨n • x.t,x.g^n⟩
  one_mul _ := TimeType.ext (zero_add _) (one_mul _)
  mul_one _ := TimeType.ext (add_zero _) (mul_one _)
  mul_assoc _ _ _ := TimeType.ext (add_assoc ..) (mul_assoc ..)
  inv_mul_cancel _ := TimeType.ext (neg_add_cancel _) (inv_mul_cancel _)
  div_eq_mul_inv _ _ := TimeType.ext (sub_eq_add_neg ..) (div_eq_mul_inv ..)
  npow_zero _ := TimeType.ext (zero_nsmul _) (pow_zero _)
  npow_succ _ _ := TimeType.ext (succ_nsmul ..) (pow_succ ..)
  zpow_zero' _ := TimeType.ext (zero_zsmul _) (zpow_zero _)
  zpow_succ' n x := TimeType.ext (add_one_zsmul x.t n) (zpow_add_one x.g n)
  zpow_neg' n x := TimeType.ext (negSucc_zsmul ..) (zpow_neg x.g n.succ)


variable (x y : TimeType G)

@[simp] theorem one_t : (1 : TimeType G).t = 0 := rfl
@[simp] theorem one_g : (1 : TimeType G).g = 1 := rfl
@[simp] theorem mul_t : (x*y).t = x.t + y.t := rfl
@[simp] theorem mul_g : (x*y).g = x.g * y.g := rfl
@[simp] theorem inv_t : x⁻¹.t = -x.t := rfl
@[simp] theorem inv_g : x⁻¹.g = x.g⁻¹ := rfl
@[simp] theorem div_t : (x/y).t = x.t - y.t := rfl
@[simp] theorem div_g : (x/y).g = x.g / y.g := rfl
@[simp] theorem pow_t (n : ℕ) : (x^n).t = n • x.t := rfl
@[simp] theorem pow_g (n : ℕ) : (x^n).g = x.g ^ n := rfl
@[simp] theorem zpow_t (n : ℤ) : (x^n).t = n • x.t := rfl
@[simp] theorem zpow_g (n : ℤ) : (x^n).g = x.g ^ n := rfl

def R (z : TimeType G) : ℝ := Real.exp z.t

end Group

section Topology
variable [TopologicalSpace G]

instance : TopologicalSpace (TimeType G) := equivProd.topologicalSpace

def homeo : TimeType G ≃ₜ ℝ × G := equivProd.homeomorph

@[fun_prop] theorem continuous_t : Continuous (@t G) := homeo.continuous.fst
@[fun_prop] theorem continuous_g : Continuous (@g G) := homeo.continuous.snd


@[fun_prop] theorem continuous_mk {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {h : X → G} (hf : Continuous f) (hh : Continuous h) :
    Continuous fun x => TimeType.mk (f x) (h x) :=
  homeo.symm.continuous.comp (hf.prodMk hh)

instance [LocallyCompactSpace G] : LocallyCompactSpace (TimeType G) :=
  homeo.locallyCompactSpace_iff.mpr inferInstance

instance [T2Space G] : T2Space (TimeType G) := homeo.symm.t2Space

instance [SecondCountableTopology G] : SecondCountableTopology (TimeType G) :=
  homeo.secondCountableTopology

instance [Group G] [IsTopologicalGroup G] : IsTopologicalGroup (TimeType G) where
  continuous_mul := continuous_mk
    (by exact (continuous_t.comp continuous_fst).add (continuous_t.comp continuous_snd))
    (by exact (continuous_g.comp continuous_fst).mul (continuous_g.comp continuous_snd))
  continuous_inv := continuous_mk continuous_t.neg continuous_g.inv

instance : MeasurableSpace (TimeType G) := borel _
instance : BorelSpace (TimeType G) := ⟨rfl⟩

end Topology

open TopologicalSpace

section Measure
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarProb G) where
  measure_univ := Measure.haarMeasure_self

instance : Measure.IsHaarMeasure (haarProb G) := by unfold haarProb; infer_instance


instance : MeasureSpace (TimeType G) where
  volume := Measure.map homeo.symm (volume.prod (haarProb G))

theorem measurePreserving_homeo_symm :
    MeasurePreserving (homeo (G := G)).symm (volume.prod (haarProb G)) volume :=
  ⟨homeo.symm.measurable,rfl⟩

theorem measurePreserving_homeo :
    MeasurePreserving homeo volume (volume.prod (haarProb G)) :=
  ⟨homeo.measurable, by
    rw [← measurePreserving_homeo_symm.map_eq, Measure.map_map homeo.measurable homeo.symm.measurable]
    simp⟩

end Measure

section Map
variable {H : Type*} [Group G] [Group H]

def map (φ : G →* H) : TimeType G →* TimeType H where
  toFun z := ⟨z.t, φ z.g⟩
  map_one' := TimeType.ext rfl (map_one _)
  map_mul' x y := TimeType.ext rfl (map_mul φ x.g y.g)

@[simp] theorem map_t (φ : G →* H) (z) : (map φ z).t = z.t := rfl
@[simp] theorem map_g (φ : G →* H) (z) : (map φ z).g = φ z.g := rfl

theorem continuous_map [TopologicalSpace G] [TopologicalSpace H]
    {φ : G →* H} (hφ : Continuous φ) : Continuous (map φ) :=
  continuous_mk continuous_t (hφ.comp continuous_g)

end Map

end TimeType
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
