module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.CpLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TPower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BaseExtension

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Common Hodge Filter Topology

set_option autoImplicit false

/-! # Cyclotomic logarithm and a germ-wise Sen criterion -/

variable {p : Nat.Primes}

def ell (g : Gp p) : ℚ_[p] :=
  ulog p (algebraMap _ _ (cyc ℚ_[p] p g).val)

lemma ell_iota (K : Base p) (g : GalAbs K) :
    ell (K.iota g) = logChi K g := by
  rw [ell, K.cyc_iota, logChi, tateChar_apply, zpow_one]

lemma continuous_ell : Continuous (ell (p := p)) :=
  (continuous_logChi (base p)).congr fun g => (ell_iota (base p) g).symm

lemma ell_mul (g h : Gp p) : ell (g*h) = ell g + ell h := by
  calc
    _ = _ := ell_iota (base p) _
    _ = _ := logChi_mul (base p) g h
    _ = _ := congrArg₂ _ (ell_iota (base p) g).symm (ell_iota (base p) h).symm

lemma ell_one : ell (1 : Gp p) = 0 := by
  simpa using (ell_mul (1 : Gp p) 1).symm

def Strain (c : Gp p → Cp p) (a : PadicAlgCl p) : Prop :=
  ∃ b : Cp p, ∀ᶠ g in 𝓝 1,
    c g = ell g • algebraMap _ (Cp p) a + (g • b - b)

private lemma exists_iota {P : Gp p → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ K : Base p, ∀ g, P (K.iota g) := by
  obtain ⟨K,_,hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp h
  refine ⟨Base.ofField K, fun g => hK ?_⟩
  have := (Base.ofField K).iota_mem g
  rw [Base.range_ofField] at this; exact this

private lemma desc (K : Base p) {c : Gp p → Cp p} (a : K) (b : Cp p)
    (h : ∀ g, c (K.iota g) = logChi K g • algebraMap _ (Cp p) a + (K.iota g • b - b)) :
    Strain c (algebraMap _ _ a) := by
  refine ⟨b, ?_⟩
  filter_upwards [K.openEmbedding_iota.isOpen_range.mem_nhds
    (show 1 ∈ Set.range K.iota from ⟨1,map_one _⟩)]
  rintro _ ⟨g,rfl⟩
  rw [h, ell_iota, ← IsScalarTower.algebraMap_apply]

lemma exists_strain (c : Gp p → Cp p)
    (hc : ∀ᶠ g in 𝓝 1, ContinuousAt c g)
    (hz : ∀ᶠ t : Gp p × Gp p in 𝓝 (1,1),
      c (t.1*t.2) = c t.1 + t.1 • c t.2) :
    ∃ a, Strain c a := by
  obtain ⟨_,hu,_,hv,h⟩ := mem_nhds_prod_iff.mp hz
  obtain ⟨K,hK⟩ := exists_iota (hc.and (inter_mem hu hv))
  obtain ⟨a, ⟨-,b,hb⟩, -⟩ := cp_log_theorem p K 0 (c ∘ K.iota)
    (continuous_iff_continuousAt.mpr fun g =>
      (hK g).1.comp K.iota.continuous.continuousAt)
    (fun g i => by
      rw [Function.comp_apply, map_mul, tateChar_zero, one_smul]
      exact h (a := (K.iota g, K.iota i)) ⟨(hK g).2.1,(hK i).2.2⟩)
  exact ⟨_,desc K a b fun g => by simpa only [Function.comp_apply, tateChar_zero, one_smul] using hb g⟩

lemma eventually_fixed (x : PadicAlgCl p) : ∀ᶠ g : Gp p in 𝓝 1, g x = x :=
  (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).mem_nhds (by simp)

namespace Strain
variable {c c' : Gp p → Cp p} {a a' : PadicAlgCl p}

lemma zero : Strain (p := p) 0 0 :=
  ⟨0, .of_forall fun _ => by simp⟩

lemma congr (h : Strain c a) (e : c =ᶠ[𝓝 1] c') : Strain c' a := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,(e.and hb).mono fun _ h => h.1.symm.trans h.2⟩

lemma add (h : Strain c a) (h' : Strain c' a') :
    Strain (fun g => c g + c' g) (a+a') := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨b',hb'⟩ := h'
  use b+b'
  filter_upwards [hb,hb'] with g hg hg'
  rw [hg,hg',map_add,smul_add,smul_add]
  abel

lemma mul (h : Strain c a) (x : PadicAlgCl p) :
    Strain (fun g => algebraMap _ _ x * c g) (x*a) := by
  obtain ⟨b,hb⟩ := h
  use algebraMap _ _ x * b
  filter_upwards [hb,eventually_fixed x] with g hg hx
  rw [hg, map_mul, smul_mul', Cp.smul_algebraMap, hx, mul_add, mul_sub, mul_smul_comm]

lemma sum {I : Type*} [Fintype I] {c : I → Gp p → Cp p} {a : I → PadicAlgCl p}
    (h : ∀ i, Strain (c i) (a i)) :
    Strain (fun g => ∑ i, c i g) (∑ i, a i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (h i).add ih

private lemma no : ¬ Strain (p := p) 0 1 := by
  rintro ⟨b,hb⟩
  obtain ⟨K,hK⟩ := exists_iota hb
  have e := cp_log_theorem p K 0 (fun _ => 0) continuous_const (by simp)
  apply zero_ne_one' K
  refine e.unique ⟨fun _ => rfl, 0, by simp⟩ ⟨by simp,b,fun g => ?_⟩
  simpa only [ell_iota,Pi.zero_apply,map_one,tateChar_zero,one_smul] using hK g

lemma unique (h : Strain c a) (h' : Strain c a') : a = a' := by
  by_contra ne
  have e := (h.add (h'.mul (-1))).mul (a-a')⁻¹
  rw [neg_one_mul, ← sub_eq_add_neg, inv_mul_cancel₀ (sub_ne_zero.mpr ne)] at e
  exact no (p := p) (e.congr (.of_forall fun _ => by simp))

end Strain

lemma algebraic_of_fixed (x : Cp p) (hx : ∀ᶠ g : Gp p in 𝓝 1, g • x = x) :
    ∃ a : PadicAlgCl p, algebraMap _ _ a = x := by
  obtain ⟨a,b,h⟩ := exists_strain (fun g => ell g • x) (.of_forall fun _ =>
    (continuous_ell.smul continuous_const).continuousAt)
    ((continuous_fst.continuousAt.eventually hx).mono fun ⟨g,t⟩ h => by
      rw [ell_mul,add_smul,smul_comm,h])
  refine ⟨a,?_⟩
  by_contra ne
  refine Strain.no ⟨b / (algebraMap _ _ a - x), ?_⟩
  filter_upwards [hx,h,eventually_fixed a] with g hg e ha
  have e' (x y : Cp p) : g • (x / y) = (g • x) / (g • y) :=
    map_div₀ (MulSemiringAction.toRingHom _ _ g) _ _
  rw [Pi.zero_apply,map_one,e',smul_sub,Cp.smul_algebraMap,ha,hg,← sub_div]
  rw [← sub_eq_iff_eq_add',eq_div_iff (sub_ne_zero.mpr ne),
    zero_sub,neg_mul,smul_mul_assoc,one_mul,smul_sub,e]
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
