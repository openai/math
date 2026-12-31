module

public import OAI.NumberTheory.Langlands.CoreArch
public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.MotionArc.Arc

public import OAI.NumberTheory.Langlands.Param.Weight
public import OAI.NumberTheory.Langlands.Param.FactorDefs
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Parameter weight operations

Basic weight operations and interface for arch weight operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]
  {P Q : Param G} {w v : ℤ}

lemma hasWeight_one : (1 : Param G).HasWeight 0 := by simp

lemma zero_hasWeight (w : ℤ) : (0 : Param G).HasWeight w := by simp [HasWeight]

lemma hasWeight_add : (P + Q).HasWeight w ↔ P.HasWeight w ∧ Q.HasWeight w := by
  simp [HasWeight]

lemma HasWeight.add (h : P.HasWeight w) (h' : Q.HasWeight w) :
    (P + Q).HasWeight w := hasWeight_add.mpr ⟨h,h'⟩

lemma HasWeight.of_le (h : P.HasWeight w) (hle : Q ≤ P) : Q.HasWeight w := by
  obtain ⟨D,rfl⟩ := exists_add_of_le hle
  exact (hasWeight_add.mp h).1

lemma HasWeight.mul (h : P.HasWeight w) (h' : Q.HasWeight v) :
    (P * Q).HasWeight (w+v) := by
  rw [HasWeight,Int.cast_add,add_div,← twist_mul_twist]
  exact Unitary.mul h h'

lemma HasWeight.dual [ContinuousInv G] (h : P.HasWeight w) :
    P.dual.HasWeight (-w) := by
  rw [HasWeight,Int.cast_neg,neg_div,← dual_twist]
  exact Unitary.dual h

lemma HasWeight.twist (h : P.HasWeight w) (n : ℤ) :
    (P.twist n).HasWeight (w - 2*n) := by
  rw [HasWeight,twist_twist]
  push_cast
  rw [show (n:ℂ) + (w - 2*(n:ℂ))/2 = w/2 by ring]
  exact h

open HasTime

lemma hasWeight_iff (P : Param G) (w : ℤ) (g : G) (hg : time g ≠ 0) :
    P.HasWeight w ↔ ∀ z ∈ P.roots g, ‖z‖ = Real.exp (-(w:ℝ)/2 * time g) := by
  simpa [HasWeight,neg_div] using unitary_twist_iff P g hg ((w:ℂ)/2)

lemma HasWeight.unique (h : P.HasWeight w) (h' : P.HasWeight v) (hne : P ≠ 0) : w = v := by
  obtain ⟨g,hg⟩ := exists_pos (G := G)
  obtain ⟨z,hz⟩ := exists_root hne g
  rw [hasWeight_iff P _ g hg.ne'] at h h'
  have he := (mul_left_inj' hg.ne').mp (Real.exp_injective ((h z hz).symm.trans (h' z hz)))
  exact_mod_cast (show (w:ℝ) = v by linarith)

end OAI.NumberTheory.Langlands.Param

open NumberField
namespace OAI.NumberTheory.Langlands
open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

namespace GaloisReciprocity
variable (K e)

open Classical in
/-- Global arch weight rules with a fixed field at the source.
Induction concatenates over *embeddings*, not places. -/
class ArchRules : Prop where
  card_archWeights (P : Param (ZF K e)) (σ) : (P.archWeights σ).card = P.dim
  archWeights_zero (σ) : (0 : Param (ZF K e)).archWeights σ = 0
  archWeights_one (σ) : (1 : Param (ZF K e)).archWeights σ = {0}
  archWeights_add (P Q : Param (ZF K e)) (σ) :
    (P + Q).archWeights σ = P.archWeights σ + Q.archWeights σ
  archWeights_mul (P Q : Param (ZF K e)) (σ) :
    (P * Q).archWeights σ =
      (P.archWeights σ).bind fun a => (Q.archWeights σ).map (a + ·)
  archWeights_dual (P : Param (ZF K e)) (σ) :
    P.dual.archWeights σ = (P.archWeights σ).map (- ·)
  archWeights_twist (P : Param (ZF K e)) (s : ℂ) (σ) :
    (P.twist s).archWeights σ = (P.archWeights σ).map (· + (0,s))
  archWeights_conj (P : Param (ZF K e)) (σ) :
    P.archWeights ((starRingEnd ℂ).comp σ) =
      (P.archWeights σ).map fun a => (-a.1, a.2)
  unitary_iff_arch (P : Param (ZF K e)) (σ) :
    P.Unitary ↔ ∀ a ∈ P.archWeights σ, a.2.re = 0

  archWeights_res (P : Param (ZF K e)) :
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e e') (σ),
    (P.comp a.map).archWeights σ = P.archWeights (σ.comp a.f.base)
  archWeights_ind (P : Param (ZF K e)) :
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e' e) (τ),
    (P.ind a.map).archWeights τ =
      ∑ σ : {σ : F →+* ℂ // σ.comp a.f.base = τ}, P.archWeights σ.1
  jTrace_res (P : Param (ZF K e)) :
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e e') (v : InfinitePlace E),
    v.IsReal → (P.comp a.map).jTrace v = P.jTrace (v.comap a.f.base)
  jTrace_ind (P : Param (ZF K e)) :
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e' e) (v : InfinitePlace E),
    (P.ind a.map).jTrace v =
      ∑ w : {w : InfinitePlace F // w.comap a.f.base = v}, P.jTrace w.1

class ArchAPI : Prop where
  rules : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F), ArchRules K e

attribute [instance] ArchAPI.rules

end GaloisReciprocity

namespace Param
open GaloisReciprocity
export ArchRules (card_archWeights archWeights_zero archWeights_one archWeights_add
  archWeights_mul archWeights_dual archWeights_twist archWeights_conj unitary_iff_arch
  archWeights_res archWeights_ind jTrace_res jTrace_ind)

variable [ArchAPI K] {P Q : Param (ZF K e)} {w v : ℤ}

lemma unitary_twist_iff_arch (P : Param (ZF K e)) (s : ℂ) (σ) :
    (P.twist s).Unitary ↔ ∀ a ∈ P.archWeights σ, a.2.re = -s.re := by
  rw [unitary_iff_arch _ σ,archWeights_twist]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Prod.snd_add,Complex.add_re,eq_neg_iff_add_eq_zero]

lemma hasWeight_iff_arch (P : Param (ZF K e)) (w : ℤ) (σ) :
    P.HasWeight w ↔ ∀ a ∈ P.archWeights σ, a.2.re = -(w:ℝ)/2 := by
  rw [HasWeight,unitary_twist_iff_arch _ _ σ]
  simp [neg_div]

/-- All arch weights satisfy t. -/
def ArchOnly (P : Param (ZF K e)) (t : ℤ × ℂ → Prop) :=
  ∀ σ, ∀ a ∈ P.archWeights σ, t a

lemma hasWeight_iff_archOnly (P : Param (ZF K e)) (w : ℤ) :
    P.HasWeight w ↔ P.ArchOnly (fun a => a.2.re = -(w:ℝ)/2) := by
  simp_rw [ArchOnly, ← hasWeight_iff_arch]
  simp

namespace ArchOnly

variable {t u v' : ℤ × ℂ → Prop}

lemma zero (t) : (0 : Param (ZF K e)).ArchOnly t := by
  simp [ArchOnly,archWeights_zero]

lemma one (ht : t 0) : (1 : Param (ZF K e)).ArchOnly t := by
  intro σ
  rw [archWeights_one]
  rintro _ ha
  rwa [Multiset.mem_singleton.mp ha]

lemma add_iff : (P+Q).ArchOnly t ↔ P.ArchOnly t ∧ Q.ArchOnly t := by
  simp only [ArchOnly,archWeights_add,Multiset.mem_add, or_imp,forall_and]

lemma of_le (h : P.ArchOnly t) (hle : Q ≤ P) : Q.ArchOnly t := by
  obtain ⟨D,rfl⟩ := exists_add_of_le hle
  exact (add_iff.mp h).1

lemma mul (h : P.ArchOnly t) (h' : Q.ArchOnly u)
    (hu : ∀ a b, t a → u b → v' (a+b)) : (P*Q).ArchOnly v' := by
  intro σ c hc
  rw [archWeights_mul,Multiset.mem_bind] at hc
  obtain ⟨a,ha,hc⟩ := hc
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
  exact hu a b (h σ _ ha) (h' σ _ hb)

lemma dual (h : P.ArchOnly t) (hu : ∀ a, t a → u (-a)) :
    P.dual.ArchOnly u := by
  intro σ c hc
  rw [archWeights_dual,Multiset.mem_map] at hc
  obtain ⟨a,ha,rfl⟩ := hc
  exact hu a (h σ _ ha)

lemma twist (h : P.ArchOnly t) (s : ℂ) (hu : ∀ a, t a → u (a+(0,s))) :
    (P.twist s).ArchOnly u := by
  intro σ c hc
  rw [archWeights_twist,Multiset.mem_map] at hc
  obtain ⟨a,ha,rfl⟩ := hc
  exact hu a (h σ _ ha)

variable {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

lemma ind_iff (a : MotionArc K e' e) : (P.ind a.map).ArchOnly t ↔ P.ArchOnly t := by
  classical
  simp only [ArchOnly,archWeights_ind,Multiset.mem_sum, Finset.mem_univ,true_and]
  constructor
  · exact fun h σ c hc => h _ c ⟨⟨σ,rfl⟩,hc⟩
  · rintro h τ c ⟨σ,hσ⟩; exact h σ c hσ

lemma res_iff (a : MotionArc K e e') : (P.comp a.map).ArchOnly t ↔ P.ArchOnly t := by
  simp only [ArchOnly,archWeights_res]
  refine ⟨?_,fun h _ => h _⟩
  intro h τ
  let := a.f.base.toAlgebra
  let := τ.toAlgebra
  let σ : E →ₐ[F] ℂ := IsAlgClosed.lift
  have hτ : σ.toRingHom.comp a.f.base = τ := RingHom.ext σ.commutes
  rw [← hτ]
  exact h σ.toRingHom

end ArchOnly

lemma HasRadial.hasWeight (h : P.HasRadial w) : P.HasWeight w := by
  rw [hasWeight_iff_archOnly]
  intro σ a ha
  simp [h σ a ha,neg_div]

lemma LAlg.hasRadial (h : P.LAlg) (hw : P.HasWeight w) : P.HasRadial w := by
  intro σ a ha
  obtain ⟨x,y,_,hs⟩ := (lIntegral_iff a).mp (h σ a ha)
  apply Complex.ext
  · simpa [neg_div] using (P.hasWeight_iff_arch w σ).mp hw a ha
  · simp [hs,neg_div]

lemma LAlg.exists_hasWeight (h : P.LAlg) (hs : P.Simple) : ∃ w, P.HasWeight w := by
  obtain ⟨D,r,-,hu,he⟩ := hs.exists_unitary
  have hu' : (P.twist (-(r:ℂ))).Unitary := by rw [← he]; simpa
  inhabit F →+* ℂ
  let σ : F →+* ℂ := default
  have hr := (P.unitary_twist_iff_arch _ σ).mp hu'
  obtain ⟨a,ha⟩ : ∃ a, a ∈ P.archWeights σ := by
    rw [← Multiset.card_pos_iff_exists_mem, card_archWeights]
    exact hs.dim_pos
  obtain ⟨x,y,_,he'⟩ := (lIntegral_iff a).mp (h σ a ha)
  refine ⟨-(x+y), (P.hasWeight_iff_arch _ σ).mpr (fun b hb => ?_)⟩
  rw [hr b hb, ← hr a ha, he']
  simp

lemma lAlg_zero : (0 : Param (ZF K e)).LAlg := ArchOnly.zero _

lemma lAlg_one : (1 : Param (ZF K e)).LAlg :=
  ArchOnly.one (t := LIntegral) ⟨0,by simp⟩

lemma lAlg_add : (P+Q).LAlg ↔ P.LAlg ∧ Q.LAlg := ArchOnly.add_iff

lemma LAlg.add (h : P.LAlg) (h' : Q.LAlg) : (P+Q).LAlg := lAlg_add.mpr ⟨h,h'⟩

lemma LAlg.of_le (h : P.LAlg) (hle : Q ≤ P) : Q.LAlg :=
  ArchOnly.of_le (t := LIntegral) h hle

lemma LAlg.mul (h : P.LAlg) (h' : Q.LAlg) : (P*Q).LAlg := by
  refine ArchOnly.mul (t := LIntegral) (u := LIntegral) h h' ?_
  rintro a b ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨x+y, by rw [Int.cast_add, ← hx, ← hy, Prod.fst_add, Int.cast_add, Prod.snd_add]; ring⟩

lemma LAlg.dual (h : P.LAlg) : P.dual.LAlg := by
  refine ArchOnly.dual (t := LIntegral) h ?_
  rintro a ⟨x,hx⟩
  exact ⟨-x, by rw [Int.cast_neg, ← hx, Prod.fst_neg, Int.cast_neg, Prod.snd_neg]; ring⟩

lemma LAlg.twist (h : P.LAlg) (n : ℤ) : (P.twist n).LAlg := by
  refine ArchOnly.twist (t := LIntegral) h n ?_
  rintro a ⟨x,hx⟩
  exact ⟨x+n, by rw [Int.cast_add, ← hx]; simp; ring⟩

lemma zero_hasRadial (w : ℤ) : (0 : Param (ZF K e)).HasRadial w := ArchOnly.zero _

lemma hasRadial_one : (1 : Param (ZF K e)).HasRadial 0 := by
  intro σ a ha
  rw [archWeights_one,Multiset.mem_singleton] at ha
  simp [ha]

lemma hasRadial_add : (P+Q).HasRadial w ↔ P.HasRadial w ∧ Q.HasRadial w := ArchOnly.add_iff

lemma HasRadial.add (h : P.HasRadial w) (h' : Q.HasRadial w) : (P+Q).HasRadial w :=
  hasRadial_add.mpr ⟨h,h'⟩

lemma HasRadial.of_le (h : P.HasRadial w) (hle : Q ≤ P) : Q.HasRadial w :=
  ArchOnly.of_le h hle

lemma HasRadial.mul (h : P.HasRadial w) (h' : Q.HasRadial v) :
    (P*Q).HasRadial (w+v) := by
  refine ArchOnly.mul h h' ?_
  intro a b ha hb
  rw [Prod.snd_add,ha,hb,Int.cast_add]
  ring

lemma HasRadial.dual (h : P.HasRadial w) : P.dual.HasRadial (-w) := by
  refine ArchOnly.dual h ?_
  intro a ha
  rw [Prod.snd_neg,ha,Int.cast_neg]
  ring

lemma HasRadial.twist (h : P.HasRadial w) (n : ℤ) :
    (P.twist n).HasRadial (w - 2*n) := by
  refine ArchOnly.twist h n ?_
  intro a ha
  simp only [Prod.snd_add,ha]
  push_cast
  ring

variable {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E}

lemma hasRadial_res (a : MotionArc K e e') :
    (P.comp a.map).HasRadial w ↔ P.HasRadial w :=
  ArchOnly.res_iff a

lemma HasRadial.res (h : P.HasRadial w) (a : MotionArc K e e') :
    (P.comp a.map).HasRadial w := (hasRadial_res a).mpr h

lemma lAlg_res (a : MotionArc K e e') :
    (P.comp a.map).LAlg ↔ P.LAlg :=
  ArchOnly.res_iff a

lemma LAlg.res (h : P.LAlg) (a : MotionArc K e e') :
    (P.comp a.map).LAlg := (lAlg_res a).mpr h

lemma hasWeight_res (a : MotionArc K e e') :
    (P.comp a.map).HasWeight w ↔ P.HasWeight w := by
  rw [hasWeight_iff_archOnly,hasWeight_iff_archOnly,ArchOnly.res_iff]

lemma HasWeight.res (h : P.HasWeight w) (a : MotionArc K e e') :
    (P.comp a.map).HasWeight w := (hasWeight_res a).mpr h

lemma hasRadial_ind (a : MotionArc K e' e) :
    (P.ind a.map).HasRadial w ↔ P.HasRadial w :=
  ArchOnly.ind_iff a

lemma HasRadial.ind (h : P.HasRadial w) (a : MotionArc K e' e) :
    (P.ind a.map).HasRadial w := (hasRadial_ind a).mpr h

lemma lAlg_ind (a : MotionArc K e' e) :
    (P.ind a.map).LAlg ↔ P.LAlg :=
  ArchOnly.ind_iff a

lemma LAlg.ind (h : P.LAlg) (a : MotionArc K e' e) :
    (P.ind a.map).LAlg := (lAlg_ind a).mpr h

lemma hasWeight_ind (a : MotionArc K e' e) :
    (P.ind a.map).HasWeight w ↔ P.HasWeight w := by
  rw [hasWeight_iff_archOnly,hasWeight_iff_archOnly,ArchOnly.ind_iff]

lemma HasWeight.ind (h : P.HasWeight w) (a : MotionArc K e' e) :
    (P.ind a.map).HasWeight w := (hasWeight_ind a).mpr h

end Param
end OAI.NumberTheory.Langlands
