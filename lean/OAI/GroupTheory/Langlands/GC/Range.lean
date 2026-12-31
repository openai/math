module

public import OAI.GroupTheory.Langlands.GC.Out.Match
public import OAI.GroupTheory.Langlands.Global
public import OAI.NumberTheory.Langlands.UnramRadical
import OAI.NumberTheory.Langlands.FinPlace.AlmostInertia
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

/-!
# Adequate finite sets and support control
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
open _root_.NumberField

variable {S : Finset (Place K)}

/-- A cofinite-place property holds off sufficiently large S. -/
theorem away {P : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ S : Finset (Place K) in atTop, ∀ v : FinPlace K, v.toPlace ∉ S → P v := by
  have f := (show {v | ¬ P v}.Finite from h).image FinPlace.toPlace
  exact (eventually_ge_atTop f.toFinset).mono fun _ le v nv ↦
    by_contra fun hn ↦ nv (le (f.mem_toFinset.mpr ⟨v,hn,rfl⟩))

theorem Out.sparse : Sparse S := by
  intro U h
  obtain ⟨N,le⟩ := exists_small h
  have k : Tendsto (Subtype.val : W S → FinPlace K) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite
  exact (k.eventually (FinPlace.eventually_inertia N.toOpenSubgroup)).mono
    fun _ h _ ht ↦ le (h _ ht)

theorem Out.degrees : Degrees S := fun _ ↦ AbsGal.degree_surjective _

structure Ample (p : ℕ) (S : Finset (Place K)) : Prop where
  arch (v : InfinitePlace K) : v.toPlace ∈ S
  fin (v : FinPlace K) : v.p.val = p → v.toPlace ∈ S

theorem ample (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ S : Finset (Place K) in atTop, Ample p S := by
  have f := (FinPlace.finite_over K ⟨p,hp.out⟩).image FinPlace.toPlace
  have g := Set.finite_range (fun v : InfinitePlace K ↦ v.toPlace)
  filter_upwards [eventually_ge_atTop g.toFinset,eventually_ge_atTop f.toFinset] with S h k
  exact ⟨fun v ↦ h (g.mem_toFinset.mpr ⟨v,rfl⟩),
    fun v e ↦ k (f.mem_toFinset.mpr ⟨v,Subtype.ext e,rfl⟩)⟩

namespace Ample

variable {p : ℕ} (h : Ample p S)
include h

theorem nonempty : S.Nonempty :=
  ⟨_, h.arch Classical.ofNonempty⟩

theorem loc_zero {A : GMod (GS S)} [DiscreteTopology A]
    (tor : ∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0)
    (v : Place K) (hv : v ∉ S) (x) :
    A.resH (GS.loc S v) 2 x = 0 := by
  cases v with
  | finite v => exact Out.loc_zero A Out.degrees tor ⟨v,hv⟩ x
  | infinite v => exact (hv (h.arch v)).elim

variable [hp : Fact p.Prime]

theorem prime_to {m r} (e : m ∣ p ^ r) (v : FinPlace K) (hv : v.toPlace ∉ S) :
    ¬ (resChar v.Comp).val ∣ m := by
  rw [v.resChar_comp]
  exact fun d ↦ hv (h.fin v
    ((Nat.prime_dvd_prime_iff_eq v.p.prop hp.out).mp (v.p.prop.dvd_of_dvd_pow (d.trans e))))


theorem desc : GS.Descends S (roots K p) := by
  apply (GS.descends_iff ..).mpr
  intro v hv τ hτ x
  obtain ⟨n,hn⟩ := Mu.root x
  have mem : v.loc.bar (Mu.val x) ∈ maxUnram v.Comp :=
    (mem_maxUnram_iff_dvd_ord (h.prime_to (dvd_refl (p^n)) v hv) (a := 1)
      (by rw [← map_pow,hn,map_one,map_one])).mpr (by rw [ordInt_one]; exact dvd_zero _)
  apply Mu.ext
  rw [Mu.val_act]
  apply v.loc.bar.injective
  rw [v.loc.bar_galMap]
  exact (IntermediateField.mem_fixedField_iff ..).mp mem τ hτ

theorem unram {A : GMod (GS S)} {m r} [NeZero m] (e : m ∣ p ^ r)
    (c : KSeq m (Out.abs A)) (v : Out.W S) (x) :
    Out.Unram A v ((c.res v.val.loc).κ x) ↔ (m : ℤ) ∣ ordInt (x.toMul : v.val.Comp) := by
  let d : KSeq m (Out.atPlace A v) := c.res v.val.loc
  change Out.Unram A v (d.κ x) ↔ _
  obtain ⟨y,a,hy,ha,ea,k⟩ := d.exists_rep x
  have hyp : GM.val y ^ m = algebraMap _ _ (x.toMul : v.val.Comp) := by
    rw [← GM.val_nsmul,hy,GM.val_base]
  rw [← ea, ← mem_maxUnram_iff_dvd_ord (h.prime_to e v.val v.prop) hyp,
    maxUnram,IntermediateField.mem_fixedField_iff]
  exact forall_congr' fun τ ↦ forall_congr' fun hτ ↦ by
    rw [GMod.evalH1_cls _ _ ha,← d.inj.eq_iff,k,map_zero,sub_eq_zero,← GM.val_act]
    exact ⟨congrArg _, GM.ext⟩

end Ample

end OAI.GroupTheory.Langlands.GC
