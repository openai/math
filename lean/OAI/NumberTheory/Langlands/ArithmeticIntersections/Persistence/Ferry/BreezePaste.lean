module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.SeedPaste
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.LocalOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.Sector
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.BasePaths
public import OAI.NumberTheory.Langlands.BaseAmbient

/-! # Patching states through a ferry -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Ferry
open Filter Arith

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
    [HaveSys] {r : Base.Relay U A B} {p : Nat.Primes}
    (f : Ferry r p) {J : Type} [Finite J]

theorem patch [SampleAPI] [GoodModelAPI]
    {u : (B.prime p).Eval → J} (hu : ∀ j, IsOpen {ω | u ω = j})
    (v : ∀ i, ((A i).prime p).Eval → J)
    (hv : ∀ᶠ i in U.f, (f.D i).Patch (v i))
    (h : ∀ {e} (s : (r.prime p).Sample e), ∀ᶠ j in s.V.f, v j.1 j.2 = u e) :
    f.E.Patch u := by
  refine Horizon.Weave.patch (Horizon.weave f.dense ?_) f.out hu
  intro L x hx
  choose y hy using hx
  choose M hM using fun j => (hy j).bound
  obtain ⟨N,hN⟩ := (Set.finite_range M).bddAbove
  have h0 (i) : ∃ z, (f.D i).reg z ∧
      (∀ ω, dist ((f.D i).eval ω z) 0 ≤ max 0 N) ∧
      ((f.D i).Patch (v i) → ∀ ω,
        (f.D i).eval ω z = (f.D i).eval ω (y (v i ω) i)) := by
    by_cases hp : (f.D i).Patch (v i)
    · obtain ⟨z,hz,eq⟩ := hp (fun j => y j i) (fun j => (hy j).reg i)
      refine ⟨z,hz,fun ω => ?_, fun _ => eq⟩
      rw [eq]
      exact le_max_of_le_right ((hM _ i ω).trans (hN (Set.mem_range_self _)))
    · refine ⟨0,(f.ok i).good.reg_zero L,fun ω => ?_,fun e => (hp e).elim⟩
      rw [(f.ok i).good.eval_zero,dist_self]
      exact le_max_left ..
  choose z hz bd eq using h0
  obtain ⟨w,hw⟩ := Small.goes (show f.Small z from ⟨hz,_,bd⟩)
  refine ⟨w,.of_forall fun ω => ?_⟩
  obtain ⟨s⟩ := SampleAPI.sample (r.prime p) ω
  apply (hw.cross.2.reaches s).agree ((hy (u ω)).cross.2.reaches s)
  filter_upwards [s.proj.eventually hv, h s] with k hp hk
  unfold src
  rw [(f.ok k.1).eval _ _ (hz k.1), (f.ok k.1).eval _ _ ((hy _).reg k.1), eq k.1 hp, hk]

variable [B.Regular] [HaveGroupingKit]

/-- Given compatibility for patchable partitions. -/
@[expose] def Partitions : Prop :=
  ∀ K : LField, ∃ v : ∀ i, ((A i).prime p).Eval → AbovePrime K p,
    (∀ᶠ i in U.f, (f.D i).Patch (v i)) ∧
      ∀ {e} (s : (r.prime p).Sample e),
        ∀ᶠ j in s.V.f, (v j.1 j.2).val = B.sector p e K

lemma paste [SampleAPI] [GoodModelAPI] (h : f.Partitions) : f.E.Paste := by
  intro K L x hx
  obtain ⟨v,hv,g⟩ := h K
  let u e : AbovePrime K p := ⟨_,B.p_sector p e K⟩
  refine f.patch (u := u) ?_ v hv ?_ (fun j => x j.val) (fun j => hx _)
  · intro j
    simp_rw [Subtype.ext_iff]
    exact B.isLocallyConstant_sector p K {j.val}
  · intro e s
    exact (g s).mono fun _ e => Subtype.ext e

lemma partitions [∀ i, (A i).Regular] [GoodModelAPI]
    (h : ∀ i, (f.D i).Paste) : f.Partitions := by
  classical
  intro K
  refine ⟨fun i e => ⟨_,(A i).p_sector p e K⟩,.of_forall fun i => ?_, fun s => s.sector K⟩
  intro L x hx
  let y (k : FinPlace K) := if h : k.p = p then x ⟨k,h⟩ else 0
  have hy k : (f.D i).reg (y k) := by
    unfold y
    split
    · exact hx _
    · exact (f.ok i).good.reg_zero _
  obtain ⟨z,hz,eq⟩ := h i K y hy
  simp only [y, dite_eq_left ((A i).p_sector p _ K)] at eq
  exact ⟨_,hz,eq⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Ferry
