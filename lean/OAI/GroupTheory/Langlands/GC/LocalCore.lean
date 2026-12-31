module

public import OAI.GroupTheory.Langlands.GC.LocalKum
public import OAI.GroupTheory.Langlands.GC.Incl
public import OAI.GroupTheory.Langlands.GC.Mu.MuDual

/-!
# Local duality
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

theorem dualMu (K : Type) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime] :
    Dualizing p (roots K p) :=
  ⟨inferInstance, Mu.divisible p, fun h ↦ Mu.good p h⟩

namespace LocalProof

open NumberTheory.Langlands

open Topology Filter CFT Function

variable {K L E : Type}
    [NontriviallyNormedField K] [LocalFld K]
    [NontriviallyNormedField L] [LocalFld L]
    [NontriviallyNormedField E] [LocalFld E]

variable [LocalFormation] (p : ℕ)

variable (K) in
abbrev inv : (roots K p).H 2 →+ QZ :=
  (invariant K).comp ((GM.mu p).H 2)

variable [Fact p.Prime]

omit [Fact p.Prime] in
theorem det (x) :
    inv K p (((roots K p).torIncl p).H 2 x) = (KSeq.tor p).val x := by
  rw [inv,AddMonoidHom.comp_apply,← GMod.Hom.comp_H]
  rfl

abbrev T (K : Type) [NontriviallyNormedField K] [LocalFld K] (p : ℕ) :=
  Test.ordinary p (inv K p)

omit [LocalFld L] in
theorem core (f : Layer K L) (s : f.cover.Split ((roots K p).tor p)) :
    (T K p).Core f.cover := by
  let P : Sylow p f.Δ := Classical.ofNonempty
  obtain ⟨E,_,_,r,hr,h⟩ := exists_local (f.sub P)
  let fin := r.base.finite_of_continuous_local hr
  have o := f.over P r fin h
  let d := dualMu K p
  let c := KSeq.tor (K := K) p
  have := d.finite_tor
  refine Test.core_induced o d s _ (fun l ↦ Test.quality_ordinary_induced d _ o.coprime
    l _ ?_ (c.res r).local_finite (c.res_bound r fin) ((c.res r).sep l))
  intro x y e
  exact c.val_injective (by rw [← det,← det]; exact e)

omit [LocalFormation] in
theorem split {A : GMod (AbsGal K)} (h : A.FiniteP p) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : LocalFld L) (f : Layer K L),
      Continuous f.base ∧ f.cover.Split ((roots K p).tor p) ∧ f.cover.Residual p A := by
  have := h.discrete
  have := h.finite
  have := (dualMu K p).finite_tor
  obtain ⟨L,_,_,f,hf,le⟩ := Layer.local_small
    ((GMod.uniform_fixed (A := (roots K p).tor p) continuous_id).and
      (GMod.uniform_fixed (A := A) continuous_id))
  exact ⟨L,_,inferInstance,f,hf,fun _ h ↦ (le (f.mem.mpr h)).1,
    Cover.Split.residual fun _ h ↦ (le (f.mem.mpr h)).2⟩

theorem finite {A : GMod (AbsGal K)} (h : A.FiniteP p) : A.cx.FiniteLow :=
  let ⟨_,_,_,f,_,s,r⟩ := split p h
  (core p f s).finiteLow (dualMu K p) h r

theorem quality (X : DM p (roots K p)) : (T K p).Quality X :=
  let ⟨_,_,_,f,_,s,r⟩ := split p X.hA
  (core p f s).quality X r

end LocalProof

end OAI.GroupTheory.Langlands.GC
