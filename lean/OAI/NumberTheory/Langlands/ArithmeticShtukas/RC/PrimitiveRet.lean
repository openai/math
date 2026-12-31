module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Primitive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Retract
import OAI.NumberTheory.Langlands.Law.EPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RetractNeutral

/-! Primitivity by eventual return. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Law Filter

variable {I : Type} {l : Filter I} {R S : Arith} {d : Map R S}
  {ι : Type} [Fintype ι] (r : ERet l d)

private theorem back_gen (p : Fmt R.G ι) :
    ∀ᶠ i in l, Nonempty (((p.map d.g).evaluated r.g.toEAF i).Iso p) := by
  filter_upwards [r.isoG p.src, r.isoG p.tgt,
    eventually_all.mpr (fun a => r.naturalG (p.arr a))] with i hs ht h
  exact ⟨⟨hs.iso, ht.iso, h⟩⟩

private theorem back_n (p : Fmt S.N ι) :
    ∀ᶠ i in l, ∃ q : Fmt R.N ι, Nonempty (Fmt.Iso
      ((p.map (S.nObj.seq S.η)).evaluated r.g.toEAF i) (q.map (R.nObj.seq R.η))) := by
  let X := S.nObj p.src
  let Y := S.nObj p.tgt
  filter_upwards [r.neutral_c (S.neutralObj_nObj p.src), r.neutral_c (S.neutralObj_nObj p.tgt),
    r.iso_fiber X, r.iso_fiber Y,
    eventually_all.mpr (fun a => r.fiber_nat (S.nObj.map (p.arr a)))] with i xs xt hs ht h
  exact ⟨⟨xs.inN, xt.inN, fun a => r.c.map (S.nObj.map (p.arr a)) i⟩,
    ⟨Fmt.Iso.symm ⟨hs.iso, ht.iso, h⟩⟩⟩

private theorem report_alt {J : Ac.{0}} (j : AF J R.G) :
    report R j = observe (R.nObj.seq R.η) j :=
  observe_iso R.nGenericIso.symm (.refl _)

include r in
private theorem back_test [l.NeBot] {J : Ac.{0}} {n : ℕ} (p : Fmt S.N (Fin n))
    (b : Fmt J (Fin n)) (j₁ j₂ : AF J R.G) :
    ∃ q : Fmt R.N (Fin n), ∀ j, j = j₁ ∨ j = j₂ →
      report S (j.seq d.g) ⟨n,p,b⟩ = report R j ⟨n,q,b⟩ := by
  let y := p.map (S.nObj.seq S.η)
  have both (j : AF J R.G) : ∀ᶠ i in l, ∀ (q : Fmt R.N (Fin n)),
      Fmt.Iso (y.evaluated r.g.toEAF i) (q.map (R.nObj.seq R.η)) →
      report S (j.seq d.g) ⟨n,p,b⟩ = report R j ⟨n,q,b⟩ := by
    filter_upwards [back_gen r (b.map j), e_pair r.g r.exactG r.rank y ((b.map j).map d.g)]
      with i he hr
    intro q e
    obtain ⟨e'⟩ := he
    rw [report_alt, report_alt]
    exact hr.symm.trans ((len R.G).respectsSplit.sq _ _ (Fmt.pair_iso (tensorBi R.G) e e'))
  obtain ⟨i,⟨q,⟨e⟩⟩,h,k⟩ := ((back_n r p).and ((both j₁).and (both j₂))).exists
  refine ⟨q,?_⟩
  rintro j (rfl|rfl)
  · exact h q e
  · exact k q e

theorem Primitive.of_hasRet (h : d.HasRet) : Primitive d := by
  obtain ⟨I,l,_,_,⟨r⟩⟩ := h
  intro J j k h
  funext t
  obtain ⟨n,p,b⟩ := t
  obtain ⟨q,hq⟩ := back_test r p b j k
  rw [hq j (.inl rfl), h, ← hq k (.inr rfl)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
