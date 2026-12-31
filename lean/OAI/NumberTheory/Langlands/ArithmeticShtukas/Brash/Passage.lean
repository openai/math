module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Window
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Carton.Cross

/-! Both branches of a storm challenge ascend through literal samples. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Cache Diagonal Jewel Buoy Mariner

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}
  {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}
  {π : (W.bind Z).Reindex L.U} {rs : Table π m}
  {p : L.years.Buttons}
  (b : Reef.Border π h.h p g.schedule g.σ h.recp rs g.Ω)
  {u : (L.pier m).Rate} {v : ∀ j, (pier π m j).Rate}

open Reef Lab

omit [Serre.Available] [GeneralizedBooleanAlgebra M] in
private lemma stitch {π : (W.bind Z).Reindex L.U}
    (A B : Bight π) (bij : Function.Bijective π)
    {Q : ∀ j, ThreadLine A B j → Prop}
    (h : ∀ᶠ j in W.f, ∃ n, Q j n) :
    ∃ k : Knot A B, ∀ᶠ j in W.f, Q j (k.cross j) := by
  have := threadLine_nonempty A B
  obtain ⟨f,hf⟩ := W.eventually_exists.mp h
  obtain ⟨k,rfl⟩ := splice A B bij f
  exact ⟨k,hf⟩

variable [BareLaw] [BookLaw] [Price.InitialAPI] [BUP.Law]
include b

lemma shine (law : Sampan)
    (fees : Floats π u v)
    (c : Carton h rs) (q : Sirocco) (P : K)
    (wet : ∀ᶠ j in W.f, (c.slice j).Bright (v j) q P) :
    c.flat.Bright u q P := by
  have := b.ci
  obtain ⟨sun⟩ := window b fees
  obtain ⟨e,carry⟩ := law.carry b
  obtain ⟨t,follow⟩ := c.export_zip e
    (carry _ _ _ c.washed c.coin c.coins c.moon c.l.hot)
  refine ⟨sun.windows t (wet.mono fun _ h => h.1), ?_⟩
  have alarm := wet.mono fun _ h => h.2
  unfold Sight.Storm Jewel.Storm at alarm
  rcases Ultrafilter.eventually_or.mp alarm with loud|test
  · exact .inl (sun.alarm t loud)
  · obtain ⟨n,test⟩ := stitch (pin π P) (pin π P) b.bij test
    refine .inr ⟨n.line, knot_stamp q n (test.mono fun _ h => h.1), ?_⟩
    have test' := test.mono fun _ h => h.2
    obtain ⟨f,echo⟩ := stitch (pin π P) c.baggage b.bij test'
    exact ⟨f.line, sun.echo ((c.drive e n).comp ((c.drive e f).comp follow)) echo⟩

theorem passage (law : Sampan) : Passage h π rs :=
  fun {_ _} fees {_ _} l gr ls => shine b law fees ⟨_,_,l,gr,ls⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
