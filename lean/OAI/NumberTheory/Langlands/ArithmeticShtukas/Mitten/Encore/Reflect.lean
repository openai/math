module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainAPI
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Reflection of ordinary-marker properties

Via countably incomplete saturation, any ordinary word property that holds eventually
for each marked test, still holds on Year repetition for every repeated-stage
marked test (not necessarily one that descended from the source).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten

open Filter LatticeModifications Custodian
open scoped Ac _root_.Topology
open PIT Supply Emission Lander Teller Wall Cabinet

-- composite definitional equalities of the repetition
set_option backward.isDefEq.lazyProjDelta false

namespace Encore

variable {I J : Type} {U : UFrame I} {V : UFrame J} {T : Theme I}
    (ρ : V.Reindex U) {m : T.Records} {f : Face} {x : Qty}

private structure Request (m : T.Records) (U : UFrame I) (f : Face) (x : Qty)
    (b : ℕ → ℕ) (i : I) (A : Tokens) (u : Marker) : Prop where
  current : f.supports A.width
  le : x ≤ A.width
  valid : A ⊆ ((m.station U f).K i).tokens
  fits : A.Fits f
  marked : ((m.station U f).K i).Marked A u ∧ u.slots = f.slots
  gate : (m.station U f).Gate u
  plain : A.Plain
  trim : ∀ t ∈ A, t.addr.role + b t.addr.n ≤ t.addr.n

lemma reflect [U.CI] (P : I → Tokens → Marker → Prop)
    (hP : ∀ {A u}, OrdMark (m.station U f) x A u → ∀ᶠ i in U.f, P i (A i) (u i))
    {A u} (o : OrdMark ((copybook m ρ).station V f) x A u) :
    ∀ᶠ j in V.f, P (ρ j) (A j) (u j) := by
  by_contra hall
  obtain ⟨b,hb,r⟩ := o.trim
  have hn : ∀ᶠ j in V.f, ¬P (ρ j) (A j) (u j) := Ultrafilter.eventually_not.mpr hall
  let Q (i : I) (z : Col × ℚ) (p : Tokens × Marker) : Prop :=
    (0 < z.2 → p.1.width z.1 ≤ x z.1 + (m.station U f).pad + z.2) ∧
    Request m U f x b i p.1 p.2 ∧ ¬P i p.1 p.2
  have hz (z) : ∀ᶠ j in V.f, Q (ρ j) z (A j, u j) := by
    have hu : ∀ᶠ j in V.f,
        0 < z.2 → (A j).width z.1 ≤ x z.1 + (m.station U f).pad + z.2 := by
      by_cases h : 0 < z.2
      · exact (o.width.upper z.1 z.2 h).mono fun _ r _ => r
      · exact .of_forall fun _ pos => (h pos).elim
    filter_upwards [hu,hn,o.width.current,o.width.le,o.allowed.valid,
      o.allowed.fits,o.marked,o.gate,o.plain,r]
    intro j x y a b c d e g q r
    exact ⟨x,⟨a,b,c,d,e,g,q,r⟩,y⟩
  have : Nonempty (Tokens × Marker) :=
    let j := hn.exists.choose
    ⟨(A j,u j)⟩
  obtain ⟨p,hp⟩ := U.saturation (P := Q) (by
    intro F
    apply ρ.eventually_iff.mp
    have s : ∀ᶠ j in V.f, ∀ z ∈ F, Q (ρ j) z (A j, u j) :=
      (eventually_all_finite F.finite_toSet).mpr fun z _ => hz z
    exact s.mono fun _ r => ⟨_,r⟩)

  have ha : ∀ᶠ i in U.f, Request m U f x b i (p i).1 (p i).2 :=
    (hp default).mono fun _ r => r.2.1
  have start : OrdMark (m.station U f) x (fun i => (p i).1) (fun i => (p i).2) := {
    white := o.white
    width := {
      supports := o.width.supports
      current := ha.mono fun _ r => r.current
      le := ha.mono fun _ r => r.le
      upper := fun c ε pos => (hp (c,ε)).mono fun _ r => r.1 pos
    }
    allowed := {
      valid := ha.mono fun _ r => r.valid
      fits := ha.mono fun _ r => r.fits
    }
    marked := ha.mono fun _ r => r.marked
    gate := ha.mono fun _ r => r.gate
    plain := ha.mono fun _ r => r.plain
    trim := ⟨b,hb,ha.mono fun _ r => r.trim⟩
  }
  obtain ⟨i,hn,hi⟩ := ((hp default).and (hP start)).exists
  exact hn.2.2 hi

lemma reflect_limit [U.CI] (P : I → Tokens → Marker → ℝ)
    (hP : ∀ {A u}, OrdMark (m.station U f) x A u →
      Tendsto (fun i => P i (A i) (u i)) U.f (𝓝 0))
    {A u} (o : OrdMark ((copybook m ρ).station V f) x A u) :
    Tendsto (fun j => P (ρ j) (A j) (u j)) V.f (𝓝 0) := by
  intro s hs
  exact reflect ρ (fun i a m => P i a m ∈ s) (fun o => hP o hs) o

end Encore
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
