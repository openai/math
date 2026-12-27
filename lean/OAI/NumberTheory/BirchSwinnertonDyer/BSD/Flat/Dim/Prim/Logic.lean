module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.HCompose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Width
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Covers

/-!
# Boolean primitives

We pay for a binary gate by a single ternary test. Bit-vector equality
and multiplexing feed the width-bounded versions by packing.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim

variable {Ω : Type} {b : ℕ}

theorem binary (u : Bool × Bool → Bool) (x : Ω → Bool × Bool) :
    Honors 1 x u := by
  let s : TestsOn Ω :=
    { T := Unit
      sig := fun _ j ω => match j with
        | 0 => (x ω).1
        | 1 => (x ω).2
        | 2 => u (x ω) }
  refine ⟨s,by simp [TestsOn.size,s], ?_⟩
  intro f g hf hg
  obtain ⟨ω,h⟩ := hf ()
  obtain ⟨v,k⟩ := hg ()
  have fω : f.Sees x (x ω) :=
    (Fake.sees_prod ..).mpr ⟨(Fake.sees_bool ..).mpr (h 0), (Fake.sees_bool ..).mpr (h 1)⟩
  have gv : g.Sees x (x v) :=
    (Fake.sees_prod ..).mpr ⟨(Fake.sees_bool ..).mpr (k 0), (Fake.sees_bool ..).mpr (k 1)⟩
  have agr (same : f.Same g x) : s.agree f g := by
    have eq := fω.unique (same.sees gv)
    intro _ j
    refine (h j).trans (Eq.trans ?_ (k j).symm)
    match j with
    | 0 => exact congrArg Prod.fst eq
    | 1 => exact congrArg Prod.snd eq
    | 2 => exact congrArg u eq
  refine ⟨⟨?_,fun same => (Fake.same_bool ..).mpr (agr same () 2)⟩,agr⟩
  intro a ha
  rw [ha.unique fω]
  exact (Fake.sees_bool ..).mpr (h 2)

theorem unary (u : Bool → Bool) (x : Ω → Bool) : Honors 1 x u :=
  Honors.pre x (Wired.id.pair .id) (binary (fun a => u a.1) _)

private theorem muxBit (x : Ω → Bool × Bool × Bool) :
    Honors 3 x (fun a ↦ if a.1 then a.2.1 else a.2.2) := by
  have h := Honors.id x
  have s := h.fst
  have l := (s.pair h.snd.fst).trans (binary (fun x => x.1 && x.2) _)
  have r := (s.pair h.snd.snd).trans (binary (fun x => !x.1 && x.2) _)
  refine ((l.pair r).trans (binary (fun x => x.1 || x.2) _)).congr ?_
  rintro ⟨_|_,a,b⟩ <;> simp

variable {α : Type} [View α]

theorem mux (x : Ω → Bool × α × α)
    (w : Fits b (Sum.elim (fun ω => (x ω).2.1) (fun ω => (x ω).2.2))) :
    Honors (3*b) x (fun a ↦ if a.1 then a.2.1 else a.2.2) := by
  obtain ⟨e,ew,c⟩ := w.encode
  refine c.honors ?_ ?_
  · rintro a ⟨f,hf⟩
    split
    · exact PossibleRead.up _ Sum.inl ⟨f,hf.map Wired.id.snd.fst⟩
    · exact PossibleRead.up _ Sum.inr ⟨f,hf.map Wired.id.snd.snd⟩
  refine Honors.mono (Honors.pi_const (c := 3) ?_) (by simp [Nat.mul_comm])
  intro i
  refine (Honors.pre x (Wired.id.fst.pair
    (((ew.app i).comp Wired.id.snd.fst).pair ((ew.app i).comp Wired.id.snd.snd)))
    (muxBit _)).congr ?_
  rintro ⟨_|_,a,b⟩ <;> rfl

theorem equals [DecidableEq α] (x : Ω → α × α)
    (w : Fits b (Sum.elim (fun ω => (x ω).1) (fun ω => (x ω).2))) :
    Honors (2*b) x (fun a ↦ decide (a.1 = a.2)) := by
  classical
  obtain ⟨e,ew,c⟩ := w.encode
  have aux (s : Finset (Fin b)) :
      Honors (2*s.card) x (fun a => decide (∀ i ∈ s, e a.1 i = e a.2 i)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ((Honors.const x true).congr (by simp)).mono (by simp)
    | @insert i s hi h =>
      have hi' := Honors.pre x
        (((ew.app i).comp Wired.id.fst).pair ((ew.app i).comp Wired.id.snd))
        (binary (fun a => decide (a.1 = a.2)) _)
      refine (((hi'.pair h).trans (binary (fun a => a.1 && a.2) _)).congr ?_).mono ?_
      · simp
      · rw [Finset.card_insert_of_notMem hi]; omega
  refine ((aux .univ).congr_sees ?_).mono (by simp)
  intro f a h
  have eq : e a.1 = e a.2 ↔ _ := c.eq_iff
    (PossibleRead.up _ Sum.inl ⟨f,h.map Wired.id.fst⟩)
    (PossibleRead.up _ Sum.inr ⟨f,h.map Wired.id.snd⟩)
  simpa using (funext_iff).symm.trans eq

theorem tri (u : Bool × Bool × Bool → Bool) (x : Ω → Bool × Bool × Bool) :
    Honors 5 x u := by
  have h b := Honors.pre x Wired.id.snd (binary (fun p => u (b,p)) _)
  refine (((Honors.id x).fst.pair ((h true).pair (h false))).trans (muxBit _)).congr ?_
  rintro ⟨_|_,a,b⟩ <;> rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
