module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Theory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry.Enamel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run.Ship
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Lifts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.JunctionOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Anchor
import OAI.NumberTheory.Langlands.LMS.RailPull
import OAI.NumberTheory.Langlands.BasePaths

/-! # Stage carry, retaining coherence slice by slice -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
open Selection Arith Filter Meters

section
variable [HaveSun] [Enamel] {I : Type} {U : UFrame I}
    {A : I → Base} {B : Base}
    [∀ i, Full (A i).R] [Full B.R]
    {K : LabelKit} {o : Loom K} {T : Script K}
    {r : Base.Relay U A B} {D : I → Set Nat.Primes} {E : Set Nat.Primes}

public abbrev sampleMix (Q : Swatch B o T) {p} (x : T.samples.Name p) :=
  Q.stage.Combines (fun t => Q.tape.sample t x)

public abbrev shotMix (Q : Swatch B o T) (x : T.shots.Name) :=
  Q.stage.Combines (fun t => Q.tape.shot t x)

/-- Common schedules before a relay. -/
public structure Aligned (P : ∀ i, Swatch (A i) o T)
    (D : I → Set Nat.Primes) : Prop where
  sample p (x : T.samples.Name p) :
    ∀ᶠ d in Slice.tests, ∀ i, p ∈ D i → sampleMix (P i) x d
  shot x : ∀ᶠ d in Slice.tests, ∀ i, shotMix (P i) x d

public structure Keeps (P : ∀ i, Swatch (A i) o T) (Q : Swatch B o T)
    (D : I → Set Nat.Primes) (E : Set Nat.Primes) : Prop where
  sample p (h : p ∈ E) (x : T.samples.Name p) d :
    (∀ i, p ∈ D i → sampleMix (P i) x d) → sampleMix Q x d
  shot x d : (∀ i, shotMix (P i) x d) → shotMix Q x d

private lemma coherence {P : ∀ i, Swatch (A i) o T} {Q : Swatch B o T}
    {j : Junction r.p (fun i => (P i).stage.proto) Q.stage.proto}
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i)
    (al : Aligned P D)
    (l : ∀ t, Run.Link r (j.pull (o.grid.part t).sg)
      (fun i => (P i).tape.run t) (Q.tape.run t) E)
    (hf : ∀ t, (Q.tape.run t).Fired E o.rate t) :
    Q.tape.Fired E ∧ Keeps P Q D E := by
  have join (d : Slice) L :=
    (j.mul (o.grid.part d.lhs L) (o.grid.part d.rhs L)).trans
      (j.iso (o.grid.combine d L))
  have sample p (h : p ∈ E) (x : T.samples.Name p) d
      (hx : ∀ i, p ∈ D i → (P i).stage.Combines (fun t => (P i).tape.sample t x) d) :
      Q.stage.Combines (fun t => Q.tape.sample t x) d := by
    have a t := ((l t).sample h x).loc
    exact (((a d.lhs).mul (a d.rhs)).act (join d _)).agree (a d.total)
      ((he p h).mono fun i hi => hx i hi)
  have shot x d
      (hx : ∀ i, (P i).stage.Combines (fun t => (P i).tape.shot t x) d) :
      Q.stage.Combines (fun t => Q.tape.shot t x) d := by
    have a t := (r.prime Classical.ofNonempty).rays ((l t).shot x)
    exact (((a d.lhs).mul (a d.rhs)).act (join d _)).agree (a d.total)
      (.of_forall hx)
  refine ⟨⟨fun t => (hf t).smooth,fun t => (hf t).sampleGaussian,?_,
    fun t => (hf t).shotGaussian,?_,fun t => (hf t).height⟩,sample,shot⟩
  · exact fun {p} h x => (al.sample p x).mono fun d => sample p h x d
  · exact fun x => (al.shot x).mono fun d => shot x d

variable [∀ i, (A i).Regular] [B.Regular]

private lemma fabric (r : Base.Relay U A B)
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i)
    (hne : ∀ i, (D i).Nonempty) (P : ∀ i, Swatch (A i) o T)
    (hp : ∀ i, (P i).Valid (D i))
    (hl : (∀ i, (P i).Level) ∨ Subsingleton I) :
    ∃ Q : Swatch B o T, ∃ j : Junction r.p (fun i => (P i).stage.proto) Q.stage.proto,
      Q.stage.Valid ∧
      ∀ t, Run.Link r (j.pull (o.grid.part t).sg)
        (fun i => (P i).tape.run t) (Q.tape.run t) E ∧
        (Q.tape.run t).Fired E o.rate t ∧ (Q.tape.run t).Correct E o.rate t ∧
        ((∀ i, ((P i).tape.run t).Level t) → (Q.tape.run t).Level t) := by
  obtain ⟨G,⟨u⟩⟩ := exists_junction r.p (fun i => (P i).stage.wide)
  let j := u.pull o.proto.enlarge.sg
  obtain ⟨c,hc,k⟩ := lines (r := r) j (c := fun i => (P i).stage.line)
    (rate := o.proto.labScale.rate) fun i =>
      let h := (hp i).stage; ⟨h.rail,h.speed,h.gaussian,h.clear⟩
  let S : Stage B o := ⟨G,c⟩
  have hs : S.Valid := ⟨hc.rail,hc.speed,hc.gaussian,hc.clear⟩
  have w t : Run.Parcel r (fun i => (P i).tape.run t) D E o.rate t :=
    Run.parcel (fun s L => s.sector L) he hne
      (fun i => (hp i).tape.toFired.run (hp i).stage t)
      (fun i => (hp i).tape.correct t) (hl.imp_left fun h i => h i t)
  choose V e l using fun t => (w t).ship (j.pull (o.grid.part t).sg) (b := S.anchor t)
    ⟨hs.rail.pull _,hs.anchor_speed t,hs.anchor_gaussian t,hs.anchor_clear t⟩
    (fun L => k (o.grid.part t L))
  let Q : Swatch B o T :=
    ⟨S,⟨(fun t => (V t).sample),fun t => (V t).shot⟩⟩
  refine ⟨Q,j,hs,fun t => ?_⟩
  have : Q.tape.run t = V t := by
    change Run.mk (S.anchor t) (V t).sample (V t).shot = V t
    rw [← e t]
    rfl
  rw [this]
  exact l t

public theorem carry (r : Base.Relay U A B)
    (he : ∀ p ∈ E, ∀ᶠ i in U.f, p ∈ D i)
    (hne : ∀ i, (D i).Nonempty) (P : ∀ i, Swatch (A i) o T)
    (hp : ∀ i, (P i).Valid (D i))
    (hl : (∀ i, (P i).Level) ∨ Subsingleton I)
    (al : Aligned P D) :
    ∃ Q : Swatch B o T, Q.Valid E ∧
      ((∀ i, (P i).Level) → Q.Level) ∧
      Keeps P Q D E ∧
      ∀ d : Stencil T.samples, d.Valid T →
        ∀ p ∈ E, Marking.LiftsAt r (fun i => (P i).mark d) (Q.mark d) p := by
    obtain ⟨Q,j,hs,l⟩ := fabric r he hne P hp hl
    obtain ⟨hf,t⟩ := coherence he al (fun t => (l t).1) (fun t => (l t).2.1)
    have hq : Q.Valid E := Swatch.Valid.mk hs ⟨hf,fun t => (l t).2.2.1⟩
    exact ⟨Q,hq,(fun h t => (l t).2.2.2 (fun i => h i t)),t,
      Swatch.lifts r he hp hq (fun t => (j.pull _).row) (fun _ h t => (l t).1.sample h)⟩

end

public theorem of_enamel [Enamel] : Theory where
  carry r D E he hne P hp hl ht := by
    have al : Aligned P D := by
      rcases ht with h|h
      · exact ⟨fun _ x => .of_forall fun d i hi => (h i).sample hi x d,
          fun x => .of_forall fun d i => (h i).shot x d⟩
      · exact ⟨fun _ x => eventually_countable_forall.mpr fun i =>
          eventually_countable_forall.mpr fun hi => (hp i).tape.sampleCoh hi x,
          fun x => eventually_countable_forall.mpr fun i => (hp i).tape.shotCoh x⟩
    obtain ⟨Q,w,l,k,m⟩ := carry r he hne P hp hl al
    exact ⟨Q,w,l,fun h =>
      ⟨fun hp x d => k.sample _ hp x d fun i hi => (h i).sample hi x d,
        fun x d => k.shot x d fun i => (h i).shot x d⟩,m⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Carry
