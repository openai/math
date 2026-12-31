module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Warranty
import OAI.NumberTheory.Langlands.UFrame.Relayable.RelaySub
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Hear
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Sight

/-!
## Warranty at buoys
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Stereo Supply PIT Anchor Emission Cuisine Cuisine.Tide Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I : Type} {W : I → WireSys B.N} {U : UFrame I}

variable [Serre.Available.{0}]
  (K : Career s U W) (v : Views K)
  {r : ℝ} {σ : (pair K v).Slides}
  (h : (pair K v).Regular U r σ) (send : Send K v σ)

/- Write at noon (batch independent of station view). -/
abbrev batch (t : Buoy I B.N.op) : Batch (fun i => (K.studio i).x.a.B.N) :=
  Batch.word t.bag (fun i => (K.studio i).x.wire (t.aux i))


include send in
lemma on_air (t : Buoy I B.N.op)
    (p : (K.radio t).Cut) :
    (shorten h K.m (batch K t)).push (((peer K v).radio t).speak U p) ≤
      h.incl.sub ((K.radio t).speak U p) := by
  apply h.relayable.down_sub _ _ _ (((peer K v).radio t).play p) ((K.radio t).play p)
    (fun a => (((peer K v).radio t).table U).push a _)
    (fun b => ((K.radio t).table U).vote_eq b _)
  obtain ⟨_,_,_,valid⟩ := h
  filter_upwards [valid,send] with i hi hs
  exact speak_down (((peer K v).radio t) i) (σ i) hi hs (p i)

variable [GenericKit.{0}] [VelocityKit.{0}]
  {Z : Type} [GeneralizedBooleanAlgebra Z]
  {π : Z → Plaque S} {wide : Qty → Prop} {M : Meeting S W}
  {d : Plan K Z} {c : Plan (peer K v) Z}
  (wd : Warranty K π wide d M) (wc : Warranty (peer K v) π wide c M)

include wd in
lemma audition (t : Buoy I B.N.op) (cd : t.Valid K.lot) (q : wide t.fare)
    (p : Plaque S → (K.radio t).Cut)
    (hp : ∀ Ω, K.Reads M t.toSticker Ω (p Ω)) (z : Z) :
    Heard (fun Ω => (K.radio t).speak U (p Ω)) (π z)
      (d.k t.fare (batch K t) z) := by
  obtain ⟨j,μ,res,back⟩ := wd.anchor
  have k := res.voices t q cd p hp (π z)
  rw [back _ cd q] at k
  exact k

include send wd wc

@[expose] def carries {L : Ac.{0}} [Tensor L] {T : Theme I}
    {P : PairYears L T} {σ : P.Slides}
    (e : P.Regular U r σ) (m : T.Records)
    (c : Recipe U (P.wide.lamp m) Z) (d : Recipe U (P.yr.lamp m) Z)
    (q : Qty) (b : Batch (P.yr.machine m).N) (z : Z) : Prop :=
  (shorten e m b).push (c.k q b z) ≤ e.incl.sub (d.k q b z)

lemma buoy_case (t : Buoy I B.N.op)
    (cd : t.Valid K.lot) (cc : t.Valid (peer K v).lot) (q : wide t.fare) (z : Z) :
    carries (Z := Z) h K.m c d t.fare (batch K t) z := by
  obtain ⟨j,μ,dd,jd⟩ := wd.anchor
  let p := K.issue M t.toSticker
  have reads (Ω) : K.Reads M t.toSticker Ω (p Ω) :=
    dd.toBroker.reads ⟨q, cd.focal⟩ _
  have left := audition (peer K v) wc t cc q p reads z
  have right := audition K wd t cd q p reads z
  exact through_heard h.relayable.scales (shorten h K.m (batch K t))
    (a := fun Ω => (K.radio t).speak U (p Ω))
    (b := fun Ω => ((peer K v).radio t).speak U (p Ω))
    (fun _ => on_air K v h send t _) right left

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
