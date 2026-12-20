module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Solo

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits Config DeskTheory DeskTheory.Proof Kit
open Flow (Packet Deck)
open ANG Wind

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Config.Costs S K}
variable {k : Kit C}
variable {D A B : Type}

/-- Comparison of angular prices, used to transport tone. -/
def Stain {D A : Type} (x : Packet k.flow D) (f : D → A)
    {D' : Type} (y : Packet k.flow D') (g : D' → A) : Prop :=
  ∀ {ι : Type} [Fintype ι] (a : Chart S ι)
    {B : Type} (h : A → B) p,
    solo (st y.desk.2) a (h ∘ g ∘ y.signal) p ≤ solo (st x.desk.2) a (h ∘ f ∘ x.signal) p

variable [AddCommGroup D] [AddCommGroup A] [AddCommGroup B]
variable (x : Packet k.flow D)

lemma retap (f : D →+ A) :
    ∃ y : Packet k.flow A, Stain x f y id ∧ y.deck ≤ x.deck.map f ∧
      y.deck.ent = (x.deck.map f).ent ∧ y.desk.2.ht ≤ x.desk.2.ht := by
  let g := f ∘ x.signal
  have s := Set.rangeFactorization_surjective (f := g)
  let d := (st x.desk.2).ready
  let y : Packet k.flow A := {
    desk := (k.desk (d.flight s good_zero)).bundle
    signal := Subtype.val
    inj := Subtype.val_injective}
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro ι _ a B h p
    have l := flight_cold d s good_zero
      (U := ANG.tap a (h ∘ Subtype.val) p) good_record
    rw [ANG.tap,pull_record] at l
    exact l
  · exact Deck.mk_le
      ((k.dom_of_extension d _ (d.flight_ext s good_zero)).comp Subtype.val) _ _
  · rw [Flow.Packet.ent_deck,Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    exact (k.desk_e _).trans <| ((d.flight_result s good_zero).2.trans (Reel.H_range g)).trans
      (Kit.H_eq _ _).symm
  · exact (k.desk_ht _).le.trans ((d.short_ht s).trans (Kit.ht_eq _).ge)

lemma residue (tr : k.Traffic) (f : D →+ A) :
    ∃ y : Packet k.flow D, Stain x id y id ∧ y.deck ≤ x.deck ∧
      y.deck.ent = x.deck.ent - (x.deck.map f).ent ∧ (y.deck.map f).ent = 0 ∧
      y.desk.2.ht + (st x.desk.2).ready.rate (f ∘ x.signal) ≤ x.desk.2.ht := by
  let d := (st x.desk.2).ready
  let g := f ∘ x.signal
  let y : Packet k.flow D := ⟨(k.desk (d.residual g)).bundle,x.signal,x.inj⟩
  let := tr.grading
  have h := tr.kernel d g
  refine ⟨y,?_,Deck.mk_le (h.dom.comp x.signal) _ _,?_,?_,h.ht'⟩
  · intro ι _ a B j p; exact d.residual_price _ _ good_record
  · rw [Flow.Packet.ent_deck,Flow.Packet.ent_deck,
      Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    exact h.e
  · rw [Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    exact h.trivial

lemma imprint (f : D →+ A) (ε : ℝ) (pos : 0 < ε) :
    ∃ (b : Shard) (y : Packet k.flow (b.label → A)),
      (∀ i, Stain x f y (fun a => a i)) ∧
      y.deck ≤ (x.deck.map f).block b.label ∧
      y.deck.ent = Fintype.card b.label * (x.deck.map f).ent ∧
      y.desk.2.ht ≤ Fintype.card b.label * ((st x.desk.2).ready.rate (f ∘ x.signal) + ε) := by
  let d := (st x.desk.2).ready
  let g := f ∘ x.signal
  have s := Set.rangeFactorization_surjective (f := g)
  obtain ⟨n,z,T,hT,hn,h⟩ := d.factory s ε pos
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r := z.st.ready
  let y : Packet k.flow (Fin n → A) := {
    desk := (k.desk (d.output_ready s r hT)).bundle
    signal := fun a i => (a i).val
    inj := fun _ _ eq => funext fun i => Subtype.ext (congrFun eq i)}
  refine ⟨{label := Fin n}, y, ?_, ?_, ?_, ?_⟩
  · intro i ι _ a B j p
    have l := output_cold d r s hT
      (U := ANG.tap a (j ∘ Subtype.val) p) good_record i
    rw [ANG.tap, pull_record,pull_record] at l
    exact l
  · have dom := (k.output_dom d s r hT).comp (fun z i => (z i).val)
    change y.deck ≤ Deck.pi (fun _ : Fin n => Deck.mk (.single x.desk) 0 g)
    rw [← deck_family]
    exact Deck.mk_le dom _ _
  · rw [Flow.Packet.ent_deck,Flow.Packet.deck,Deck.map_mk,Deck.ent_mk]
    change (k.desk (d.output_ready s r hT)).e = Fintype.card (Fin n) * x.desk.2.H g
    rw [k.desk_e,d.output_e s r hT,Fintype.card_fin,Reel.H_range,Kit.H_eq]
  · change (k.desk (d.output_ready s r hT)).ht ≤ Fintype.card (Fin n) * (d.rate g + ε)
    rw [k.desk_ht,Fintype.card_fin,← d.rate_range]
    exact h

/-- Packet grade at left projection: left from image, right from
kernel. Left on repeated alphabet. -/
structure Cut (f : D →+ A) (g : D →+ B) (ε : ℝ) where
  b : Shard
  left : Packet k.flow (b.label → A)
  right : Packet k.flow B
  kernel : Deck k.flow D
  ker_le : kernel ≤ x.deck
  ker_null : (kernel.map f).ent = 0
  left_le : left.deck ≤ (x.deck.map f).block b.label
  right_le : right.deck ≤ kernel.map g
  rate : x.deck.ent = left.deck.ent / Fintype.card b.label + right.deck.ent
  cost : left.desk.2.ht / Fintype.card b.label + right.desk.2.ht ≤ x.desk.2.ht + ε
  left_stain (i) : Stain x f left (fun a => a i)
  right_stain : Stain x g right id

lemma cut (tr : k.Traffic) (f : D →+ A) (g : D →+ B) (inj : Function.Injective (f.prod g))
    (ε : ℝ) (pos : 0 < ε) : Nonempty (Cut x f g ε) := by
  obtain ⟨k,ks,kd,ke,kn,kh⟩ := residue x tr f
  obtain ⟨z,zs,zd,ze,zh⟩ := retap k g
  obtain ⟨b,y,ys,yd,ye,yh⟩ := imprint x f ε pos
  have card : 0 < (Fintype.card b.label : ℝ) := by positivity
  refine ⟨⟨b,y,z,k.deck,kd,kn,yd,zd,?_,?_,ys,?_⟩⟩
  · have ge : (k.deck.map g).ent = k.deck.ent := by
      refine le_antisymm (Deck.ent_map_le ..) ?_
      have h := Deck.ent_fst_snd (k.deck.map (f.prod g))
      rw [Deck.ent_map_eq _ inj, Deck.map_map,Deck.map_map] at h
      change _ ≤ (k.deck.map f).ent + (k.deck.map g).ent at h
      rwa [kn,zero_add] at h
    rw [ye,mul_div_cancel_left₀ _ card.ne',ze,ge,ke,add_sub_cancel]
  · exact (add_le_add ((div_le_iff₀' card).mpr yh) zh).trans <| by
      rw [add_comm, ← add_assoc]
      exact add_le_add_left kh ε
  · intro ι _ a B j p
    exact (zs a j p).trans (ks a (j ∘ g) p)
