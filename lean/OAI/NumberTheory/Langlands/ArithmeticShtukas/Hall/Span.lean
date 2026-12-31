module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Pitch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fares
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pivot

/-!
# From one lane to another
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Hall

variable {T : WireSys W.bg.N}
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S)
    (μ : (W.parquet S s).Spec T)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (r : Mission.Run (fun _ : I => T) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd)))

open Tender

variable (S s) in
@[expose] def Crossing : Prop :=
  ∀ (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S),
    e.Eligible S U x → ∃ r, Lane W U e hd hs (.id (W.parquet S s)) x r

variable [HaveKinematics] [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K]
    [VelocityKit.{0}] [W.ConcertLaw] [HasDonors g W.T.K] {W U e hd hs μ x}
    {e' : Excursion g W.T.K s I} {hd' : e'.d.p ∉ g.S₀} {hs' : e'.d.p ∉ S}
    {q : Mission.Run (fun _ : I => W.parquet S s) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd))}
    {q' : Mission.Run (fun _ : I => W.parquet S s) (W.o e'.d hd') (W.scope e'.d hd')
      (fun _ => g.slot (W.scope e'.d hd'))}
    (hS : g.S₀ ⊆ S) (edge : g.EdgeLaw S U.f) (guide : Camp.Guide g.setup W.bg W.good)
include hS edge guide

lemma Lane.rich (h : Lane W U e hd hs (.id _) x q) :
    Rich (hike q) U x.shape := by
  obtain ⟨L,hL,_⟩ := hires W U x hS h.variegated
  obtain ⟨w,hw⟩ := h.eligible.ok.exists_lift (roundTrip W)
  exact guide.fills (h.pitch edge hw hL)

lemma Lane.transfer (h : Lane W U e hd hs (.id _) x q)
    (h' : Lane W U e' hd' hs' (.id _) x q')
    {w w' : I → s.Packet → Idele g.E}
    (hw : e.Lift U (Bandstand.rep W.T g) w)
    (hw' : e'.Lift U (Bandstand.rep W.T g) w')
    (ho : ∀ i, g.setup.Overlap S (w i) (w' i)) :
    Refines (hike q) (hike q') U x.shape := by
  obtain ⟨L,hL,_⟩ := hires W U x hS h.variegated
  refine guide.transfers (h.pitch edge hw hL) (h'.pitch edge hw' hL)
    (rig_shares edge hs hs' hw hw' ho) (rig_shares edge hs' hs hw' hw ?_)
  intro i
  rcases ho i with k|⟨p,hp,k⟩
  · exact .inl fun _ _ => (k _ _).symm
  exact .inr ⟨p,hp,fun _ _ e => (k _ _ e).symm⟩

variable (c : Crossing S s W U x)
include c

lemma Lane.span (h : Lane W U e hd hs (.id _) x q)
    (h' : Lane W U e' hd' hs' (.id _) x q') :
    Refines (hike q) (hike q') U x.shape := by
  obtain ⟨w,hw⟩ := h.eligible.ok.exists_lift (roundTrip W)
  obtain ⟨w',hw'⟩ := h'.eligible.ok.exists_lift (roundTrip W)
  have hs : S.Nonempty := by
    refine ⟨⟨2,Nat.prime_two⟩, hS ?_⟩
    by_contra hp
    exact (show ¬5 < 2 from by decide) (g.good hp).large
  obtain ⟨e₀,z,_,_,he,hz,ho,ho'⟩ :=
    (roundTrip W).pivot h.variegated hs hw.lim hw'.lim
  obtain ⟨q₀,h₀⟩ := c e₀ (fun a => he.ok.prime (hS a)) he.ok.prime he
  intro A y rate b p
  exact h₀.transfer hS edge guide h' hz hw' ho' A y rate b
    (h.transfer hS edge guide h₀ hw hz ho A y rate b p)

variable {r}

lemma Lane.give [T.Complete] [T.Independent]
    (h : Lane W U e hd hs μ x r)
    (h' : Lane W U e' hd' hs' (.id _) x q')
    {A z} (rate : Rate U x.shape A z) (b)
    (p : Pass (hike q') U A z b) :
    Pass (hike r) U A z (fun i => μ.sp (b i)) := by
  obtain ⟨q,k⟩ := c e hd hs h.eligible
  have pq := h'.span hS edge guide c k A z rate b p
  obtain ⟨L,hL,hired⟩ := hires W U x hS h.variegated
  obtain ⟨L',hL',hf⟩ := hired μ
  obtain ⟨w,hw⟩ := h.eligible.ok.exists_lift (roundTrip W)
  have a := k.pitch edge hw hL
  have b' := h.pitch edge hw hL'
  exact guide.ties (fun _ => μ) le_rfl a.welcome b'.welcome a.toFair b'.toPolar
    a.hears b'.hears hf a.self (fun _ _ => rfl) rate b pq

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
