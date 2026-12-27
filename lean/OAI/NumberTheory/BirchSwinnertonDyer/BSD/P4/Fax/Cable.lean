module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Flights

/-!
# Horizontal link and transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Filter

structure Cable (m : Msg) (h s : Cut ℝ) (c : ℝ) where
  z : ℝ
  rise : c ≤ z
  E : Cut Seam
  r : Cut ℝ
  B : Pole
  spec : Flight m.A m.p E h s z r B

namespace Cable

variable {m : Msg} {h s : Cut ℝ} {c : ℝ} (a : Cable m h s c)

abbrev wide := s + a.r
abbrev fee := pin m.p a.r + a.B

lemma pay : Pays m.A a.E true a.fee := a.spec.pay

lemma compact : a.E.val.Compact := a.pay.compact a.E.2

structure Armed (d : ℕ) : Prop where
  out : m.Loaded h 0 d
  arrived : m.Loaded s c d
  high : m.Loaded a.wide a.z d
  range : ∃ N, m.depth h ≤ N ∧ a.E.val.Horizon m.p (m.depth a.wide) N ∧
    m.Clear 0 N d

lemma arm : ∀ᶠ d in clears, a.Armed d := by
  obtain ⟨N,le,g⟩ := ((eventually_ge_atTop (m.depth h)).and
    (a.E.val.eventually_horizon a.compact m.p (m.depth a.wide))).exists
  filter_upwards [m.load h 0,m.load s c,m.load a.wide a.z,m.clear 0 N]
    with d p q r b
  exact ⟨p,q,r,N,le,g,b⟩


variable {I : Type}

abbrev op (i j : I) := (WAtom.tran m.A i j a.z 0 a.E true a.fee).op

variable {i j : I}

lemma avail (ne : i ≠ j) : (a.op i j).Avail :=
  WOp.tran_avail ne a.spec.forward a.pay

lemma nonneg (i j : I) : 0 ≤ (a.op i j).cost := by
  simp [op,-map_add]
  apply map_nonneg
  exact a.pay.nonneg

variable [Finite I] [LinearOrder I] {R : Realization} [R.World] {ℓ : Nat.Primes}
  {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}

lemma shows (ne : i ≠ j) (k : S.Killed ps (LegTwist.edgeCut i j a.E)) :
    S.Shows (m.sector i j a.E) ((a.op i j).eval S ps)
      (fun g => (m.A.obj.act ℓ (g i / g j)).map (PadicInt.toZModPow S.n)) :=
  .eval (heard_atom ((a.avail ne).ready S) (Sense.listens_edge.mpr k))
    (by simp [op]; exact .inr (.inl rfl))

lemma transport (ne : i ≠ j) {d} (p : a.Armed d)
    (l : m.Dials S ps i a.wide) (r : m.Dials S ps j h)
    (k : S.Killed ps (LegTwist.edgeCut i j a.E)) :
    ((a.op i j).eval S ps).prepend (m.send S ps j 0 d) =
      (Sat.ofNat (m.send S ps i a.z d)).relax (map_nonneg _ (a.nonneg ..)) := by
  by_cases e : ℓ = m.p
  · subst ℓ
    obtain ⟨N,b,t,u,f⟩ := p.range
    obtain ⟨v,g⟩ := p.high.clear
    rw [Msg.send_here (r.flood.mono b) f,Msg.send_here l.flood g]
    exact S.puff_transport none ne a.spec.forward a.pay k l.flood r.flood.moored t
      (m.fixed d) g f
  · apply (Msg.sector_test e l.listens r.listens k ne a.compact).eq
      ((Msg.visible_send p.out.paid e r.listens 0 (Msg.sector_r _)).prepend (a.shows ne k))
      ((Msg.visible_send p.out.paid e l.listens a.z (Msg.sector_l _)).shows.relax _)
    intro g _
    rw [← Matrix.map_mul,m.column_trans]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Cable
