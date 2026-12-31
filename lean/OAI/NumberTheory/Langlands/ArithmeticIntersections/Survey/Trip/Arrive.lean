module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Trip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Return on one fleet -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Trip

open First Arith Search Receiver

variable [HaveSun] [GoodModelAPI] [LimitSpecAPI] [Win.RoomAPI]
    {o : OrdFrame} {T : PlaceTower} {B D : Base} [Full B.R] [Ambient B.R] [Full D.R]
    {M : Machine o T} {k : ℕ} {m : o.Axes} {W : o.Width} {g : ℕ}

local notation "K" => T.K k
local notation "d" => fuel g
local notation "X" => tape (T.K k) m W

variable {P : Survey M (T.K k) m W g}
    {A : (fuel g).Ω → Row B.R.B} {H : ∀ w : (fuel g).Ω, Score (P w.2).L → Score (A w).bdl.Cut}
    (p : P.Trip A H)
    {r : Base.Relay (fuel g).W (fun _ => B) D} [r.p.T.IsDense]

include p

section
variable {u : ∀ w, (A w).bdl.Cut} {F : Fleet r.p u}
    (e : First.Pilot ((M.ar 0).degree (tape (T.K k) m W)) (P.issued A H) F)
    (j : ℕ) (v : FinPlace (T.K j))

theorem resolves (Q : (M.ar j).Room (M.shift j) v X)
    {f g'} (hf : e.accord.rel f g')
    (z : ∀ w : (fuel g).Ω, (B.place _ v.toPlace).Total (A w))
    (hz : ∀ w, z w =
      ((B.place _ v.toPlace).canSpec.prismSystem (A w)).send (P.issued A H w f)) :
    Seen F.harvest F.q (r.place _ v.toPlace) (fun w => (z w).val) g' ∧
      ∀ x y, e.accord.cut x y →
        let Q' := (D.place _ v.toPlace).canSpec.prism F.Y
        Q'.J (.ind y) (Q'.send g') = e.accord.ratio * Q.prism.J (.ind x) (Q.prism.send f) := by
  have h := p.lights j v Q
  rw [flatDegree] at h
  have done {a b : ℝ} (hl : a ≤ b) := e.resolves v.toPlace.weight_pos h
    (LimitSpecAPI.dense (r.place _ v.toPlace) _ (D.place _ v.toPlace).canSpec) hf z
    (.of_forall hz) hl
  obtain ⟨b,hb,hg⟩ := hf.bounded.2.exists_inRange
  exact ⟨fun hl hm => (done hl hm).1, (done (by linarith : -b≤b) hg).2⟩

theorem resonant :
    ScorePair.Resonant (M.ar j) X (D.pal (T.K j)) F.Y e.accord where
  costs := e.saved.costs
  bills v := by
    intro f g' x y h hn hxy
    let Q := (M.ar j).rooms (M.shift j) v X
    have ht := (p.resolves e j v Q h _ (fun _ => rfl)).2 x y hxy
    have hn' := (e.accord.zero.le h).mp hn
    dsimp only at ht
    rw [Prism.J_eq_bill _ h.bounded.2 hn',
      Specialization.prism_bill _ _ h.bounded.2 hn',
      Q.prism.J_eq_bill h.bounded.1 hn, Q.prism_bill h.bounded.1 hn] at ht
    exact ht

end

variable [HeatResults] [Pave.Theory] [PNT.Chebotarev]
    [LowerResults] [UpperResults] [ChargeTensorAPI] [B.Regular]

theorem arrives (t : ThresholdRule) (hm : 0 < m.ρ) (per : M.Period)
    (hr : (M.reed K m W).Valid (m.r K) W.w) (ratio : ℝ) (hp : 0 < ratio)
    {τ} (ht : Tailor τ) :
    ∃ u, ∃ F : Fleet r.p u, ∃ e : First.Pilot ((M.ar 0).degree X) (P.issued A H) F,
      (∀ i, Tagged (F.harvest i) τ (ratio * den (M.Slab K m W))) ∧
      M.Return D k m W ratio F.Y e.accord ∧ ∀ f, P.Tested f → ∃ y, e.accord.rel f y := by
  have c := p.climate t
  obtain ⟨_,_,b⟩ := p.base 1 one_pos
  obtain ⟨u,F,e,tagged,hY,he,hbl,h⟩ := ferry (J := fun i => (P i).L)
    d A H P.rack (fun i => (P i).up) ((M.ar 0).degree X) r.p ratio hp
    (.of_forall P.up_pos) c.mass b.core.source c.output
    (.of_forall fun w => (p.post w).neutral)
    (.of_forall p.beats) (fun _ hf => .of_forall fun w => p.l2 w hf) ht
  have mate {f} (ht : P.Ticket H (debt d A) f) := h f ht.fare ht.clear
  have tests f hf := mate (f := f) (c.tickets hf)
  exact ⟨_,_,_,tagged,{
    neutral := hY
    ratio := he
    admits := p.valid.admits hr _ tests (fun q => mate (c.tones q ⟨_,rfl⟩ hr hm per))
    resonant := p.resonant e
    blends := hbl
    dense := e.saved.dense (e.r.dense _)
  },tests⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Trip
