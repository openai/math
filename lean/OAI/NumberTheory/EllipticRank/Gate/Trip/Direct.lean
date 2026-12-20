module
public import OAI.NumberTheory.EllipticRank.Gate.Trip.Lineup
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Direct

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

variable (m : q.cast.Meets)
variable (c : Ctx (t.cat r).Sym)

lemma allowed (b : (q.pal m).Menu) (s : c.size ≤ t.I.M ^ 5) :
    b.fits ((t.cat r).offer.ctx c).toSlotList := by
  refine ⟨s,fun i => ?_⟩
  change Catalog.Slot.All _ ((q.pal m).C.offer.slot (c.slot i))
  cases c.slot i with
  | key => exact Or.inr ⟨_,rfl⟩
  | aux => exact trivial

variable (z : (t.lab r).Roster (q.cast.cues c))

lemma label_msg (h : ∀ i, t.plain r (c.slot i)) :
    (q.trip m).label c z = q.cast.messages c ∘ z.vec :=
  funext fun _ => congrArg c.symbols.symm
    (funext fun i => congrFun (q.plain (h i) (z.seat i)) _)

abbrev renamed := (t.cat r).offer.ctx c

lemma msg_coord (i) (x) :
    (renamed c).sym i (q.cast.messages c x) =
      (t.cat r).offer.alphabet (c.slot i) ((q.cast.packet (c.slot i)).signal (x i)) :=
  congrArg _ (congrFun (c.symbols.apply_symm_apply _) i)

lemma rv_match (P : Flow.Ports) (s) :
    let X := ((renamed c).reveals (P := P) s).pull (q.cast.messages c)
    let Y := (q.cast.cues c).reveals (P := P) s
    X ≤ Y ∧ Y ≤ X := by
  simp only [Ctx.reveals,Flow.Ctx.reveals,Test.sum_pull,Test.exact_pull]
  constructor
  · refine Finset.sum_le_sum fun i _ => Test.exact_le.mpr fun x y e => ?_
    rw [Function.comp_apply,Function.comp_apply,q.msg_coord,q.msg_coord]
    have e : x i = y i := e.eq le_rfl
    rw [e]
  · refine Finset.sum_le_sum fun i _ => Test.exact_le.mpr fun x y e => ?_
    have e := e.eq le_rfl
    rw [Function.comp_apply,Function.comp_apply,q.msg_coord,q.msg_coord] at e
    exact (q.cast.packet (c.slot i)).inj ((Equiv.injective _) e)

variable (v : Option t.clock.V) (s : c.I → ℝ) (T : Test (t.clock.ports v) c.Ω)

abbrev played :=
  ((q.trip m).test v ((renamed c).reveals s + T)).pull ((q.trip m).label c z)

lemma start_price (h : ∀ i, t.plain r (c.slot i)) :
    let τ := start z.roots
    let mode := (q.trip m).mode v
    let X := q.played m c z v s T
    τ.Valid mode X ∧ τ.q mode X = q.cast.physical ⟨c,v,s,T⟩ := by
  let E := t.lab r
  let mode := (q.trip m).mode v
  let U := (q.trip m).test v T
  let V := U.pull (q.cast.messages c)
  let Y := (q.cast.cues c).reveals s + V
  have f : (q.trip m).test v ((renamed c).reveals s + T) =
      (renamed c).reveals s + U := by cases v <;> rfl
  dsimp only [played]
  rw [q.label_msg _ _ _ h,f,← Test.pull_pull,Test.add_pull]
  obtain ⟨l,r'⟩ := q.rv_match c (E.port mode) s
  have g := Test.pull_mono (add_le_add l (le_refl V)) z.vec
  have i := Test.pull_mono (add_le_add r' (le_refl V)) z.vec
  have w := (z.start_raw mode s (T := Y) Test.fst_le).1
  refine ⟨w.equivalent (Test.stamp_mono _ g) (Test.stamp_mono _ i),
    (w.q_congr i g).symm.trans ((z.start_price mode s V).trans ?_)⟩
  let a (i) := q.cast.packet (c.slot i)
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl
    (fun i _ => congrArg (s i * ·) (packet_rate r (a i))))
  unfold V
  rw [Test.pull_dil]
  cases v <;> rfl

/-- In any quote, plain prices from fresh seats, hence winner
bounds. -/
lemma price_readout {b p} (k : (q.trip m).Quote b p) : q.cast.Direct p := by
  apply q.direct
  rintro ⟨c,v,s,T⟩ len h
  obtain ⟨τ,_,_,w,_,u⟩ := k.fresh v
  obtain ⟨z,d⟩ : ∃ z : (t.lab r).Roster (q.cast.cues c), Disjoint τ.roots z.roots :=
    Batch.exists_fresh _ _
  obtain ⟨l,g⟩ := q.start_price m c z v s T h
  exact (u c (q.allowed m c b len) z d s T).2.trans
    (sub_eq_iff_eq_add'.mpr ((w.enlarge_q l d).trans (congrArg (_ + ·) g)))
