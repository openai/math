module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Printer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.YearEnd
import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Annual arena

Use the printer over the ambient stock, *before* restriction to a level.
`Recoverable` expresses silence on a dense family assembled from levels;
via countable incompleteness get exact silence for our purposes.
-/

open Filter
open scoped Ac
variable {K A H B : Ac.{0}} [Tensor K] [Tensor A] [Tensor H]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    {E : RaceFrames} {Ω : Store.{0}}
    {x : Case K A Ω} {W : Stock H Ω}
    {y : Case K B Ω} {v : y.w.F.Scales 1}
    [Serre.Available.{0}] {q : Session E.fieldF y.w v}
    {Λ : Type}

def Accessible (c : Chart E.Field x y) : Prop :=
  ∀ p f, ∃ f', ClearsOne E.cupF (fun i => c ⟨p,i⟩) f f'

namespace Race
variable (r : Race Λ E y.w) (g : Gate W q.stock)

def Nearby (f : Λ → Shelf W) (ε : ℝ) : Prop :=
  ∃ f' : Λ → Shelf W,
    (∀ l, (len W.C).rk (f l - f' l) ≤ ε) ∧
    ∃ a : Λ → E.Field → Shelf y.w,
      (∀ l, g.send (f' l) = entry q (a l)) ∧
      ∀ᶠ p in E.pF.f, r.Silent p (fun l i => a l ⟨p,i⟩)

def Recoverable : Prop := ∀ f ε, 0 < ε → r.Nearby g f ε

theorem nearby_level [y.w.Sound] (a : Gate x.w W) (c : Chart E.Field x y)
    (b : Bridge q (a.seq g) c) (ac : Accessible c) (recov : r.Recovery c)
    (f : Λ → Shelf W) (ε : ℝ) (f' : Λ → Shelf x.w)
    (h : ∀ l, (len W.C).rk (f l - a.send (f' l)) ≤ ε) :
    r.Nearby g f ε := by
  choose k hk using fun p l => ac p (f' l)
  let e (l) (i : E.Field) := k i.1 l i.2
  refine ⟨_, h, e, fun l => ?_, recov.mono fun p hp => hp f' (k p) (hk p)⟩
  rw [← Gate.seq_send, ← b.send_iff]
  intro N hN
  exact (UFrame.eventually_bind ..).mpr (Eventually.of_forall fun p => hk p l hN)

variable [W.Sound]

private theorem send_diff (f e : Shelf W) :
    (len _).rk (g.send f - g.send e) = (len _).rk (f-e) := by
  let d := q.stock.F.iso g.j.unit
  rw [← g.map_rank]
  apply rk_square _ _ d d
  change _ ≫ₐ q.stock.F.map g.j.unit.hom = q.stock.F.map g.j.unit.hom ≫ₐ _
  rw [sub_eq_add_neg, Mor.add_seq,Mor.neg_seq,g.send_unit,g.send_unit,
    sub_eq_add_neg,g.map_add,g.map_neg,Mor.seq_add,Mor.seq_neg]

variable {r g} {Δ : Type} {D : UFrame Δ} [D.CI] {p : Session D q.stock q.scales}

private theorem recovery (p : Session D q.stock q.scales)
    (h : r.Recoverable g) (f : Λ → Shelf W) :
    ∃ y', r.Still D y' ∧
      (Gate.diag p).send ∘ (g.send ∘ f) = order p y' := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto D
  choose f' hf' a ha s using
    fun d => h f (1 / ((n d : ℝ) + 1)) (by positivity)
  refine ⟨a,Eventually.of_forall s,funext fun l => ?_⟩
  rw [Function.comp_apply,Function.comp_apply,Gate.diag_send,order,fill,p.entry_roll,p.entry_roll,
    p.roll_eq_iff]
  apply squeeze_zero (fun d => (len _).rk_nonneg _)
    _ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
  intro d
  rw [← ha,send_diff]
  exact hf' d l

open Probability.Langlands.Amal
variable [Abel H] [Measured H] {core : Ω.Region}

private theorem from_printer
    (w : W.F.Scales 1) (rel : Releases W) (recov : r.Recoverable g)
    {x₀ : Tuple Λ (Stack E.fieldF B).cat}
    (z : Printer g (fun n => E.fieldF.cls fun _ => n) core x₀ p)
    {a : Λ → E.Field → Shelf y.w} (ha : r.Loud a)
    (sh : Shell (entry q ∘ a) x₀) :
    r.Polished p core (g.seq (Gate.diag p)) := by
  obtain ⟨f,hf,_⟩ := Shell.pad w z.y z.len_y _ Ω.bank_top
  obtain ⟨y',hy,ey⟩ := recovery p recov f
  refine ⟨z.m,a,y',ha,hy,fun σ => ?_⟩
  let t := if σ 0 = 0 then entry q ∘ a else g.send ∘ f
  have et : (Gate.diag p).send ∘ t =
      order p (if σ 0 = 0 then fun _ => a else y') := by
    unfold t
    split
    · exact funext fun l => Gate.diag_send p (entry q (a l))
    · exact ey
  obtain ⟨k,b,hk,hb,hflag,hfix,hpair⟩ :=
    z.folio w rel σ (a := t) (by unfold t; split; exact sh; exact hf.send g)
  refine ⟨fun _ => k,b,funext hb,hflag,?_⟩
  have ek : fill p (fun _ => k) = (Gate.diag p).send ∘ k :=
    (funext fun l => Gate.diag_send p (k l)).symm
  rw [ek,← et]
  refine ⟨(Gate.diag p).same hk, fun n h l => ?_, hpair⟩
  exact (Gate.Moves.send
    (Gate.diag_moves p (E.fieldF.cls fun _ => n)) (k l)).trans
    (congrArg (Gate.diag p).send (hfix n h l))

theorem annual
    [Abel A] [Measured A] [TensorMeasured A] [x.w.Sound] [y.w.Sound]
    [Finite Λ] [Stock.StepLaw] [GenerationAPI] [BidAPI]
    (src : r.Source)
    (w : W.F.Scales 1) (rel : Releases W) (rel' : Releases y.w)
    (recov : r.Recoverable g)
    (print : Printers g (fun n => E.fieldF.cls fun _ => n) core q.scales Λ)
    (a : Gate x.w W) (ma : ∀ n, a.Moves n n)
    (mg : ∀ n, g.Moves n (E.fieldF.cls fun _ => n))
    (c : Chart E.Field x y) (b : Bridge q (a.seq g) c) :
    r.Offers c core := by
  obtain ⟨l,hl⟩ := BidAPI.loud src
  obtain ⟨x₀,hx⟩ := Shell.of_releases (q.releases rel') (entry q ∘ l)
  obtain ⟨Δ,D,hD,p,⟨z⟩⟩ := print x₀ (hx.one q.scales)
  have hp := from_printer w rel recov z hl hx
  exact yearEnd (p := p) (by rw [Gate.seq_assoc]; exact Polished.pre p hp a ma)
    (fun n => Gate.Moves.seq (ma n) (mg n)) b src

end Race
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
