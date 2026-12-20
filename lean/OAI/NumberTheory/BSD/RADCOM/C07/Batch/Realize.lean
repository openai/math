module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rounds
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation

/-!
# Finite realization transfer

Transporting finite-batch laws along integral isomorphisms gives laws on
trial cells admitted via finite realization (`Rounds.laws`).

-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet MeasureTheory

variable {T : Tower} {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]
open OAI.NumberTheory.HeckeWeil.AR

namespace Engine

variable {o : Engine T W P} {ready : VMark T .E W P → Prop}
  {L : Arena T W P} {D : Finset Draw}
  {c : Cell W.G} {Q : W.C.Ob} {w : ℝ} {n : ℕ} {d : ℕ → Draw} {f : W.C.Arr}

theorem Panel.read_le (h : o.Panel L D) (e : PosExpr Flag) :
    o.read L D e ≤ (o.ghost L D).full :=
  h.imp (e := .bot) (f := e) fun _ => False.elim

def ask (d : ℕ → Draw) (t : Trial) : Ask := ⟨d t.n, t.e, t.l⟩

def rename (d : ℕ → Draw) : Bit → Flag
  | .clock A => .clock A
  | .success t i s => .win (ask d t) i s

def bound : Bit → ℕ
  | .clock _ => 0
  | .success t .. => t.n

def depth (e : Expr) : ℕ := e.finite_vars.toFinset.sup bound

theorem lt_of_depth {e : Expr} (h : depth e < n) {i} (hi : i ∈ e.vars) : bound i < n :=
  lt_of_le_of_lt (Finset.le_sup (e.finite_vars.mem_toFinset.mpr hi)) h

lemma iso_map_kern {C : Sheet}
    {α : Type*} {A B : C.Ob} {f : C.Arr} {p q : α → C.Cut}
    {e : PosExpr α} (hf : f :ₒ A ⟶ B) (hi : f.Iso)
    (he : ∀ i ∈ e.vars, f.map (p i) = q i) :
    f.map (e.kern A.full ⊥ p) = e.kern B.full ⊥ q :=
  e.eval_rel (X := C.Cutᵒᵈ) (Y := C.Cutᵒᵈ) (fun x y => f.map x = y)
    (p := p) (p' := q)
    (f.map_bot)
    (by rw [Arr.map_full hf.src, hi.epi.im, hf.tgt])
    (by rintro _ _ _ _ rfl rfl; exact hi.mono.map_inf ..)
    (by rintro _ _ _ _ rfl rfl; exact f.map_sup ..)
    he

structure Show (o : Engine T W P) (readyFn : VMark T .E W P → Prop)
    (c : Cell W.G) (Q : W.C.Ob) (w : ℝ) (n : ℕ)
    (L : Arena T W P) (D : Finset Draw) (d : ℕ → Draw) (f : W.C.Arr) : Prop
    extends o.Stage readyFn c Q w n L D d f where
  host : c.host = W.η.ob Q
  active : Active L D readyFn
  timed : o.Timed L D
  panel : o.Panel L D
  moments : o.Moments L D

theorem Built.showcase (k : o.Built ready c Q w) (h : o.Rounds ready) (j : ℕ) :
    ∃ L D d f, o.Show ready c Q w (j+1) L D d f := by
  obtain ⟨L,D,d,f,s⟩ := k.realizes (j+1) (Nat.succ_pos _)
  have act : Active L D ready := ⟨s.ready, s.plays, d j, s.mem (Nat.lt_succ_self _)⟩
  exact ⟨L,D,d,f,s,k.host,act,h.timed act,h.panel act,h.moments act⟩

namespace Show
variable (s : o.Show ready c Q w n L D d f)
include s

theorem bundle : W.Bundle Q := s.timed.bundle.of_iso s.on s.iso

theorem gon : W.η.arr f :ₒ o.ghost L D ⟶ c.host := by
  rw [s.host]
  exact W.η.arr_on s.on

theorem giso : (W.η.arr f).Iso := W.η.iso_arr s.iso (by wt)

theorem gen {i} (hi : bound i < n) :
    (W.η.arr f).map (o.flag L D (rename d i)) = c.gen i := by
  cases i with
  | clock A => exact s.clk A
  | success t i r =>
    change t.n < n at hi
    rw [rename, flag, ask, ite_eq_left (s.mem hi)]
    exact s.wins hi i r

theorem kern {e} (he : depth e < n) :
    (W.η.arr f).map (o.read L D (e.map (rename d))) = c.kern e := by
  rw [read, PosExpr.kern_map]
  exact iso_map_kern s.gon s.giso fun _ hi => s.gen (lt_of_depth he hi)

theorem full : (W.η.arr f).map (o.ghost L D).full = c.host.full := by
  rw [Arr.map_full s.gon.src, s.giso.epi.im, s.gon.tgt]

theorem rk : c.host.rk = (o.ghost L D).rk := by
  rw [← s.gon.src, ← s.gon.tgt, s.giso.rk_eq]

theorem pos : 0 < c.ρ := s.mult.symm ▸ s.timed.pos

theorem rank : c.host.rk = c.ρ * c.box.mass := by
  rw [s.box, s.mult, s.rk]
  exact s.timed.rank

theorem pay {X} (hx : X ≤ (o.ghost L D).full) :
    c.mass ((W.η.arr f).map X) = o.mass L D X := by
  rw [Cell.mass, s.rk, s.mult, s.giso.mono.len_map (by rwa [s.gon.src])]
  rfl

theorem live {t : Trial} (ht : t.n < n) (legal : c.Legal t) :
    (ask d t).Live L.B D := by
  rw [Cell.Legal, s.widths ht, s.box] at legal
  exact ⟨s.mem ht, legal⟩

theorem one {A} (ha : A ≤ c.box) {t : Trial} (ht : t.n < n) (legal : c.Legal t) (i) :
    bipolar (fun r => c.mass (c.clk A ⊔ c.win t i r)) =
      ∫ x in rect A, (c.w t.n).A t.e t.l x := by
  rw [s.widths ht]
  refine Eq.trans ?_ (s.moments.one (s.live ht legal) (s.box ▸ ha) i)
  apply congrArg bipolar
  funext r
  rw [← s.clk A, ← s.wins ht i r, ← Arr.map_sup]
  exact s.pay (sup_le (s.panel.clock_bound _) (s.panel.wins_le (s.mem ht) ..))

theorem two {A} (ha : A ≤ c.box) {t u : Trial} (ht : t.n < n) (hu : u.n < n)
    (lt : c.Legal t) (lu : c.Legal u) (hne : t.n ≠ u.n) :
    (∀ i, bipolar (fun r => bipolar (fun q => c.mass (c.clk A ⊔ c.win t i r ⊔ c.win u i q))) =
        ∫ x in rect A, (c.w t.n).A t.e t.l x * (c.w u.n).A u.e u.l x) ∧
    (∑ i, (c.w t.n).signal (fun r =>
      (c.w u.n).signal (fun q => c.mass (c.clk A ⊔ c.win t i r ⊔ c.win u i q)))) =
        ∫ x in rect A, Trials.d t.e t.l x * Trials.d u.e u.l x := by
  have pay2 (i r q) : c.mass (c.clk A ⊔ c.win t i r ⊔ c.win u i q) =
      o.rate2 L D A (ask d t) (ask d u) i r q := by
    rw [← s.clk A, ← s.wins ht i r, ← s.wins hu i q, ← Arr.map_sup, ← Arr.map_sup]
    exact s.pay (sup_le (sup_le (s.panel.clock_bound _) (s.panel.wins_le (s.mem ht) ..))
      (s.panel.wins_le (s.mem hu) ..))
  simp only [s.widths ht, s.widths hu, pay2]
  exact s.moments.two (s.live ht lt) (s.live hu lu) (mt (s.inj ht hu) hne) (s.box ▸ ha)

theorem spec {p : Nat.Primes} {d' : ℝ} (hp : p ∈ P) (hd : 0 ≤ d') {e} (he : depth e < n) :
    let v := W.place p
    v.spec d' Q (c.kern e) =
      e.kern (v.red d' Q).full ⊥ (fun i => v.spec d' Q (c.gen i)) := by
  let v := W.place p
  have hu : (v.redArr d' f).Iso :=
    Arr.Iso.mul (f := (v.tape d').id) (by simp) s.iso
  have compat {X} (hx : X ≤ (o.ghost L D).full) :
      v.spec d' Q ((W.η.arr f).map X) =
        (v.redArr d' f).map (v.spec d' (o.host L D) X) :=
    ((W.extended p).dom ⟨s.timed.bundle, hx⟩).spec_map_of_mono hd s.bundle s.on hu.mono
  dsimp only
  rw [← s.kern he, compat (s.panel.read_le _), s.panel.spec hp hd, PosExpr.kern_map]
  exact iso_map_kern (v.redArr_on d' s.on) hu fun i hi => by
    rw [← s.gen (lt_of_depth he hi), compat (s.panel.flag_le _)]

end Show

theorem Rounds.spec (h : o.Rounds ready) (k : o.Built ready c Q w) : c.Spec P Q := by
  intro p d hp hd e
  obtain ⟨_,_,_,_,s⟩ := k.showcase h (depth e)
  exact s.spec hp hd (Nat.lt_succ_self _)

theorem Rounds.good (h : o.Rounds ready) (k : o.Built ready c Q w) : c.Good := by
  have basic : 0 < c.ρ ∧ c.host.rk = c.ρ * c.box.mass := by
    obtain ⟨_,_,_,_,s⟩ := k.showcase h 0
    exact ⟨s.pos, s.rank⟩
  refine ⟨basic.1, k.repeat_width, basic.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_,_,_,_,s⟩ := k.showcase h (bound i)
    rw [← s.gen (Nat.lt_succ_self _), ← s.full]
    exact Arr.map_mono _ (s.panel.flag_le _)
  · intro e f hef
    obtain ⟨_,_,_,_,s⟩ := k.showcase h (max (depth e) (depth f))
    rw [← s.kern (Nat.lt_succ_of_le (le_max_left ..)),
      ← s.kern (Nat.lt_succ_of_le (le_max_right ..))]
    exact Arr.map_mono _ (s.panel.imp fun p v =>
      PosExpr.interpret_map .. |>.mpr (hef _ ((PosExpr.interpret_map ..).mp v)))
  · intro b hb
    obtain ⟨_,_,_,_,s⟩ := k.showcase h 0
    rw [← s.clk b, s.pay (s.panel.clock_bound _)]
    exact s.timed.clock_mass (s.box ▸ hb)
  · intro a b hab hb
    obtain ⟨_,_,_,_,s⟩ := k.showcase h 0
    rw [← s.clk a, ← s.clk b]
    exact Arr.map_mono _ (s.timed.clock_le hab (s.box ▸ hb))

  · intro a b ha hb hab
    obtain ⟨_,_,_,_,s⟩ := k.showcase h 0
    rw [← s.clk a, ← s.clk b, ← Arr.map_sup,
        s.timed.clock_disj (s.box ▸ ha) (s.box ▸ hb) hab]
    exact s.full
  · intro A ha t ht i
    obtain ⟨_,_,_,_,s⟩ := k.showcase h t.n
    exact s.one ha (Nat.lt_succ_self _) ht i
  · intro A ha t u ht hu ne i
    obtain ⟨_,_,_,_,s⟩ := k.showcase h (max t.n u.n)
    exact (s.two ha (by omega) (by omega) ht hu ne).1 i
  · intro A ha t u ht hu ne
    obtain ⟨_,_,_,_,s⟩ := k.showcase h (max t.n u.n)
    exact (s.two ha (by omega) (by omega) ht hu ne).2

/-- Finite batch laws imply the realization principle and cost bound. -/
public theorem Rounds.laws (h : o.Rounds ready) (x : o.Extern) (y : o.Natural ready) :
    o.Laws ready where
  toExtern := x
  toNatural := y
  good := h.good
  spec := h.spec
  cheap M hm ℓ hp hu := by
    obtain ⟨K, hk⟩ := h.price M hm ℓ hp hu
    refine ⟨K, ?_⟩
    intro G F B c he hB hc hρ k j hz
    obtain ⟨L,D,d,f,s⟩ := k.showcase h j
    have hb : B = L.B := hc.symm.trans s.box
    subst hb
    rw [s.widths (Nat.lt_succ_self _)] at hz
    obtain ⟨e, hi, cheap⟩ := hk s.active he hB s.width.symm _ (s.mem (Nat.lt_succ_self _)) hz
    refine ⟨e,hi,fun i r => ?_⟩
    obtain ⟨hr, hcost⟩ := cheap i r
    rw [← s.wins (Nat.lt_succ_self _), F.cutCost_of_reg (hr.map s.bundle s.on),
      ← W.d_iso s.on s.iso, hr.deg_map_of_iso s.on s.iso, ← hρ, s.mult]
    exact_mod_cast (div_le_iff₀' s.timed.pos).mpr hcost

end Engine
end OAI.NumberTheory.BSD.RADCOM.Trials
