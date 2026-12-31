module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games.Node

/-!
# Assembling laser games (implementation)

We first play dual strategies against one another. Interior scripts give
full slot families of messages (we can even populate the non-live slots;
only the live slots matter for strategy correctness). Then we play on a
log-grid at a common finite degree. A uniformization makes the degree
computable internally, so except in pin mode the joint increment can
be constructed explicitly by an ordinary function.

From this procedure we obtain finite iteration steps with strictly
shrinking domains. We get synchronized families using gain grids of
increasing degrees, interpolating after each step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Filter Ultra Stab Stab.Laser
open Stab.Laser.GlobalK hiding Slot Receipt Exchange Delivery Mediates
open Stab.Laser.Polar.Reef

variable {I R X : Type}

/-! ## Playing dual strategies -/

section

variable {H : Harbor} {T : ℝ} {n : ℕ} {S S' : Hy View}

theorem SendF.change {f : Hy MeanFn} (h : SendF H T S f) (e : Ev (S = S')) :
    SendF H T S' f := by
  refine ⟨h.regular, ?_⟩
  filter_upwards [e, h.edge] with _ e h
  exact e ▸ h

theorem PhaseAt.change {s} {g : Hy MeanFn} {ψ : Hy PhaseFn}
    (h : PhaseAt H T S s g ψ) (e : Ev (S = S')) :
    PhaseAt H T S' s g ψ := by
  refine ⟨h.regular, ?_⟩
  filter_upwards [e, h.eqn] with _ e h
  exact e ▸ h

theorem WaveDriven.change {s} {B : Hy WaveFn}
    (h : WaveDriven H T n S s B) (e : Ev (S = S')) :
    WaveDriven H T n S' s B := by
  refine ⟨h.reg, ?_⟩
  filter_upwards [e, h.eqn] with _ e h
  exact e ▸ h

theorem IActs.change {m} {W : Hy WaveFn} {special ρ}
    {i : Hy (IScript R)} {win : IWin R}
    (h : IActs H T n m W special ρ S i win) (e : Ev (S = S')) :
    IActs H T n m W special ρ S' i win := by
  have e' : Ev (S' = S) := e.mono (fun h => h.symm)
  cases m with
  | free =>
    refine ⟨h.1.change e, fun g hg => ?_⟩
    obtain ⟨a, b, c⟩ := h.2 g hg
    exact ⟨a.change e, b.change e, c⟩
  | pin =>
    refine ⟨h.1.change e, h.2.1.change e, h.2.2.1, fun d hd hd' => ?_⟩
    obtain ⟨a, b⟩ := h.2.2.2 d hd (hd'.change e')
    exact ⟨a.change e, b⟩
  | drive =>
    intro B hB
    obtain ⟨a, b⟩ := h B (hB.change e')
    exact ⟨a.change e, b⟩
  | _ => exact h

end

/-- A joint increment, in cellwise format. -/
abbrev Joint (I R X : Type) :=
  Multi I (ℝ → R) × (ℝ → Bool → X)

section

variable [Zero R] [Zero X]

/-- Execute dual strategies (except pin). -/
def play (ii : Multi I (IScript R)) (e : EScript I X) : Mode → Joint I R X
  | .free =>
    let f s := (ii s).f
    let g := e.freeG f
    (fun s => (ii s).free (g s),
      e.free f (fun s => (ii s).freeBack (g s)) (fun s => (ii s).freeOut (g s)))
  | .pin => 0
  | .drive =>
    (fun s => (ii s).drive (e.driveBack s), e.drive (fun s => (ii s).driveOut (e.driveBack s)))
  | .serve => (fun s => (ii s).serve, e.serve (fun s => (ii s).serveOut))
  | .idle => (fun s => (ii s).idle, e.idle)

theorem duel {v : Venue I} {T n m} {W : Hy (I → WaveFn)}
    {special} {ρ : HSlot I → Receipt} {χ}
    {S : HSlot I → Hy View}
    {ii : Hy (Multi I (IScript R))} {e : Hy (EScript I X)}
    {wi : (q : HSlot I) → v.Live q → IWin R} {we : EWin I X}
    (t : Range v.L T) (med : m = .pin → Mediates v special ρ χ)
    (hi : ∀ q, ∀ h : v.Live q, IActs (v.harbor q.idx) T n m (W q.idx)
      special (ρ q) (S q) (ii q.val) (wi q h))
    (he : EActs v T n m W special χ S e we) :
    ∃ (p : Hy (Joint I R X)) (u : HSlot I → Hist View),
      we p.2 u ∧ (∀ q, ∀ h : v.Live q, wi q h (p.1 q.val) (u q)) ∧
      (m ≠ .pin → ∀ [UIdx], p = play ii e m) := by
  let f : Hy (Multi I MeanFn) := fun s => (ii s).f
  cases m with
  | free =>
    obtain ⟨hg, out⟩ := he f (fun q h => (hi q h).1)
    have hψ q h := (hi q h).2 _ (hg q h)
    have done := out
      (fun s => (ii s).freeBack (e.freeG f s))
      (fun s => (ii s).freeOut (e.freeG f s))
      (fun q h => (hψ q h).1) (fun q h => (hψ q h).2.1)
    exact ⟨play ii e .free, _, done, fun q h => (hψ q h).2.2, fun _ _ => rfl⟩
  | pin =>
    have data := he f (fun q h => (hi q h).1)
      (fun s q h => ((hi q h).2.2.1 s).mono (fun h => h.1))
    obtain ⟨d, ⟨back, out⟩, hd⟩ := med rfl T t f (fun s => (ii s).ψp) _
      (fun q h => (hi q h).1.regular)
      (fun q h => (hi q h).2.1.regular)
      (fun s q h => (hi q h).2.2.1 s) data
    have ho q h := (hi q h).2.2.2 _ (hd q h) (back q h)
    obtain ⟨Δ, done⟩ := out (fun s => (ii s).pinOut (d s)) (fun s => (ii s).emits (d s))
      (fun q h => (ho q h).1) (fun q h => (ho q h).2.1)
    exact ⟨(fun s => (ii s).pin (d s), Δ), _, done, fun q h => (ho q h).2.2, fun h => (h rfl).elim⟩
  | drive =>
    have ho q h := hi q h _ (he.1 q h)
    have done := he.2 (fun s => (ii s).driveOut (e.driveBack s)) (fun q h => (ho q h).1)
    exact ⟨play ii e .drive, _, done, fun q h => (ho q h).2, fun _ _ => rfl⟩
  | serve =>
    have done := he (fun s => (ii s).serveOut) (fun q h => (hi q h).1)
    exact ⟨play ii e .serve, _, done, fun q h => (hi q h).2, fun _ _ => rfl⟩
  | idle => exact ⟨play ii e .idle, (fun _ => 0), he, hi, fun _ _ => rfl⟩

end

/-! ## Playing plans at a common log degree -/

open Classical in
def least (p : ℕ → Prop) : ℕ :=
  if h : ∃ d, p d then Nat.find h else 0

theorem least_ev {p : Hy (ℕ → Prop)} {d : ℕ} (h : Ev (p d)) :
    ∃ k : ℕ, Ev (least p = k ∧ p k) := by
  classical
  have ex : ∃ k, Ev (p k) := ⟨_, h⟩
  let k := Nat.find ex
  have hk : Ev (p k) := Nat.find_spec ex
  have no : Ev (∀ j : Fin k, ¬p j.val) :=
    eventually_all.mpr fun j => ev_not.mpr (Nat.find_min ex j.isLt)
  refine ⟨k, ?_⟩
  filter_upwards [hk, no] with _ hk no
  have e : ∃ j, p j := ⟨_, hk⟩
  rw [least, dite_eq_left e]
  exact ⟨le_antisymm (Nat.find_min' e hk)
    (not_lt.mp fun lt => no ⟨_, lt⟩ (Nat.find_spec e)), hk⟩

def Covers (uses : I → Prop) (ii : Multi I (IPlan R)) (e : EPlan I X) (d : ℕ) : Prop :=
  e.deg ≤ d ∧ ∀ s, uses s.1 → (ii s).deg ≤ d

theorem covers_ev {v : Venue I} {ii : Hy (Multi I (IPlan R))} {e : Hy (EPlan I X)}
    (hi : ∀ q, v.Live q → ∃ d : ℕ, Ev ((ii q.val).deg = d))
    (he : ∃ d : ℕ, Ev (e.deg = d)) :
    ∃ d : ℕ, Ev (least (Covers v.board.uses ii e) = d ∧ Covers v.board.uses ii e d) := by
  have hi' (s : Hy (Slot I)) : ∃ d : ℕ, Ev (v.board.uses s.1 → (ii s).deg ≤ d) := by
    obtain ⟨q, hq⟩ := HSlot.surj s
    by_cases l : Ev (v.board.uses s.1)
    · have : v.Live q := by
        filter_upwards [hq, l] with _ h l using show v.board.uses q.val.1 from h ▸ l
      obtain ⟨d, hd⟩ := hi q this
      refine ⟨d, ?_⟩
      filter_upwards [hq, hd] with _ h e _
      rw [h, e]
    · exact ⟨0, ev_imp.mpr (fun h => (l h).elim)⟩
  obtain ⟨d, hd⟩ := uniformize
    (fun k (s : Slot I) => v.board.uses s.1 → (ii s).deg ≤ k)
    (Ev.of_forall fun _ _ _ le h a => le_trans (h a) le) hi'
  obtain ⟨d', hd'⟩ := he
  refine least_ev (d := max d d') ?_
  filter_upwards [hd, hd'] with _ h e
  exact ⟨e.le.trans (le_max_right ..), fun s a => (h s a).trans (le_max_left ..)⟩

variable [AddCommGroup R] [Module ℝ R] [AddCommGroup X] [Module ℝ X]

def blend {d : ℕ} (p : Fin (d+1) → Joint I R X) : Joint I R X :=
  (fun s => logmix (fun j => (p j).1 s), logmix fun j => (p j).2)

def negotiate (uses : I → Prop) (ii : Multi I (IPlan R)) (e : EPlan I X) (m : Mode) :
    Joint I R X :=
  blend (d := least (Covers uses ii e)) fun j =>
    play (fun s => (ii s).run j.val) (e.run j.val) m

/-- Repackage as a history for the team. -/
def attach (p : Joint I R X) : ℝ → Bool → Team I R X :=
  fun b c => (fun i => p.1 (i, c) b, p.2 b c)

theorem session {N : Node I R X} {T k n s}
    {force : Hy (Multi I MeanFn)} {W : Hy (I → WaveFn)}
    {special} {ρ : HSlot I → Receipt} {χ}
    {ii : Hy (Multi I (IPlan R))} {e : Hy (EPlan I X)}
    {bg : Hist (Team I R X)} {x : Hist (Bool → Team I R X)}
    {Iok : HSlot I → Hist R → Prop} {Eok : Hist (Bool → X) → Prop}
    (t : Range N.v.L T)
    (core : ∀ i, N.v.Used i → (N.v.harbor i).Core)
    (mb : ∀ i, N.v.Used i → N.Match T i bg)
    (mx : ∀ q, N.v.Live q → N.Match T q.idx (fun b => x b q.bit))
    (med : mode k n s = .pin → Mediates N.v special ρ χ)
    (hi : ∀ q, N.v.Live q →
      IPlays (N.v.harbor q.idx) (N.iView q.idx) T k n s (force q.val) (W q.idx) special
        (ρ q) (fun b => (bg b).1 q.idx) (fun b => (x b q.bit).1 q.idx) (ii q.val) (Iok q))
    (he : EPlays N.v N.eView T k n s force W special χ
      (fun b => (bg b).2) (fun b c => (x b c).2) e Eok) :
    ∃ p : Hy (Joint I R X),
      Eok p.2 ∧ (∀ q, N.v.Live q → Iok q (p.1 q.val)) ∧
      (∀ q, N.v.Live q → N.Match T q.idx (fun b => attach p b q.bit)) ∧
      (mode k n s ≠ .pin → @p = (fun [UIdx] => negotiate N.v.board.uses ii e (mode k n s))) := by
  obtain ⟨d, hd⟩ := covers_ev (v := N.v) (ii := ii) (fun q l => (hi q l).1) he.1
  -- Run each dialogue.
  choose wi ai oi using fun q l => (hi q l).2
  obtain ⟨we, ae, oe⟩ := he.2
  have step (ℓ : ℝ) := duel (wi := fun q l => wi q l ℓ)
    (ii := fun s => (ii s).run ℓ)
    t med (fun q l => (ai q l ℓ).change
      (radar_congr (core _ l) t (mb _ l) (mx q l) k (force q.val) n ℓ)) (ae ℓ)
  choose δ u ew iw deterministic using fun j : Fin (d+1) => step j.val
  -- Use the internal algorithm if possible; it agrees with interpolation.
  let p : Hy (Joint I R X) := if mode k n s = .pin then blend (fun j => δ j)
    else negotiate N.v.board.uses ii e (mode k n s)
  have hp : Ev (p = blend (fun j => δ j)) := by
    filter_upwards [hd] with _ h
    dsimp only [p]
    split
    · rfl
    · rename_i hne
      rw [negotiate, h.1]
      exact congrArg blend (funext fun j => (deterministic j hne).symm)
  -- Interpolation guarantees all the goals.
  obtain ⟨E, S⟩ := oe d (hd.mono fun h => h.2.1)
    (fun j => (δ j).2) u ew p.2 (hp.mono fun h => congrArg Prod.snd h)
  have est q (l : N.v.Live q) : Ev ((ii q.val).deg ≤ d) := by
    filter_upwards [hd, l] with _ h l using h.2.2 _ l
  have both q l := oi q l d (est q l)
    (fun j => (δ j).1 q.val) (fun j => u j q) (fun j => iw j q l)
    (p.1 q.val) (hp.mono fun h => congrArg (fun p => p.1 q.val) h)
  exact ⟨p, E, fun q l => (both q l).1,
    fun q l => (both q l).2.trans (S q l).symm,
    fun hne => funext fun _ => ite_eq_right hne⟩

/-! ## Slate law for the assembled team -/

theorem Seen.interpolate {H : Harbor} {T} {g : Grid Gain}
    {x y : HistFam Gain View} (rx : Ev (g.Reps x)) (ry : Ev (g.Reps y))
    (h : ∀ j, Seen H T (x (g.node j)) (y (g.node j)))
    (p : Hy Gain) : Seen H T (x p) (y p) := by
  have e : Ev (∀ j b, SmallB H.ω.a b → Face H.q T (x (g.node j) b) (y (g.node j) b)) :=
    eventually_all.mpr h
  filter_upwards [e, rx, ry] with _ e rx ry b hb
  rw [← rx p, ← ry p, Grid.mix_apply, Grid.mix_apply]
  exact Face.sum fun j _ => (e j b hb).smul _

variable {N : Node I R X} {seed : Hy Gain → Hy (I → WaveFn)}
  {ii : Hy (I → IBuilder R)} {e : Hy (EBuilder I X)}

namespace Node

section

variable {T U : ℝ} {i : Hy I} {x y : Hist (Team I R X)}

theorem Match.restrict (h : N.Match T i x) (le : U ≤ T) :
    N.Match U i x := Seen.restrict h le

theorem match_zero : N.Match T i 0 :=
  Seen.of_ev (Ev.of_forall fun _ => (map_zero _).trans (map_zero _).symm)

theorem Match.add (h : N.Match T i x) (k : N.Match T i y) :
    N.Match T i (x+y) := by
  refine Seen.trans ?_ ((Seen.add h k).trans ?_)
  · exact Seen.of_ev (Ev.of_forall fun _ => map_add ..)
  · exact Seen.of_ev (Ev.of_forall fun _ => (map_add ..).symm)

end

theorem Built.law (n : N.Built seed ii e) : N.slate.Law N.v.L := by
  have li i u := (n.inside i u).law
  have le := n.outside.law
  constructor <;> dsimp only [slate]
  · exact fun h a => ⟨fun i u => (li i u).origin h a, le.origin h a, fun _ _ => match_zero⟩
  · exact fun h a b x => ⟨fun i u => (li i u).restrict h a b (x.inside i u),
      le.restrict h a b x.outside, fun i u => (x.agrees i u).restrict h.lt.le⟩
  · exact fun h a => ⟨fun i u => (li i u).zero h a, le.zero h a⟩
  · exact fun h a x y => ⟨fun i u => (li i u).add h a (x.inside i u) (y.inside i u),
      le.add h a x.outside y.outside⟩
  · exact fun h a x => ⟨fun i u => (li i u).shrink h a (x.inside i u), le.shrink h a x.outside⟩
  · intro T k g G x y t pos nxt rx zx gx ry gy sh p hp
    have xi (i : Hy I) : Ev (g.Reps (fun p b => (x p b).1 i)) :=
      rx.mono fun h => .pi fun b => ((h.apply b).map (LinearMap.fst ..)).apply i
    have yi (i : Hy I) : Ev (G.Reps (fun p b => (y p b).1 i)) :=
      ry.mono fun h => .pi fun b => ((h.apply b).map (LinearMap.fst ..)).apply i
    have xe : Ev (g.Reps (fun p b => (x p b).2)) :=
      rx.mono fun h => .pi fun b => (h.apply b).map (LinearMap.snd ..)
    have ye : Ev (G.Reps (fun p b => (y p b).2)) :=
      ry.mono fun h => .pi fun b => (h.apply b).map (LinearMap.snd ..)
    have inside i u := (li i u).mix t pos nxt (xi i)
      (fun h => (zx h).mono fun e => by rw [e]; rfl)
      (fun h p a => (gx h p a).inside i u) (yi i)
      (fun j => (gy j).inside i u) (fun j => (sh j).inside i u) p hp
    obtain ⟨go, so⟩ := le.mix t pos nxt xe
      (fun h => (zx h).mono fun e => by rw [e]; rfl)
      (fun h p a => (gx h p a).outside) ye
      (fun j => (gy j).outside) (fun j => (sh j).outside) p hp
    refine ⟨⟨fun i u => (inside i u).1, go, fun i u => ?_⟩, fun i u => (inside i u).2, so⟩
    exact Seen.interpolate (g := G)
      (x := fun p b => N.iView i ((y p b).1 i))
      (y := fun p b => N.eView i (y p b).2)
      ((yi i).mono fun h => .pi fun b => (h.apply b).map _)
      (ye.mono fun h => .pi fun b => (h.apply b).map _)
      (fun j => (gy j).agrees i u) p

end Node

/-! ## Obtaining linear responses -/

theorem mode_pin {k n s} (h : mode k n s = .pin) :
    Even n ∧ k = .pin := by
  cases s <;> simp only [mode] at h <;> split_ifs at h
  exact ⟨by assumption, by assumption⟩

namespace Brief.Access

variable {B : Brief I R X} {d : Hy Gain}
  (a : B.Access N d) (h : N.Built seed ii e)
  {T U : ℝ} {m n : ℕ} {bg : Hist (Team I R X)}

include a

theorem start (t : Range N.v.L T) (m5 : 5 ≤ m)
    (g : N.Good T m .a d bg) :
    B.Good N T 4 .a bg 0 :=
  ⟨fun q l => (a.inside q l).initial t m5 (g.inside _ (a.subset _ l)),
   a.outside.initial t m5 g.outside,
   fun _ _ => Node.match_zero⟩

include h

theorem step {s} {x : Hist (Bool → Team I R X)}
    (tu : Tighten N.v.L T U) (n4 : 4 ≤ n) (nm : n+1 ≤ m)
    (g : N.Good T m .a d bg) (gx : B.Good N T n s bg x)
    (init : n = 4 → s = .a → ∀ [UIdx], x = 0) :
    ∃ y : Hist (Bool → Team I R X), B.Good N U (s.nextRow n) s.next bg y := by
  let ip : Hy (Multi I (IPlan R)) := fun q => a.ii q T U n s
    (fun b => (bg b).1 q.1) (fun b => (x b q.2).1 q.1)
  let ok (q : HSlot I) (δ : Hist R) :=
    (B.interior q).Good U (s.nextRow n) s.next
      (fun b => (bg b).1 q.idx) (fun b => (x b q.bit).1 q.idx + δ b)
  have outside := a.outside.plays (n := n) (s := s) tu n4 nm g.outside gx.outside
    (fun hn hs => by intro; rw [init hn hs]; rfl)
  obtain ⟨p, eok, iok, matched, _⟩ := session
    (N := {N with v := B.venue N}) (bg := bg) (x := x)
    (ρ := a.receipt) (ii := ip) (Iok := ok)
    tu.small (fun i l => h.core i (a.subset i l))
    (fun i l => (g.agrees i (a.subset i l)).restrict tu.lt.le)
    (fun q l => (gx.agrees q l).restrict tu.lt.le)
    (fun pin => a.mediates n n4 (mode_pin pin).1 (mode_pin pin).2)
    (fun q l => (a.inside q l).plays tu n4 nm (g.inside _ (a.subset _ l)) (gx.inside q l)
      (fun hn hs => by intro; rw [init hn hs]; rfl)) outside
  exact ⟨x + attach p, iok, eok, fun q l =>
    ((gx.agrees q l).restrict tu.lt.le).add (matched q l)⟩

theorem steps (tu : Tighten N.v.L T U)
    (n4 : 4 ≤ n) (nm : n+1 ≤ m) (g : N.Good T m .a d bg) :
    ∃ x : Hist (Bool → Team I R X), B.Good N U n .a bg x ∧
      (n = 4 → ∀ [UIdx], x = 0) := by
  have atSize {V} (tv : Tighten N.v.L T V) : N.Good V m .a d bg :=
    h.law.restrict tv (by omega) a.limited g
  induction n, n4 using Nat.le_induction generalizing U with
  | base => exact ⟨0, a.start tu.small nm (atSize tu), fun _ _ => rfl⟩
  | succ n n4 ih =>
    have nm' : n+1 ≤ m := by omega
    obtain ⟨x, gx, z⟩ := ih tu.left.left nm'
    obtain ⟨y, gy⟩ := a.step h tu.left.right n4 nm' (atSize tu.left.left) gx
      (fun hn _ => z hn)
    obtain ⟨v, gv⟩ := a.step h tu.right.left n4 nm' (atSize tu.left) gy
      (fun _ hs => by cases hs)
    obtain ⟨w, gw⟩ := a.step h tu.right.right n4 nm' (atSize (tu.left.trans tu.right.left)) gv
      (fun _ hs => by cases hs)
    exact ⟨w, gw, fun e => ((show n.succ ≠ 4 by omega) e).elim⟩

theorem respond : (B.trial N).Achievable N.v.L N.slate d := by
  intro n T U bg n4 tu g
  obtain ⟨x, gx, _⟩ := a.steps h tu n4 le_rfl g
  exact ⟨x, gx⟩

end Brief.Access

/-! ## Advancing the nonlinear state -/

/-- Function for advancing histories one row. -/
abbrev Advance (R : Type) :=
  ℝ → ℝ → ℕ → Gain → (ℝ → R) → ℝ → R

def Advances (L : ℝ) (S : Slate R) (f : Hy (Advance R)) : Prop :=
  ∀ {T U n} {d : Hy Gain} {x : Hist R},
    Tighten L T U → 1 ≤ n → Limited d →
    (n = 1 → ∀ [UIdx], x = 0) →
    (2 ≤ n → S.Good T n .a d x) →
    S.Good U (n+1) .a d (f T U n d x) ∧ S.Shift U n (f T U n d x - x)

theorem Slate.Law.trans {L T U : ℝ} {n : ℕ} {x y z : Hist R} {S : Slate R}
    (l : S.Law L) (tu : Tighten L T U) (hn : 1 ≤ n)
    (h : S.Shift T n (y-x)) (k : S.Shift U n (z-y)) :
    S.Shift U n (z-x) := by
  have e : (fun [UIdx] => z-y+(y-x)) = (fun [UIdx] => z-x) :=
    funext fun _ => sub_add_sub_cancel ..
  exact e ▸ l.add tu.small hn k (l.shrink tu hn h)

section

variable (uses : I → Prop) (bi : I → IBuilder R) (be : EBuilder I X)

def kick (T : ℝ) (d : Gain) (b : ℝ) : Team I R X :=
  (fun i => (bi i).kick T d b, be.kick T d b)

def move (T U : ℝ) (n : ℕ) (s : Stage) (d : Gain) (x : ℝ → Team I R X) :
    ℝ → Team I R X :=
  let p := negotiate uses
    (fun q => (bi q.1).plan T U n s d (fun b => (x b).1 q.1))
    (be.plan T U n s d (fun b => (x b).2))
    (mode .nonlinear n s)
  x + fun b => attach p b false

def row : Advance (Team I R X) :=
  fun T U n d x =>
    if n = 1 then kick bi be U d else
    let F := move uses bi be
    let V := (T+U)/2
    let W := (V+U)/2
    F W U n .c d (F V W n .b d (F T V n .a d x))

end

namespace Node.Built

variable (h : N.Built seed ii e) {T U : ℝ} {d : Hy Gain} {n : ℕ} {s : Stage}
include h

theorem kick_ok (t : Range N.v.L T) (hd : Limited d) :
    N.Good T 2 .a d (kick ii e T d) ∧ N.Shift T 1 (kick ii e T d) := by
  have ki i l := (h.inside i l).kick t hd
  obtain ⟨g, k, se⟩ := h.outside.kick t hd
  exact ⟨⟨fun i l => (ki i l).1, g, fun i l => (ki i l).2.2.trans (se i l).symm⟩,
    fun i l => (ki i l).2.1, k⟩

theorem move_ok {x : Hist (Team I R X)}
    (tu : Tighten N.v.L T U) (hn : 2 ≤ n) (hd : Limited d)
    (gx : N.Good T n s d x) :
    let y : Hist (Team I R X) := move N.v.board.uses ii e T U n s d x
    N.Good U (s.nextRow n) s.next d y ∧ N.Shift U n (y-x) := by
  classical
  have np : mode .nonlinear n s ≠ .pin := fun pin => by cases (mode_pin pin).2
  choose ρ inside using fun i l => (h.inside i l).plays tu hn hd (gx.inside i l)
  obtain ⟨χ, outside⟩ := h.outside.plays tu hn hd gx.outside
  let recp (q : HSlot I) : Receipt :=
    if l : N.v.Used q.idx then ρ q.idx l else fun _ _ _ _ => True
  let ok (q : HSlot I) (δ : Hist R) :=
    (N.interior q.idx).Good U (s.nextRow n) s.next d (fun b => (x b).1 q.idx + δ b) ∧
    (N.interior q.idx).Shift U n δ
  obtain ⟨p, eok, iok, matched, det⟩ := session
    (N := N) (bg := 0) (x := fun b _ => x b) (ρ := recp) (Iok := ok)
    (ii := fun q => (ii q.1).plan T U n s d (fun b => (x b).1 q.1))
    tu.small h.core (fun _ _ => match_zero)
    (fun q l => (gx.agrees _ l).restrict tu.lt.le)
    (fun hp => (np hp).elim)
    (fun q l => by dsimp only [recp]; rw [dite_eq_left (show N.v.Used _ from l)]; exact inside _ l)
    outside
  intro y
  let δ : Hist (Team I R X) := fun b => attach p b false
  have ey : @y = (fun [UIdx] => x + δ) := by dsimp only [δ]; rw [det np]; rfl
  rw [ey]
  simp only [add_sub_cancel_left]
  exact ⟨⟨fun i l => (iok ⟨i, false⟩ l).1, eok.1,
      fun i l => ((gx.agrees i l).restrict tu.lt.le).add (matched ⟨i, false⟩ l)⟩,
    fun i l => (iok ⟨i, false⟩ l).2, eok.2⟩

theorem advances : Advances N.v.L N.slate (row N.v.board.uses ii e) := by
  intro T U n d x tu pos hd zx gx
  by_cases hn : n = 1
  · subst n
    simp only [row, ↓reduceIte, @zx rfl, sub_zero]
    exact h.kick_ok tu.small hd
  · simp only [row, hn, ↓reduceIte]
    have h2 : 2 ≤ n := by omega
    obtain ⟨ga, sa⟩ := h.move_ok tu.left h2 hd (gx h2)
    obtain ⟨gb, sb⟩ := h.move_ok tu.right.left h2 hd ga
    obtain ⟨gc, sc⟩ := h.move_ok tu.right.right h2 hd gb
    exact ⟨gc, h.law.trans tu.right.right pos (h.law.trans tu.right.left pos sa sb) sc⟩

end Node.Built

/-! ## Iteration on shrinking domains -/

def tick (T U : ℝ) : ℕ → ℝ
  | 0 => (T+U)/2
  | n+1 => (tick T U n + U)/2

namespace Tighten

variable {L T U : ℝ}

theorem later (h : Tighten L T U) (n) : Tighten L (tick T U n) U := by
  induction n with
  | zero => exact h.right
  | succ _ ih => exact ih.right

theorem tick_next (h : Tighten L T U) (n) :
    Tighten L (tick T U n) (tick T U (n+1)) :=
  (h.later n).left

theorem earlier (h : Tighten L T U) (n) : Tighten L T (tick T U n) := by
  induction n with
  | zero => exact h.left
  | succ _ ih => exact ih.trans (h.tick_next _)

end Tighten

def path (f : Advance R) (T U : ℝ) : ℕ → Gain → ℝ → R
  | 0 => 0
  | n+1 => if n = 0 then 0 else
      fun d => f (tick T U n) (tick T U (n+1)) n d (path f T U n d)

namespace Advances

variable {L T U : ℝ} {S : Slate R} {f : Hy (Advance R)}
  (l : S.Law L) (a : Advances L S f)
include l a

theorem track (tu : Tighten L T U) {d : Hy Gain} (hd : Limited d) :
    S.Track U d (fun n => path f T U n d) := by
  let x (n : ℕ) : Hist R := path f T U n d
  have one : ∀ [UIdx], x 1 = 0 := by intro; simp only [x, path, ↓reduceIte]; rfl
  have both n (hn : 1 ≤ n) :
      S.Good (tick T U (n+1)) (n+1) .a d (x (n+1)) ∧
      S.Shift (tick T U (n+1)) n (x (n+1) - x n) := by
    induction n with
    | zero => omega
    | succ k ih =>
      have recur : (@x (k+1+1)) = (fun [UIdx] =>
          f (tick T U (k+1)) (tick T U (k+1+1)) (k+1) d (x (k+1))) :=
        funext fun _ => by dsimp only [x]; rw [path, ite_eq_right (Nat.succ_ne_zero _)]
      rw [recur]
      exact a (tu.tick_next _) hn hd
        (fun h => by rw [h]; exact one) (fun hk => (ih (by omega)).1)
  refine ⟨one, ?_, fun n hn => l.shrink (tu.later _) hn (both n hn).2⟩
  rintro (_|n) hn
  · omega
  · exact l.restrict (tu.later _) hn hd (both n (by omega)).1

/-- Invariant for the synchronized family after a row step. -/
structure Net (S : Slate R) (tips : Bool → ℕ → Hist R)
    (T : ℝ) (n : ℕ) (x : HistFam Gain R) : Prop where
  reps : ∃ g : Grid Gain, Ev (g.Reps fun p => x (frame p))
  one : n = 1 → ∀ [UIdx], x = 0
  good : 2 ≤ n → ∀ d : Hy Gain, Limited d → S.Good T n .a d (x d)
  tip (b) : ∀ [UIdx], x (Gain.tip b) = tips b n
  origin : ∀ [UIdx], x 0 = 0

variable {tips : Bool → ℕ → Hist R}

theorem extend {n : ℕ} {x : HistFam Gain R}
    (tu : Tighten L T U) (hn : 1 ≤ n)
    (ht : ∀ b, S.Track U (Gain.tip b) (tips b))
    (hx : Net S tips T n x) :
    ∃ y : HistFam Gain R, Net S tips U (n+1) y ∧
      ∀ d : Hy Gain, Limited d → S.Shift U n (y d - x d) := by
  have np : 2 ≤ n+1 := by omega
  -- Advance the row at any standard gain, optionally with prescription.
  have point (d : Gain) :
      ∃ v : Hist R,
        S.Good U (n+1) .a d v ∧ S.Shift U n (v - x d) ∧
        (∀ b, d = Gain.tip b → ∀ [UIdx], v = tips b (n+1)) ∧
        (d = 0 → ∀ [UIdx], v = 0) := by
    by_cases tip : ∃ b, d = Gain.tip b
    · obtain ⟨b, rfl⟩ := tip
      refine ⟨tips b (n+1), (ht b).good _ np, ?_, ?_, fun e => (Gain.tip_ne_zero b e).elim⟩
      · simp only [@hx.tip b]
        exact (ht b).shift n hn
      · intro c e
        rw [Gain.tip_injective e]
        intro; rfl
    have notip (b : Bool) (e : d = Gain.tip b) : False := tip ⟨b, e⟩
    by_cases z : d = 0
    · subst d
      refine ⟨0, l.origin tu.small np, ?_, fun b e => (notip b e).elim, fun _ _ => rfl⟩
      simp only [@hx.origin, sub_zero]
      exact l.zero tu.small hn
    obtain ⟨g, s⟩ := a (x := x d) tu hn (limited_const d)
      (fun h => by intro; rw [hx.one h]; rfl)
      (fun k => hx.good k _ (limited_const d))
    exact ⟨_, g, s, fun b e => (notip b e).elim, fun e => (z e).elim⟩
  -- Interpolate on the finer grid.
  choose v good shift tip origin using point
  obtain ⟨g, rx⟩ := hx.reps
  obtain ⟨G, nxt⟩ := g.exists_next (n+1)
  let y : HistFam Gain R :=
    fun d => G.mix (fun j => v (frame (G.node j))) (frame.symm d)
  have ry : Ev (G.Reps fun p => y (frame p)) :=
    Ev.of_forall (by
      intro
      simp only [y, ContinuousLinearEquiv.symm_apply_apply]
      exact G.reps_mix _)
  have node (j : G.Idx) : ∀ [UIdx],
      y (frame (G.node j)) = v (frame (G.node j)) := by
    intro
    simp only [y, ContinuousLinearEquiv.symm_apply_apply, Grid.mix_node]
  have atGain (d : Hy Gain) (hd : Limited d) :
      S.Good U (n+1) .a d (y d) ∧ S.Shift U n (y d - x d) := by
    have h := l.mix tu.small hn nxt rx
      (fun eq => Ev.of_forall (by intro; rw [hx.one eq]; rfl))
      (fun k p hp => l.restrict tu k (limited_frame hp) (hx.good k _ (limited_frame hp)))
      ry
      (fun j => by simp only [node]; exact good _)
      (fun j => by simp only [node]; exact shift _)
      _ (limited_frame_symm hd)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
  refine ⟨y, ⟨⟨_, ry⟩, by omega, fun _ d h => (atGain d h).1, ?_, ?_⟩, fun d h => (atGain d h).2⟩
  · intro b _
    obtain ⟨j, e⟩ := frame_has_tip G b
    rw [← e]
    exact (node j).trans (tip _ _ e)
  · intro
    have e : frame (G.node 0) = 0 := by rw [G.node_zero, map_zero]
    rw [← e]
    exact (node 0).trans (origin _ e)

omit l a in
theorem loop {α : Type*} (P : ℕ → α → Prop) (r : ℕ → α → α → Prop)
    {x : α} (init : P 1 x)
    (step : ∀ n y, 1 ≤ n → P n y → ∃ z, P (n+1) z ∧ r n y z) :
    ∃ z : ℕ → α, ∀ n, 1 ≤ n → P n (z n) ∧ r n (z n) (z (n+1)) := by
  choose! f hf hr using step
  let z : ℕ → α := Nat.rec x (fun n y => if n = 0 then x else f n y)
  have next n (hn : 1 ≤ n) : z (n+1) = f n (z n) := ite_eq_right (by omega)
  have h n (hn : 1 ≤ n) : P n (z n) := by
    induction n, hn using Nat.le_induction with
    | base => exact init
    | succ n h ih => rw [next n h]; exact hf _ _ h ih
  exact ⟨z, fun n hn => ⟨h n hn, by rw [next n hn]; exact hr _ _ hn (h n hn)⟩⟩

theorem span (tu : Tighten L T U)
    (ht : ∀ b, S.Track T (Gain.tip b) (tips b)) :
    ∃ z, S.Span U tips z := by
  have init : Net S tips (tick T U 1) 1 0 :=
    ⟨⟨default, Ev.of_forall (by intro; exact Grid.Reps.const _)⟩,
      fun _ _ => rfl, by omega, fun b => (ht b).one.symm, by intro; rfl⟩
  obtain ⟨z, h⟩ := loop
    (fun n => Net S tips (tick T U n) n)
    (fun n x y => ∀ d : Hy Gain, Limited d → S.Shift (tick T U (n+1)) n (y d - x d))
    init (fun n _ hn => a.extend l (tu.tick_next _) hn
      (fun b => l.track_restrict (tu.earlier _) (limited_const _) (ht b)))
  refine ⟨z, fun d hd => ?_, fun n hn => (h n hn).1.tip, fun n hn => (h n hn).1.origin,
    fun n hn => (h n hn).1.reps⟩
  constructor
  · intro
    rw [(h 1 le_rfl).1.one rfl]; rfl
  · exact fun n hn => l.restrict (tu.later _) hn hd ((h n (by omega)).1.good hn d hd)
  · exact fun n hn => l.shrink (tu.later _) hn ((h n hn).2 d hd)

end Advances

def start (L U : ℝ) := (15*L+U)/2

theorem start_good {L U} (h : Range L U) : Tighten L (start L U) U := by
  unfold start
  exact ⟨⟨by linarith only [h.1, h.2], by linarith only [h.2]⟩, h, by linarith only [h.2]⟩

/-! ## Provider -/

public theorem makeAPI : API where
  produce _ _ _ _ _ _ _ := by
    refine ⟨fun L uses bi be U => path (row uses bi be) (start L U) U, ?_⟩
    intro N seed ii e h
    exact ⟨h.law, h.law.track_restrict,
      fun _ _ hu => Advances.track h.law h.advances (start_good hu),
      Advances.span h.law h.advances⟩
  respond h a := a.respond h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Games.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Games
