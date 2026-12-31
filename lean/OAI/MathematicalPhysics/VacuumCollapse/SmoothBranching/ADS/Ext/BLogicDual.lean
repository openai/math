module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Wave estimates with two (or more) tariffs

The wave fields deserve a better price than some of the underlying metric.
For example in ADS dann and downstream, one may want expensive waves
interacting with an input tariff that's expensive only on the wake.

One could estimate the Picard iterates; instead work with the actual fixed
point, so its extra regularity can be used more directly.

* varying reserve `r(x)` and width `v(x)` for the slow input and fabric,
  fixed reserve `R` at least as big for wave prices
* induct strictly in degree for the nonlinear packet
* a local difference estimate against wave-free, with a bonus `R−r`,
  for the projected nonlinear forcing
* invert with the axis, which needs a fee that may depend on the axis
  but must be paid by the local reserve where the forcing interacts
* this alone gives the expensive wave estimate, via linear contraction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Refined fee for the axis primitive -/

namespace Raw.Ops

variable {Θ : Type}

/-- Pay for `T` with half the local reserve. -/
def Ticketable (u : Ops Θ) (z : Zone Θ) (r : K4 → ℝ) (wt : ℝ → Profile Θ → Prop) : Prop :=
  ∀ ⦃F p⦄, z.saneF F → (∀ w, Price (p + r w.2 / 2) (F w)) → wt p (u.T F)

variable {u : Ops Θ} {z : Zone Θ} {wt : ℝ → Profile Θ → Prop} {r : K4 → ℝ}

theorem ticketable_fee {fee : ℝ}
    (ht : ∀ ⦃F p⦄, z.saneF F → Price (p+fee) F → wt p (u.T F))
    (hs : ∀ ⦃F⦄, z.saneF F → ∀ w, F w ≠ 0 → 2*fee ≤ r w.2) :
    u.Ticketable z r wt := by
  intro F p h hp
  refine ht h (fun w => ?_)
  by_cases hw : F w = 0
  · rw [hw]; exact Price.zero
  exact (hp w).mono (by linarith only [hs h w hw])

theorem ticketable_act {α : Type} {ι : α → Type} [DecidableEq α] {a : α}
    {U : Clocks ι → Ops (Clock (ι a))}
    {Z : Clocks ι → Zone (Clock (ι a))}
    {W : Clocks ι → ℝ → MP (ι a) → Prop}
    (hu : ∀ θ t, U (Function.update θ a t) = U θ)
    (h : ∀ θ, (U θ).Ticketable (Z θ) r (W θ)) :
    (act a U).Ticketable (Zone.act a Z) r (allFocus a W) := by
  intro F p hs hp θ
  rw [focus_act_T hu]
  exact h θ (hs θ) (fun _ => hp _)

/-- If the WKB seed and nonlinear forcing pay, so does any bounded wave. -/
theorem Contracts.force {Λ : KC} {cost gain p d : ℝ} {Y s F : Profile Θ} {g : MF}
    (h : u.Contracts z Λ cost gain wt)
    (hg : z.gw g) (hy : z.saneY Y) (hf : z.saneF F)
    (e : Y = s + u.C Y - u.T (F + lin Λ g Y))
    (hb : Price d Y) (hs : wt p s) (ht : wt p (u.T F)) :
    wt p Y := by
  have e' : Y = s + (u.C Y - u.T (lin Λ g Y)) - u.T F :=
    e.trans (by rw [h.linear.T_add hf (h.sane hg hy)]; abel)
  obtain ⟨j,hj⟩ := exists_nat_gt ((p+cost-d)/gain)
  suffices ∀ k : ℕ, ∀ q ≤ p, q+cost-d ≤ k*gain → wt q Y from
    this j _ le_rfl ((div_lt_iff₀ h.gain_pos).mp hj).le
  intro k
  induction k with
  | zero =>
    intro q _ hq
    rw [Nat.cast_zero, zero_mul] at hq
    exact h.of_pay (hb.mono (sub_nonpos.mp hq))
  | succ k ih =>
    intro q hq hk
    rw [Nat.cast_succ, add_mul, one_mul] at hk
    rw [e']
    refine h.sub (h.add (h.mono hs hq) ?_) (h.mono ht hq)
    rw [← sub_add_cancel q gain]
    exact h.contract hg hy (ih _ ((sub_le_self _ h.gain_pos.le).trans hq) (by linarith only [hk]))

end Raw.Ops

namespace Logic

open Clocks

variable {α : Type} {ι : α → Type} {σ β : Type} [Finite σ]

/-- Width and payment conditions at the local reserve, wave reserve `R`.
This is a predicate in one case, `g` the slow metric, `fabric` the solved one. -/
structure SplitBudget (D : Set (MI σ)) (c : σ → ℝ) (R : ℝ) (r v : K4 → ℝ) (Λ : KC)
    (g fabric : Meter σ ι) : Prop where
  pos (x) : 0 < v x
  fund (x) : 10000*v x ≤ r x
  cap (x) : r x ≤ R
  lambda (x) : Price (-v x) Λ
  bed (z) : Board (Tariff.weighted D c (r z.2)) (v z.2) z g
  hol (z : Clocks ι × K4) {n} : n ∈ D → Hol (freeze (fabric n) z.1) (disc (v z.2) z.2)

variable {D : Set (MI σ)} {c : σ → ℝ} {R : ℝ} {r v : K4 → ℝ} {n : MI σ}

namespace SplitBudget

variable {Λ : KC} {g f : Meter σ ι}

variable (h : SplitBudget D c R r v Λ g f)
include h

theorem valid (hd : MI.Down D) (x) : (Tariff.weighted D c (r x)).Valid (v x) :=
  Tariff.weighted_valid hd (h.pos x) (h.fund x)

theorem pair (he : f 0 = g 0) (hp : Paid (Tariff.weighted D c R) 0 (f - g)) (z) :
    Board.Pair (Tariff.weighted D c (r z.2)) (v z.2) (R-r z.2) z f g := by
  have hd (m) (hm : m ∈ D) (x) :
      Price ((Tariff.weighted D c (r z.2)).base m + -v z.2 + (R-r z.2))
        (f m (z.1,x) - g m (z.1,x)) := by
    by_cases hm0 : m = 0
    · rw [hm0, he, sub_self]; exact Price.zero
    rw [Tariff.base_of_ne _ hm0]
    exact (hp.price hm hm0 (z.1,x)).mono
      (by simp only [Tariff.weighted]; linarith only [h.pos z.2])
  refine ⟨⟨h.hol z, he.symm ▸ (h.bed z).head, ?_⟩, h.bed z, fun hm _ _ => hd _ hm _⟩
  intro m hm x hx
  rw [← sub_add_cancel (f m (z.1,x)) (g m (z.1,x))]
  exact ((hd m hm x).mono (le_add_of_nonneg_right (sub_nonneg.mpr (h.cap z.2)))).add
    ((h.bed z).price hm _ hx)

theorem forcing [ArcTheory] (hd : MI.Down D) (hn : n ∈ D) (hn0 : n ≠ 0)
    (he : f 0 = g 0)
    (hp : ∀ m < n, m ≠ 0 → Price ((Tariff.weighted D c R).p m) (f m - g m)) (z) :
    Price ((Tariff.weighted D c R).p n + r z.2 / 2)
      (quad Λ f n z - quad Λ g n z) := by
  classical
  let u : Meter σ ι := ⟨fun m => if m < n then f m else g m⟩
  have e (m) : u m = if m < n then f m else g m := rfl
  have he' : u 0 = g 0 := by rw [e, he, ite_self]
  have hu : SplitBudget D c R r v Λ g u :=
    { h with
      hol := by
        intro w m hm
        rw [e]; split
        · exact h.hol w hm
        · exact (h.bed w).hol hm }
  have hp' : Paid (Tariff.weighted D c R) 0 (u - g) := by
    intro m _ hm0
    change Price _ (u m - g m)
    rw [e, add_zero]
    split
    · exact hp m ‹_› hm0
    · rw [sub_self]; exact Price.zero
  have cost := ((hu.pair he' hp' z).quad (h.valid hd z.2).modest (h.lambda z.2) hn).diff
  rw [Tariff.base_of_ne _ hn0, quad_causal Λ
    (show ∀ m < n, u m = f m from fun m hm => (e m).trans (ite_eq_left hm))] at cost
  refine cost.mono ?_
  simp only [Tariff.weighted]
  linarith only [h.fund z.2, h.pos z.2]

end SplitBudget

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]
variable [ArcTheory] [RawTheory] [Logic.Theory]
variable {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι} {s : β → Threads σ ι}
variable {b : β}

theorem Ready.dual_weighed (h : Ready F L g s)
    (hd : MI.Down D) (hs : D ⊆ F.D)
    (hb : SplitBudget D c R r v (L b).Λ (g b) ((L b).fabric (g b) (s b)))
    (ht : ∀ a, ((L b).ops a).Ticketable (F.zone b a) r (F.wt b a))
    (hp : Weighed F b (Tariff.weighted D c R) 0 (s b)) :
    Weighed F b (Tariff.weighted D c R) 0 ((L b).solve (g b) (s b)) := by
  intro n
  induction n using WellFoundedLT.induction
  rename_i n ih
  intro hn hn0 a
  have he := hs hn
  have w := h.works
  have M := w.master
  have hy := h.correct.solve_ok
  obtain ⟨_, bound⟩ := hy.bounded he
  have ok := M.ok_quad (fun b => (L b).Λ) w.lambda h.fabric_fits he
  have sane := w.sane_proj he ok b a
  refine (w.contracts b a).force (h.ground.gw b a) ((hy.yok he a).sane b) sane
    ((h.correct.fp he b a).trans (Loom.turn_of_ne _ _ _ _ _ hn0))
    (bound b a) (hp hn hn0 a) (ht a sane ?_)
  have slow := quad_free (n := n) (L b).Λ (fun m hm => h.ground.slow (hs (hd.mem hn hm.le)) b)
  have ok0 := M.ok_quad (fun b => (L b).Λ) w.lambda h.ground.fits he
  have reg := (M.ok_uniform he ok b).sub (M.ok_uniform he ok0 b)
  have kill := proj_sub a (quad (L b).Λ ((L b).fabric (g b) (s b)) n) (quad (L b).Λ (g b) n)
  rw [(slow a (Set.mem_univ _)).proj_eq_zero, sub_zero] at kill
  rintro ⟨θ,x⟩
  rw [add_zero, ← kill]
  refine Raw.proj_price_at ((LiftsOn.id.pair (LiftsOn.const x)).post reg.lifts)
    (fun φ => ?_) a θ
  dsimp only [Pi.sub_apply]
  refine hb.forcing hd hn hn0 (Loom.fabric_zero _ _ _) ?_ (φ,x)
  intro m hm hm0
  let := Fintype.ofFinite α
  rw [Loom.fabric, stitch_apply, add_sub_cancel_left]
  refine Price.sum (fun a' _ => ?_)
  simpa only [add_zero] using (w.contracts b a').pay (ih m hm (hd.mem hn hm.le) hm0 a')

/-- Wave estimate with multiple tariffs. -/
theorem Ready.dual (h : Ready F L g s)
    (hd : MI.Down D) (hs : D ⊆ F.D)
    (hb : SplitBudget D c R r v (L b).Λ (g b) ((L b).fabric (g b) (s b)))
    (ht : ∀ a, ((L b).ops a).Ticketable (F.zone b a) r (F.wt b a))
    (hp : ∀ a, Paid (Tariff.weighted D c R) F.w (s b a)) (a) :
    Paid (Tariff.weighted D c R) 0 ((L b).solve (g b) (s b) a) :=
  h.works.paid (h.dual_weighed hd hs hb ht (h.works.weighed (by rwa [zero_add]))) a

end Logic

namespace Score

variable {t : Tune} {σ β ρ : Type} {b : Cases β ρ}
variable {D : Set (MI σ)} {G : Cuts t σ β ρ}
variable {H : Hall σ β ρ} {L : Lines t σ β ρ} {k : Inputs t σ β ρ}

abbrev Pilot.Ticketable {i : Type} (p : Pilot i) (r : K4 → ℝ) :=
  p.ops.Ticketable p.zone r p.wt

/-- Width at each point, for a fixed case. -/
def ExtendsAt (D : Set (MI σ)) (J : Gr t σ β ρ) (b : Cases β ρ) (v : K4 → ℝ) : Prop :=
  ∀ ⦃n⦄, n ∈ D → ∀ ⦃f⦄, J.sliced n f → ∀ θ x, Hol (freeze (f b) θ) (disc (v x) x)

variable {J : Gr t σ β ρ} {v : K4 → ℝ}

theorem ExtendsAt.of_reach
    (h : ∀ x, ∃ r U, r ≤ v x ∧ x ∈ U b ∧ Reach D r U J) :
    ExtendsAt D J b v := by
  intro _ hn _ hf θ x
  obtain ⟨_,_,hv,hx,k⟩ := h x
  refine (hol_slice (k hn hf b θ _ hx)).comp ((Hol.const θ).pair Hol.id) ?_
  intro _ hy
  exact disc_anti hv (High.pair (mem_disc.mp (mem_disc_self (x := θ))) hy)

theorem ExtendsAt.matrix (h : ExtendsAt D J b v) {n f}
    (hn : n ∈ D) (hf : Logic.OK J.sliced n f) (θ x) :
    Hol (freeze (f b) θ) (disc (v x) x) :=
  fun _ hc hu i j => h hn (hf i j) θ x hc hu

theorem Room.Spill.extendsAt {r : Room β ρ} {I}
    (h : r.Spill D I J) (he : ExtendsAt D J b v)
    (hc : ∀ x, r.fee ≤ v x ∨ ∀ y ∈ disc (v x) x, y ∉ r.area b) :
    ExtendsAt D I b v := by
  intro n hn f hf θ x
  obtain ⟨g,hg,hw,heq⟩ := h hn hf
  have hu := he hn (f := g.slice) hg θ x
  rcases hc x with hw'|hc'
  · have hb := (hw b.1).hol (θ,b.2,x)
    have hp := hol_slice (b := b) (f := DSL.Sheet.gather f - g) hb
    have hq := hp.comp (U := disc (v x) x) ((Hol.const θ).pair Hol.id)
      (fun _ hy => disc_anti hw' (High.pair (mem_disc.mp (mem_disc_self (x := θ))) hy))
    exact (hq.add hu).congr fun _ _ => sub_add_cancel _ _
  · exact hu.congr fun y hy => (heq b θ (hc' y hy)).symm

theorem Board.Built.extendsAt {B : Board t σ β ρ} {S : B.Stack}
    {r : t.Packet → Room β ρ} {s} (h : B.Built L r S) (hs : IsLowerSet s)
    (he : ExtendsAt B.D (S Set.univ ⊤) b v)
    (hc : ∀ p x, (r p).fee ≤ v x ∨ ∀ y ∈ disc (v x) x, y ∉ (r p).area b) :
    ExtendsAt B.D (B.cuts S s) b v := by
  have ht := cutBackward (P := fun u => ExtendsAt B.D (S u ⊤) b v) hs he
    (fun p ih => (h.step p).spill.extendsAt ih (hc p))
  intro n hn f hf
  exact ht hn ((h.valid hs).read_top hn hf)

variable [Finite σ]

namespace Hall

/-- Dual rate conditions, with local width required of the initial grammar.
The game has already been played; in fact one only uses width of through
fabric and bed. -/
structure SplitBudget (H : Hall σ β ρ) (L : Lines t σ β ρ) (G : Cuts t σ β ρ)
    (k : Inputs t σ β ρ) (b : Cases β ρ)
    (D : Set (MI σ)) (c : σ → ℝ) (R : ℝ) (r v : K4 → ℝ) : Prop where
  down : MI.Down D
  sub : D ⊆ H.D
  pos (x) : 0 < v x
  fund (x) : 10000*v x ≤ r x
  cap (x) : r x ≤ R
  lambda (x) : Price (-v x) (H.Λ b)
  lead (x) : ∀ y ∈ disc (v x) x, Logic.Background (v x) ((k b).lead y)
  bed (x) {n} : n ∈ D → n ≠ 0 → ∀ y ∈ disc (v x) x,
    Price (MI.weight c n + r x) ((k b).bed n y)
  seed (a) : Logic.Paid (Logic.Tariff.weighted D c R) H.w ((k b).seed a)
  extendsAt : ExtendsAt H.D (G ∅) b v
  ticketable (a θ) : ((L a).pilot b θ).Ticketable r

variable {c : σ → ℝ} {R : ℝ} {r : K4 → ℝ}

theorem Correct.splitBudget (h : H.Correct L G k) (hb : H.SplitBudget L G k b D c R r v) :
    Logic.SplitBudget D c R r v (H.Λ b) (k b).meter ((H.score L b).fabric (k b)) where
  pos := hb.pos
  fund := hb.fund
  cap := hb.cap
  lambda := hb.lambda
  hol z _ hn := hb.extendsAt.matrix (hb.sub hn) (h.logic.fabric_ok (hb.sub hn)) z.1 z.2
  bed z := {
    hol := fun hn => hb.extendsAt.matrix (hb.sub hn)
      (h.ready.ground.fits.ok (hb.sub hn)) z.1 z.2
    head := hb.lead z.2 z.2 mem_disc_self
    price := by
      intro n hn y hy
      by_cases h0 : n = 0
      · rw [h0, Logic.Tariff.base_zero, zero_add]
        exact (hb.lead _ y hy).price
      rw [Logic.Tariff.base_of_ne _ h0]
      exact (hb.bed _ hn h0 y hy).mono (add_le_of_nonpos_right (neg_nonpos.mpr (hb.pos _).le)) }

omit [Finite σ] in
theorem Chain.ticketable (h : H.Chain L G) (a)
    (ht : ∀ θ, ((L a).pilot b θ).Ticketable r) :
    ((L a).ops b).Ticketable ((L a).zone b) r ((L a).wt b) := by
  apply Raw.Ops.ticketable_act _ ht
  intro θ u
  have f : (L a).Fit H _ _ := h.fit a.packet a.idx
  rw [f.stable b _ θ (fun i hi => Function.update_of_ne hi.ne' _ _)]

theorem Played.dual [Finite ρ] [Theory] [Logic.Theory] [RawTheory] [ArcTheory]
    (h : H.Played L G k) (hb : H.SplitBudget L G k b D c R r v) (a) :
    Logic.Paid (Logic.Tariff.weighted D c R) 0 ((H.score L b).wave (k b) a) :=
  h.correct.ready.dual hb.down hb.sub (h.correct.splitBudget hb)
    (fun a => h.chain.ticketable a (hb.ticketable a)) hb.seed a

end Hall

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
