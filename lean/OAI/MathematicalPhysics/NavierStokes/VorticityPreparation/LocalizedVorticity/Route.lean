module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cord
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Winches
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.StampAndShadowAlgebra


open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped Analysis.NormEstimates.FastNormed FastVector

namespace VorticityPreparation.LocalizedVorticity.Bridge
open Set Metric SDK
open scoped Finance Book.Fees

variable {I : Type} {c : Caps} {l : Reel} {A : Set R3} {x : I → R3}

variable {E F H r : ℝ}

/-- Refining bridge, used on return from the donation pads. -/
structure Refines (c : Caps) (Ei Em : ℝ) (x : I → R3) (D : Solver I) : Prop
    extends Solves c Ei Em Ei (4 * awardRadius c) (c.u 1700) (c.u 65000) x D where
  near {e f A} : c.Mild Ei D.score.I e → IsPacket (4 * awardRadius c) f → SupLe f A →
    ∀ i, ‖D.survey e i f - readChi f‖ ≤ c.N ^ (-2 : ℝ) * A

/-! ## Ladders

Footing for each step is inherited by halving; build a ladder and
use it in either direction. H is the ambient charge size (weakest
shadow activation).
-/

namespace Ladder

variable [Fintype I]

structure Foot (c : Caps) (l : Reel) (H : ℝ) (x : I → R3) (A : Set R3)
    (E : ℝ) : Prop where
  allows : c.Allows E
  top : E ≤ H
  station : Station c l E x A

def Peer (r : ℝ) := r = 2 ∨ r = 2⁻¹

inductive Path (foot : ℝ → Prop) : ℝ → ℝ → ℕ → Prop
  | start {E : ℝ} : foot E → Path foot E E 0
  | next {E F G r : ℝ} {n : ℕ} :
    Path foot E F n → Peer r → G = F * r → foot G → Path foot E G (n + 1)

variable {foot : ℝ → Prop} {n : ℕ}

theorem Path.last (h : Path foot E F n) : foot F := by cases h <;> assumption

theorem Path.prefix {G} (h : Path foot E F n) (hg : foot G) (hr : Peer r)
    (e : E = G * r) : Path foot G F (n + 1) := by
  induction h with
  | start he => exact .next (.start hg) hr e he
  | next _ hr e' hf ih => exact .next ih hr e' hf

variable [c.Funds]

theorem station_half (h : Station c l F x A)
    (he : c.Allows E) (e : F = E * 2) : Station c l E x A := by
  obtain ⟨z, R, hz, hR, b⟩ := h
  refine ⟨z, R, hz, hR, {
    inside := b.inside
    snapped := ?_
    seated := {
      inside := b.seated.inside
      sep := fun i j hne => le_trans (by pay [he, e]) (b.seated.sep i j hne)
      sparse := ?_
      card := b.seated.card
      mass := ?_ } }⟩
  · intro i j
    obtain ⟨k, hk⟩ := b.snapped i j
    refine ⟨2 * k, hk.trans ?_⟩
    rw [e]
    dsimp only [Caps.cell]
    push_cast
    ring
  · intro t
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (b.seated.sparse t)
    exact Finset.monotone_filter_right _ fun _ _ hi => hi.trans (by pay [he, e])
  · intro _
    pay [he, e, b.seated.mass rfl]

abbrev TopPath (c : Caps) (l : Reel) (H : ℝ) (x : I → R3) (A : Set R3) :=
  Path (Foot c l H x A)

theorem both (he : c.Allows E) (hf : Foot c l H x A F) (e : F = E * 2 ^ n) :
    TopPath c l H x A E F n ∧ TopPath c l H x A F E n := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero, mul_one] at e
    subst F
    exact ⟨.start hf, .start hf⟩
  | succ n ih =>
    let G := E * 2 ^ n
    have eq : F = G * 2 := by rw [e, pow_succ, ← mul_assoc]
    have hg₁ : E ≤ G := le_mul_of_one_le_right (by pay [he]) (one_le_pow₀ (by norm_num))
    have hg₂ : G ≤ F := by pay [he, hg₁, eq]
    have hg : c.Allows G := ⟨he.1.trans hg₁, hg₂.trans hf.allows.2⟩
    obtain ⟨p, q⟩ := ih ⟨hg, hg₂.trans hf.top, station_half hf.station hg eq⟩ rfl
    exact ⟨.next p (.inl rfl) eq hf,
      Path.prefix q hf (.inr rfl) (by rw [eq]; ring)⟩

abbrev height (c : Caps) := c.M ^ (1e-5 : ℝ)

theorem paths (h : CanGrow c l E H x A) :
    ∃ n : ℕ, ((n : ℝ) + 1) ≤ height c ∧
      TopPath c l H x A E H n ∧ TopPath c l H x A H E n := by
  obtain ⟨n, e⟩ := h.scale
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hb := Book.bit_bound (c := c) (d := n) (by pay [e, h.old, h.new, hp])
  exact ⟨n, by pay [hb], both h.old ⟨h.new, le_rfl, h.station⟩ e⟩

end Ladder

/-! ## Change of scale on packets -/

theorem shrink_cord [c.Funds] (he : c.Allows E) (hf : c.Allows F)
    (hr : 0 < r) (e : F = E * r)
    {s t : ℝ} (rad : s / r ≤ t) (f : I → VF) :
    ∃ ϕ, Cord c ((c.cell E).board x (c.fee E) s) ((c.cell F).board x (c.fee E) t)
      f (shrink r ∘ f) 1 ϕ := by
  let B := (c.cell E).board x (c.fee E) s
  let C := (c.cell F).board x (c.fee E) t
  have hp : c.fee E ≠ 0 := by pay [he]
  have ht : (c.cell F).h = (c.cell E).h * r := by
    rw [e]; exact (mul_assoc _ E r).symm
  have hz : 0 < (c.cell E).h := by pay [he]
  have ad : B.Adapts C 1 := {
    centers _ := rfl
    left _ := hz
    right _ := show 0 < (c.cell F).h from by pay [hf]
    radius _ := by
      change s * _ ≤ t * (c.cell F).h
      rw [ht, mul_comm _ r, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp rad) hz.le
    nonzero _ := hp
    ratio _ := show |c.fee E / c.fee E| ≤ 1 by simp [hp] }
  have eq : B.resize C f = shrink r ∘ f := by
    funext i
    change ((c.fee E / c.fee E : ℝ) : ℂ) •
      shrink ((c.cell F).h / (c.cell E).h) (f i) = _
    rw [div_self hp, Complex.ofReal_one, one_smul, ht, mul_div_cancel_left₀ _ hz.ne']; rfl
  exact ⟨_, eq ▸ ad.cord c le_rfl f⟩

namespace Ladder

open Analysis.AsymptoticField Filter

class Gear (c : Caps) : Prop extends Caps.Funds c where
  reg : c.reg.Good c.N
  fee {r : ℝ} : Peer r → c.N⁻¹ ≤ peer c.reg r

theorem gears [Wash.API] : ForReels (fun c _ => Gear c) := by
  apply ForReels.of_caps
  intro _ c h
  have t := h.grows_N.tendsto
  filter_upwards [forCaps_funds h, Book.kit_good h,
    t.eventually (peer_lower 2 (by positivity)),
    t.eventually (peer_lower 2⁻¹ (by positivity))]
    with i _ kit lo hi
  refine ⟨kit.toGood, ?_⟩
  rintro r (rfl | rfl)
  · exact lo _ kit.toGood
  · exact hi _ kit.toGood

variable {E₀ s : ℝ} {n : ℕ}

/-- Per-step activation price and gain price are Book.price
and Book.cost exactly. n counts steps, including initial reset. -/
structure Run (c : Caps) (E₀ F H s : ℝ) (x : I → R3)
    (n : ℕ) (D : Solver I) : Prop
    extends Solves c E₀ F H s (Book.price c ^ n) (Book.cost c ^ n) x D where
  near {e f B} : c.Mild H D.score.I e → IsPacket s f → SupLe f B →
    ∀ i, ‖D.survey e i f - c.reg.read f‖ ≤ n * (c.N ^ (-8 : ℝ) * B)

variable [g : Gear c]

theorem Run.bound {D} (h : Run c E₀ E H s x n D)
    (hn : (n : ℝ) ≤ height c)
    {e f B} (he : c.Mild H D.score.I e) (hf : IsPacket s f) (hb : SupLe f B) (i) :
    ‖D.survey e i f‖ ≤ c.N * B :=
  (norm_le_norm_sub_add _ _).trans
    ((add_le_add (h.near he hf hb i) (g.reg.read_bd hb)).trans
      (by pay [hn, hb.nonneg, c.read_fee]))

variable [Fintype I]

theorem Foot.mild (p : Foot c l H x A E)
    {T e} (he : c.Mild H T e) : c.Mild E T e := by
  exact Env.Small.lower he (by pay [p.allows]) p.top

def start (R : Book.Reset I) : Solver I where
  toTip := R.toTip
  survey := R.read

theorem begin (p : Foot c l H x A E) {R}
    (h : Book.Resets c E x (c.fee E) (c.fee E) s 1 R) :
    Run c E E H s x 1 (start R) where
  toPolished := h.toPolished
  linear he := {
    smul _ _ {_} hf := h.smul (p.mild he) hf _ _
    add _ {_ _} hf hg := h.add (p.mild he) hf hg _ }
  test_survey te he := ⟨fun tf => h.test_read te tf (fun z hz => p.mild (he z hz))⟩
  shadow he hf hb := by
    rw [pow_one, pow_one]
    exact (h.shadow (p.mild he) hf (fun i => (hb i).mono (by finance))).mono (by finance) (by finance)
  near he hf hb i := by
    have k := h.read (p.mild he) hf hb i
    rw [Complex.ofReal_one, one_mul] at k
    rw [Nat.cast_one, one_mul]
    exact k.trans (by pay [p.allows, hb.nonneg])

/-! ## Reset from a neighboring scale -/

abbrev rad (c : Caps) := c.N ^ (0.3 : ℝ)
abbrev knob (c : Caps) (r : ℝ) := (peer c.reg r)⁻¹

theorem Peer.knob_bound (hr : Peer r) : |knob c r| ≤ c.N := by
  have hp := g.fee hr
  rw [abs_of_pos (by pay [hp])]
  pay [hp]

def carry (r : ℝ) (D : Solver I) (R : Book.Reset I) (e : Env) (i : I) :=
  R.read e i (shrink r (D.profile e i))

def more (r : ℝ) (D : Solver I) (R : Book.Reset I) : Solver I where
  toTip := R.toTip.pre D.score
  survey e i f := D.survey e i f * carry r D R e i

structure Refit (c : Caps) (E F r : ℝ) (x : I → R3) (R : Book.Reset I) : Prop where
  small : Peer r
  source : c.Allows E
  target : c.Allows F
  scale : F = E * r
  reset : Book.Resets c F x (c.fee E) (c.fee F) (rad c) (knob c r) R

namespace Refit

variable {R} (k : Refit c E F r x R)
include k

omit [Fintype I]

omit g in
theorem low : (1 : ℝ) / 2 ≤ r := by rcases k.small with rfl | rfl <;> norm_num

omit g in
theorem pos : 0 < r := by pay [k.low]

theorem radius : (c.cell E).regRad / r ≤ rad c := by pay [k.low]

theorem packet {f} (hf : c.Canon E f) : IsPacket (rad c) (shrink r f) :=
  (isPacket_shrink k.pos hf.packet).mono k.radius

theorem sup {f} (hf : c.Canon E f) : SupLe (shrink r f) 11 :=
  fun _ => hf.sup k.source g.reg _

/-- Gain adjustment for one peer reset. -/
theorem near {f e} (he : c.Mild F R.score.I e) (hf : c.Canon E f) (i) :
    ‖R.read e i (shrink r f) - 1‖ ≤ c.N ^ (-20 : ℝ) := by
  have normed : (knob c r : ℂ) * c.reg.read (shrink r c.reg.profile) = 1 := by
    rw [← peer_real g.reg, ← Complex.ofReal_mul, knob,
      inv_mul_cancel₀ (by pay [g.fee k.small]), Complex.ofReal_one]
  have hg :
      ‖(knob c r : ℂ) * c.reg.read (shrink r f) - 1‖ ≤
      c.N * (readCost * E⁻¹) := by
    rw [← normed, ← mul_sub, ← map_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul k.small.knob_bound (g.reg.read_bd (fun _ => hf.near _))
      (norm_nonneg _) (by pay)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (k.reset.read he (k.packet hf) (k.sup hf) i) hg).trans
      (by pay [k.source, k.target, c.read_fee]))

theorem shadow {D : Solver I} {v : I → ℂ} {e}
    (he : c.Mild F R.score.I e) (hf : c.Profiles E (D.profile e))
    (hv : ∀ i, ‖v i‖ ≤ c.N * cap c) :
    Shadow c R.score (c.cut E x) (c.cut F x) e
      (Book.encode (D.profile e) v)
      (Book.encode (R.profile e) (fun i => v i * carry r D R e i))
      0 (Book.price c) (Book.cost c) := by
  let h := shrink r ∘ Book.encode (D.profile e) v
  obtain ⟨_, cord⟩ := shrink_cord (x := x) k.source k.target k.pos k.scale k.radius
    (Book.encode (D.profile e) v)
  have data : (fun i => v i * carry r D R e i) = fun i => R.read e i (h i) :=
    funext fun i => (k.reset.smul he (k.packet (hf i)) i (v i)).symm
  rw [data, ← one_mul (Book.price c)]
  exact ((k.reset.shadow he (f := h)
    (fun i => (k.packet (hf i)).smul (v i))
    (fun i => ((k.sup (hf i)).smul (v i)).mono (by finance [hv i]))).mono
      (by finance) (by finance)).pre cord

end Refit

/-! ## Extend the run -/

section
variable {D : Solver I} {R : Book.Reset I}
variable (h : Run c E₀ E H s x n D) (hn : (n : ℝ) ≤ height c)
variable (p : Foot c l H x A E) (q : Foot c l H x A F)
variable (k : Refit c E F r x R) (co : Book.Consecutive D.score R.score)
include h hn p q k co

theorem near_more {e f B} (he : c.Mild H (D.score.seq R.score).I e)
    (hf : IsPacket s f) (hb : SupLe f B) (i) :
    ‖(more r D R).survey e i f - c.reg.read f‖ ≤ (n + 1 : ℕ) * (c.N ^ (-8 : ℝ) * B) := by
  have hd := he.mono co.left_subset
  have fee : ‖carry r D R e i - 1‖ ≤ _ :=
    k.near (q.mild (he.mono co.right_subset)) (h.profiles (p.mild hd) i) i
  push_cast
  rw [add_comm (n : ℝ), add_mul, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (h.near hd hf hb i))
  dsimp only [more]
  rw [← mul_sub_one, norm_mul]
  pay [h.bound hn hd hf hb i, fee, hb.nonneg]

theorem extend :
    Run c E₀ F H s x (n + 1) (more r D R) where
  toPolished := k.reset.toPolished.pre co
  linear he := by
    have a := h.linear (he.mono co.left_subset)
    constructor
    · intro i _ _ hf
      dsimp only [more]
      rw [a.smul _ _ hf, mul_assoc]
    · intro i _ _ hf hg
      dsimp only [more]
      rw [a.add _ hf hg, add_mul]
  test_survey {m e} te he := by
    have tl := te.mono co.left_subset
    have hd z hz := (he z hz).mono co.left_subset
    have hp z hz := h.profiles (p.mild (hd z hz))
    have tp := h.test_profile tl (fun z hz => p.mild (hd z hz))
    have tk i : Test m (fun z => carry r D R (e z) i) :=
      k.reset.test_read (te.mono co.right_subset)
        (f := fun z => shrink r (D.profile (e z) i))
        (fun _ => tp i _)
        (fun z hz => q.mild ((he z hz).mono co.right_subset))
        (fun z hz => k.packet (hp z hz i))
        (fun z hz => k.sup (hp z hz i)) i
    exact ⟨fun tf hf hb i => ((h.test_survey tl hd).test tf hf hb i).mul (tk i)⟩
  shadow he hf hb := by
    have hd := he.mono co.left_subset
    have u := (h.shadow hd hf hb).seq (k.shadow
      (q.mild (he.mono co.right_subset)) (h.profiles (p.mild hd))
      (fun i => h.bound hn hd (hf i) (hb i) i)) co.eq
    rw [splice_self] at u
    rw [pow_succ, pow_succ]
    exact u
  near := near_more h hn p q k co

end

end Ladder

/-! ## Compilation -/

variable [Fintype I] {a b : ℝ}

theorem Station.reset [c.Funds] (w : Book.Workshop c l) (he : c.Allows E)
    (h : Station c l E x A)
    {u s k} (hu : u ∈ c.Duties) (hs : s ∈ Icc 1 (c.N ^ (0.5 : ℝ))) (hk : |k| ≤ c.N)
    (ht : Book.Length c (b - a)) :
    ∃ R, Book.Resets c E x u (c.fee E) s k R ∧ Book.Paid c A a b R.score := by
  obtain ⟨z, r, hf, ha, hx⟩ := h
  obtain ⟨R, hr, hp⟩ := w.reset he hf hx ht hu (Book.duty_fee he) hs hk
  rw [unshift] at hr
  exact ⟨R, hr, hp.seat ha⟩

namespace Ladder

variable {s : ℝ} {n : ℕ}
variable [g : Gear c]

theorem Peer.refit (w : Book.Workshop c l)
    (p : Foot c l H x A E) (q : Foot c l H x A F)
    (h : Peer r) (e : F = E * r) (ht : Book.Length c (b - a)) :
    ∃ R, Refit c E F r x R ∧ Book.Paid c A a b R.score := by
  obtain ⟨R, hr, hp⟩ := q.station.reset w q.allows (Book.duty_fee p.allows)
    (s := rad c) ⟨by pay, by pay⟩ h.knob_bound ht
  exact ⟨R, ⟨h, p.allows, q.allows, e, hr⟩, hp⟩

theorem issue (w : Book.Workshop c l)
    (path : TopPath c l H x A E F n)
    (hn : ((n : ℝ) + 1) ≤ height c) (hs : s ∈ Icc 1 (c.N ^ (0.5 : ℝ)))
    (ht : Book.Steps (c.N ^ (-100 : ℝ)) (n + 1) a b) :
    ∃ D, Run c E F H s x (n + 1) D ∧ Book.Paid c A a b D.score := by
  induction path generalizing b with
  | start p =>
    obtain ⟨R, h, hp⟩ := p.station.reset w p.allows (Book.duty_fee p.allows) hs
      (k := 1) (by rw [abs_one]; pay) ht.one
    exact ⟨_, begin p h, hp⟩
  | @next F G r n path hr e q ih =>
    obtain ⟨t, ht, ht'⟩ := ht.split (by pay)
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ height c := le_trans (le_add_of_nonneg_right zero_le_one) hn
    obtain ⟨D, h, hp⟩ := ih (by exact_mod_cast hn') ht
    obtain ⟨R, k, hq⟩ := hr.refit w path.last q e ht'.one
    exact ⟨_, extend h hn' path.last q k (hp.consecutive hq), hp.seq hq⟩

theorem enough (ht : b - a ∈ Icc 0.001 1) (hn : ((n : ℝ) + 1) ≤ height c) :
    Book.Steps (c.N ^ (-100 : ℝ)) (n + 1) a b :=
  ⟨le_trans (by push_cast; pay [hn]) ht.1, ht.2⟩

section
omit [Fintype I]
theorem Run.solves {D} (h : Run c E F H s x (n + 1) D)
    (hn : ((n : ℝ) + 1) ≤ height c) {p q}
    (hp : c.u 1501 ≤ p) (hq : c.u 60001 ≤ q) :
    Solves c E F H s p q x D :=
  have price (i) : c.u i ^ (n + 1) ≤ c.u (i + 1) := by
    rw [← Real.rpow_natCast]
    exact c.pow_u_bump i 1 (by push_cast; pay [hn])
  { h.toSolves with
    shadow he hf hb := (h.shadow he hf hb).mono
      ((price 1500).trans hp) ((price 60000).trans hq) }

theorem Run.grows {D}
    (h : Run c E F F (c.cell E).regRad x (n + 1) D)
    (hn : ((n : ℝ) + 1) ≤ height c) (ha : c.Allows E) : Grows c E F x D where
  toSolves := h.solves hn (by finance) (by finance)
  near he hf i := by
    have t := h.near he hf.packet (hf.sup ha g.reg) i
    rw [hf.read] at t
    exact t.trans (by push_cast; pay [hn])

theorem Run.refines {D}
    (h : Run c F E F (4 * awardRadius c) x (n + 1) D)
    (hn : ((n : ℝ) + 1) ≤ height c) : Refines c F E x D where
  toSolves := h.solves hn (by finance) (by finance)
  near he hf hb i :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (h.near he hf hb i) (g.reg.read_close hf.cont hb)).trans
        (by push_cast; pay [hn, hb.nonneg]))

end

theorem grow (w : Book.Workshop c l) (h : CanGrow c l E F x A) :
    ∃ D, Grows c E F x D ∧ Book.Paid c A 0.159 0.162 D.score := by
  obtain ⟨n, hn, path, _⟩ := paths h
  obtain ⟨D, hD, hp⟩ := issue w path hn
    (s := (c.cell E).regRad) ⟨by pay, by pay⟩
    (a := 0.159) (b := 0.162) (enough (by norm_num) hn)
  exact ⟨D, hD.grows hn h.old, hp⟩

theorem back (w : Book.Workshop c l) (h : CanGrow c l E F x A) :
    ∃ D, Refines c F E x D ∧ Book.Paid c A 0.027 0.0295 D.score := by
  obtain ⟨n, hn, _, path⟩ := paths h
  obtain ⟨D, hD, hp⟩ := issue w path hn
    (s := 4 * awardRadius c) ⟨by pay, by pay⟩
    (a := 0.027) (b := 0.0295) (enough (by norm_num) hn)
  exact ⟨D, hD.refines hn, hp⟩

end Ladder

end VorticityPreparation.LocalizedVorticity.Bridge

/-!
## Jump (minus to ordinary). -/

namespace VorticityPreparation.LocalizedVorticity
open Set SDK
open scoped Finance Book.Fees

variable {I : Type} {c : Caps} {x : I → R3}

/-! ## Clipping a reset to localize its profile -/

namespace Book.Reset

def clipped (R : Reset I) (c : Caps) : Reset I where
  score := R.score
  profile := R.profile ∘ c.clip R.score.J
  read := R.read ∘ c.clip R.score.J

theorem recent (R : Reset I) (c : Caps) {e e'} (h : Env.Agrees R.score.J e e') :
    (R.clipped c).profile e = (R.clipped c).profile e' := by
  exact congrArg R.profile (c.clip_local h)

theorem clip [c.Funds] [Fintype I] {E u v r g R} (h : Resets c E x u v r g R) :
    Resets c E x u v r g (R.clipped c) :=
  have mild {e} (he : c.Mild E R.score.I e) :
      c.Mild E R.score.I (c.clip R.score.J e) :=
    (he.mono Ico_subset_Icc_self).clip
  {
    profiles he := h.profiles (mild he)
    heater he hk hb hp := h.heater (mild he) hk hb
      ((hp.mono Ico_subset_Icc_self).clip (by pay [hb.1]))
    test_profile te he :=
      h.test_profile ((te.mono Ico_subset_Icc_self).clip c) (fun z hz => mild (he z hz))
    read he := h.read (mild he)
    smul he := h.smul (mild he)
    add he := h.add (mild he)
    test_read te tf he :=
      h.test_read ((te.mono Ico_subset_Icc_self).clip c) tf (fun z hz => mild (he z hz))
    shadow he hf hb :=
      (h.shadow (mild he) hf hb).transfer (mild he).toRegular (c.agrees_clip _ _).symm
  }

end Book.Reset

namespace Bridge

namespace Jump

abbrev radius (c : Caps) := c.N ^ (0.2 : ℝ)
abbrev ratio (n : ℝ) := n ^ 2
abbrev boost (n : ℝ) := ratio n ^ 4

abbrev slot (c : Caps) (Em n : ℝ) := c.fee Em / boost n

def scale (n : ℝ) (f : VF) : VF := (boost n : ℂ) • f

theorem scale_real (n : ℝ) (f : VF) : scale n f = boost n • f := by
  rw [scale]; exact IsScalarTower.algebraMap_smul ℂ (boost n) f

def relay (D : Terminal.Night I) (n : ℝ) (e : Env) (i : I) (f : VF) : VF :=
  scale n (D.lane e i (shrink (ratio n) f))

def solve (D : Terminal.Night I) (R : Book.Reset I) (n : ℝ) : Solver I where
  toTip := R.toTip.pre D.score
  survey e i f := R.read e i (relay D n e i f)

variable {Em E Nm n : ℝ} {A : Set R3} {l : Reel} [Fintype I]

structure Setup (c : Caps) (l : Reel) (Em E Nm n : ℝ) (x : I → R3) (A : Set R3)
    (D : Terminal.Night I) (R : Book.Reset I) : Prop extends CanJump c l Em E Nm n x A where
  mist : Terminal.Mist c E x (c.fee Em) 1 (radius c) D
  reset : Book.Resets c E x (slot c Em n) (c.fee E) (radius c) 1 R
  co : Book.Consecutive D.score R.score
  recent {e e'} : Env.Agrees (Ico 0.13425 0.135) e e' → R.profile e = R.profile e'

namespace Setup

variable {D R} (h : Setup c l Em E Nm n x A D R)
include h

theorem rates :
    c.Allows E ∧ 1 ≤ Nm ∧ 1 ≤ n ∧
    c.N ≤ n ^ (1e-6 : ℝ) ∧ Nm ≤ n ^ (1e-6 : ℝ) ∧ n ≤ E ^ (1e-6 : ℝ) :=
  ⟨h.new, h.Nm_low, h.n_low, h.N_high, h.Nm_high, h.n_high⟩

theorem pos : 0 < ratio n := by pay [h.n_low]
theorem size : 0 ≤ entry Nm := by pay [h.Nm_low]
theorem seat : entry Nm / ratio n ≤ 1 := by pay [h.rates]

variable {f : VF}

theorem shrunk (hf : IsPacket (entry Nm) f) : IsPacket 1 (shrink (ratio n) f) :=
  (isPacket_shrink h.pos hf).mono h.seat

variable {e : Env} (he : c.Mild E D.score.I e)
include he

theorem packet (hf : IsPacket (entry Nm) f) (i) : IsPacket (radius c) (relay D n e i f) :=
  (h.mist.has he (h.shrunk hf)).smul _

theorem linear (hr : c.Mild E R.score.I e) :
    Linear (entry Nm) ((solve D R n).survey e) where
  smul i t {f} hf := by
    dsimp only [solve]
    rw [← h.reset.smul hr (h.packet he hf i) i t]
    apply congrArg (R.read e i)
    change (boost n : ℂ) • D.lane e i (t • shrink _ f) = _
    rw [h.mist.smul he (h.shrunk hf), smul_comm]; rfl
  add i {f g} hf hg := by
    dsimp only [solve]
    rw [← h.reset.add hr (h.packet he hf i) (h.packet he hg i) i]
    apply congrArg (R.read e i)
    change (boost n : ℂ) • D.lane e i (shrink _ f + shrink _ g) = _
    rw [h.mist.add he (h.shrunk hf) (h.shrunk hg), smul_add]; rfl

variable [g : Ladder.Gear c] {B : ℝ}

/-- Mist simulation and cell power compensation leave just a dipole. -/
theorem shape_error (hf : IsPacket (entry Nm) f) (hb : SupLe f B) (i) :
    SupLe (relay D n e i f - shape (dipole f)) (n⁻¹ * B) := by
  let g := shrink (ratio n) f
  have a := (h.mist.fog (i := i) he (h.shrunk hf)
    (show SupLe g B from fun _ => hb _)).smul (boost n : ℂ)
  have b := heat_shrink h.pos h.size hf hb
  rw [show ratio n ^ 4 = boost n from rfl, ← scale_real] at b
  rw [smul_sub, Complex.norm_of_nonneg (by pay [h.n_low])] at a

  rw [← sub_add_sub_cancel _ (scale n (heat (1 : ℝ) g))]
  exact (a.add b).mono (by pay [h.rates, hb.nonneg])

theorem sup (hf : IsPacket (entry Nm) f) (hb : SupLe f B) (i) :
    SupLe (relay D n e i f) (n ^ (1e-5 : ℝ) * B) := by
  have d := norm_dipole_le h.size hb (fun _ hx => hf.supp hx)
  rw [← sub_add_cancel (relay D n e i f) (shape (dipole f))]
  exact ((h.shape_error he hf hb i).add (shape_sup _)).mono
    (by pay [d, h.rates, hb.nonneg])

section
variable (hr : c.Mild E R.score.I e) (hf : IsPacket (entry Nm) f) (hb : SupLe f B)
include hr hf hb

theorem accuracy (i) :
    ‖(solve D R n).survey e i f - c.reg.read (relay D n e i f)‖ ≤ n⁻¹ * B := by
  have a := h.reset.read hr (h.packet he hf i) (h.sup he hf hb i) i
  rw [Complex.ofReal_one, one_mul] at a
  exact a.trans (by pay [h.rates, hb.nonneg])

theorem near (i) :
    ‖(solve D R n).survey e i f - response (dipole f)‖ ≤
      c.N⁻¹ * (B + ‖dipole f‖) := by
  have a := g.reg.read_bd (h.shape_error he hf hb i)
  rw [map_sub] at a
  have b := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add a (read_shape g.reg _))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h.accuracy he hr hf hb i) b).trans
      (by rw [mul_add]; pay [h.rates, hb.nonneg, c.read_fee]))

theorem bound (i) :
    ‖(solve D R n).survey e i f‖ ≤ n ^ (0.001 : ℝ) * B :=
  (norm_le_norm_sub_add _ _).trans
    ((add_le_add (h.accuracy he hr hf hb i) (g.reg.read_bd (h.sup he hf hb i))).trans
      (by pay [h.rates, hb.nonneg, c.read_fee]))

end

omit he

theorem cord (f : I → VF) :
    ∃ ϕ, Cord c ((c.cell E).board x (c.fee Em) (radius c))
      ((c.cell E).board x (slot c Em n) (radius c)) f (scale n ∘ f) (boost n) ϕ := by
  let B := (c.cell E).board x (c.fee Em) (radius c)
  let C := (c.cell E).board x (slot c Em n) (radius c)
  have fee : c.fee Em / slot c Em n = boost n := div_div_cancel₀ (by pay [h.old])
  have pos : 0 < (c.cell E).h := by pay [h.new]
  have hb : 1 ≤ boost n := by pay [h.n_low]
  have ad : B.Adapts C (boost n) := {
    centers _ := rfl
    left _ := pos
    right _ := pos
    radius _ := le_rfl
    nonzero _ := show slot c Em n ≠ 0 by pay [h.n_low, h.old]
    ratio _ := show |c.fee Em / slot c Em n| ≤ _ by rw [fee, abs_of_pos (by pay [hb])] }
  have eq : B.resize C f = scale n ∘ f := by
    funext i
    change ((c.fee Em / slot c Em n : ℝ) : ℂ) • (fun y => f i (((c.cell E).h / (c.cell E).h) • y)) = _
    rw [fee, div_self pos.ne']
    simp only [one_smul]
    rfl
  exact ⟨_, eq ▸ ad.cord c hb f⟩

theorem passes : Passes c Em E Nm n x (solve D R n) where
  toPolished := h.reset.toPolished.pre h.co
  recent eq := h.recent eq
  linear he := h.linear (he.mono h.co.left_subset) (he.mono h.co.right_subset)
  bound he := h.bound (he.mono h.co.left_subset) (he.mono h.co.right_subset)
  near he := h.near (he.mono h.co.left_subset) (he.mono h.co.right_subset)
  test_survey {m e} te he := by
    constructor
    intro f B tf hf hb i
    have hd z hz := (he z hz).mono h.co.left_subset
    have tg : TestVF m (fun z => relay D n (e z) i (f z)) :=
      (h.mist.test (i := i) (x := fun z => shrink (ratio n) (f z))
        (te.mono h.co.left_subset) (fun _ => tf _) hd
        (fun z hz => h.shrunk (hf z hz)) (fun z hz _ => hb z hz _)).smul (Test.real _)
    exact h.reset.test_read (te.mono h.co.right_subset) tg
      (fun z hz => (he z hz).mono h.co.right_subset)
      (fun z hz => h.packet (hd z hz) (hf z hz) i)
      (fun z hz => h.sup (hd z hz) (hf z hz) (hb z hz) i) i
  shadow {e f} he hf hb := by
    have hd := he.mono h.co.left_subset
    obtain ⟨_, cin⟩ := shrink_cord (x := x) h.old h.new h.pos h.scale h.seat f
    have d := (h.mist.shadow hd (x := shrink (ratio n) ∘ f)
      (fun i => h.shrunk (hf i))
      (fun i _ => (hb i _).trans (by finance))).pre cin
    obtain ⟨_, cout⟩ := h.cord (D.out e (shrink (ratio n) ∘ f))
    have r := (h.reset.shadow (he.mono h.co.right_subset)
      (fun i => h.packet hd (hf i) i)
      (fun i => (h.sup hd (hf i) (hb i) i).mono (by finance [h.rates]))).pre cout
    have u := d.seq r h.co.eq
    rw [splice_self] at u
    exact u.mono (by finance [h.rates]) (by finance)

end Setup

theorem mist [c.Funds]
    (lease : Terminal.Lease c l) (h : CanJump c l Em E Nm n x A) :
    ∃ D, Terminal.Mist c E x (c.fee Em) 1 (radius c) D ∧
      Book.Paid c A 0.130 0.13425 D.score := by
  obtain ⟨z, R, hf, ha, hx⟩ := h.station
  have ht : Book.Length c (0.13425 - 0.130) := ⟨by norm_num; pay, by norm_num⟩
  obtain ⟨D, hD, hp⟩ := lease.mist h.new hf ht hx (Book.duty_fee h.old)
    (r := 1) ⟨le_rfl, by pay⟩
    (s := radius c) ⟨by pay, by pay⟩ (by pay)
  rw [unshift] at hD
  exact ⟨D, hD, hp.seat ha⟩

theorem issue [Ladder.Gear c]
    (lease : Terminal.Lease c l) (w : Book.Workshop c l)
    (h : CanJump c l Em E Nm n x A) :
    ∃ D, Passes c Em E Nm n x D ∧ Book.Paid c A 0.130 0.135 D.score := by
  obtain ⟨D, hD, p⟩ := mist lease h
  have ht : Book.Length c (0.135 - 0.13425) := ⟨by norm_num; pay, by norm_num⟩
  have hs : slot c Em n ∈ c.Duties := by
    constructor <;> finance [h.old, h.new, h.n_low, h.n_high]
  obtain ⟨R, hR, q⟩ := h.station.reset w h.new hs
    (s := radius c) ⟨by pay, by pay⟩ (k := 1) (by rw [abs_one];pay) ht
  have g : Setup c l Em E Nm n x A D (R.clipped c) := {
    toCanJump := h
    mist := hD
    reset := Book.Reset.clip hR
    co := p.consecutive q
    recent eq := R.recent c (by rw [MotionSchedule.J, q.1, q.2.1]; exact eq) }
  exact ⟨_, g.passes, p.seq q⟩

end Jump

theorem routes {c : Caps} [Ladder.Gear c] {l : Reel}
    (w : Book.Workshop c l) (lease : Terminal.Lease c l) : Routes c l where
  grow h := Ladder.grow w h
  jump h := Jump.issue lease w h

end Bridge
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
