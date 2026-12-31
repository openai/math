module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cloth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Accounting
public import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Steps
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Polish
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! Convexity and monotonicity of calls along square rays.

No compactness is used here; applies to regular cuts alone. Gives a direct
squeeze when a transverse width has zero degree (below). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable (F : Cloth S A) (j : J) {K L : ∀ W, Sb (A W)}

/-- Increment in degree on a cut. -/
def delta (K : ∀ W, Sb (A W)) (W) := F.val j W (K W) - F.val j 0 (K 0)

theorem delta_zero (K : ∀ W, Sb (A W)) : F.delta j K 0 = 0 := sub_self _

theorem delta_bot (W) : F.delta j ⊥ W = 0 := by
  simp [delta, val, S.d_bot]

variable [Measured G]

/-- Call at fixed strike, vary width last. -/
def ask (K L : ∀ W, Sb (A W)) (t : ℝ) (W) := win (F.val j W) (K W) (L W) t

/-- Put. -/
def bid (K L : ∀ W, Sb (A W)) (t : ℝ) (W) := back (F.val j W) (K W) (L W) t

variable (k : Invariant A K) (l : Invariant A L) (kl : K ≤ L)
include F k

theorem rank (W V) : rk (K W) = rk (K V) := k.rank F.patch W V

theorem delta_net (t W) :
    F.delta j K W = net (F.val j W) t (K W) - net (F.val j 0) t (K 0) := by
  unfold delta net
  rw [F.rank k W 0]
  ring

private theorem balance_net (t W u) :
    2 * net (S.d j (F.m (W + twice u))) t (K _) =
    net (S.d j (F.m W)) t (K _) + net (S.d j (F.m (W + twice u + twice u))) t (K _) := by
  unfold net
  rw [F.rank k (W + twice u) W, F.rank k (W + twice u + twice u) W]
  linear_combination F.balance k j W u

variable [S.Tame]
include l kl

private theorem convex_ask (t) : CV (F.ask j K L t) := by
  intro W u
  have s := (F.sub W u).all j
  have q := (F.qu (W + twice u) u).good.all j
  have e := s.win_split q (F.patch.short W u).exact (Sb.prod_mono (kl _) (kl _)) t (by
    rw [(k.stable F.patch).pinc_pull, (k.stable F.patch).pquo_push,
      S.net_plus, ← F.balance_net j k, two_mul])
  rw [S.win_plus _ _ _ (kl _) (kl _), (k.stable F.patch).pinc_pull,
    (l.stable F.patch).pinc_pull, (k.stable F.patch).pquo_push,
    (l.stable F.patch).pquo_push] at e
  rw [two_mul]
  exact e

private theorem convex_bid (t) : CV (F.bid j K L t) := by
  intro W u
  have e := F.convex_ask j k l kl t W u
  unfold ask val at e
  unfold bid back gain val
  linear_combination e + F.balance_net j k t W u - F.balance_net j l t W u

/-- Upper bound on call at negative neighbor. -/
private theorem negative (t W u) :
    F.ask j K L t W ≤ 2 * F.ask j K L t (W + twice u) := by
  have h := (F.sub W u).good.all j
  have e := h.win_le (kl W) (Sb.prod_mono (kl _) (kl _))
    (by rw [(k.stable F.patch).pinc_pull, inf_eq_right.mpr (kl _)])
    (Mor.sends_iff_pull.mpr (by rw [(l.stable F.patch).pinc_pull])) t
  rw [S.win_plus _ _ _ (kl _) (kl _)] at e
  rw [two_mul]
  exact e

private theorem positive (t W u) :
    F.bid j K L t (W + twice u) ≤ 2 * F.bid j K L t W := by
  have h := (F.qu W u).good.all j
  have e := h.back_le (Sb.prod_mono (kl _) (kl _)) (kl _)
    (by rw [(l.stable F.patch).pquo_push, sup_eq_left.mpr (kl _)])
    (Mor.sends_iff_push.mpr (by rw [(k.stable F.patch).pquo_push])) t
  rw [S.back_plus _ _ _ (kl _) (kl _)] at e
  rw [two_mul]
  exact e

theorem ask_incr (t W u) :
    F.ask j K L t W ≤ F.ask j K L t (W + twice u) := by
  apply (F.convex_ask j k l kl t).incr
  intro V
  refine ⟨2 * F.ask j K L t V, fun v => ?_⟩
  simpa only [sub_add_cancel] using F.negative j k l kl t (V - twice v) v

theorem bid_decr (t W u) :
    F.bid j K L t (W + twice u) ≤ F.bid j K L t W :=
  (F.convex_bid j k l kl t).decr (fun V => ⟨_, F.positive j k l kl t V⟩) W u

private theorem val_interval (W u) :
    F.val j W (L W) - F.val j W (K W) ≤
      F.val j (W + twice u) (L _) - F.val j (W + twice u) (K _) := by
  have a := F.ask_incr j k l kl 0 W u
  have b := F.bid_decr j k l kl 0 W u
  unfold ask at a
  unfold bid back gain net at b
  linear_combination a + b

theorem delta_le_twice (u) : F.delta j K (twice u) ≤ F.delta j L (twice u) := by
  have h := F.val_interval j k l kl 0 u
  rw [zero_add] at h
  unfold delta
  linear_combination h

omit l kl

theorem delta_add (W V) :
    F.delta j K (W + V) = F.delta j K W + F.delta j K V := by
  have h : FA (fun W => F.val j W (K W)) := F.balance k j
  have e := h.add (fun T u => by
    simpa [val, S.d_bot] using (F.val_interval j .bot k bot_le T u)) W V
  unfold delta
  linear_combination e

theorem delta_nonneg_twice (u) : 0 ≤ F.delta j K (twice u) := by
  rw [← F.delta_bot j (twice u)]
  exact F.delta_le_twice j .bot k bot_le _

theorem val_add (W V) :
    F.val j (W + V) (K _) = F.val j W (K _) + F.delta j K V := by
  have h := F.delta_add j k W V
  unfold delta at *
  linear_combination h

include l kl

theorem ask_le (t W u) :
    F.ask j K L t (W + twice u) ≤ F.ask j K L t W + F.delta j ⊤ (twice u) := by
  have b := F.bid_decr j k l kl t W u
  unfold ask
  unfold bid back gain net at b
  rw [F.rank k (W+_) W, F.rank l (W+_) W, F.val_add j k, F.val_add j l] at b
  linear_combination b + F.delta_le_twice j l .top le_top u + F.delta_nonneg_twice j k u

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! Periods of calls in width directions involving a null vector. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED

section
variable {d : Type}

/-- Bounds on steps. -/
structure BoundStep (D f : Width d → ℝ) : Prop where
  add (A B) : D (A+B) = D A + D B
  lower (A u) : f A ≤ f (A + twice u)
  upper (A u) : f (A + twice u) ≤ f A + D (twice u)

namespace BoundStep

open Matrix

variable {D f : Width d → ℝ} (h : BoundStep D f)
    {x y : d → GaussRat}
include h

theorem smul (t : ℚ) (V) : D (t • V) = (t : ℝ) * D V := by
  let g : Width d →+ ℝ :=
    { toFun := D, map_add' := h.add,
      map_zero' := by simpa using h.add 0 0 }
  exact (map_rat_smul g t V).trans (Rat.smul_def ..)

/-- Bounds also on pure squares. -/
theorem square (A x) : f A ≤ f (A + Width.sq x) ∧
    f (A + Width.sq x) ≤ f A + D (Width.sq x) := by
  let y := (1 / 2 : ℚ) • x
  rw [show Width.sq x = twice y + twice y by
    unfold twice y; rw [Width.sq_smul]; module,
    h.add, ← add_assoc, ← add_assoc]
  exact ⟨(h.lower ..).trans (h.lower ..),
    (h.upper ..).trans (add_le_add_left (h.upper ..) _)⟩

theorem null (hx : D (Width.sq x) = 0) (A) : f (A + Width.sq x) = f A := by
  refine le_antisymm ?_ (h.square ..).1
  simpa [hx] using (h.square A x).2

omit h in
private theorem switch (t : ℚ) :
    Width.cross (t • x) y = Width.cross x (t • y) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  simp [Width.cross_apply, Rat.smul_def]
  ring

private theorem cross_le (hx : D (Width.sq x) = 0) (y A) :
    f A ≤ f (A + Width.cross x y) := by
  let seq : ℕ → ℚ := fun n => (n+1 : ℚ)⁻¹
  suffices b : ∀ t : ℚ, t ≠ 0 →
      f A ≤ f (A + Width.cross x y) + (t : ℝ)^2 * D (Width.sq y) by
    have lim : Filter.Tendsto (fun n => (seq n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [seq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have lim' := (((lim.pow 2).mul_const (D (Width.sq y))).const_add
      (f (A + Width.cross x y)))
    simpa using ge_of_tendsto' lim' (fun n => b (seq n) (by unfold seq; positivity))
  intro t ht
  have a := (h.square A (t⁻¹ • x + t • y)).1
  rw [show Width.sq (t⁻¹ • x + t • y) = Width.cross x y + Width.sq (t • y) +
    Width.sq (t⁻¹ • x) by
      have e : Width.cross (t⁻¹ • x) (t • y) = Width.cross x y := by
        rw [switch, inv_smul_smul₀ ht]
      rw [← e]; unfold Width.cross; abel,
    ← add_assoc, ← add_assoc, h.null (x := t⁻¹ • x)
      (by rw [Width.sq_smul, h.smul, hx, mul_zero])] at a
  have b := a.trans (h.square _ _).2
  rwa [Width.sq_smul, h.smul, Rat.cast_pow] at b

theorem cross (hx : D (Width.sq x) = 0) (y A) :
    f (A + Width.cross x y) = f A := by
  refine le_antisymm ?_ (h.cross_le hx y _)
  apply le_trans (h.cross_le hx (-y) _)
  rw [add_assoc, ← Width.cross_add_right, add_neg_cancel, Width.cross]
  simp

/-- Changing the vector by a null vector has no effect. -/
theorem move (hx : D (Width.sq (x-y)) = 0) (A) :
    f (A + Width.sq x) = f (A + Width.sq y) := by
  rw [show Width.sq x = Width.sq y + Width.sq (x-y) + Width.cross (x-y) y by
    unfold Width.cross; rw [sub_add_cancel]; abel,
    ← add_assoc, h.cross hx, ← add_assoc, h.null hx]

theorem pull {I : Type} [Fintype I] (T T' : Matrix I d GaussRat)
    (hx : ∀ x, D (Width.sq (x ᵥ* T - x ᵥ* T')) = 0)
    (W : Width I) (A) :
    f (A + W.pull T) = f (A + W.pull T') := by
  induction W using Width.sq_induction generalizing A with
  | square x => simpa using h.move (hx x) A
  | add B C ih₁ ih₂ =>
    rw [Width.add_pull, Width.add_pull, ← add_assoc, ih₂,
      add_right_comm, ih₁, add_right_comm, add_assoc]
  | neg B ih =>
    have n (V : Matrix I d GaussRat) : (-B).pull V = -(B.pull V) :=
      (Width.pullLinear ℚ V).map_neg B
    rw [n, n]
    have e := (ih (A + -(B.pull T) + -(B.pull T'))).symm
    rw [add_assoc, neg_add_cancel, add_zero, add_right_comm, add_assoc A _ (B.pull T),
      neg_add_cancel, add_zero] at e
    exact e

end BoundStep
end

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable (F : Cloth S A) (j : J) {K L : ∀ W, Sb (A W)}

variable [Measured G] [S.Tame]

theorem ask_bounds (k : Invariant A K) (l : Invariant A L) (kl : K ≤ L) (t) :
    BoundStep (F.delta j ⊤) (F.ask j K L t) :=
  ⟨F.delta_add j .top, F.ask_incr j k l kl t, F.ask_le j k l kl t⟩

theorem delta_bounds (k : Invariant A K) :
    BoundStep (F.delta j ⊤) (F.delta j K) :=
  ⟨F.delta_add j .top,
    fun W u => by rw [F.delta_add j k]; exact le_add_of_nonneg_right (F.delta_nonneg_twice j k _),
    fun W u => by
      rw [F.delta_add j k]
      exact add_le_add_right (F.delta_le_twice j k .top le_top u) _⟩

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

/-! The single-column theorem in dual-column form. See BSDRank §10.22. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

namespace Atelier
variable {G : Ac} [Abel G] [Measured G] {J : Type} {S : Atelier G J} [S.Tame]
  {a b c : J} {X Y : G} {x : S.M X} {y : S.M Y} {q : Sq X Y}

theorem PowerDuet.part {n} (h : S.PowerDuet a b c n x)
    (s : S.Part x y q) (lo : S.d b x q.lo = 0) : S.PowerDuet a b c n y := by
  induction n generalizing X Y with
  | succ n ih =>
    exact ih (x := S.plus x x) h (s.prod s) (by rw [q.prod_lo, S.d_plus,lo,add_zero])
  | zero =>
    rw [PowerDuet] at h ⊢
    intro K L kl k l t
    obtain ⟨U, z, a, c⟩ := h (q.pull_mono kl) (by rw [s.pull,k,lo,add_zero])
      (by rw [s.pull,l,lo,add_zero]) t
    have e := q.pull_push_of_mem ((q.lo_le_pull _).trans a.lo) (a.hi.trans (q.pull_le_hi _))
    rw [← e] at z a c
    rw [s.pull, lo, zero_add] at z
    exact ⟨_, z, s.tip _ a, s.tip _ c⟩

end Atelier

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

namespace Cloth

variable (F : Cloth S A) (j : J) {K L : ∀ W, Sb (A W)}

open Matrix

variable [Measured G] [S.Tame] {F} {a b c : J} {T : Matrix d d GaussRat}

section Sweep

variable (null : ∀ x, F.delta b ⊤ (Width.sq (x ᵥ* T)) = 0)
include null

private theorem on_pull (k : Invariant A K) (W) :
    F.val b (Width.pull W T) (K _) = F.val b 0 (K _) := by
  have e := (F.delta_bounds b k).pull T 0 (by simpa using null) W 0
  have n : W.pull (0 : Matrix d d GaussRat) = 0 := Subtype.ext (by simp [Width.pull])
  rw [n, zero_add, zero_add, F.delta_zero] at e
  exact sub_eq_zero.mp e

private theorem sweep (n : F.Still) (p : ∀ i, S.PowerDuet a b c i (F.m 0)) (W) :
    ∀ i, S.PowerDuet a b c i (F.m (Width.pull W T)) := by
  have z (W) : S.d b (F.m (Width.pull W T)) ⊤ = 0 :=
    (on_pull null .top W).trans (n.total _)
  have e (W u) : Width.pull (W + twice u) T = W.pull T + twice (u ᵥ* T) := by simp [twice]
  apply twice_steps (P := fun W => ∀ i, S.PowerDuet a b c i (F.m (Width.pull W T)))
    (V := 0) _ _ _ W
  · rw [Width.zero_pull]; exact p
  · intro W u ih i
    have f := (F.qu (W.pull T) (u ᵥ* T)).part
    have d' := f.total b
    have y := z (W + twice u)
    rw [e] at y ⊢
    rw [Sq.epi_hi, S.plus_top,z,y,add_zero,add_zero] at d'
    have g := ih (i+1)
    rw [Atelier.PowerDuet] at g
    exact g.part f d'.symm
  · intro W u ih i
    have g := ih (i+1)
    rw [e, Atelier.PowerDuet] at g
    exact g.part (F.sub _ _).part (by rw [Sq.mono_lo, S.d_bot])

private theorem find (n : F.Still) (w : F.Wind a b)
    (k : F.Flat K) (l : F.Flat L) (kl : K ≤ L) (W : Width d) (t) :
    ∃ P, Invariant A P ∧ F.val b 0 (P 0) = 0 ∧ K ≤ P ∧ P ≤ L ∧
      Tip (F.val a (W.pull T)) (K _) (L _) t (P _) := by
  obtain ⟨c,p,hc⟩ := w
  have g : S.PowerDuet a b c 0 _ := sweep null n p W 0
  rw [Atelier.PowerDuet] at g
  obtain ⟨U,z,left,right⟩ := g (kl _) ((on_pull null k.1 W).trans (k.zero b))
    ((on_pull null l.1 W).trans (l.zero b)) t
  have i := hc k.1 l.1 _ U (by
    rintro f lo hi (ha|hb)
    · exact ha.sendsTip lo hi left left
    · exact hb.sendsTip lo hi right right)
  obtain ⟨P,j,rfl⟩ := i
  exact ⟨P,j,(on_pull null j W).symm.trans z,
    (k.1.le_iff F.patch j _).mp left.lo, (j.le_iff F.patch l.1 _).mp left.hi,left⟩

end Sweep

private theorem at_sym {U : Matrix d d GaussRat}
    (k : Invariant A K) (m : ∀ x,
      F.delta a K (Width.sq (x ᵥ* T)) = F.delta b K (Width.sq (x ᵥ* U)))
    (W) : F.delta a K (Width.pull W T) = F.delta b K (W.pull U) := by
  induction W using Width.sq_induction with
  | square x => simpa using m x
  | add A B x y => rw [Width.add_pull, Width.add_pull, F.delta_add a k, F.delta_add b k,x,y]
  | neg A h =>
    apply add_right_cancel (b := F.delta a K (A.pull T))
    rw [← F.delta_add a k, h, ← F.delta_add b k, ← Width.add_pull, ← Width.add_pull]
    simp [F.delta_zero]

omit [S.Tame] in
private theorem flat_from_swap (n : F.Still) (d : F.Axis a b)
    {W V : Width _} {t}
    (match_ : ∀ R, Invariant A R → F.delta a R W = F.delta b R V)
    {P Q : ∀ W, Sb (A W)} (p : Invariant A P) (q : Invariant A Q)
    (zp : F.val b 0 (P 0) = 0) (zq : F.val a 0 (Q 0) = 0)
    (hp : net (F.val a W) t (Q _) ≤ net (F.val a W) t (P _))
    (hq : net (F.val b V) t (P _) ≤ net (F.val b V) t (Q _)) :
    F.Flat P := by
  refine ⟨p, d.detects _ (le_antisymm (n.nonpos ..) ?_) zp⟩
  have pp := match_ P p
  have qq := match_ Q q
  unfold delta at pp qq
  unfold net at hp hq
  rw [F.rank q W V, F.rank p W V] at hp
  linear_combination hp + hq + pp - qq - zp - zq + n.nonpos b (Q 0)

private theorem pullTip
    (project : ∀ x, F.delta a ⊤ (Width.sq (x - x ᵥ* T)) = 0)
    (k : F.Flat K) (l : F.Flat L) (kl : K ≤ L) (W t)
    {P} (p : Invariant A P) (kp : K ≤ P) (pl : P ≤ L)
    (x : Tip (F.val a (Width.pull W T)) (K _) (L _) t (P _)) :
    Tip (F.val a W) (K W) (L W) t (P W) := by
  classical
  -- Transfer via identical calls.
  have key {f} (s : BoundStep (F.delta a ⊤) f) : f W = f (W.pull T) := by
    simpa using s.pull 1 T (by simpa using project) W 0
  have calls : win (F.val a W) (K W) (L W) =
      win (F.val a (W.pull T)) (K _) (L _) :=
    funext fun t => key (F.ask_bounds a k.1 l.1 kl t)
  have charge R (r : Invariant A R) :
      net (F.val a W) t (R _) = net (F.val a (W.pull T)) t (R _) := by
    have e := key (F.delta_bounds a r)
    rwa [F.delta_net a r t, F.delta_net a r t, sub_left_inj] at e
  refine ⟨kp _,pl _,?_,?_⟩
  · unfold gain
    rw [charge P p, charge K k.1,calls]
    exact x.eq
  · rw [calls,F.rank p W (W.pull T), F.rank k.1 W (W.pull T)]
    exact x.cap

/-- Sharpness transports through duets; intended for shearing. -/
theorem drift (n : F.Still) (sharp : ∀ V, F.Sharp a V)
    (duet : ∀ i, S.PowerDuet a b c i (F.m 0))
    (project : ∀ x, F.delta c ⊤ (Width.sq (x - x ᵥ* T)) = 0)
    (first : ∀ x, F.delta b ⊤ (Width.sq (x ᵥ* T)) = 0)
    (W) : F.Sharp c W := by
  intro K L k l kl t
  have g : S.PowerDuet a b c 0 _ := sweep first n duet W 0
  rw [Atelier.PowerDuet] at g
  obtain ⟨X,_,u,v⟩ := g (kl _) ((on_pull first k.1 W).trans (k.zero b))
    ((on_pull first l.1 W).trans (l.zero b)) t
  obtain ⟨P,p,y⟩ := sharp (W.pull T) k l kl t
  have e : X = P (W.pull T) :=
    le_antisymm
      (y.ge (S.tariff ..) u.lo u.hi (u.max (S.tariff ..) y.lo y.hi))
      (u.ge (S.tariff ..) y.lo y.hi (y.max (S.tariff ..) u.lo u.hi))
  rw [e] at v
  exact ⟨P,p,pullTip project k l kl W t p.1
    ((k.1.le_iff F.patch p.1 _).mp v.lo) ((p.1.le_iff F.patch l.1 _).mp v.hi) v⟩

/-- **Single-column theorem**. Here `T` projects to directions for the
first test and `U` takes them to directions for the second. Besides the
axis hypotheses on the base model, the inputs are on *degree
increments*, while the conclusion concerns *calls* at every width. -/
theorem single (n : F.Still) (h : F.Axis a b) (T U : Matrix d d GaussRat)
    (project : ∀ x, F.delta a ⊤ (Width.sq (x - x ᵥ* T)) = 0)
    (first : ∀ x, F.delta b ⊤ (Width.sq (x ᵥ* T)) = 0)
    (second : ∀ x, F.delta a ⊤ (Width.sq (x ᵥ* U)) = 0)
    (match_ : ∀ P, Invariant A P → ∀ x,
      F.delta a P (Width.sq (x ᵥ* T)) = F.delta b P (Width.sq (x ᵥ* U)))
    (W) : F.Sharp a W := by
  classical
  intro K L k l kl t
  -- Matched widths, mirrored optimizers both work, hence are flat.
  obtain ⟨P,p,z,kp,pl,x⟩ := find first n h.left k l kl W t
  obtain ⟨Q,q,y,kq,ql,v⟩ := find second n h.right k l kl W t
  refine ⟨P,flat_from_swap n h (fun _ r => at_sym r (match_ _ r) W) p q z y
    (x.max (S.tariff ..) (kq _) (ql _)) (v.max (S.tariff ..) (kp _) (pl _)),?_⟩
  exact pullTip project k l kl W t p kp pl x

end Cloth
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
