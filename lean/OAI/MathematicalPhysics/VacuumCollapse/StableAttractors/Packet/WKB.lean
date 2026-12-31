module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Lead
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Local WKB modules

Amplitudes with controlled symbol norms on a small spacetime slab around
a point. They form a module over the spatial PDO algebra by stencil action.
We realize pure-branch tests with arbitrary (controlled) displacement data;
this is local and does not invoke the later flight machinery.

* `ball` is a spacetime pad for amplitudes; `▶` symbol action. A wave is
  amplitude times carrier, a spacetime exponential; `p.diff` means
  differentiate the wave, record amplitude.
* `sound` = wave operator, `miss` = a factor: velocity discrepancy from the
  branch graph. By ellipticity of the opposite factor, when tuned to the
  branch a wave solution must lie on the graph (quantitative `miss_sound`).
* `realize`: pure-branch solutions via a short series in the miss.
  Thus test a symbol/product via action on such solutions (`test`).

Next: `Tint` for compatibility with PDE operations on actual wave
representatives; `Leakage` for observer rows, gauge cancellation on amplitudes
and triangular estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive FastComplex

@[expose] public section
noncomputable section

open scoped Dominance Est PD Pad.Q Price

open ER PS Pad
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Amplitude pad -/

/-- Two slope-length pairs, for summing a series on the smaller spot. -/
inductive Fog where
| outer | spot

def Fog.r : Fog → ℝ
| .outer => 0.58
| .spot => 0.63

def Fog.cap (F : Fog) (S : Scope) : ℝ := F.r * S.r

def Patch.ball {S : Scope} (P : Patch S) (F : Fog) : Pad S.K (X 4) (Fin 4) where
  cap _ := F.cap S
  cell x := S.K.Bd (-F.r * S.r) (x - P.z.1)
  thick :=
    ⟨F.cap S, fun _ _ hx hy =>
      (Patch.recenter hx).mp (hy.mono (by unfold Fog.cap; price))⟩

abbrev Patch.amp {S : Scope} (P : Patch S) := P.ball .spot

variable {S : Scope} {P : Patch S} {F : Fog}
    {x : ℋ (X 4)} {z : ℋ Z4}
    {m n : ℝ}

theorem Fog.range (P : Patch S) (F : Fog) :
    0.58 * S.r ≤ F.cap S ∧ F.cap S ≤ 0.63 * S.r := by
  cases F <;> simp only [Fog.cap, Fog.r] <;> constructor <;> cash P

theorem ball_cell :
    (P.ball F).cell x ↔ S.K.Bd (-(F.cap S)) (x - P.z.1) := by
  unfold Fog.cap
  rw [← neg_mul]
  rfl

theorem ball_self (P : Patch S) (F : Fog) : (P.ball F).cell P.z.1 :=
  ball_cell.mpr (by simp only [sub_self]; dominance)

theorem ball_box (hx : (P.ball F).cell x) : P.box (x, P.z.2) := by
  obtain ⟨hl, -⟩ := F.range P
  exact ⟨(ball_cell.mp hx).mono (by cash P), P.box_self.2⟩

theorem Patch.ball_round (P : Patch S) (F : Fog) : (P.ball F).Round := by
  intro x y hx h
  rw [ball_cell] at *
  exact (recenter hx).mp (.pi fun i => (h i).bd)

section Play

/-! ## Stencil action -/

theorem Scope.step (S : Scope) : S.plan.K.Bd 0 (1 : ℋ ℝ) := by dominance

theorem Fog.x_ok (P : Patch S) (F : Fog) : F.cap S < S.plan.d := by
  obtain ⟨-, h⟩ := F.range P
  change _ < 0.7 * S.r
  cash P

theorem Patch.k_valid (P : Patch S) : -P.ℓ < -(S.plan.d + 0) := by
  change _ < -(0.7 * S.r + 0)
  cash P

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {f : ℋ (Z4 → A)} {v : ℋ (X 4 → B)}

theorem Pad.OK.at_ball (h : P.pad.OK m f) (hx : (P.ball F).cell x) :
    S.plan.S 0 f (x, P.z.2) (F.cap S) (-P.ℓ) m := by
  obtain ⟨hl, -⟩ := F.range P
  intro y hy
  exact ((h.wide (ball_box hx)).mono (show P.d ≤ F.cap S by cash P) le_rfl le_rfl)
    y (hy.mono (by cash P))

theorem ball_shift (hx : (P.ball F).cell x)
    (hz : S.plan.inBox 0 (x, P.z.2) z) : (P.ball F).cell z.1 :=
  ball_cell.mpr ((Patch.recenter (ball_cell.mp hx)).mp
    (hz.fst.mono (neg_le_neg (F.x_ok P).le)))

theorem ball_shift_box (hx : (P.ball F).cell x)
    (hz : S.plan.inBox 0 (x, P.z.2) z) : P.box z :=
  ⟨(ball_box (ball_shift hx hz)).1, hz.snd.mono (show 0.7 * S.r + 0 ≤ _ by cash P)⟩

theorem Pad.OK.ball_lift (h : (P.ball F).OK n v) (hx : (P.ball F).cell x) :
    S.plan.S 0 (fun z : Z4 => v z.1) (x, P.z.2) (F.cap S) (-P.ℓ) n :=
  fun y hy => (h y.1 (ball_shift hx hy)).liftLeft

theorem ball_ok (hf : ∀ x : ℋ (X 4), (P.ball F).cell x →
    S.plan.S 0 f (x, P.z.2) (F.cap S) (-P.ℓ) m) :
    (P.ball F).OK m (fun x => f (x, P.z.2)) :=
  fun x hx => (hf x hx).sym.curryLeft (fun _ _ => trivial)

theorem Pad.OK.ball_spread (hf : P.pad.OK m f) (hx : (P.ball F).cell x) :
    S.K.Bd (m + P.d + -(F.cap S)) (f (x, P.z.2) - f P.z) :=
  Patch.sym_spread (f := fun x => f (x, P.z.2)) (fun _ hy =>
    (hf.wide (ball_box (ball_cell.mpr hy))).sym.curryLeft (fun _ _ => trivial))
      (ball_cell.mp hx)

def Fog.lock (F : Fog) : Arr P.pad A A (P.ball F) 0 where
  fn f x := f (x, P.z.2)
  ok := fun hf => (ball_ok (fun _ => hf.at_ball)).mono (by price)
  diff := fun _ _ => Like.of_eq (fun _ _ => Ev.all rfl)
  scale := fun _ _ _ => Like.of_eq (fun _ _ => Ev.all rfl)

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [Join A B C] [Join.OK A B C]
    {a : P.pad.Q A} {u : (P.ball F).Q B}

/-- Spatial stencil action on amplitudes. -/
def play : Pairing P.pad A B C (P.ball F) (P.ball F) where
  fn a u x := S.plan.prod 1 a (fun z => u z.1) (x, P.z.2)
  ok := fun ha hu => ball_ok fun _ hx => (ha.at_ball hx).prod (hu.ball_lift hx) S.step
  diff_left := fun _ _ _ => funext fun _ => Plan.prod_sub_left ..
  diff_right := fun _ _ _ => funext fun _ => Plan.prod_sub_right ..
  scale_left := fun _ _ _ => funext fun _ => Plan.prod_smul_left ..
  scale_right := fun _ _ _ => funext fun _ => Plan.prod_smul_right ..

scoped infixr:68 " ▶ " => play

/-- Small symbol in values (not necessarily in page norm as the
pad needn't be round) gives small action. -/
theorem play_cost (ht : a.Has f) (hc : P.pad.Cost m f) (hu : u.Bd n) :
    (a ▶ u).Bd (m + n) := by
  have h := play.has ht u.has_get
  refine h.bd (Pad.Cost.renew (fun x hx => ?_) (P.ball_round _) h.modt)
  dsimp only [play]
  exact S.plan.prod_bd S.step (fun _ hz => hc _ (ball_shift_box hx hz))
    (fun _ hz => (u.has_get.ok hu).cost _ (ball_shift hx hz))

theorem Pad.Line.run {g : ℋ (ℝ → Z4 → A)} {v : ℋ (ℝ → X 4 → B)}
    (hg : P.pad.Line m g) (hv : (P.ball F).Line n v) :
    (P.ball F).Line (m + n) (fun t => (play (P := P) (F := F)).fn (g t) (v t)) where
  ok t ht := play.ok (hg.ok t ht) (hv.ok t ht)
  plot x hx := by
    simp only [play, Plan.prod_eq, expect, ← joinB_apply]
    refine Scale.Plot.hsum_dep (a := 0) (by simpa using! bd_card S.K) (fun i _ => ?_)
    refine (Scale.Plot.const (bd_wt _ i).modt).smul
      ((hg.plot _ ?_).bilin (hv.plot _ ?_) _)
    · exact ball_shift_box hx (S.plan.inBox_left _ S.step (bd_t _ i))
    · exact ball_shift hx (S.plan.inBox_right _ _ (bd_s _ i))

theorem play_leading (ha : a.Bd m) (hu : u.Bd n) :
    (a ▶ u - F.lock a ⋅₀ u).Bd (m + n + (F.cap S - P.ℓ)) := by
  pages
  apply Pad.OK.mono _ (show m + n + (0 + F.cap S + -P.ℓ) ≤ _ by price)
  exact ball_ok (f := fun z => S.plan.prod 1 a.get (fun z => u.get z.1) z -
    Join.m (a.get z) (u.get z.1)) fun _ hx =>
    ((a.has_get.ok ha).at_ball hx).leading ((u.has_get.ok hu).ball_lift hx)
      S.step (F.x_ok P) P.k_valid

theorem slow_play {g : ℋ (X 4 → A)} (ha : a.Has (fun z => g z.1)) :
    a ▶ u = F.lock a ⋅₀ u := by
  obtain ⟨_, hf⟩ := ha.modt
  obtain ⟨_, hv⟩ := u.modt
  pages
  intro x hx
  dsimp only [play]
  refine ((hv.ball_lift hx).const_left S.step (F.x_ok P)
    (hf.cost _ (ball_box hx)).modt).congr (Ev.all ?_)
  intro
  -- On the left slot, position stays fixed.
  unfold Plan.prod
  rfl

theorem const_play (y : A) :
    Q.const P.pad y ▶ u = Q.const (P.ball F) y ⋅₀ u := by
  rw [slow_play (g := fun _ => y) (by est)]
  leafwise
  rfl

theorem play_const (y : B) :
    a ▶ Q.const (P.ball F) y = F.lock a ⋅₀ Q.const (P.ball F) y := by
  obtain ⟨_, hf⟩ := a.modt
  pages
  exact fun _ hx => (hf.at_ball hx).const_right S.step P.k_valid (by dominance)

theorem unit_play {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : (P.ball F).Q (ι → ℂ)) :
    unitMx P.pad ι ▶ u = u := by
  rw [unitMx, const_play]
  leafwise
  exact Matrix.one_mulVec _

attribute [local est high] Coin.has_one

theorem star_play {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [Join B U V] [Join.OK B U V]
    [Join C U W] [Join.OK C U W]
    [Join A V W] [Join.OK A V W]
    [Assoc A B U C V W]
    {b : P.pad.Q B} {v : (P.ball F).Q U} :
    a ⋆[(1 : Coin P)] b ▶ v = a ▶ b ▶ v := by
  obtain ⟨_, hf⟩ := a.modt
  obtain ⟨_, hg⟩ := b.modt
  obtain ⟨_, hv⟩ := v.modt
  pages
  intro x hx
  dsimp only [play]
  refine ((hf.at_ball hx).assoc (hg.at_ball hx) (hv.ball_lift hx)
    S.step (F.x_ok P) P.k_valid Assoc.law).congr (Ev.all ?_)
  intro
  -- On the right stencil slot, frequency stays locked to P.z.2.
  unfold Plan.prod
  rfl

theorem pd_lift (i : Fin 4) (f : X 4 → A) :
    pd (.inl i) (fun z : Z4 => f z.1) = fun z => pd i f z.1 := by
  funext z
  by_cases h : DifferentiableAt ℝ (fun z : Z4 => f z.1) z
  · exact pd_inl i h
  · have hn : ¬ DifferentiableAt ℝ f z.1 := fun hd => h (hd.comp z differentiableAt_fst)
    simp [pd, fderiv_zero_of_not_differentiableAt, h, hn]

theorem D_play (i : Fin 4) :
    Q.D i (a ▶ u) = Q.D (.inl i) a ▶ u + a ▶ Q.D i u := by
  obtain ⟨_, hf⟩ := a.modt
  obtain ⟨_, hv⟩ := u.modt
  pages
  apply Like.of_eq
  intro x hx
  have he := (hf.at_ball hx).pd_prod (hv.ball_lift hx) S.step (.inl i)
  have hd := ((hf.at_ball hx).prod (hv.ball_lift hx) S.step).sym.uc.diff le_top
  evt [he, hd]
  rw [pd_inl _ hd, pd_lift] at he
  exact he

theorem xi_play (N : Node P) (i : Fin 3) :
    (N.xi i).q ▶ u = Q.D i.succ u + F.lock (N.xi i).q ⋅₀ u := by
  obtain ⟨b, hv⟩ := u.modt
  pages
  intro x hx
  have he := (hv.ball_lift hx).freq_left S.step (F.x_ok P) P.freq.bd.modt i
  have aux {e : ℋ B} (h : S.plan.K.Negl e) : S.plan.K.Negl (Complex.I • e) := by dominance
  refine (aux he).congr (Ev.all ?_)
  intro
  rw [pd_lift, Complex.ofReal_one, mul_one, smul_sub, smul_sub, smul_smul,
    smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add,
    add_comm, ← Plan.prod_smul_left]
  rfl

theorem time_play {c : (P.ball F).Q ℂ} {r : ℋ (ℝ → ℂ)}
    (hc : c.Has (fun x => r (x 0))) :
    a ▶ (c ⋅₀ u) = c ⋅₀ (a ▶ u) := by
  leafwise
  change S.plan.prod 1 a.get (fun z => r (z.1 0) • u.get z.1) _ =
    _ • S.plan.prod 1 a.get (fun z => u.get z.1) _
  rw [← Plan.prod_smul_right]
  unfold Plan.prod
  apply Finset.sum_congr rfl
  intro j _
  have h (x : X 4) (v : X 3) : (x + (Dim.lift v : X 4)) 0 = x 0 :=
    show x 0 + 0 = x 0 from add_zero _
  dsimp only
  rw [h]

/-! ## Physical derivatives -/

/-- Choice of temporal frequency. Spatial frequency is fixed to patch center. -/
structure Pitch (P : Patch S) where
  τ : ℋ ℝ
  bd : S.K.Bd P.ℓ τ

namespace Pitch

variable (p : Pitch P)

def iw (F : Fog) (i : Fin 4) : (P.ball F).Ink P.ℓ ℂ where
  rep _ := Complex.I * (X.cons p.τ P.z.2 i : ℝ)
  ok := by
    apply Pad.OK.const
    cases i using Fin.cases
    · change S.K.Bd _ (Complex.I * (p.τ : ℂ))
      dominance [p.bd]
    · rename_i j
      change S.K.Bd _ (Complex.I * (P.z.2 j : ℂ))
      dominance [P.freq.bd.coord j]

def diff (i : Fin 4) : Arr (P.ball F) A A (P.ball F) P.ℓ where
  fn v x := pd i v x + (p.iw F i).rep x • v x
  ok := by
    intro v _ hv
    obtain ⟨-, h⟩ := F.range P
    exact ((hv.pd i).mono (add_le_add le_rfl (show F.cap S ≤ P.ℓ by cash P))).add
      (((p.iw F i).ok.join hv).mono (by price))
  -- Reduce linearity on representatives to that for D; multiplication exactly linear.
  diff hv hw x hx := by
    simpa only [Pi.sub_apply, smul_sub, add_sub_add_comm, sub_self, add_zero, Q.D] using
      (Q.D i).diff hv hw x hx
  scale t v hv x hx := by
    refine ((Q.D i).scale t hv x hx).congr (Ev.all ?_)
    intro
    simp only [Pi.smul_apply, smul_add, smul_comm _ t, add_sub_add_right_eq_sub, Q.D]

theorem diff_eq (i : Fin 4) :
    p.diff i u = Q.D i u + (p.iw F i).q ⋅₀ u := by
  leafwise
  rfl

theorem diff_play (i : Fin 4) :
    p.diff i (a ▶ u) = Q.D (.inl i) a ▶ u + a ▶ p.diff i u := by
  rw [diff_eq, diff_eq, D_play, Pairing.add_right]
  rw [time_play (r := fun _ => Complex.I * (X.cons p.τ P.z.2 i : ℝ))
    (p.iw F i).has, add_assoc]

theorem diff_x (N : Node P) (i : Fin 3) :
    p.diff i.succ u = (N.xi i).q ▶ u := by
  rw [xi_play, diff_eq]
  leafwise
  rfl

theorem diff_scalar (i : Fin 4) (t : (P.ball F).Q ℂ) :
    p.diff i (t ⋅₀ u) = Q.D i t ⋅₀ u + t ⋅₀ p.diff i u := by
  rw [diff_eq, diff_eq, Q.D_point, Pairing.add_right, add_assoc]
  have hc (a b : (P.ball F).Q ℂ) : a ⋅₀ (b ⋅₀ u) = b ⋅₀ (a ⋅₀ u) := by
    leafwise
    exact smul_comm ..
  rw [hc]

end Pitch

end Play

/-! ## Factorization on a pitch -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_play (r : P.pad.Q ℂ) (u : (P.ball F).Q (ι → ℂ)) :
    (r ⋅₀ unitMx _ ι) ▶ u = r ▶ u := by
  rw [← Coin.const_right (1 : Coin P), star_play, unit_play]

theorem play_axis {r : P.pad.Q ℂ} {M : P.pad.Q (Mx ι ι)}
    (hr : r.Bd P.ℓ)
    (hM : (M - r ⋅₀ unitMx _ _).Bd (F.cap S))
    {u : (P.ball F).Q (ι → ℂ)} (hu : u.Bd m) :
    (M ▶ u - F.lock r ⋅₀ u).Bd (m + F.cap S) := by
  rw [← sub_add_sub_cancel _ ((r ⋅₀ unitMx _ ι) ▶ u), ← Pairing.sub_left, scalar_play]
  est [play_leading hr hu]; price

namespace Node

variable (N : Node P) (L : Rule ι) (p : Pitch P)
variable {u : (P.ball F).Q (ι → ℂ)}

theorem play_vel (hu : u.Bd m) :
    (N.vel L 1 ▶ u - F.lock N.rho.q ⋅₀ u).Bd (m + F.cap S) := by
  obtain ⟨h, -⟩ := F.range P
  apply play_axis N.rho.bd _ hu
  rw [← root, ← N.vel_zero L]
  exact (N.vel L).one_sub.mono (by cash P)

theorem play_a1 (hu : u.Bd m) :
    (N.a1 L 1 ▶ u - F.lock N.sigma.q ⋅₀ u).Bd (m + F.cap S) := by
  obtain ⟨h, -⟩ := F.range P
  apply play_axis N.sigma.bd _ hu
  rw [a1, Coin.push_one, add_sub_cancel_left]
  est; cash P

/-- Pitch tuned to the root at patch center (up to growth exponent b). -/
def tuned (p : Pitch P) (b : ℝ := 0.82 * S.r) : Prop :=
  S.K.Bd b (p.τ + N.g.ham P.z)

theorem ham_bd : S.K.Bd P.ℓ (N.g.ham P.z) := by
  have h : S.K.Bd P.ℓ (-Complex.I * (N.g.ham P.z : ℂ)) :=
    N.rho.ok.cost _ P.box_self
  intro b hb
  simpa using h b hb

def pitch : Pitch P := ⟨_, N.ham_bd.neg⟩

theorem tuned_pitch (b : ℝ := 0.82 * S.r) : N.tuned N.pitch b := by
  simp only [tuned, pitch, neg_add_cancel]
  dominance

omit [DecidableEq ι] in
theorem tune_diff {b : ℝ} (hp : N.tuned p b) (hb : F.cap S ≤ b) (hu : u.Bd m) :
    (p.diff 0 u - F.lock N.rho.q ⋅₀ u).Bd (m + b) := by
  have he : ((p.iw F 0).q - F.lock N.rho.q).Bd b := by
    apply Q.Has.bd (by est)
    apply Pad.Cost.renew _ (P.ball_round _)
    · exact (Pad.OK.subMax (p.iw _ _).ok ((F.lock).ok N.rho.ok)).modt
    intro x hx
    change S.K.Bd b (Complex.I * (p.τ : ℂ) - N.g.rho (x, P.z.2))
    have hg : S.K.Bd b (Complex.I * (p.τ : ℂ) - N.g.rho P.z) := by
      have : S.K.Bd b (Complex.I * ((p.τ + N.g.ham P.z : ℝ) : ℂ)) := by
        unfold tuned at hp; dominance
      simpa [mul_add, Glass.rho] using this
    obtain ⟨hl, -⟩ := F.range P
    have hs : S.K.Bd b (N.g.rho (x, P.z.2) - N.g.rho P.z) :=
      (N.rho.ok.ball_spread hx).mono (by cash P)
    simpa only [sub_sub_sub_cancel_right] using hg.sub hs
  rw [p.diff_eq, add_sub_assoc, ← Pairing.sub_left]
  have hd : (Q.D 0 u).Bd (m + F.cap S) := Arr.bd _ hu
  est; price

def miss (u : (P.ball F).Q (ι → ℂ)) := p.diff 0 u - N.vel L 1 ▶ u

def sound (u : (P.ball F).Q (ι → ℂ)) :=
  p.diff 0 (p.diff 0 u) - (N.a0 L 1 ▶ u + N.a1 L 1 ▶ p.diff 0 u)

theorem sound_factor :
    N.sound L p u =
      p.diff 0 (N.miss L p u) + (N.vel L 1 - N.a1 L 1) ▶ (N.miss L p u) := by
  rw [sound, miss, ← N.ric L, Coin.push_one, Pairing.add_left, star_play,
      Arr.sub, p.diff_play, Pairing.sub_right]
  simp only [Pairing.sub_left]
  abel

theorem pitch_miss (hu : u.Bd m) : (N.miss L N.pitch u).Bd (m + F.cap S) := by
  simpa only [miss, sub_sub_sub_cancel_right] using
    (N.tune_diff _ (N.tuned_pitch _) le_rfl hu).sub (N.play_vel L hu)

theorem sound_miss (hu : (N.miss L p u).Bd m) :
    (N.sound L p u).Bd (m + P.ℓ) := by rw [sound_factor]; est; price

/-- Away from the opposite root: wave error controls velocity error.
The opposite factor is the gap (multiplication), plus an operator
of strictly lower order: `tune_diff`, `play_vel`, `play_a1`.
Invert the gap pointwise and bootstrap. -/
theorem miss_sound (hp : N.tuned p) (hu : (N.sound L p u).Bd m) :
    (N.miss L p u).Bd (m - P.ℓ) := by
  apply Q.improve (P.ℓ - 0.82 * S.r) (by cash P)
  intro b hv
  let v := N.miss L p u
  change v.Bd _ at hv ⊢
  rw [sound_factor, Pairing.sub_left] at hu
  change (p.diff 0 v + (N.vel L 1 ▶ v - N.a1 L 1 ▶ v)).Bd _ at hu
  let r := F.lock N.rho.q
  let s := F.lock N.sigma.q
  obtain ⟨-, hf⟩ := F.range P
  have he : ((r + r - s) ⋅₀ v).Bd (max m (b + 0.82 * S.r)) := by
    dsimp only [r, s]
    rw [Pairing.sub_left, Pairing.add_left]
    exact (hu.subMax ((N.tune_diff p hp (by cash P) hv).addMax
      ((N.play_vel L hv).sub (N.play_a1 L hv)))).reframe (by abel) (by cash P)
  have hi : F.lock N.den.q ⋅₀ ((r + r - s) ⋅₀ v) = v := by
    dsimp only [r, s]
    pages
    apply Like.of_eq
    intro x hx
    evt [N.reg (ball_box hx)] with h
    exact inv_smul_smul₀ h.gap_ne (v.get x)
  rw [← hi]
  est; price

/-- Exact pure-branch relation, modulo negligible errors. -/
def Graph (u : (P.ball F).Q (ι → ℂ)) : Prop :=
  p.diff 0 u = N.vel L 1 ▶ u

theorem graph_miss : N.Graph L p u ↔ N.miss L p u = 0 := sub_eq_zero.symm

section
variable {N L p}

theorem Graph.miss_zero (h : N.Graph L p u) : N.miss L p u = 0 := (N.graph_miss L p).mp h

theorem Graph.sound_zero (h : N.Graph L p u) : N.sound L p u = 0 := by
  rw [sound_factor, h.miss_zero, Arr.zero, Pairing.zero_right, add_zero]

end

theorem graph_of_sound (hp : N.tuned p) (h : N.sound L p u = 0) :
    N.Graph L p u :=
  (N.graph_miss L p).mpr (Q.separated fun m =>
    (N.miss_sound L p hp (m := m + P.ℓ) (by rw [h]; exact Q.bd_zero)).mono (by price))

theorem miss_clock {c : (P.ball F).Q ℂ} {r : ℋ (ℝ → ℂ)}
    (hc : c.Has (fun x => r (x 0))) :
    N.miss L p (c ⋅₀ u) = Q.D 0 c ⋅₀ u + c ⋅₀ N.miss L p u := by
  rw [miss, miss, time_play hc, p.diff_scalar, Pairing.sub_right, add_sub_assoc]

theorem miss_add (u v : (P.ball F).Q (ι → ℂ)) :
    N.miss L p (u + v) = N.miss L p u + N.miss L p v := by
  simp only [miss, Arr.add, Pairing.add_right, add_sub_add_comm]

end Node

/-! ## Local realization

We sum `Σᵢ (t₀−t)ⁱ/i! missⁱ u`, where t₀ is the center time.
Since only the bare time derivative sees these powers, the result solves
`miss = 0`. Iterates on the outer ball lose `.58 r` per step; restricting
to the spot, powers gain `.63 r`, giving a summable series in the filtration.
-/

open Fog

-- Divided powers on the spot. Also allow custom factorial index,
-- to factor off a time power (to match the prescribed Cauchy value).

def tick (P : Patch S) (j k : ℕ) : ℋ (ℝ → ℂ) :=
  fun t => (k.factorial : ℂ)⁻¹ * ((P.z.1 0 - t : ℝ) : ℂ) ^ j

theorem ball_lag (P : Patch S) (F : Fog) :
    (P.ball F).OK (-F.cap S) (fun x => P.z.1 - x) := by
  intro x hx
  change S.K.Sym (F.cap S) (-(F.cap S)) _ _
  refine (Gauge.Drift.sub (g := fun x => x) (.const P.z.1) ?_).sym (by
    simpa only [neg_sub] using (ball_cell.mp hx).neg.dom)
  exact Gauge.Drift.of_linear (.id ℝ _) (fun i => by dominance)

def clock (P : Patch S) (j : ℕ) (k : ℕ := j) :
    P.amp.Ink (-spot.cap S * j) ℂ where
  rep x := tick P j k (x 0)
  ok := by
    intro x hx
    have h := (((ball_lag P spot x hx).coord 0).clm Complex.ofRealCLM).pow j
    exact (h.clm (ContinuousLinearMap.mul ℝ _ (k.factorial : ℂ)⁻¹)).mono (by dominance)

theorem clock_time {j : ℕ} :
    (clock P j).q.Has (fun x => tick P j j (x 0)) :=
  (clock P j).has

theorem D_clock (P : Patch S) (j : ℕ) :
    Q.D 0 (clock P (j + 1)).q = -(clock P j).q := by
  leafwise
  dsimp only [Q.D, clock, tick]
  pdiff
  rw [show axis (X 4) 0 0 = 1 from rfl, Nat.factorial_succ]
  have hn : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  simp only [Nat.cast_mul, Nat.add_sub_cancel, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hn, mul_neg, mul_one]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

theorem clock_zero (u : P.amp.Q A) :
    (clock P 0).q ⋅₀ u = u := by
  leafwise
  change (((0 : ℕ).factorial : ℂ)⁻¹ * (_ : ℂ) ^ 0) • _ = _
  simp

theorem clock_roll (j : ℕ) (u : P.amp.Q A) :
    (clock P 1).q ⋅₀ ((clock P j (j+1)).q ⋅₀ u) = (clock P (j+1)).q ⋅₀ u := by
  leafwise
  change (_ : ℂ) • (_ : ℂ) • _ = (_ : ℂ) • _
  dsimp only [clock, tick]
  rw [smul_smul, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    pow_succ', mul_left_comm]

def narrow : Arr (P.ball .outer) A A P.amp 0 where
  fn v := v
  ok := by
    intro v m hv
    have h : Fog.outer.cap S ≤ Fog.spot.cap S := by
      simp only [Fog.cap, Fog.r]; cash P
    intro x hx
    have ho := hv.tune (c := P.amp.cap) (fun _ => h)
    exact (ho.mono (show m ≤ m + 0 by price)) x
      (ball_cell.mpr ((ball_cell.mp hx).mono (neg_le_neg h)))
  diff := fun _ _ => .refl
  scale := fun _ _ _ => .refl

theorem Patch.amp_width (P : Patch S) : P.amp.Width S.width := by
  have h : Fog.spot.cap S ≤ S.width := by
    simp only [Fog.cap, Fog.r, Scope.width]; cash P
  exact ⟨fun _ => h, fun _ _ hx hy => ball_cell.mpr
    ((recenter (ball_cell.mp hx)).mp (hy.mono (neg_le_neg h)))⟩

-- Completeness in a form giving series tails.

theorem tails [CompleteSpace A] (v : ℕ → P.amp.Q A) {d : ℝ}
    (hd : 0 < d)
    (hv : ∀ i, (v i).Bd (m - d * i)) :
    ∃ z : ℕ → P.amp.Q A, (∀ i, (z i).Bd (m - d * i)) ∧
      ∀ i, z i = v i + z (i+1) := by
  let w (i : ℕ) := ∑ j ∈ Finset.range i, v j
  have step i : w (i+1) = w i + v i := Finset.sum_range_succ ..
  have hb (i) : (w i).Bd m := by
    induction i with
    | zero => simpa only [w, Finset.range_zero, Finset.sum_empty] using Q.bd_zero
    | succ i hi =>
      rw [step]
      exact hi.add ((hv i).mono (sub_le_self _ (by positivity)))
  have hs : P.amp.Stair m d (fun i => (w i).get) :=
    ⟨hd, fun i => (w i).has_get.ok (hb i),
      fun i => ((w _).has_get.sub (w _).has_get).ok (by rw [step, add_sub_cancel_left]; exact hv i)⟩
  obtain ⟨hu, h⟩ := hs.limit_ok le_rfl P.amp_width S.powers_zoom
  have he := Q.has_make hu.modt
  refine ⟨_, fun i => (he.sub (w i).has_get).bd (h i), fun i => ?_⟩
  rw [step]
  abel

end

namespace Node

variable (N : Node P) (L : Rule ι)

theorem miss_narrow (p : Pitch P) (u : (P.ball .outer).Q (ι → ℂ)) :
    N.miss L p (narrow u) = narrow (N.miss L p u) := by
  unfold miss
  leafwise
  rfl

theorem realize_of_seq (v : ℕ → P.amp.Q (ι → ℂ))
    (vb : ∀ i, (v i).Bd (m + outer.cap S * i))
    (hs : ∀ i, N.miss L N.pitch (v i) = v (i+1)) :
    ∃ w : P.amp.Q (ι → ℂ), (v 0 + (clock P 1).q ⋅₀ w).Bd m ∧
      N.Graph L N.pitch (v 0 + (clock P 1).q ⋅₀ w) := by
  have hg : 0 < spot.cap S - outer.cap S := by simp only [Fog.cap, Fog.r]; cash P
  obtain ⟨w, hb, hw⟩ := tails (m := m + outer.cap S)
    (fun i => (clock P i (i+1)).q ⋅₀ v (i+1))
    hg (fun i => by est [vb (i+1)]; push_cast; price)
  refine ⟨w 0, ?_, ?_⟩
  · est [vb 0, hb 0]; push_cast; price
  -- Telescoping: the miss can be pushed arbitrarily far into the tail.
  have e (i : ℕ) :
      N.miss L N.pitch (v 0 + (clock P 1).q ⋅₀ w 0) =
      (clock P i).q ⋅₀ v (i+1) + N.miss L N.pitch ((clock P 1).q ⋅₀ w i) := by
    induction i with
    | zero => rw [miss_add, hs, clock_zero]
    | succ i hi =>
      rw [hi, hw i, Pairing.add_right, clock_roll, miss_add, miss_clock _ _ _ clock_time,
          D_clock, hs, Pairing.neg_left]
      abel
  rw [graph_miss]
  apply Q.separated
  intro b
  obtain ⟨i, _, hi⟩ := late (m + outer.cap S) b hg 0
  rw [e i]
  refine Q.Bd.add ?_ ?_
  · est [vb (i+1)]; push_cast; price
  · exact (N.pitch_miss L (Pairing.bd Q.point (clock P 1).bd (hb i))).mono (by push_cast; price)

/-- Extend the center-slice data of any outer page to a graph solution on the spot. -/
theorem realize {u : (P.ball .outer).Q (ι → ℂ)} (hu : u.Bd m) :
    ∃ w : P.amp.Q (ι → ℂ), (narrow u + (clock P 1).q ⋅₀ w).Bd m ∧
    N.Graph L N.pitch (narrow u + (clock P 1).q ⋅₀ w) := by
  let v (i : ℕ) := (N.miss L N.pitch)^[i] u
  have vs i : v (i+1) = N.miss L N.pitch (v i) := Function.iterate_succ_apply' ..
  have vb (i) : (v i).Bd (m + outer.cap S * i) := by
    induction i with
    | zero => simpa [v]
    | succ i ih =>
      rw [vs]
      exact (N.pitch_miss L ih).mono (by push_cast; price)
  refine N.realize_of_seq L (fun i => narrow (v i)) (fun i => by est [vb i]; price) ?_
  intro i
  rw [vs, miss_narrow]

/-- Test the symbol by pure branch solutions, with an optional matrix of
initial data composed on the right. -/
theorem test {j k : Type} [Fintype j] [Fintype k]
    (a : P.pad.Q (Mx j ι)) (b : P.pad.Q (Mx ι k))
    (hb : b.Bd n)
    (ht : ∀ u : P.amp.Q (ι → ℂ), u.Bd n → N.Graph L N.pitch u → (a ▶ u).Bd m)
    {f : ℋ (Symbol j k)} (hf : (a ⋆[(1 : Coin P)] b).Has f) :
    S.K.Bd m (f P.z) := by
  classical
  have col (y : k → ℂ) : S.K.Bd m ((f P.z).mulVec y) := by
    obtain ⟨w, hg, hw⟩ := N.realize L (m := n) (u := b ▶ Q.const _ y) (by est; price)
    have h := ht _ hg hw
    rw [Pairing.add_right, time_play clock_time,
        show narrow (b ▶ Q.const _ y) = b ▶ Q.const P.amp y from by leafwise; rfl,
        ← star_play, play_const] at h
    pages at h
    have hh := h.cost _ (ball_self P .spot)
    refine hh.congr (Ev.all ?_)
    intro
    change (f P.z).mulVec y + ((clock P 1).rep P.z.1) • _ = _
    -- The tick vanishes at patch center.
    simp [clock, tick]
  change S.K.Bd m (fun i l => f P.z i l)
  exact .pi fun i => .pi fun l => by
    simpa using! (col (Pi.single l 1)).coord i

end Node

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
