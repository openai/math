module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.Heat

/-!
# Optimal paths and their shadows

At fixed temperature t we optimize cost on stable admissible boards
(best in the only sense we need, against rescaled continuations).
A sequence of such optimizers in the zero-temperature limit gives a
shadow lattice. It keeps those cuts satisfying a first-order cheapness
criterion, and remembers valuation limits and a residual tax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
universe uL

open BSD.P2 BSD.P2.SimpleScore
open Filter hiding map_inf map_sup map_top map_bot
open scoped Topology

namespace Setup

variable {s : Setup.{uL}} {t : ℝ}

namespace Board

variable (B : s.Board)

/-- Largest admissible family, by union of all. -/
def Valid (t : ℝ) : Prop :=
  ∃ F, Game t F ∧ F B

lemma valid_game : Game t (fun B : s.Board => B.Valid t) where
  pass := by rintro B ⟨_, h, hB⟩; exact h.pass B hB
  extend := by
    rintro B ⟨_, h, hB⟩
    obtain ⟨U, R, hp, hc⟩ := h.extend B hB
    exact ⟨U, R, ⟨_, h, hp⟩, fun c hc' => by
      obtain ⟨H, hm, hv⟩ := hc c hc'
      exact ⟨H, hm, _, h, hv⟩⟩

structure Best (t : ℝ) : Prop where
  valid : B.Valid t
  stable : B.Stable t
  bound : B.b ≤ 2*B.d
  growth (c : ℝ) (hc : s.Scale c) (C : s.Board) :
    C.Valid t → C.Stable t → C.b = B.b * s.factor (t*c) →
    C.cost - B.cost ≤ s.r*s.θ*(1/2+2*s.δ) * (B.d*(t*c)^2)

variable {B}

lemma Best.pass (h : B.Best t) : B.Pass := valid_game.pass _ h.valid

lemma Best.pad (h : B.Best t) {U : Arena.{uL}} (R : Rect B.amb.vol s.probe.vol U.vol)
    (hv : (B.pad U R).Valid t) : (B.pad U R).Best t where
  valid := hv
  stable := h.stable.pad R
  bound := by rw [d_pad]; exact h.bound
  growth c hc C := by
    rw [cost_pad, d_pad]
    exact h.growth c hc C

end Board

/-! ### Limits -/

abbrev cold : Filter ℕ := (Ultrafilter.of atTop).toFilter

lemma cold_tendsto {f g h : ℕ → ℝ} {a c : ℝ} (hf : Tendsto f cold (𝓝 a))
    (hh : Tendsto h cold (𝓝 c)) (h1 : ∀ n, f n ≤ g n) (h2 : ∀ n, g n ≤ h n) :
    Tendsto g cold (𝓝 (cold.limUnder g)) := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := a-1) (b := c+1)).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map g) (by
      apply le_principal_iff.mpr
      change ∀ᶠ n in cold, g n ∈ Set.Icc _ _
      filter_upwards [hf.eventually_const_le (sub_one_lt _),
        hh.eventually_le_const (lt_add_one _)] with n hn hn'
      exact ⟨hn.trans (h1 n), (h2 n).trans hn'⟩)
  change Tendsto g cold (𝓝 x) at hx
  rwa [hx.limUnder_eq]

lemma cold_eq {f g : ℕ → ℝ} {x y : ℝ} (hf : Tendsto f cold (𝓝 x))
    (hg : Tendsto g cold (𝓝 y)) (h : ∀ n, f n = g n) : x = y :=
  tendsto_nhds_unique (hf.congr h) hg

structure Path (s : Setup.{uL}) where
  t : ℕ → ℝ
  tp (n) : 0 < t n
  cool : Tendsto t cold (𝓝 0)
  B : ℕ → s.Board
  best (n) : (B n).Best (t n)

namespace Path

variable (p : s.Path)

abbrev Raw := ∀ n, (p.B n).amb.L

lemma den_pos (n) : 0 < (p.B n).d * p.t n := mul_pos (p.B n).d_pos (p.tp n)

/-- Residual cost rate. -/
def rate (n) (x : (p.B n).amb.L) :=
  -(p.B n).F x / ((p.B n).d * p.t n)

lemma rate_nonneg (n x) : 0 ≤ p.rate n x :=
  div_nonneg (neg_nonneg.mpr ((p.best n).stable.base x)) (p.den_pos n).le

lemma rate_top (n) : p.rate n ⊤ ≤ s.κ := by
  apply (div_le_iff₀ (p.den_pos n)).mpr
  linear_combination (p.best n).stable.top

lemma rate_sub (n) : IsSub (p.rate n) := by
  intro x y
  unfold rate
  rw [←add_div, ←add_div]
  apply div_le_div_of_nonneg_right _ (p.den_pos n).le
  linear_combination (p.B n).F_super x y

/-- Cheap iff bounded in the ultrafilter, expressed by existence of
a real limit. -/
def Cheap (x : p.Raw) : Prop :=
  ∃ a, Tendsto (fun n => p.rate n (x n)) cold (𝓝 a)

lemma cheap_of_le {x : p.Raw} {f : ℕ → ℝ} {a} (hf : Tendsto f cold (𝓝 a))
    (hle : ∀ n, p.rate n (x n) ≤ f n) : p.Cheap x :=
  ⟨_, cold_tendsto tendsto_const_nhds hf (fun n => p.rate_nonneg n (x n)) hle⟩

lemma cheap_top : p.Cheap ⊤ := p.cheap_of_le tendsto_const_nhds p.rate_top

lemma cheap_bot : p.Cheap ⊥ := by
  use 0
  simp [rate]

lemma cheap_both {x y : p.Raw} (hx : p.Cheap x) (hy : p.Cheap y) :
    p.Cheap (x ⊓ y) ∧ p.Cheap (x ⊔ y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  constructor
  · exact p.cheap_of_le (ha.add hb) fun n =>
      (le_add_of_nonneg_right (p.rate_nonneg n _)).trans (p.rate_sub n (x n) (y n))
  · exact p.cheap_of_le (ha.add hb) fun n =>
      (le_add_of_nonneg_left (p.rate_nonneg n _)).trans (p.rate_sub n (x n) (y n))

/-- Shadow lattice. -/
def Shadow := {x : p.Raw // p.Cheap x}

instance : Lattice p.Shadow := Subtype.lattice
  (fun _ _ hx hy => (p.cheap_both hx hy).2) (fun _ _ hx hy => (p.cheap_both hx hy).1)

instance : BoundedOrder p.Shadow := Subtype.boundedOrder p.cheap_bot p.cheap_top

instance : IsModularLattice p.Shadow where
  sup_inf_le_assoc_of_le {_} y {_} h := sup_inf_le_assoc_of_le y.1 h

def eval (n) : BoundedLatticeHom p.Shadow (p.B n).amb.L where
  toFun x := x.1 n
  map_inf' _ _ := rfl
  map_sup' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp] lemma eval_mk (n x h) : p.eval n ⟨x, h⟩ = x n := rfl

lemma ext {x y : p.Shadow} (h : ∀ n, p.eval n x = p.eval n y) : x = y :=
  Subtype.ext (funext h)

lemma eval_mono (n) : Monotone (p.eval n) := OrderHomClass.monotone _

/-- Residual cost. -/
def tax (x : p.Shadow) := cold.limUnder (fun n => p.rate n (p.eval n x))

lemma tax_lim (x) :
    Tendsto (fun n => p.rate n (p.eval n x)) cold (𝓝 (p.tax x)) := by
  obtain ⟨a, ha⟩ := x.2
  change Tendsto (fun n => p.rate n (p.eval n x)) cold (𝓝 a) at ha
  rwa [tax, ha.limUnder_eq]

lemma tax_nonneg (x) : 0 ≤ p.tax x :=
  ge_of_tendsto' (p.tax_lim x) fun _ => p.rate_nonneg ..

@[simp] lemma tax_bot : p.tax ⊥ = 0 :=
  cold_eq (p.tax_lim ⊥) tendsto_const_nhds fun _ => by simp [rate]

lemma tax_top : p.tax ⊤ ≤ s.κ :=
  le_of_tendsto' (p.tax_lim ⊤) p.rate_top

lemma F_lim (x) :
    Tendsto (fun n => (p.B n).F (p.eval n x) / (p.B n).d) cold (𝓝 0) := by
  have h := (p.tax_lim x).neg.mul p.cool
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [rate, ←neg_div, neg_neg]
  have := p.tp n
  field_simp

def rawVol (l) (x : p.Raw) :=
  cold.limUnder (fun n => (p.B n).μ l (x n) / (p.B n).d)

lemma rawVol_lim (l) (x : p.Raw) :
    Tendsto (fun n => (p.B n).μ l (x n) / (p.B n).d) cold (𝓝 (p.rawVol l x)) := by
  apply cold_tendsto (a := 0) (c := 1) tendsto_const_nhds tendsto_const_nhds
  · exact fun n => div_nonneg ((p.B n).μ_nonneg ..) (p.B n).d_pos.le
  · exact fun n => (div_le_one (p.B n).d_pos).mpr ((p.best n).stable.single_le l _)

/-- Leg volumes on shadow. -/
def ν (l) (x : p.Shadow) := p.rawVol l x.1

lemma ν_lim (l x) :
    Tendsto (fun n => (p.B n).μ l (p.eval n x) / (p.B n).d) cold (𝓝 (p.ν l x)) :=
  p.rawVol_lim ..

@[simp] lemma ν_bot (l) : p.ν l ⊥ = 0 :=
  cold_eq (p.ν_lim l ⊥) tendsto_const_nhds fun _ => by simp

@[simp] lemma ν_unit : p.ν none ⊤ = 1 :=
  cold_eq (p.ν_lim none ⊤) tendsto_const_nhds fun n => div_self (p.B n).d_pos.ne'

lemma ν_sum (x) : ∑ i, p.ν (some i) x = p.ν none x := by
  have h := tendsto_finsetSum Finset.univ (fun i _ => p.ν_lim (some i) x)
  have ht : s.r*s.θ*((∑ i, p.ν (some i) x) - p.ν none x) = 0 := by
    refine cold_eq (tendsto_const_nhds.mul (h.sub (p.ν_lim none x))) (p.F_lim x) ?_
    intro n
    simp only [Board.F_eq, ←Finset.sum_div]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left s.rθ_pos.ne')

lemma ν_mix (x) : ∑ l, s.v l * p.ν l x = p.ν none x := by
  rw [s.mix, ν_sum, ← add_mul, add_comm s.θ, s.rθ, one_mul]

lemma ν_mono (l) : Monotone (p.ν l) := by
  intro x y h
  refine le_of_tendsto_of_tendsto' (p.ν_lim l x) (p.ν_lim l y) fun n =>
    div_le_div_of_nonneg_right ((p.B n).μ_mono l (p.eval_mono n h)) (p.B n).d_pos.le

lemma ν_nonneg (l x) : 0 ≤ p.ν l x :=
  (p.ν_bot l).ge.trans (p.ν_mono l bot_le)

lemma ν_mod (l) : IsMod (p.ν l) := by
  let f (l x) := s.v l * (p.ν l x / s.a l)
  have hl (l x) : Tendsto
      (fun n => s.v l * (p.B n).D l (p.eval n x) / (p.B n).d) cold (𝓝 (f l x)) := by
    refine ((tendsto_const_nhds (x := s.v l)).mul ((p.ν_lim l x).div_const _)).congr ?_
    intro n
    rw [Board.D_eq]
    ring
  have hz (x) : ∑ l, f l x = 0 :=
    cold_eq (tendsto_finsetSum _ (fun l _ => hl l x)) (p.F_lim x)
      fun _ => (Finset.sum_div ..).symm
  have hs (l) : IsSuper (f l) := by
    intro x y
    refine le_of_tendsto_of_tendsto' ((hl l x).add (hl l y))
      ((hl l (x ⊓ y)).add (hl l (x ⊔ y))) ?_
    intro n
    simp only [←add_div, ←mul_add]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((p.B n).D_super l _ _) (s.v_pos l).le) (p.B n).d_pos.le
  intro x y
  have hall : ∀ l ∈ Finset.univ, f l x + f l y = f l (x ⊓ y) + f l (x ⊔ y) := by
    apply (Finset.sum_eq_sum_iff_of_le (fun l _ => hs l x y)).mp
    simp only [Finset.sum_add_distrib, hz]
  have h := (hall l (Finset.mem_univ l)).symm
  simp only [f, ←mul_add, ←add_div] at h
  exact (div_left_inj' (s.a_ne l)).mp (mul_left_cancel₀ (s.v_pos l).ne' h)

lemma ν_vol (l) : IsVol (p.ν l) :=
  ⟨p.ν_bot _, p.ν_mono _, p.ν_mod _⟩

end Path

/-- Extension by a fresh probe; all scale trials available. -/
structure Trial (p : s.Path) where
  U : ℕ → Arena.{uL}
  R (n) : Rect (p.B n).amb.vol s.probe.vol (U n).vol
  valid (n) : ((p.B n).pad (U n) (R n)).Valid (p.t n)
  move (n c) (hc : s.Scale c) : ∃ H, s.Move (p.t n*c) H ∧
    ((p.B n).append (U n) (R n) (p.t n*c) H).Valid (p.t n)

lemma trial_exists (p : s.Path) : Nonempty (Trial p) := by
  choose U R hpad hmove using fun n => Board.valid_game.extend (p.B n) (p.best n).valid
  exact ⟨U, R, hpad, hmove⟩

namespace Trial

variable {p : s.Path} (e : Trial p)

/-- Padded path, still optimal. -/
abbrev q : s.Path where
  t := p.t
  tp := p.tp
  cool := p.cool
  B n := (p.B n).pad (e.U n) (e.R n)
  best n := (p.best n).pad (e.R n) (e.valid n)

lemma qB (n) : e.q.B n = (p.B n).pad (e.U n) (e.R n) := rfl

lemma qd (n) : (e.q.B n).d = (p.B n).d := (p.B n).d_pad _

lemma qrate_left (n x) : e.q.rate n ((e.R n).left x) = p.rate n x := by
  simp only [Path.rate]
  rw [qd]
  exact congrArg (fun y => -y / ((p.B n).d * p.t n)) ((p.B n).F_pad_left _ x)

lemma qrate_right (n x) : e.q.rate n ((e.R n).right x) =
    e.q.rate n ⊤ * s.probe.vol x := by
  unfold Path.rate
  rw [(p.B n).F_pad_right (e.R n), (p.B n).F_pad_top (e.R n)]
  ring

def old : BoundedLatticeHom p.Shadow e.q.Shadow where
  toFun x := ⟨fun n => (e.R n).left (p.eval n x),
    _, (p.tax_lim x).congr fun n => (e.qrate_left n _).symm⟩
  map_inf' _ _ := e.q.ext fun n => map_inf (e.R n).left _ _
  map_sup' _ _ := e.q.ext fun n => map_sup (e.R n).left _ _
  map_top' := e.q.ext fun n => map_top (e.R n).left
  map_bot' := e.q.ext fun n => map_bot (e.R n).left

def fresh : BoundedLatticeHom s.probe.L e.q.Shadow where
  toFun x := ⟨fun n => (e.R n).right x, _,
    ((e.q.tax_lim ⊤).mul_const (s.probe.vol x)).congr fun n => (e.qrate_right n _).symm⟩
  map_inf' _ _ := e.q.ext fun n => map_inf (e.R n).right _ _
  map_sup' _ _ := e.q.ext fun n => map_sup (e.R n).right _ _
  map_top' := e.q.ext fun n => map_top (e.R n).right
  map_bot' := e.q.ext fun n => map_bot (e.R n).right

@[simp] lemma eval_old (n x) : e.q.eval n (e.old x) = (e.R n).left (p.eval n x) := rfl

@[simp] lemma eval_fresh (n a) : e.q.eval n (e.fresh a) = (e.R n).right a := rfl

lemma ν_rect (l x a) :
    e.q.ν l (e.old x ⊓ e.fresh a) = p.ν l x * s.probe.vol a := by
  refine cold_eq (e.q.ν_lim l _) ((p.ν_lim l x).mul_const _) ?_
  intro n
  rw [qd, map_inf, eval_old, eval_fresh, (p.B n).μ_pad_rect l (e.R n)]
  ring

def rect (l) : Rect (p.ν l) s.probe.vol (e.q.ν l) :=
  ⟨e.old, e.fresh, e.ν_rect l⟩

lemma ν_old (l x) : e.q.ν l (e.old x) = p.ν l x := by
  simpa [s.probe.unit] using e.ν_rect l x ⊤

lemma ν_fresh (l a) : e.q.ν l (e.fresh a) = e.q.ν l ⊤ * s.probe.vol a := by
  rw [← map_top e.old, e.ν_old]
  simpa using e.ν_rect l ⊤ a

lemma tax_fresh (a) : e.q.tax (e.fresh a) = e.q.tax ⊤ * s.probe.vol a :=
  cold_eq (e.q.tax_lim _) ((e.q.tax_lim ⊤).mul_const _) fun n => e.qrate_right n _

lemma tax_fresh_le {a x} (h : e.fresh a ≤ x) : e.q.tax (e.fresh a) ≤ e.q.tax x := by
  refine le_of_tendsto_of_tendsto' (e.q.tax_lim _) (e.q.tax_lim _) fun n => ?_
  have hF := (p.B n).F_pad_diff_bound (e.R n) (p.best n).stable.base
    (a := a) (x := e.q.eval n x) (e.q.eval_mono n h)
  exact div_le_div_of_nonneg_right (neg_le_neg (sub_nonpos.mp hF)) (e.q.den_pos n).le

/-- Push a probe score to shadow. -/
def lift (T : SimpleScore s.probe.L) : SimpleScore e.q.Shadow := T.pushL e.fresh

lemma law_lift (l T) :
    (e.lift T).law (e.q.ν l) = e.q.ν l ⊤ • T.law s.probe.vol := by
  simp_rw [lift, law_pushL, ν_fresh, law_mul_fn]

lemma sq_lift (l T) :
    (e.lift T).sq (e.q.ν l) = e.q.ν l ⊤ * T.sq s.probe.vol := by
  simp [SimpleScore.sq, law_lift]

lemma lovasz_lift (l T) :
    (e.lift T).lovasz (e.q.ν l) = e.q.ν l ⊤ * T.lovasz s.probe.vol := by
  simp [←law_id, law_lift]

lemma tax_lift (T) :
    (e.lift T).lovasz e.q.tax = e.q.tax ⊤ * T.lovasz s.probe.vol := by
  simp [←law_id, lift, law_pushL, tax_fresh, law_mul_fn]

@[simp] lemma level_lift (T x) : (e.lift T).level x = e.fresh (T.level x) := rfl

@[simp] lemma strict_lift (T x) : (e.lift T).strict x = e.fresh (T.strict x) :=
  strict_pushL ..

@[simp] lemma lift_add (T U) : e.lift (T+U) = e.lift T + e.lift U := pushL_add ..

@[simp] lemma lift_scale (T c) : e.lift (T.scale c) = (e.lift T).scale c := pushL_scale ..

@[simp] lemma lift_const (c) : e.lift (const c) = const c := pushL_const ..

@[simp] lemma lift_zero : e.lift 0 = 0 := pushL_zero _

@[gcongr] lemma lift_mono : Monotone e.lift := fun _ _ => pushL_mono _

lemma lift_nonneg {T} (h : 0 ≤ T) : 0 ≤ e.lift T := by
  simpa using e.lift_mono h

lemma lift_le {T c} (h : T ≤ const c) : e.lift T ≤ const c := by
  simpa using e.lift_mono h

end Trial
end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
