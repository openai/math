module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.DigitBall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial

open Probe Probe.RAb _root_.CategoryTheory CategoryTheory P3.Vol Filter Topology Real
open scoped ENNReal

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound _root_.Real.Bound P2 P3 P3.CoeffMod

variable {R : Realization}

abbrev Lab (D : R.Rect) (m : ℕ) := (R.label D).obj (cyc m)
abbrev red (D : R.Rect) (m : ℕ) : Lab D 0 ⟶ Lab D m := (R.label D).map (CoeffMod.cast (dvd_zero _))

/-- Compatible reductions on two rectangles. -/
structure Reductions (D E : R.Rect) where
  map (m : ℕ) (hm : 1 < m) : Lab D m ⟶ Lab E m
  comm {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (h : m ∣ n) :
    (R.label D).map (CoeffMod.cast h) ≫ map _ hm =
    map _ hn ≫ (R.label E).map (CoeffMod.cast h)

variable {D E : R.Rect} {U : R.sat.C}

namespace Reductions

variable (F : Reductions D E)

def Small (u : ℝ) (p : Growth) : Prop :=
  ∀ v ≥ u, ∀ (m : ℕ) (hm : 1 < m), log m ≤ exp v →
    h (R.digitBall D m 4)
      ((R.digitBall E m (exp (p v))).preimage (F.map m hm)) ≤ tiny v

def Match (x : Lab D 0 U) (y : Lab E 0 U) : Prop :=
  ∀ m hm, red E m y = F.map m hm (red D m x)

variable {F} {x x' : Lab D 0 U} {y y' : Lab E 0 U}

private theorem match_zero : F.Match (U := U) 0 0 := fun _ _ => by simp

private theorem Match.add (h : F.Match x y) (h' : F.Match x' y') :
    F.Match (x+x') (y+y') := fun m hm => by simp [h m hm, h' m hm]

private theorem Match.res (h : F.Match x y) {V} (a : V ⟶ U) :
    F.Match ((Lab D 0).res a x) ((Lab E 0).res a y) :=
  fun m hm => by simpa using congrArg ((Lab E m).res a) (h m hm)

private theorem Match.uniq (h : F.Match x y) (h' : F.Match x y') : y = y' := by
  rw [← sub_eq_zero]
  apply (Lab E 0).sheaf.sep
  have g := Part.top_apply (y-y')
  rw [← R.iSup_digitBall E 0, Part.iSup_apply] at g
  apply g.mono
  rintro V a ⟨n,b⟩
  rw [PreAb.res_zero]
  apply R.digitBall_zero (dvd_zero (n+2)) (by simp) b
  simpa using congrArg ((Lab E (n+2)).res a) (sub_eq_zero.mpr
    ((h (n+2) (by omega)).trans (h' (n+2) (by omega)).symm))

variable (F)

private def domain : (Lab D 0).Part :=
  .localize (fun x => ∃ y, F.Match x y) ⟨_, match_zero⟩

private theorem generate (h : R.digitBall D 0 4 ≤ F.domain) : ⊤ ≤ F.domain := by
  have add : F.domain + F.domain ≤ F.domain := by
    rw [Part.add_le_iff]
    intro U x x' hx hx'
    unfold domain Part.localize at *
    apply (hx.and hx').mono
    rintro _ a ⟨⟨y,g⟩,y',g'⟩
    exact ⟨_, by simpa using g.add g'⟩
  rw [← R.iSup_digitBall D 0]
  refine iSup_le fun n => ?_
  induction n with
  | zero => exact (R.digitBall_mono _ _ (by norm_num)).trans h
  | succ n ih =>
    have e : R.digitBall D 0 (n+1 : ℕ) = R.digitBall D 0 n + R.digitBall D 0 1 := by
      apply R.embed_image_injective D (cyc 0)
      dsimp only
      rw [Part.image_add, R.digitBall_image, R.digitBall_image, R.digitBall_image,
        Nat.floor_natCast, Nat.floor_natCast, Nat.floor_one, Stone.Privacy.mbox_add]
    rw [e]
    exact (add_le_add ih ((R.digitBall_mono _ _ (by norm_num)).trans h)).trans add

private def Price (u : ℝ) (q : Growth) : Prop :=
  ∀ v ≥ u, ∀ {U} (x : Lab D 0 U), R.digitBall D 0 4 x →
    cost (fun a => ∃ y, F.Match ((Lab D 0).res a x) y ∧
      R.digitBall E 0 (exp (q v)) y) ≤ tiny v

variable {F} {u : ℝ} {p q : Growth}

private theorem Price.lift (h : F.Price u q) :
    ∃ f : Lab D 0 ⟶ Lab E 0,
      (∀ m hm, f ≫ red E m = red D m ≫ F.map m hm) ∧
      ∀ v ≥ u, Probe.h (R.digitBall D 0 4) ((R.digitBall E 0 (exp (q v))).preimage f)
        ≤ tiny v := by
  have lo : ⊤ ≤ F.domain := by
    apply generate
    rw [← h_eq_zero, ← nonpos_iff_eq_zero]
    apply h_le
    intro U x hx
    refine ge_of_tendsto tiny_limit ((eventually_ge_atTop u).mono fun v hv =>
      (cost_mono ?_).trans (h v hv x hx))
    rintro _ _ ⟨y,g,_⟩
    exact Loc.pure fun _ => ⟨_,g.res _⟩
  obtain ⟨f,hf,s⟩ := solve F.Match (fun a _ _ g => g.res a) match_zero
    (fun g g' j => (g.add g').uniq j)
    (fun x => (show Loc _ from lo (Part.top_apply x)).cost_zero.le)
  refine ⟨f,fun m hm => RAb.hom_ext _ _ (fun x => ?_), fun v hv => h_le fun U x hx => ?_⟩
  · exact (Lab E m).sheaf.sep ((s x).mono fun _ g => by simpa using g m hm)
  · refine (cost_mono ?_).trans (h v hv x hx)
    rintro _ _ ⟨_,g,H⟩
    rwa [Part.preimage_apply, hf g]

private theorem cast_red (D : R.Rect) {m n : ℕ} (d : m ∣ n) (x : Lab D 0 U) :
    (R.label D).map (CoeffMod.cast d) (red D n x) = red D m x := by
  rw [← comp_apply,red,← Functor.map_comp,CoeffMod.cast_cast]

private theorem shrink {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (d : m ∣ n)
    (h : red E n y = F.map _ hn (red D n x)) :
    red E m y = F.map _ hm (red D m x) := by
  rw [← cast_red E d, h, ← comp_apply, ← F.comm hm, comp_apply, cast_red]

private theorem stage (h : F.Small u p) (hx : R.digitBall D 0 4 x)
    {v : ℝ} (hv : u ≤ v) {m} (hm : 1 < m) (sm : log (m:ℕ) ≤ exp v) :
    cost (fun a => ∃ y, R.digitBall E 0 (exp (p v)) y ∧
      red E m y = F.map _ hm (red D m ((Lab D 0).res a x))) ≤ tiny v := by
  have hx' : R.digitBall D m 4 (red D m x) := by
    rw [← R.image_digitBall _ _ (dvd_zero m)]
    exact Part.mem_image _ hx
  refine cost_loc.trans ((cost_mono ?_).trans ((cost_le_h _ hx').trans (h v hv m hm sm)))
  intro V a ha
  rw [Part.preimage_apply, ← R.image_digitBall _ _ (dvd_zero m), Part.image_apply] at ha
  simpa using ha

private theorem stages (h : F.Small u p) (hx : R.digitBall D 0 4 x)
    (w : ℕ → ℝ) (hw : ∀ n, u ≤ w n) (M : ℕ → ℕ) (hm : ∀ n, 1 < M n)
    (sm : ∀ n, log (M n) ≤ exp (w n))
    (big : ∀ n, exp (p (w n)) + exp (p (w (n+1))) < M n)
    (dvd : ∀ n, M n ∣ M (n+1)) (cofinal : ∀ m : ℕ, 1 < m → ∃ n, m ∣ M n) :
    cost (fun a => ∃ y, F.Match ((Lab D 0).res a x) y ∧
      R.digitBall E 0 (exp (p (w 0))) y) ≤ ∑' n, tiny (w n) := by
  refine (cost_mono ?_).trans (cost_all_nat (fun n {_} a => ∃ y,
    R.digitBall E 0 (exp (p (w n))) y ∧
      red E _ y = F.map _ (hm n) (red D _ ((Lab D 0).res a x))) _ ?_ ?_)
  · intro V a g
    choose y b eqn using g
    have e (n) : y 0 = y n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        refine ih.trans (R.digitBall_inj (dvd_zero (M n)) (exp_pos _).le
          (exp_pos _).le ?_ (b _) (b _) ?_)
        · exact (Nat.floor_lt (by positivity)).mpr (big n)
        · exact (eqn n).trans (shrink _ _ (dvd n) (eqn _)).symm
    refine ⟨y 0,fun m m1 => ?_, b 0⟩
    obtain ⟨n,d⟩ := cofinal m m1
    rw [e n]
    exact shrink _ _ d (eqn n)
  · rintro n V W a b ⟨y,g,t⟩
    exact ⟨_, (R.digitBall _ _ _).res b g,
      by simpa using congrArg ((Lab E _).res b) t⟩
  · intro n V a
    simpa using stage h ((R.digitBall D 0 4).res a hx) (hw n) (hm n) (sm n)

private theorem fact_bounds (n : ℕ) :
    ((n:ℝ) - 1) * log 2 ≤ log n.factorial ∧ log n.factorial ≤ (n:ℝ) ^ 2 := by
  have l : 0 ≤ log 2 := (log_pos (by norm_num)).le
  induction n with
  | zero => simpa
  | succ n ih =>
    by_cases zn : n = 0
    · subst n; simp
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne'), Nat.cast_succ]
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zn
    constructor
    · linarith [ih.1, log_le_log (by norm_num) (show (2:ℝ) ≤ n+1 by linarith)]
    · linarith [ih.2, log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)]

private def fac (v : ℝ) := Nat.factorial ⌊exp (2⁻¹ * v)⌋₊

private theorem ready (p : Growth) : ∀ᶠ v in atTop, 1 < fac v ∧
    log (fac v) ≤ exp v ∧ exp (p v) + exp (p (v+1)) < fac v := by
  have l : 0 < log 2 := log_pos (by norm_num)
  have p0 : Poly (fun v => v) (fun v => 3 + p (v+1) * (log 2)⁻¹) :=
    (Poly.const _ _).add ((((Poly.refl _).add (Poly.const _ _)).growth p).mul (Poly.const _ _))
  filter_upwards [p0.eventually_lt_exp_mul tendsto_id (by norm_num : 0 < (2:ℝ)⁻¹)] with v hv
  let k := ⌊exp (2⁻¹ * v)⌋₊
  replace hv := ((le_abs_self _).trans_lt hv).trans
    (show exp (2⁻¹ * v) < k+1 from Nat.lt_floor_add_one _)
  refine ⟨Nat.one_lt_factorial.mpr ?_, (fact_bounds k).2.trans ?_, ?_⟩
  · have : 1 < (k:ℝ) := by
      linarith [mul_nonneg (p.nonneg (v+1)) (inv_nonneg.mpr l.le)]
    exact_mod_cast this
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) _).trans ?_
    rw [sq, ← exp_add]
    exact le_of_eq (by congr 1; ring)
  · refine (add_le_add (exp_le_exp.mpr (p.mono (show v ≤ v+1 by linarith))) le_rfl).trans_lt ?_
    rw [← two_mul, ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_add,
      ← lt_log_iff_exp_lt (by exact_mod_cast Nat.factorial_pos k)]
    refine lt_of_lt_of_le ?_ (fact_bounds k).1
    have h : p (v+1) / log 2 < k - 2 := by rw [div_eq_mul_inv]; linarith
    linarith [(div_lt_iff₀ l).mp h]

private theorem sum_tiny (x c : ℝ) (hc : 1 ≤ c) :
    (∑' n : ℕ, tiny (x+c+n)) ≤ tiny x := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro k
  rw [tiny]
  unfold tiny
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (b := exp (-x) - exp (-(x+k))) ?_ (sub_le_self _ (exp_pos _).le)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    refine (add_le_add ih (exp_le_exp.mpr (show -(x+c+k) ≤ -(x+(k+1)) by linarith))).trans ?_
    have h : 2 * exp (-(x+(k+1))) ≤ exp (-(x+k)) := by
      refine (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith
    linarith

/-- Uniform stabilization. -/
theorem fix (R : Realization) (p : Growth) :
    ∃ q : Growth, ∀ {D E : R.Rect} (F : Reductions D E) (u : ℝ), F.Small u p →
      ∃ f : Lab D 0 ⟶ Lab E 0,
        (∀ m hm, f ≫ red E m = red D m ≫ F.map m hm) ∧
        ∀ v ≥ u, Probe.h (R.digitBall D 0 4) ((R.digitBall E 0 (exp (q v))).preimage f)
          ≤ tiny v := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp ((ready p).and (eventually_ge_atTop 1))
  have hc : 1 ≤ C := (hC C le_rfl).2
  refine ⟨p.comp (Growth.id + Growth.const C), ?_⟩
  intro D E F u h
  apply Price.lift
  intro v hv U x hx
  let s := max 0 v
  have vs : v ≤ s := le_max_right ..
  have s0 : 0 ≤ s := le_max_left ..
  let w (n : ℕ) := s+C+n
  have next (n) : w (n+1) = w n + 1 := by simp [w, add_assoc]
  have low n : s+C ≤ w n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have ready (n) := (hC (w n) (by linarith [low n])).1
  simp only [Growth.comp_apply, Growth.add_apply, Growth.id_apply, Growth.const_apply,
    abs_of_nonneg (zero_le_one.trans hc), ← show w 0 = max 0 v + C by simp [w,s]]
  refine (stages h hx w (fun n => by linarith [low n]) (fun n => fac (w n))
    (fun n => (ready n).1) (fun n => (ready n).2.1)
    (by intro n; rw [next]; exact (ready n).2.2) ?_ ?_).trans ((sum_tiny s C hc).trans
      (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (neg_le_neg vs))))
  · intro n
    rw [next]
    exact Nat.factorial_dvd_factorial (Nat.floor_mono (exp_le_exp.mpr (by linarith)))
  · intro m hm
    refine ⟨2*m,Nat.dvd_factorial (by omega) (Nat.le_floor ?_)⟩
    refine le_trans ?_ (add_one_le_exp _)
    dsimp [w]; push_cast; linarith

end Reductions
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factorial
