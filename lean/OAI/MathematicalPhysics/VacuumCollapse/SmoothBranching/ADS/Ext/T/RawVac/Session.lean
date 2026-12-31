module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Drum

/-!
# Hard equations and spin

For both types of modes we can analyze the hard equations in a selected
block, reducing there to a linearization on a model field. For the pure
mode this involves a targeted quadratic convolution estimate, in two
frames.

We assume the signature of the soft solver, expressed as the availability
of approximate pp decks.

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Session

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci Horn

open scoped Band Tempo

variable [Request] [Design] [Block] [Radii.Spec] [Arts]
variable [Ridge] [Ridge.Valid] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]
variable {j : Center} {S : Session j}

/-- Requirements on a pp deck, given the soft field and pitches.
The uu entry should be minus twice the potential (before subtracting
detuning). -/
structure Matches (S : Session j) (p : Pitch) (i : Fin 2) (G : Mat) : Prop where
  deck : Solo.Deck (peak j S.δ i) i G
  real : Paired false G
  lifted : Slow (lift i S.field)
  near : Price (2*hVal+εVal) (lift i S.field - G)
  tilt : Price (2*εVal) (G (ux i) (ux i) -
    (-2) * (S.tune.potential p i + r (S.δ i)))
  spin : Price (2*hVal+3.8*τVal)
    (Solo.rotation (peak j S.δ i) i G -
      r (τZ^3 * (-2)*hZ^2) * S.tune.curl j i)

def Ready (S : Session j) (p : Pitch) :=
  ∀ i, ∃ G, S.Matches p i G

private def model (S : Session j) (k : Key) (G : Mat) :=
  key (S.dial k) G⁻¹ G (S.fret k)

private def sing (S : Session j) (k : Key) (G : Mat) :=
  hel (curl k.hand (S.dial k) (ζ j S.δ k.hand k.mode) (S.model k G))

namespace Good
variable (g : S.Good)
include g

private lemma stage {k : Key} {G}
    (d : Solo.Deck (S.dial k) k.hand G) :
    Solo.Stage (S.dial k) k.hand G k.mode
      (z j S.δ k.hand k.mode) (ζ j S.δ k.hand k.mode) (S.fret k) where
  toDeck := d
  tone := g.tone k
  gauge := S.fret_gauge k
  chord := g.chord_fret k

private lemma model_row {k : Key} {G r}
    (d : Solo.Deck (S.dial k) k.hand G)
    (h : Price r (S.fret k)) (a) :
    Price (r+hVal)
      (S.model k G (vx k.hand) a - z j S.δ k.hand k.mode * S.cord k a) := by
  rw [← g.cross]; exact (g.stage d).row_error h a

private lemma sing_cost {k : Key} {G p}
    (h : ∀ a b, Row k.hand a b → Price p ((S.measure k - S.model k G) a b)) :
    Price p (S.hear k - S.sing k G) := by
  rw [hear,sing,← map_sub,← map_sub]
  exact price_hel (price_curl _ (g.sound k) (g.tone k).inv_price
    (h _ _ (.v _)) (fun _ => h _ _ (.v _)) (fun _ _ => h _ _ (.m _ _)))

private lemma model_change {k : Key} {G G' p q} (d : Slow G) (e : Slow G')
    (h : Price p (S.fret k)) (m : Price q (G-G')) :
    Price (p+q) (S.model k G - S.model k G') :=
  diff_key (g.sound k) d.inv e.inv d.price e.price h (d.inv_sub e.toPoise m) m

private lemma recross_cost {k : Key} {G r a}
    (d : Price r ((S.measure k - S.model k G) (vx k.hand) a))
    (h : Price r (S.model k G (vx k.hand) a - z j S.δ k.hand k.mode * S.cord k a)) :
    Price r (S.recross k a) := by
  rw [Matrix.sub_apply] at d
  have e := (g.tone k).inv_price.mul (d.sub_trans h).sub_symm
  rw [zero_add,mul_sub,← mul_assoc,mul_comm _ (z ..),(g.tone k).mul,one_mul] at e
  exact e

local notation "D" => main j S.δ
local notation "Nix" => nix D S.field⁻¹ S.field
local notation "quad" => (Nix S.hard S.hard)

private lemma linearize (k : Key) :
    Price (3*loudVal) (band k.mode S.problem -
      key D S.field⁻¹ S.field (S.part k) - band k.mode quad) := by
  have f : band k.mode (wave D S.field) = 0 :=
    Matrix.ext fun a b => (g.slow.chord_wave (g.on.sound j) a b).other k.ne
  have t := price_band g.taylor k.mode
  rw [map_sub,map_sub,map_sub, f, sub_zero, band_key (g.on.sound j) g.slow,g.positive] at t
  rw [problem,map_sub,sub_right_comm _ (band _ _),sub_right_comm _ (band _ _)]
  exact t.sub ((price_band (g.proper.price_down g.silent) _).mono (by tune_time))

section Mixed

variable (k : Mix)
local notation "Kₘ" => (Key.blend k)

private lemma blend_measure :
    Price (loudVal+loudVal) (S.measure Kₘ - S.model Kₘ eta) := by
  refine Price.sub_trans (b := S.model Kₘ S.field) ?_
    ((g.model_change g.slow eta_slow (g.blend_price k) g.near).mono (by tune_time))
  have h := ((g.linearize Kₘ).mono (by tune_time)).add (price_band g.price_quad (Kₘ).mode)
  rw [sub_add_cancel,Key.mode,part] at h
  rw [measure,model,dial]
  exact h

private lemma blend_recross (a) :
    Price (1+mixVal) (S.recross Kₘ a) :=
  g.recross_cost ((g.blend_measure k _ _).mono (by tune_time))
    ((g.model_row (Solo.deck_eta (g.sound Kₘ) _) (g.blend_price k) a).mono (by tune_time))

private lemma mix_leading (s) :
    Price (mixVal+hVal)
      (S.sing Kₘ eta s + 2 * z j S.δ 0 k * z j S.δ 1 k * S.player Kₘ s) := by
  rw [sing,model,eta_inv,← S.fret_hel]
  exact (g.stage (Solo.deck_eta (g.sound Kₘ) _)).mixed (g.blend_price k)
    (fun _ c => main_v c j S.δ 1) (fun _ h => main_m_price h j S.δ) s

private lemma pluck_cost (s) :
    Price (1+mixVal) (S.pluck k s) := by
  have e : Price (1+mixVal)
      (S.hear Kₘ s + 2 * z j S.δ 0 k * z j S.δ 1 k * S.player Kₘ s) := by
    simpa only [Pi.sub_apply,← add_assoc, sub_add_cancel] using (((g.sing_cost (fun _ _ _ => g.blend_measure k _ _)) s).mono
      (show 1+mixVal ≤ _ by tune_time)).add ((g.mix_leading k s).mono (by tune_time))

  have w : Price 0 (half * ζ j S.δ 0 k * ζ j S.δ 1 k) := by
    tune_price [g,Key.both_ne k]; tune_time
  have h := w.mul e
  rw [zero_add,mul_add,← mul_assoc,mul_comm _ (2 * _ * _),g.invert,one_mul,add_comm _ (S.player _ _)] at h
  exact h

end Mixed

/-! ## Pure convolution -/

private def fee (m : ℕ+) : ℝ :=
  if m=1 then loudVal+2*hVal+3.9*τVal else loudVal+loudVal

local macro "fee_time" : tactic => `(tactic| (unfold fee; split <;> tune_time))

section

variable {i : Fin 2}

private lemma axis_floor (k : Note) (h : k i.rev = 0) :
    Price loudVal (lift i (band k S.hard)) := by
  refine Key.axis k h ?_ (fun m => ?_) (fun m => ?_)
  · rw [g.zero,map_zero]; exact .zero
  · rw [g.peak]; exact g.price_fret _
  · rw [S.band_negative,lift_cj,g.peak]
    exact fun a b => price_conj (g.price_fret _ a b)

private lemma axis_extra (k : Note) (h : k i.rev = 0) :
    k i ≠ 1 → k i ≠ -1 →
    Price (loudVal+0.8*hVal) (lift i (band k S.hard)) := by
  refine Key.axis k h ?_ (fun m => ?_) (fun m => ?_)
  · rw [g.zero,map_zero]; exact fun _ _ => .zero
  · intro p _; rw [g.peak]; exact g.high_boost i (fun e => p (by simp [e,solo]))
  · intro _ n
    rw [S.band_negative,lift_cj,g.peak]
    exact fun a b => price_conj (g.high_boost i (fun e => n (by simp [e,solo])) a b)

private lemma pair_cost (slow : Slow (lift i S.field)) {a b} (r : Row i a b)
    {m k l} (e : k+l = solo i m) :
    Price (fee m) (sharp i (Nix (band k S.hard) (band l S.hard)) a b) := by
  have ei : k i + l i = m.val := by simpa [solo] using congrFun e i
  have eo : k i.rev + l i.rev = 0 := by simpa [Key.off] using congrFun e i.rev
  by_cases h : k i.rev = 0
  · have h' : l i.rev = 0 := by omega
    rw [g.on.nix g.slow slow h h' (chord_band _ _) (chord_band _ _)]
    have d := g.on.peak_sound j i
    unfold fee
    split
    · next m1 =>
      rw [m1,PNat.one_coe,Nat.cast_one] at ei
      have : (k i ≠ 1 ∧ k i ≠ -1) ∨ (l i ≠ 1 ∧ l i ≠ -1) := by omega
      rcases this with ⟨p,n⟩|⟨p,n⟩
      · exact (price_nix d slow.inv slow.price (g.axis_extra k h p n)
          (g.axis_floor l h') a b).mono (by tune_time)
      · exact (price_nix d slow.inv slow.price (g.axis_floor k h)
          (g.axis_extra l h' p n) a b).mono (by tune_time)
    · exact price_nix d slow.inv slow.price (g.axis_floor k h) (g.axis_floor l h') a b
  · by_cases p : k i = 0
    · exact (r.cost (price_nix (g.on.sound j) g.slow.inv g.slow.price
        (price_band g.price_hard _) (g.mixed (k := l) (two i (by have := m.pos; omega) (by omega))) a b)).mono
          (by fee_time)

    · exact (r.cost (price_nix (g.on.sound j) g.slow.inv g.slow.price
        (g.mixed (two i p h)) (price_band g.price_hard _) a b)).mono (by fee_time)

end

variable {p : Pitch}

section Pure
variable {i : Fin 2} {G} (t : S.Matches p i G)
variable (m : ℕ+)
local notation "k" => (Key.line i m)

include t

private lemma measure_core {a b} (r : Row i a b) :
    Price (fee m) ((S.measure k - S.model k (lift i S.field)) a b) := by
  have x := r.cost (g.linearize k a b)
  rw [map_sub,map_sub,g.on.key g.slow t.lifted (Key.off i m)
      (g.chord_part k),S.lift_part,Key.mode] at x
  rw [measure,model,dial]
  have y : Price (fee m) (sharp i (band (solo i m) quad) a b) :=
    sharp_bound (g.on.sound j) g.slow (fun _ _ e => g.pair_cost t.lifted r e)
  have z := (x.mono (by fee_time)).add y
  rw [Matrix.sub_apply,sub_add_cancel] at z
  exact z

private lemma measure_line (a b) (r : Row i a b) :
    Price (fee m) ((S.measure k - S.model k G) a b) := by
  have y := g.model_change t.lifted t.deck.toSlow (g.price_fret k) t.near
  simp only [Matrix.sub_apply] at *
  exact Price.sub_trans (g.measure_core t m r) ((y a b).mono (by fee_time))

local notation "Δ" => Horn.peak j S.δ i
local notation "zi" => z j S.δ i (solo i m)
local notation "ζi" => ζ j S.δ i (solo i m)

private lemma line_stage :
    Solo.Stage Δ i G (solo i m) zi ζi (S.fret k) :=
  g.stage («k» := k) t.deck

private lemma line_recross (a) :
    Price (1+bridgeVal i a) (S.recross k a) := by
  apply g.recross_cost ((g.measure_line t m _ _ (.v a)).mono (by
    simp only [bridgeVal]
    split <;> fee_time))
  unfold bridgeVal
  split
  · next e =>
    subst a
    rw [← g.cross, model, dial, Key.hand, Key.mode]
    exact ((g.line_stage t m).vv_error (g.price_fret k)
      ((g.trace i m).mono (by tune_time))).mono (by tune_time)
  · exact (g.model_row («k» := k) t.deck (g.price_fret k) a).mono (by tune_time)

local notation "rotat" => Solo.rotation Δ i G

private lemma line_leading (a) :
    Price (fee m)
      (S.hear k a -
        (-box Δ G⁻¹ (S.aim i m a) + 2 * rotat * zi * Screen.turn a * S.aim i m a)) := by
  refine Price.sub_trans (g.sing_cost («k» := k) (g.measure_line t m) a) ?_
  have h := (g.line_stage t m).helicity (g.price_fret k)
    ((g.trace i m).mono (by tune_time)) a
  rw [S.fret_hel,player] at h
  rw [sing,model,dial,Key.hand,Key.mode]
  exact h.mono (by fee_time)

end Pure

theorem strum_cost (ready : S.Ready p) : Price 1 S.strum := by
  constructor
  · intro a
    refine (neck a).price_pack (g.fade_recross a) ?_
    rintro (⟨i,m⟩|⟨k⟩)
    · obtain ⟨_,t⟩ := ready i
      exact g.line_recross t m a
    · exact g.blend_recross k a
  · intro b
    exact tailpiece.price_pack (g.fade_pluck.eval b) (fun k => g.pluck_cost k b)

end Good

/-! ## Scalar equation -/

namespace Good
variable (g : S.Good) {p : Pitch} {i : Fin 2} {G} (t : S.Matches p i G)
variable (m : ℕ+)
local notation "Δ" => Horn.peak j S.δ i
local notation "ω" => Solo.rotation Δ i G
local notation "ci" => count j i m
local notation "zi" => z j S.δ i (solo i m)
local notation "Φ" => (S.tune.voice i m)
local notation "β" => (S.tune.tilt i)
local notation "α" => S.gain i
local notation "F" => S.aim i m
local notation "ν" => (2*ci^2)
local notation "V" => (S.tune.potential p i)

include g

/-- Use the mode equation to certify a profile model y. -/
private lemma transfer {q : ℝ} {y}
    (h : ∀ a, Price (gainVal + q)
      (S.hear (.line i m) a - S.dialGain i m • sway β y a)) :
    Price q (S.song i m - y) := by
  have d : Price (gainVal+q)
      (S.hear (.line i m) - (S.dialGain i m • sway β y)) := h
  have e : Price q ((S.dialGain i m)⁻¹ •
      sway (-β) (S.hear (.line i m) - (S.dialGain i m • sway β y))) := by
    tune_price [d,g]; price []
  rw [map_sub,LinearMap.map_smul_of_tower,sway_inv (g.tune.slight i),
      smul_sub,inv_smul_smul₀ (g.exact_dialGain i m).ne_zero] at e
  exact e

omit g [Ridge.Valid] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] in
private lemma scalar (L : R →ₗ[KC] R) (a) :
    S.dialGain i m • sway β (fun b => L (Φ b)) a = ν • L (F a) := by
  rw [sway_comm,aim,Pi.smul_apply,Tune.score,dialGain,
      LinearMap.map_smul_of_tower,smul_smul]

omit g [Ridge.Valid] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [Ridge] in
@[local tune_rule] private lemma ii_price : Price 0 Screen.ii := Screen.price_turn 0

section Rough

local notation "z₀" => (Screen.ii * r ci)
local notation "u₀" => (-Screen.ii * r (ci * S.δ i))
local notation "kb" => ((m:ℕ) * Round.kAct j i)

omit g [Ridge.Valid] in
private lemma lap (x) : Solo.lap Δ x = r ((τZ^3)^2) * R.lap x := by
  rw [Solo.lap,lap_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [peak_m,peak_m]
  rw [pow_two,map_mul r]
  rw [Derivation.leibniz,dz_r]
  simp [mul_assoc]

omit g in
private lemma rough_id (x) :
    ν • sch kb V x = -Solo.lap Δ x + (r ν * V) * x := by
  have b : kb ≠ 0 := by
    exact mul_ne_zero (Scale.exact_m m).ne_zero (Round.kAct_exact j i).ne_zero
  have c : ν * (2*kb^2)⁻¹ = (τZ^3)^2 := by
    rw [show ci = τZ^3 * kb by unfold count carrier; ring,mul_pow,
      mul_left_comm,mul_assoc,mul_inv_cancel₀ (by exact mul_ne_zero (by norm_num) (pow_ne_zero _ b)),mul_one]
  rw [sch_eq]
  change r ν * _ = _
  rw [lap,mul_add,← mul_assoc,← map_mul,mul_neg,c,map_neg,neg_mul,mul_assoc]

include t

private lemma zeroth :
    Price (2*εVal)
      ((2*zi*u₀ - G (ux i) (ux i) * zi^2) - -(r ν * V)) := by
  have eqn : -(r ν * V) =
      2*z₀*u₀ - ((-2)*(V+r (S.δ i))) * z₀^2 := by
    rw [map_mul,map_pow,map_ofNat,map_mul]
    have ii : Screen.ii ^ 2 = -1 := Screen.turn_sq 0
    linear_combination -2 * (r ci)^2 * V * ii
  rw [eqn,pow_two,pow_two]
  refine Price.sub_trans
    (b := 2*z₀*u₀ - G (ux i) (ux i) * (z₀*z₀)) ?_ ?_
  · tune_price (cap := 10*hVal) +contrast [g,g.on.size,g.on.z_diff j i m,t.deck.price]
    tune_time
  · rw [sub_sub_sub_cancel_left,← sub_mul]
    tune_price [t.tilt.sub_symm]; tune_time

private lemma scalar_close (a) :
    Price (gainVal+(verse m + 1.8*εVal))
      (-box Δ G⁻¹ (F a) + 2 * ω * zi * Screen.turn a * F a -
        ν • sch kb V (F a)) := by
  have w : Price (gainVal+verse m) (F a) := by
    rw [aim,Pi.smul_apply]; tune_price [g]; price []
  have c := g.chord_aim i m a
  rw [rough_id,add_sub_right_comm]
  apply Price.add
  · have h := t.deck.box_leading (g.on.high j (solo_pos i m).ne') c w (peak_u c j S.δ)
    refine Price.sub_trans (b := -(Solo.lap Δ (F a) +
      (2*zi*u₀ - G (ux i) (ux i) * zi^2) * F a)) ?_ ?_
    · rw [← neg_sub']; exact h.neg.mono (by price [])
    · have e := ((g.zeroth t m).mul w).neg
      rw [sub_mul,neg_mul _ (F a)] at e
      rw [neg_add,add_sub_add_left_eq_sub, ← neg_add', ← sub_neg_eq_add _ (_ * F a)]
      exact e.mono (by price [])
  tune_price [w,t.deck.price_rotation,g]; price []

private lemma leading :
    Price (verse m + 1.8*εVal) (S.song i m - S.tune.model j p i m) := by
  apply g.transfer
  intro a
  unfold Tune.model; rw [scalar]
  refine Price.sub_trans ((g.line_leading t m a).mono ?_) (g.scalar_close t m a)
  unfold fee verse
  split <;> tune_time

end Rough

section Fine

/- The scalar correction remains exactly self-adjoint here, not just at
the order visible in the leading Schrödinger equation. -/

omit g [Ridge.Valid] in
private lemma ipp {x : R} (h : Thin x) (y) (a) :
    mass (x * Δ a y) = -mass (Δ a x * y) := by
  have e : mass (Δ a (x*y)) = 0 := mass_stroke (h.mul_right _) _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,map_add] at e
  exact eq_neg_of_add_eq_zero_left e

omit g [Ridge.Valid] in
private lemma box_adj {U : Mat} (s : U.IsSymm) {x y : R} (h : Thin x) (f : Thin y) :
    mass (x * box Δ U y) = mass (box Δ U x * y) := by
  simp only [box,Finset.mul_sum,Finset.sum_mul,map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  rw [ipp h,mul_comm _ y,ipp f,s.apply a b,mul_left_comm,
    mul_left_comm (Δ b y),mul_comm (Δ a x)]

omit g [Ridge.Valid] in
private lemma box_real {U : Mat} (h : Paired false U) (x) :
    conj (box Δ U x) = box Δ U (conj x) := by
  have d a y : conj (Δ a y) = Δ a (conj y) := (stroke_cj _ _).symm
  have r a b := (h a b).real
  simp only [box,map_sum,d,map_mul,r]

local notation "C₁" => count j i 1
local notation "ν₁" => (2*C₁^2)
local notation "z₁" => z j S.δ i (solo i 1)
local notation "Φ₁" => S.tune.voice i 1
local notation "μ" => S.tune.spin j i

private def scalarOp (g : S.Good) (i : Fin 2) (G : Mat) : R →ₗ[KC] R where
  toFun x := (2*count j i 1 ^ 2)⁻¹ • -box (Horn.peak j S.δ i) G⁻¹ x
  map_add' _ _ := by rw [Solo.box_add,neg_add,smul_add]
  map_smul' z x := by
    rw [show z • x = R.c z * x from rfl, Solo.box_scalar (g.on.peak_sound j i),← mul_neg,
      RingHom.id_apply]
    exact smul_comm _ z _

private lemma op_eq (x) :
    ν₁ • scalarOp g i G x = -box Δ G⁻¹ x :=
  smul_inv_smul₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ (exact_count ..).ne_zero)) _

include t

private lemma op_adj {x y} (h : Thin x) (f : Thin y) :
    mass (conj x * scalarOp g i G y) =
      mass (conj (scalarOp g i G x) * y) := by
  change mass (conj x * (R.c (KC.ofK ν₁⁻¹) * _)) =
    mass (conj (r ν₁⁻¹ * _) * y)
  rw [map_mul (starRingEnd _),(Echo.real_const _).real,map_neg,
      box_real (t.real.inv t.deck.toPoise),
      mul_left_comm,mass_c_mul,mul_neg,map_neg,
      box_adj t.deck.symm.inv h.cj f,mul_assoc,neg_mul]

  rw [← map_neg mass,← mass_c_mul]; rfl

local notation "z₀₁" => (Screen.ii * r C₁)
local notation "b₀" => (τZ^3 * (-2)*hZ^2)
local notation "ω₀" => (r b₀ * S.tune.curl j i)

omit t g in
private lemma spin_unit :
    r ν₁ * μ = 2 * ω₀ * z₀₁ * Screen.ii := by
  have k : Round.kAct j i ≠ 0 := (Round.kAct_exact j i).ne_zero
  have e : ν₁ * (2*hZ^2/Round.kAct j i) = -2 * b₀ * C₁ := by
    simp only [count,carrier,PNat.one_coe,Nat.cast_one,one_mul]
    field_simp
  rw [Tune.spin]
  change r ν₁ * (r _ * _) = _
  rw [← mul_assoc, ← map_mul, e, map_mul r, map_mul r (-2), map_neg,map_ofNat]
  have u : Screen.ii ^ 2 = -1 := Screen.turn_sq 0
  linear_combination -2 * ω₀ * r C₁ * u

private lemma spin_close (a : Fin 2) :
    Price (2*hVal+3.8*τVal)
      (2 * ω * z₁ * Screen.turn a - r ν₁ * (if a=0 then μ else -μ)) := by
  have e : r ν₁ * (if a=0 then μ else -μ) = 2 * ω₀ * z₀₁ * Screen.turn a := by
    unfold Screen.turn
    split
    · exact spin_unit
    · rw [mul_neg,spin_unit,mul_neg _ Screen.ii]
  rw [e]
  refine Price.sub_trans (b := 2 * ω * z₀₁ * Screen.turn a) ?_ ?_

  · rw [← sub_mul,← mul_sub]
    tune_price [g.on.z_diff j i 1,t.deck.price_rotation]; tune_time
  · rw [← sub_mul,← sub_mul,← mul_sub]
    tune_price [t.spin]; tune_time

local notation "X" => (fun a => scalarOp g i G (Φ₁ a))
local notation "Y" => kick β μ Φ₁

private lemma fine_equation :
    Price (2*hVal+2.8*τVal) (S.song i 1 - (X + Y)) := by
  apply g.transfer
  intro a
  refine Price.sub_trans ((g.line_leading t 1 a).mono (by
    rw [fee,ite_eq_left rfl]; tune_time)) ?_
  rw [map_add,Pi.add_apply,smul_add,scalar,g.op_eq,add_sub_add_left_eq_sub,
    kick,sway_right (g.tune.slight i)]
  have e := (g.spin_close t a).mul (g.price_aim i 1 a)
  have f : r ν₁ * (if a=0 then μ else -μ) * S.aim i 1 a =
      S.dialGain i 1 • ((if a=0 then μ else -μ) * sway β Φ₁ a) := by
    rw [dialGain,aim,Pi.smul_apply,Tune.score]
    change _ * (r _ * _) = r _ * _
    rw [map_mul r ν₁,mul_mul_mul_comm]
  rw [sub_mul,f] at e
  exact e.mono (by tune_time)

omit g t [Ridge] [Ridge.Valid] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private lemma wr_sub (x y z) :
    wr x (y-z) = wr x y - wr x z := by
  simp only [wr,Pi.sub_apply,map_sub,mul_sub,sub_mul]
  abel

private lemma fine [Soft.LogTheory] :
    Price (2*hVal + 3.5*τVal)
      (S.tune.wronskian S.song i - wr Φ₁ Y) := by
  have sym : wr Φ₁ X = 0 := by
    rw [wr,map_sub,g.op_adj t (g.tune.soft _ _ _) (g.tune.soft _ _ _),sub_self]
  rw [Tune.wronskian,← wr_sub,← sub_zero (wr _ _),← sym, ← wr_sub,sub_sub,add_comm Y]
  unfold wr
  tune_price [g.fine_equation t,g]; tune_time

end Fine

theorem fidelity [Soft.LogTheory] (r : S.Ready p) :
    S.tune.Fidelity j p S.song where
  toSung := g.sung
  leading i m := (r i).elim fun _ t => g.leading t m
  fine i := (r i).elim fun _ t => g.fine t

end Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Session
