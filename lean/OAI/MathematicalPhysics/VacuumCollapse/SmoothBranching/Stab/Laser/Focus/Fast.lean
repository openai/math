module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Slow

/-!
# Fast coefficients at focus

[V] L4 and the coefficient part of L5.3. We pan with the fast phase,
keeping half-period parity in place of explicit Fourier expansions.
The actual spacetime coefficients are recovered at zero angle shift.

* `Rig.tuned` : panning bounds on the fast pulse at each point. Uses
  the exterior branch alternative of `Packet`.
* `Rig.bounds` : basic halo bounds, answering the first requirement
  of `Theory` on the way.
* `Rig.table` : dimensionless coefficients of (actual − slow).
  To estimate them, take the two-jet of the fast pulse and use the
  linear response formula in the previous file. Leads to
  `Rig.Point.at_beam` for the odd coefficients (all of them) as
  well as estimates for their remainder after subtracting the
  leading harmonic (`Rig.echo`).
* `Rig.quick` : uses the actual principal part. Write (actual − quick)
  on fields in two ways, advective and conservative (`Rig.Point`).
  The latter uses a potential (`Rig.toll`) which we approximate in
  turn by a harmonic, `Rig.song`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped Real
variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]
local notation "U" => (I → ℝ)
variable {C : Context P I} {W : Scale} {x : Hy X}
local notation "R" => rr W.K x
local notation "pay" => (W.K * R)⁻¹

lemma Halo.cash (hx : Halo x) (W : Scale) :
    (Focus.rr W.K x ≺ 1) ∧ (W.K⁻¹ ≲ Focus.rr W.K x) ∧
    (W.a ≺[W.sub] 1) ∧
    Ev (0 < Focus.rr W.K x ∧ 0 < W.K ∧ 0 < W.a ∧ W.a^4 = W.K⁻¹) :=
  ⟨(hx.stock W).1, (hx.stock W).2.1, W.a_sub, by
    filter_upwards [(hx.stock W).2.2, W.a_pos, W.a_pow] with i p q r
    exact ⟨p.1, p.2, q, r⟩⟩

lemma Exterior.germ_radius (e : Exterior W x) (hx : Halo x) :
    Ev (∀ᶠ y in 𝓝 x, radius y = rr W.K y) :=
  germ_outer (fun _ _ k => k.rad_eq) hx e

lemma clear_unzoom (W : Scale) (x : Hy X) :
    Soft W x 1 (unzoom 1 (W.K⁻¹ + radius x) x) := by
  unfold unzoom
  fjgrow [Magnify.time 1 (rr W.K x) x, Magnify.space 1 (rr W.K x) x, rr_size W x, W.K_pos]

/-- Local amplitude unit. -/
def ticket (W : Scale) : Hy (X → ℝ) :=
  fun y => W.a * (W.K * rr W.K y)⁻¹

lemma ticket_ne (W : Scale) : Ev (∀ y, ticket W y ≠ 0) := by
  filter_upwards [W.a_pos, W.K_pos] with i a k y
  exact mul_ne_zero a.ne' (inv_ne_zero (mul_ne_zero k.ne' (rr_pos k y).ne'))

lemma Soft.ticket_est (W : Scale) (x : Hy X) :
    Soft W x (ticket W x) (ticket W) := by
  unfold ticket
  simp only [mul_inv]
  jgrow [Lens.rr_inv_est W x]

lemma Soft.ticket_inv (W : Scale) (x : Hy X) :
    Soft W x (ticket W x)⁻¹ (fun y => (ticket W y)⁻¹) :=
  (Soft.ticket_est W x).inverse (by ugrow []) ((ticket_ne W).mono fun h => h x)

lemma Stage.Pan.spend {l : Stage W} {θ A B : Hy ℝ} {f : Hy (ℝ → X → E)}
    (h : l.Pan θ A f) (le : A ≲[W.sub] B) : l.Pan θ B f :=
  h.mono le

lemma Stage.Pan.at_center {μ : Hy (X → ℝ)} {θ A : Hy ℝ} {f : Hy (ℝ → X → E)}
    (h : (scene W x μ).Pan θ A f) : ‖f θ x‖ ≲[W.sub] A :=
  h.value

namespace Rig
variable (D : Rig W C)

def roll : Hy ((X × ℝ → E) → ℝ → X → E) :=
  fun f u y => f (D.Z y, u + W.K * D.d.phase (D.Z y))

variable {μ : Hy (X → ℝ)} {θ p A : Hy ℝ}
local notation "Pan" => Stage.Pan (scene W x μ)
local notation "here" => scene W x μ

lemma roll_est (hx : Halo x) (hp : Ev (p ≠ 0)) (hl : p ≲[W.sub] 1)
    (ha : Soft W x p⁻¹ (fun y => W.K * (D.d.phase (D.Z y) - μ y))) (θ : Hy ℝ)
    {f : Hy (X × ℝ → E)}
    (hf : ∀ n : ℕ, Profiles.ConormWF W C (D.back x) (A*p^n) f) :
    (here).Pan θ A (D.roll f) := by
  let d : Hy ℝ := W.K⁻¹ + radius (D.back x)
  have hd : Ev (d ≠ 0) := by unfold d; ugrow [rr_size W (D.back x), W.K_pos]
  let t : Hy (X → X) := fun y => unzoom 1 d (D.back x) (D.back y)
  let e : Hy (X × ℝ → X × ℝ) := fun v =>
    (t ((here).sight v), (here).angle θ v + W.K * D.d.phase (D.Z ((here).sight v)))
  let g : Hy (X × ℝ → E) := fun q =>
    f (C.χ (zoom 1 d (D.back x) q.1), q.2)
  have z : Ev ((e 0).1 = 0) := .of_forall (by intro; simp [e, t, Stage.sight])
  have hg (n : ℕ) : SmoothJetAt W.sub (A*p^n) g (e 0) :=
    (hf n ((e 0).2)).congr_point (z.mono fun h => Prod.ext h.symm rfl)
  suffices h : SmoothJetAt W.sub p⁻¹ (fun v => e v - e 0) 0 by
    apply (compose_rapid hp hl h hg).congr
    filter_upwards [hd] with i h
    exact .of_forall fun v => by
      dsimp only [g, e, t]
      rw [zoom_unzoom one_ne_zero h]; rfl
  have ht : Soft W x 1 t := D.carry hx (clear_unzoom W _)
  let k : Hy (X × ℝ → X × ℝ) := fun v =>
    (t ((here).sight v), v.2 + W.K * (D.d.phase (D.Z ((here).sight v)) - μ ((here).sight v)))
  have hk : SmoothJetAt W.sub p⁻¹ k 0 := by
    unfold k
    jgrow [ht.still μ θ, ha.still μ θ, sj_id_zero (X × ℝ), hp, hl]
  apply (hk.sub (JAt.const hk.val)).congr
  exact .of_forall (.of_forall fun v => Prod.ext rfl (by
    simp only [e, k, Prod.snd_sub, Stage.angle, mul_sub]
    dsimp only [scene]
    abel))

lemma roll_one (hx : Halo x)
    (ha : Soft W x 1 (fun y => W.K * (D.d.phase (D.Z y) - μ y))) (θ : Hy ℝ)
    {f : Hy (X × ℝ → E)} (hf : Profiles.ConormWF W C (D.back x) A f) :
    Pan θ A (D.roll f) :=
  D.roll_est hx hz_one (by ugrow []) (by simpa only [inv_one]) θ (fun n => by
    simpa only [one_pow, mul_one])

lemma phase_soft (hx : Halo x) :
    Soft W x R (fun y => D.d.phase (D.Z y) - y 0) := by
  obtain ⟨α, h⟩ := D.point hx
  apply Lens.middle (fun y => D.back y 0)
  · have a := (D.carry hx (D.good hx).phase.soft).at_cost (B := R)
      (by ugrow [rr_size W (D.back x), W.K_pos, D.rr_back hx])
    apply Lens.replace a
    apply germ_of_near _ hx
    intro y hy
    filter_upwards [D.chart_loc hy] with i e
    change D.d.phase (D.Z y) - D.back y 0 = D.d.phase (D.Z y) - C.κ (D.Z y) 0
    rw [e]
  · change Soft W x R (fun y => (D.back y - y) 0)
    jgrow [h.displacement, h.slim]

def pulseO : Hy (ℝ → X → U) := D.roll D.d.odd
def pulseE : Hy (ℝ → X → U) := D.roll D.d.even
def pulse : Hy (ℝ → X → U) := fun u y => D.pulseO u y + D.pulseE u y

lemma germ_pulse (hx : Halo x) :
    Ev (∀ᶠ y in 𝓝 x, D.u (D.Z y) = D.mean y + D.pulse 0 y ∧
      ∀ θ, D.pulseO (θ+π) y = -D.pulseO θ y ∧ D.pulseE (θ+π) y = D.pulseE θ y) := by
  apply germ_of_near _ hx
  intro y hy
  filter_upwards [(D.good hy).state, (D.good hy).parity] with i s p
  constructor
  · rw [pulse, pulseO, pulseE, roll, roll, zero_add, ← add_assoc]
    exact s
  · intro θ
    simp only [pulseO, pulseE, roll]
    rw [add_right_comm θ]
    exact p _

local notation "gap" => (pay + W.a^2)
local notation "fare" => (W.a * pay)

def promoted (i : Bool) : Hy (X → U × U) :=
  fun y => ticket W y • D.amp i y

structure Shot (x : Hy X) (i : Bool) : Prop where
  absent : Ev (∀ᶠ y in 𝓝 x, D.amp (!i) y = 0)
  error (θ : Hy ℝ) :
    (film W x i).Pan θ (W.a * (W.K * rr W.K x)⁻¹ * ((W.K * rr W.K x)⁻¹ + W.a^2)) (fun u y =>
      D.pulseO u y - wavelet (D.promoted i y) (u + W.K * cone i y))

section
variable (x μ)

structure Tuned : Prop where
  halo : Halo x
  valid : (scene W x μ).Valid
  soft : Soft W x 1 μ
  odd (θ : Hy ℝ) : Pan θ fare D.pulseO
  even (θ : Hy ℝ) : Pan θ (fare * W.a * gap) D.pulseE
  shot : Exterior W x → ∃ i, @μ = (cone i : Hy (X → ℝ)) ∧ D.Shot x i

end

private lemma time_soft (W : Scale) (hx : Halo x) :
    Soft W x 1 (fun y => y 0) := by
  jgrow [Lens.id W hx]

private lemma cone_soft (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x 1 (cone i) := by
  apply Lens.via_minus _ _ (time_soft W hx)
  jgrow [e.cone_sub i, hx.rr W]

lemma tuned_one (hx : Halo x) (v : (scene W x μ).Valid) (s : Soft W x 1 μ)
    (ha : Soft W x 1 (fun y => W.K * (D.d.phase (D.Z y) - μ y)))
    (shot : Exterior W x → ∃ i, @μ = (cone i : Hy (X → ℝ)) ∧ D.Shot x i) :
    D.Tuned x μ := by
  refine ⟨hx, v, s, fun θ => ?_, fun θ => ?_, shot⟩
  · exact (D.roll_one hx ha θ (D.good hx).odd).mono (by ugrow [D.ratios_same hx])
  · exact (D.roll_one hx ha θ (D.good hx).even).mono (by ugrow [D.ratios_same hx, hx.cash W])

lemma off (hx : Halo x) (i : Bool) (h : Ev (D.d.A i =ᶠ[𝓝 (D.Z x)] 0)) :
    Ev (∀ᶠ y in 𝓝 x, D.amp i y = 0) := by
  filter_upwards [D.chart_sm hx, h] with j s e
  filter_upwards [s.continuousAt.eventually e] with y k
  simp [amp, k]

lemma tuned (hx : Halo x) : ∃ μ : Hy (X → ℝ), D.Tuned x μ := by
  by_cases e : Exterior W x
  swap
  · refine ⟨_, D.tuned_one hx
      (Stage.valid_time x (hx.rr_le W _) (by ugrow []) (by ugrow [hx.stock W]))
      (time_soft W hx) ?_ (fun h => False.elim (e h))⟩
    jgrow [D.phase_soft hx, small_core e, hx.stock W]
  rcases (D.outer hx e).branch with ⟨i, hs, h⟩ | ⟨hs, h⟩
  · have matchEq : Ev (∀ᶠ y in 𝓝 x, D.d.phase (D.Z y) = cone i y) := by
      filter_upwards [D.chart_sm hx, hs, D.phase_germ hx e i] with j s p k
      exact (s.continuousAt.eventually p.1).mp (k.mono fun _ k g => g.trans k)
    have ha : Soft W x 1 (fun y => W.K * (D.d.phase (D.Z y) - cone i y)) := by
      apply Lens.replace (u := fun _ => 0) JAt.zero
      exact matchEq.mono fun p => p.mono fun _ e => by rw [e, sub_self, mul_zero]
    refine ⟨cone i, D.tuned_one hx (valid_film hx e i) (cone_soft hx e i) ha
      (fun _ => ⟨i, rfl, ?_, fun θ => ?_⟩)⟩
    · exact D.off hx (!i) (hs.mono fun g => g.2)
    · refine Stage.Pan.local_eq ((D.roll_one hx ha θ h).spend
        (by ugrow [D.ratios_same hx, hx.cash W])) ?_
      filter_upwards [matchEq, D.germ_cone_amp hx e, e.germ_radius hx] with j m k r
      filter_upwards [m, k, r] with y p q v u
      simp only [pulseO, roll, p, q, promoted, wavelet_smul, coneAmp, ticket, v,
        smul_smul, mul_inv, div_eq_mul_inv, mul_assoc]
  · let i := true
    let p : Hy ℝ := ratios W.K (D.back x)
    have hp : p ≐ pay := D.ratios_same hx
    have pn : Ev (p ≠ 0) := by ugrow [hp, hx.cash W]
    have pl : p ≲[W.sub] 1 := by ugrow [hp, hx.cash W]
    have ha : Soft W x p⁻¹ (fun y => W.K * (D.d.phase (D.Z y) - cone i y)) := by
      have n := Lens.middle _ (D.phase_soft hx)
        ((e.cone_sub i).reverse.mono_budget (Budget.base_le W.sub))
      jgrow [n, hp]
    have ho (θ : Hy ℝ) : (film W x i).Pan θ (fare * gap) D.pulseO := by
      apply D.roll_est hx pn pl ha
      intro n τ
      apply ((h (2+n)).1 τ).mono
      simp only [pow_add]; ugrow [hp, hx.cash W]
    have zero (j : Bool) := D.off hx j (hs.mono fun h => h j)
    refine ⟨cone i, hx, valid_film hx e i, cone_soft hx e i,
      fun θ => (ho θ).spend (by ugrow [hx.cash W]), fun θ => ?_,
      fun _ => ⟨i, rfl, zero (!i), fun θ => ?_⟩⟩
    · apply D.roll_est hx pn pl ha
      intro n τ
      apply ((h (2+n)).2 τ).mono
      simp only [pow_add]; ugrow [hp, hx.cash W]
    · apply Stage.Pan.local_eq (ho θ)
      filter_upwards [zero i] with j p
      filter_upwards [p] with y k u
      rw [promoted, k, smul_zero, wavelet_zero, sub_zero]

lemma Tuned.added {D : Rig W C} (t : D.Tuned x μ) (θ : Hy ℝ) :
    Pan θ fare D.pulse := by
  unfold pulse
  jgrow [t.odd θ, t.even θ, t.halo.cash W]

/-! ### Direct packet bounds -/

lemma pan_stopped (hx : Halo x) (s : Soft W x 1 μ)
    {f : Hy (ℝ → X → E)} (h : Pan θ A f) :
    SmoothJetAt W.poly A (f θ) x := by
  let r : Hy (X → X × ℝ) := fun v =>
    (v, W.K * (μ (zoom 1 R x v) - μ x))
  have k : SmoothJetAt W.poly 1 r 0 := by
    unfold r
    jgrow [sj_id_zero X, s, s.size, W.K_poly, W.sub_le]
  have e : Ev (0 = r 0) := .of_forall (by intro; simp [r]; rfl)
  have g : Lens W W.poly x A (f θ) := by
    apply (k.comp_left ((h.mono_budget W.sub_le).congr_point e)).congr
    exact .of_forall (.of_forall fun v => by
      simp only [Stage.angle, Stage.sight, r, add_sub_cancel_right])
  exact g.sj (by ugrow []) (Rig.unit_of_poly hx W).2

lemma pulse_faint (hx : Halo x) :
    Faint W x (D.pulse 0) := by
  obtain ⟨μ, t⟩ := D.tuned hx
  have a := t.added 0
  refine ⟨(pan_stopped hx t.soft a).mono (by ugrow [hx.cash W, W.sub_le]),
    a.at_center.trans (by ugrow [hx.cash W]), ?_⟩
  have k : ‖grad (D.pulse 0) x‖ ≲[W.sub] fare * W.K := (a.grad t.valid).at_center
  ugrow [k]

lemma bounds [FiniteDimensional ℝ P] {z : Hy X} (hz : Near (𝓝 C.node) z) :
    Close W D.y C.baseY (C.radE z) z ∧ Close W D.u C.baseU (C.radE z) z := by
  have hx := D.push_halo hz
  obtain ⟨α, h⟩ := D.point hx
  constructor
  · apply D.close hz D.ok.baseY_sm (w := fun y => D.param y - D.baseY y)
    · apply Faint.soft hx
      jgrow [h.param_sub, h.stock]
    · exact .of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm)
  · apply D.close hz D.ok.baseU_sm (w := fun y => D.pulse 0 y + (D.mean y - D.baseU y))
    · apply (D.pulse_faint hx).add
      apply Faint.soft hx
      jgrow [h.mean_sub, h.stock]
    · filter_upwards [D.germ_pulse hx] with j p
      filter_upwards [p] with y k
      rw [k.1, baseU, add_assoc, sub_add_cancel, add_comm]

/-! ### Jets -/

def jetO : Hy (ℝ → X → Jet2 U) :=
  fun u y => scaleJ W.K⁻¹ (j2 (D.pulseO u) y)

def jetE : Hy (ℝ → X → Jet2 U) :=
  fun u y => scaleJ W.K⁻¹ (j2 (D.pulseE u) y)

def addJet : Hy (ℝ → X → Jet2 U) :=
  fun u y => D.jetO u y + D.jetE u y

def signal : Hy (ℝ → X → Jet2 U) :=
  fun u y => (ticket W y)⁻¹ • D.jetO u y

lemma jet_pi (hx : Halo x) :
    Ev (∀ u, D.jetO (u+π) x = -D.jetO u x ∧ D.jetE (u+π) x = D.jetE u x) := by
  filter_upwards [D.germ_pulse hx] with j p u
  constructor
  · have g : D.pulseO (u+π) =ᶠ[𝓝 x] -D.pulseO u :=
      p.mono fun _ h => (h.2 u).1
    simp only [jetO, j2_congr g, j2_neg]
    simp [scaleJ]
  · have g : D.pulseE (u+π) =ᶠ[𝓝 x] D.pulseE u :=
      p.mono fun _ h => (h.2 u).2
    rw [jetE, j2_congr g, jetE]

namespace Tuned
variable {D} (t : D.Tuned x μ)
include t

lemma jet_odd (θ : Hy ℝ) : Pan θ fare D.jetO :=
  (t.odd θ).jet t.valid

lemma jet_even (θ : Hy ℝ) : Pan θ (fare * W.a * gap) D.jetE :=
  (t.even θ).jet t.valid

lemma jet_total (θ : Hy ℝ) : Pan θ fare D.addJet := by
  unfold addJet
  jgrow [t.jet_odd θ, t.jet_even θ, t.halo.cash W]

end Tuned

lemma inv_est (μ : Hy (X → ℝ)) (θ : Hy ℝ) :
    (scene W x μ).Pan θ fare⁻¹ (fun _ y => (ticket W y)⁻¹) :=
  (Soft.ticket_inv W x).still μ θ

lemma Tuned.signal_est {D : Rig W C} (t : D.Tuned x μ) (θ : Hy ℝ) :
    Pan θ 1 D.signal := by
  unfold signal
  jgrow [t.jet_odd θ, inv_est (W := W) (x := x) μ θ]

lemma addJet_live (hx : Halo x) :
    Ev (D.addJet 0 x = scaleJ W.K⁻¹ (j2 (D.pulse 0) x)) := by
  obtain ⟨μ, t⟩ := D.tuned hx
  filter_upwards [(t.odd 0).cd t.valid, (t.even 0).cd t.valid] with i o e
  change D.addJet 0 x = scaleJ W.K⁻¹ (j2 (D.pulseO 0 + D.pulseE 0) x)
  rw [Laser.j2_add (o.of_le (by decide)) (e.of_le (by decide)), scaleJ_add]
  rfl

lemma promoted_est (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x fare (D.promoted i) := by
  have m : Soft W x fare (ticket W) := Soft.ticket_est W x
  unfold promoted
  jgrow [m, D.amps hx e i]

end Rig

lemma Stage.Pan.middle {l : Stage W} {θ A : Hy ℝ} {f h : Hy (ℝ → X → E)}
    (g : Hy (ℝ → X → E)) (s : l.Pan θ A (fun u y => f u y - g u y))
    (t : l.Pan θ A (fun u y => g u y - h u y)) :
    l.Pan θ A (fun u y => f u y - h u y) := by
  simpa only [sub_add_sub_cancel] using s.add t

local notation "gap" => (pay + W.a^2)
local notation "fare" => (W.a * pay)
variable {μ : Hy (X → ℝ)} {θ : Hy ℝ}
local notation "Pan" => Stage.Pan (scene W x μ)

namespace Rig
variable {D : Rig W C}

lemma Shot.signal_gap {i : Bool} (s : D.Shot x i) (hx : Halo x)
    (e : Exterior W x) (θ : Hy ℝ) :
    (film W x i).Pan θ gap (fun u y => D.signal u y - D.model i u y) := by
  apply Stage.Pan.middle _ _ ((D.model_diff hx e i θ).spend (by ugrow [hx.cash W]))
  have k := Stage.Pan.carrier_estimate (f := D.pulseO)
    (valid_film hx e i) (D.promoted_est hx e i)
    (by ugrow [hx.cash W]) (s.error θ)
  apply Stage.Pan.local_eq (f := fun u y => (ticket W y)⁻¹ •
      (scaleJ W.K⁻¹ (j2 (D.pulseO u) y) - carrier (grad (cone i) y)
        (D.promoted i y) (u + W.K * cone i y)))
  · jgrow [k, inv_est (W := W) (x := x) (cone i) θ]
  · exact (ticket_ne W).mono fun p => .of_forall fun y u => by
      rw [smul_sub, promoted, carrier_smul, inv_smul_smul₀ (p y)]
      rfl

/-! ### Coefficient table

Instead of decomposing into individual harmonics, retain the half-period
parity and an estimate on deviation from a first harmonic. No Fourier or
Taylor truncation is needed here.
-/

variable [DecidableEq I]
variable (D)

def linearPart : Hy (ℝ → X → LC I ℝ) :=
  fun u y => D.slope y (D.signal u y)

/-- Fast nonlinear remainder, including the spill from the even pulse. -/
def spill : Hy (ℝ → X → LC I ℝ) :=
  fun u y => (ticket W y)⁻¹ •
    (D.kick y (D.addJet u y) - scaleLC W.K⁻¹ (D.meanLC y) -
      D.slope y (D.addJet u y) + D.slope y (D.jetE u y))

def bias : Hy (ℝ → X → LC I ℝ) :=
  fun α y => (ticket W y)⁻¹ • scaleLC W.K⁻¹ (D.meanLC y - D.slow α y)

@[no_expose] def oddCoeff : Hy (ℝ → X → LC I ℝ) :=
  fun u y => D.linearPart u y + (2:ℝ)⁻¹ • (D.spill u y - D.spill (u+π) y)

@[no_expose] def evenCoeff : Hy (ℝ → ℝ → X → LC I ℝ) :=
  fun α u y => D.bias α y + (2:ℝ)⁻¹ • (D.spill u y + D.spill (u+π) y)

/-- H of [V] L4 (full angle family). -/
def table : Hy (ℝ → ℝ → X → LC I ℝ) :=
  fun α u y => D.oddCoeff u y + D.evenCoeff α u y

lemma table_eq [UIdx] (α u : ℝ) (y : X) :
    D.table α u y = (ticket W y)⁻¹ •
      (D.kick y (D.addJet u y) - scaleLC W.K⁻¹ (D.slow α y)) := by
  rw [table, oddCoeff, evenCoeff, add_add_add_comm, ← smul_add, sub_add_add_cancel,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
  rw [linearPart, signal, map_smul, bias, scaleLC_sub, spill, addJet, map_add]
  rw [← smul_add, ← smul_add]
  congr 1
  abel

lemma parity (hx : Halo x) :
    Ev (∀ α u, D.oddCoeff (u+π) x = -D.oddCoeff u x ∧
      D.evenCoeff α (u+π) x = D.evenCoeff α u x) := by
  filter_upwards [D.jet_pi hx] with j p α u
  have l : D.linearPart (u+π) x = -D.linearPart u x := by
    simp only [linearPart, signal, (p u).1, smul_neg, map_neg]
  have g : D.spill (u+π+π) x = D.spill u x := by
    simp only [spill, addJet, (p _).1, (p _).2, neg_neg]
  constructor
  · rw [oddCoeff, g, l, oddCoeff, neg_add, ← smul_neg, neg_sub]
  · rw [evenCoeff, g, add_comm (D.spill _ _), evenCoeff]

lemma kick_actual (hx : Halo x) :
    Ev (D.kick x (D.addJet 0 x) = scaleLC W.K⁻¹ (D.actual x) ∧
      (D.actual x).a.IsSymm) := by
  have f := D.pulse_faint hx
  have k := D.kick_live hx f.poly.sm (by ugrow [f.val, W.a_sub])
    ((D.germ_pulse hx).mono fun p => p.mono fun _ k => k.1)
  filter_upwards [k, D.addJet_live hx] with i e g
  rw [g]; exact e

lemma table_actual (hx : Halo x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ α, scaleLC W.K⁻¹ (D.actual y - D.slow α y) =
      ticket W y • D.table α 0 y) := by
  apply germ_of_near _ hx
  intro y hy
  filter_upwards [D.kick_actual hy, ticket_ne W] with i k p α
  rw [table_eq, k.1, smul_inv_smul₀ (p y), scaleLC_sub]

variable {D} {α : Hy ℝ}

lemma Point.bias_est (h : D.Point α x) : Soft W x W.a (D.bias α) := by
  unfold bias
  have m : Soft W x fare⁻¹ (fun y => (ticket W y)⁻¹) := Soft.ticket_inv W x
  jgrow [h.fast_gap, m]

lemma Point.bias_c (h : D.Point α x) :
    Soft W x (W.a * pay) (fun y => (D.bias α y).c) := by
  change Soft W x _ (fun y =>
    (ticket W y)⁻¹ • (scaleLC W.K⁻¹ (D.meanLC y - D.slow α y)).c)
  have m : Soft W x fare⁻¹ (fun y => (ticket W y)⁻¹) := Soft.ticket_inv W x
  jgrow [h.fast_gap_c, m]

namespace Tuned
variable (t : D.Tuned x μ)
include t

lemma linear_est (θ : Hy ℝ) : Pan θ 1 D.linearPart := by
  unfold linearPart
  jgrow [(D.slope_est t.halo).still μ θ, t.signal_est θ]

lemma spill_est (θ : Hy ℝ) : Pan θ (W.a * gap) D.spill := by
  unfold spill
  have k := D.kick_error t.halo (t.jet_total θ) (by ugrow [t.halo.cash W])
  jgrow [inv_est (W := W) (x := x) μ θ, k, (D.slope_est t.halo).still μ θ,
    t.jet_even θ, t.halo.cash W]

lemma spill_pi (θ : Hy ℝ) : Pan θ (W.a * gap) (fun u => D.spill (u+π)) :=
  Stage.Pan.shift _ (t.spill_est _)

lemma odd_est (θ : Hy ℝ) : Pan θ 1 D.oddCoeff := by
  unfold oddCoeff
  jgrow [t.linear_est θ, t.spill_est θ, t.spill_pi θ, t.halo.cash W]

lemma even_est (h : D.Point α x) (θ : Hy ℝ) :
    Pan θ W.a (D.evenCoeff α) := by
  unfold evenCoeff
  jgrow [h.bias_est.still μ θ, t.spill_est θ, t.spill_pi θ, h.stock]

lemma table_est (h : D.Point α x) (θ : Hy ℝ) :
    Pan θ 1 (D.table α) := by
  unfold table
  jgrow [t.odd_est θ, t.even_est h θ, W.a_sub]

lemma even_c (h : D.Point α x) (θ : Hy ℝ) :
    Pan θ (W.a * gap) (fun u y => (D.evenCoeff α u y).c) := by
  change Pan θ _ (fun u y => (D.bias α y).c + _)
  fjgrow [h.bias_c.still μ θ, t.spill_est θ, t.spill_pi θ, h.stock]

end Tuned

-- Put the Taylor assembly behind a reducibility boundary.

attribute [irreducible] spill bias linearPart oddCoeff evenCoeff

lemma odd_gap {i : Bool} (t : D.Tuned x (cone i)) (s : D.Shot x i)
    (e : Exterior W x) (θ : Hy ℝ) :
    (film W x i).Pan θ gap (fun u y => D.oddCoeff u y - D.response i u y) := by
  have hx := t.halo
  apply Stage.Pan.middle D.linearPart
  · simp only [oddCoeff, add_sub_cancel_left]
    jgrow [t.spill_est θ, t.spill_pi θ, hx.cash W]
  · simp only [linearPart, response_slope]
    apply Stage.Pan.middle (fun u y => D.slope y (D.model i u y))
    · simp only [← map_sub]
      jgrow [(D.slope_est hx).still (cone i) θ, s.signal_gap hx e θ]
    · simp only [← sub_apply]
      jgrow [(D.slope_gap hx).still (cone i) θ, D.model_est hx e i θ, hx.cash W]

lemma odd_angle (D : Rig W C) (hx : Halo x) (j k : Fin 3) :
    ‖rot j k (D.oddCoeff 0) x‖ ≲[W.sub] 1 := by
  obtain ⟨μ, t⟩ := D.tuned hx
  exact (t.odd_est 0).rot_bound t.valid (by ugrow [(Lens.spatial W x).size]) j k

lemma odd_null (D : Rig W C) (hx : Halo x) (e : Exterior W x) (i : Bool) :
    ‖(D.oddCoeff 0 x).resid (ideal W.K i x (D.amp i x))‖ ≲[W.sub] W.a^2 + pay := by
  obtain ⟨μ, t⟩ := D.tuned hx
  obtain ⟨j, r, s⟩ := t.shot e
  change @μ = _ at r
  subst μ
  by_cases h : i = j
  · subst i
    exact D.ideal_test hx e j (t.odd_est 0).at_center
      ((odd_gap t s e 0).at_center.trans (by ugrow [hx.cash W]))
  · have n : i = (!j) := by cases i <;> cases j <;> (first | rfl | exact False.elim (h rfl))
    subst i
    have k : Ev (‖(D.oddCoeff 0 x).resid (ideal W.K (!j) x (D.amp (!j) x))‖ = 0) := by
      filter_upwards [s.absent] with k p
      rw [p.self_of_nhds, ideal_carrier, carrier_zero, FCalc.r_res, map_zero, norm_zero]
    ugrow [k]

/-! ### Leading harmonic -/

def pairCoeff (D : Rig W C) : Hy (ℝ → X → LC I ℝ) :=
  fun u y => D.response true u y + D.response false u y

@[no_expose] def echo (D : Rig W C) : Hy (ℝ → X → LC I ℝ) :=
  fun u y => shell (core W) y • D.pairCoeff u y

lemma echo_shift (D : Rig W C) [UIdx] (u v : ℝ) (y : X) :
    D.echo (u+v) y = wavelet (D.echo u y, D.echo (u+π/2) y) v := by
  simp only [echo, pairCoeff]
  rw [response_add, response_add D false u v,
    ← wavelet_add, ← wavelet_smul]
  rfl

lemma echo_pi (D : Rig W C) [UIdx] (u : ℝ) (y : X) :
    D.echo (u+π) y = -D.echo u y := by
  rw [echo_shift]
  simp [wavelet]

namespace Tuned
variable (t : D.Tuned x μ)
include t

lemma pair_gap (e : Exterior W x) (θ : Hy ℝ) :
    Pan θ gap (fun u y => D.oddCoeff u y - D.pairCoeff u y) := by
  obtain ⟨i, r, s⟩ := t.shot e
  change @μ = _ at r
  subst μ
  apply Stage.Pan.local_eq (odd_gap t s e θ)
  filter_upwards [s.absent] with j p
  filter_upwards [p] with y k u
  have h : D.response (!i) u y = 0 := by
    rw [response_slope, model, k, carrier_zero, map_zero]
  cases i
  · rw [pairCoeff, show D.response true u y = 0 from h, zero_add]
  · rw [pairCoeff, show D.response false u y = 0 from h, add_zero]

omit t in
lemma edge_est (hx : Halo x) (W : Scale) :
    Soft W x (W.K * rr W.K x)⁻¹ (fun y => 1 - shell (core W) y) := by
  have p := (core_size W).2.2
  have h : W.K⁻¹ ≲ core W := by ugrow [core_size W]
  rcases (shell_zone p h x).2 with e|e
  · apply Lens.replace (u := fun _ => 0) JAt.zero
    exact e.mono fun k => k.mono fun _ g => by rw [g, sub_self]
  · jgrow [shell_est p h x, e, hx.cash W, core_size W]

lemma echo_gap (θ : Hy ℝ) :
    Pan θ gap (fun u y => D.oddCoeff u y - D.echo u y) := by
  have p := (core_size W).2.2
  by_cases e : Exterior W x
  · have g : Soft W x 1 (shell (core W)) := by
      jgrow [shell_est (W := W) p (by ugrow [core_size W]) x]
    apply Stage.Pan.local_eq (f := fun u y =>
      (1 - shell (core W) y) • D.oddCoeff u y +
      shell (core W) y • (D.oddCoeff u y - D.pairCoeff u y))
    · jgrow [(edge_est t.halo W).still μ θ, g.still μ θ, t.odd_est θ, t.pair_gap e θ,
        t.halo.cash W]
    · exact .of_forall (.of_forall fun y u => by
        rw [sub_smul, one_smul, smul_sub, sub_add_sub_cancel, echo])
  · apply Stage.Pan.local_eq ((t.odd_est θ).spend (by ugrow [small_core e, t.halo.cash W]))
    filter_upwards [inside_of_core e, p] with i h p
    filter_upwards [(continuous_radius.tendsto x).eventually (gt_mem_nhds h)] with y k u
    rw [echo, shell_zero p k.le, zero_smul, sub_zero]

lemma echo_est (θ : Hy ℝ) : Pan θ 1 D.echo := by
  have h : Pan θ 1 (fun u y => D.oddCoeff u y - (D.oddCoeff u y - D.echo u y)) := by
    jgrow [t.odd_est θ, t.echo_gap θ, t.halo.cash W]
  simpa only [sub_sub_cancel] using h

lemma table_echo (h : D.Point α x) (θ : Hy ℝ) :
    Pan θ (W.a + pay) (fun u y => D.table α u y - D.echo u y) := by
  refine Stage.Pan.local_eq (f := fun u y => (D.oddCoeff u y - D.echo u y) +
    D.evenCoeff α u y) ?_ (.of_forall (.of_forall fun y u => add_sub_right_comm ..))
  jgrow [t.even_est h θ, t.echo_gap θ, h.stock]

end Tuned

/-! ### The beam to be used for diffraction -/

def beam (D : Rig W C) (α : Hy ℝ) : Hy (Beam I) where
  Q := D.slow α
  H := D.oddCoeff 0
  amp i := D.amp i
  trace := D.d.trace
  coeff i := D.coeff i

lemma Point.at_beam (h : D.Point α x) : Beam.At W (D.beam α) x where
  symm := D.metric_symm h.halo
  optical := .of_forall (fun p i => D.metric_null p i)
  flat_core := D.metric_flat
  metric := by
    change Soft W x _ (fun z => D.metric z - eta 4)
    jgrow [h.metric_est, h.stock]
  metric_base := h.metric_est.mono (by ugrow [h.stock])
  low := by
    change Soft W x _ (fun z => (D.slow α z).2)
    jgrow [h.slow_low, h.stock]
  hnorm := by
    obtain ⟨μ, t⟩ := D.tuned h.halo
    exact ⟨(t.odd_est 0).cd t.valid, (t.odd_est 0).at_center⟩
  ang j k := (D.odd_angle h.halo j k).trans (by ugrow [h.stock])
  amp := D.amps h.halo
  coeff := D.coeff_est h.halo
  trace := (D.goodAt x h.halo).trace
  matching := (D.goodAt x h.halo).matching
  axis := D.axis h.halo
  transport := h.slow_transport
  ideal := D.odd_null h.halo

lemma echo_beam (hx : Halo x) (far : Ev (2 * core W ≤ radius x))
    (w : Hy (X → I → ℝ)) :
    Ev ((D.echo 0 x).c *ᵥ w x = R • (D.beam α).forcing W.K w x) := by
  have p := (core_size W).2.2
  have e : Exterior W x := by
    by_contra h
    obtain ⟨_, k, a, b⟩ := (far.and (p.and (inside_of_core h))).exists
    linarith only [k, a, b]
  filter_upwards [e.rad_eq, e.rad_pos, far, p, D.response_c hx true, D.response_c hx false]
    with i r g k p m n
  have k1 (z : ℝ) (v : U) :
      radius x • z • (radius x)⁻¹ • v = z • v := by
    rw [smul_comm, smul_inv_smul₀ g.ne']
  rw [echo, shell_one p k, one_smul, pairCoeff]
  change ((D.response true 0 x).c + (D.response false 0 x).c) *ᵥ w x = _
  simp only [Matrix.add_mulVec, m, n, zero_add, ← r,
    Beam.forcing, Fintype.sum_bool, Beam.coneAmp, smul_add, k1]
  rfl

end Rig

/-! ### Divergence correction

Q is the divergence-form variant of the actual operator with same
principal part, lower coefficients taken from the slow operator in
divergence form. If `f` denotes actual minus slow, the difference of
actual and Q uses `tilt f` on first derivatives and `f.c` on values;
or equivalently the divergence of tilt times the field, plus the
order-zero multiplier `gain f`.

Here and below LC.resid includes a global minus sign.
-/

variable [DecidableEq I]

def tilt (f : X → LC I ℝ) (x : X) : Drift I :=
  (f x).b - divPrincipal I (grad (fun y => (f y).a) x)

def gain (f : X → LC I ℝ) (x : X) : Square I :=
  (f x).c - flux (tilt f) x

section
open SmoothBranching.Extensions
variable {f g : X → LC I ℝ} {x : X}

lemma tilt_sm (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (tilt f) x :=
  h.snd.fst.sub ((divPrincipal I).contDiff.contDiffAt.fun_comp x (h.fst.grad (by decide)))

lemma tilt_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    tilt (f + g) x = tilt f x + tilt g x := by
  simp only [tilt, LC.a, LC.b, Pi.add_apply, Prod.fst_add, Prod.snd_add,
    grad_add hf.fst hg.fst, map_add, add_sub_add_comm]

lemma tilt_congr (h : f =ᶠ[𝓝 x] g) : tilt f x = tilt g x := by
  rw [tilt, tilt, h.self_of_nhds]
  rw [grad_congr (show (fun y => (f y).a) =ᶠ[𝓝 x] (fun y => (g y).a) from
    h.mono fun _ p => congrArg _ p)]

lemma gain_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    gain (f + g) x = gain f x + gain g x := by
  have k : tilt (f + g) =ᶠ[𝓝 x] (fun y => tilt f y + tilt g y) := by
    filter_upwards [cd_two hf, cd_two hg] with y a b
    exact tilt_add (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  rw [gain, flux, grad_congr k, grad_add ((tilt_sm hf).differentiableAt (by decide))
    ((tilt_sm hg).differentiableAt (by decide)), map_add, gain, gain, ← add_sub_add_comm]
  rfl

lemma grad_csmul (t : ℝ) (f : X → E) (x : X) :
    grad (fun y => t • f y) x = t • grad f x :=
  funext fun _ => pd_fun_const_smul t

lemma tilt_smul (t : ℝ) (f : X → LC I ℝ) : tilt (t • f) = t • tilt f := by
  funext y
  simp [tilt, LC.a, LC.b, grad_csmul, smul_sub]

lemma gain_smul (t : ℝ) (f : X → LC I ℝ) (x : X) :
    gain (t • f) x = t • gain f x := by
  rw [gain, tilt_smul, flux,
    show t • tilt f = (fun y => t • tilt f y) from rfl, grad_csmul, map_smul, gain, smul_sub]
  rfl

lemma gain_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    gain (f - g) x = gain f x - gain g x := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, gain_add (g := (-1:ℝ) • g) hf (hg.const_smul (-1:ℝ)),
    gain_smul, neg_one_smul, sub_eq_add_neg]

end

def unroll (W : Scale) : Hy ((ℝ → X → LC I ℝ) → ℝ → X → LC I ℝ) :=
  fun H u y => ticket W y • scaleLC W.K (H u y)

/-- Bounds in the three slots of an operator. -/
structure Levels (W : Scale) (x : Hy X) (μ : Hy (X → ℝ)) (θ A : Hy ℝ)
    (f : Hy (ℝ → X → LC I ℝ)) : Prop where
  valid : (scene W x μ).Valid
  second : (scene W x μ).Pan θ (W.a * (W.K * rr W.K x)⁻¹ * A) (fun u y => (f u y).a)
  first : (scene W x μ).Pan θ (W.a / rr W.K x * A) (fun u y => (f u y).b)
  value : (scene W x μ).Pan θ (W.a * W.K / rr W.K x * A) (fun u y => (f u y).c)

namespace Levels
variable {A : Hy ℝ} {f : Hy (ℝ → X → LC I ℝ)}

omit [DecidableEq I] in
lemma of_unroll (v : (scene W x μ).Valid) (h : Pan θ A f) :
    Levels W x μ θ A (unroll W f) := by
  have p : Pan θ fare (fun _ => ticket W) := (Soft.ticket_est W x).still μ θ
  constructor
  · exact v
  all_goals
    simp only [unroll, scaleLC, LC.a, LC.b, LC.c, Prod.smul_fst, Prod.smul_snd]
    jgrow [p, h]

omit [DecidableEq I] in
lemma sm (h : Levels W x μ θ A f) :
    Ev (ContDiffAt ℝ ∞ (f θ) x) := by
  filter_upwards [h.second.cd h.valid, h.first.cd h.valid, h.value.cd h.valid] with i a b c
  exact a.prodMk (b.prodMk c)

lemma tilt_est (h : Levels W x μ θ A f) :
    Pan θ (W.a / R * A) (fun u => tilt (f u)) := by
  unfold tilt
  jgrow [h.first, h.second.grad h.valid]

lemma gain_est (h : Levels W x μ θ A f) :
    Pan θ (W.a * W.K / R * A) (fun u => gain (f u)) := by
  unfold gain flux
  jgrow [h.value, h.tilt_est.grad h.valid]

end Levels

namespace Rig
variable (D : Rig W C)

/-- Difference actual minus slow, extended to an angle family. -/
def changeOp : Hy (ℝ → ℝ → X → LC I ℝ) :=
  fun α => unroll W (D.table α)

def harmonic : Hy (ℝ → X → Square I) :=
  fun u => gain (unroll W D.echo u)

/-- Demodulated pair for the leading gain. -/
def pair : Hy (X → Square I × Square I) :=
  fun y => (D.harmonic (0 - W.K * y 0) y, D.harmonic (π/2 - W.K * y 0) y)

def song : Hy (X → Square I) :=
  fun y => wavelet (D.pair y) (W.K * y 0)

namespace Tuned
variable {D} (t : D.Tuned x μ)
include t

lemma roll_echo (θ : Hy ℝ) :
    Levels W x μ θ 1 (unroll W D.echo) :=
  .of_unroll t.valid (t.echo_est θ)

lemma harmonic_est (θ : Hy ℝ) :
    Pan θ (W.a * W.K / R) D.harmonic :=
  (t.roll_echo θ).gain_est.spend (by ugrow [])

lemma harmonic_shift (θ v : Hy ℝ) :
    Ev (D.harmonic (θ+v) x =
      wavelet (D.harmonic θ x, D.harmonic (θ+π/2) x) v) := by
  filter_upwards [(t.roll_echo θ).sm, (t.roll_echo (θ+π/2)).sm] with i c s
  let f := Real.cos v • unroll W D.echo θ
  let g := Real.sin v • unroll W D.echo (θ+π/2)
  have hf : ContDiffAt ℝ ∞ f x := c.const_smul (Real.cos v)
  have hg : ContDiffAt ℝ ∞ g x := s.const_smul (Real.sin v)
  have e : unroll W D.echo (θ+v) = f+g := by
    funext y
    dsimp only [unroll, f, g, Pi.add_apply, Pi.smul_apply]
    rw [echo_shift, wavelet, scaleLC_add, scaleLC_smul, scaleLC_smul,
      smul_add, smul_comm _ (Real.cos v), smul_comm _ (Real.sin v)]
  rw [harmonic, e, gain_add hf hg]
  unfold f g
  rw [gain_smul, gain_smul]; rfl

lemma song_eq : Ev (D.song x = D.harmonic 0 x) := by
  filter_upwards [t.harmonic_shift (0-W.K*x 0) (W.K*x 0)] with i p
  rw [sub_add_cancel, sub_add_eq_add_sub, zero_add] at p
  exact p.symm

lemma pair_sm : Ev (ContDiffAt ℝ ∞ D.pair x) := by
  let f : Hy (ℝ → X → Square I) :=
    fun u y => D.harmonic (u - W.K * y 0) y
  have k (u : Hy ℝ) : Ev (ContDiffAt ℝ ∞ (f u) x) := by
    filter_upwards [(t.harmonic_est (u-W.K*x 0)).cd_both t.valid] with i h
    have k : ContDiffAt ℝ ∞ (fun y : X => u - W.K * y 0) x :=
      contDiffAt_const.sub (contDiffAt_const.mul (contDiff_apply ..).contDiffAt)
    exact h.fun_comp (f := fun y => (u - W.K * y 0, y)) x (k.prodMk contDiffAt_id)
  filter_upwards [k 0, k (π/2)] with i a b
  exact a.prodMk b

lemma pair_time : SmoothJetAt W.sub (W.a * W.K / R)
    (fun v => D.pair (tx (x 0 + v) (sp x))) 0 := by
  have k (u : Hy ℝ) := Stage.Pan.time (θ := u) (t := 1)
    t.valid (t.harmonic_est _) (by exact .refl _)
  simp only [one_mul] at k
  simp only [pair, tx_zero]
  exact (k 0).prodMk (k _)

lemma changeOp_est {α : Hy ℝ} (h : D.Point α x) (θ : Hy ℝ) :
    Levels W x μ θ 1 (D.changeOp α) :=
  .of_unroll t.valid (t.table_est h θ)

end Tuned

lemma Point.song_error {D : Rig W C} {α : Hy ℝ} (h : D.Point α x) :
    ‖gain (D.changeOp α 0) x - D.song x‖ ≲[W.sub]
      W.a * W.K / R * (W.a + pay) := by
  obtain ⟨μ, t⟩ := D.tuned h.halo
  let d : Hy (ℝ → X → LC I ℝ) := fun u y => D.table α u y - D.echo u y
  have err : Levels W x μ 0 (W.a + pay) (unroll W d) :=
    .of_unroll t.valid (t.table_echo h 0)
  have e : Ev (gain (D.changeOp α 0) x - D.song x = gain (unroll W d 0) x) := by
    filter_upwards [t.song_eq, (t.changeOp_est h 0).sm, (t.roll_echo 0).sm] with i s m n
    have k : unroll W d 0 = D.changeOp α 0 - unroll W D.echo 0 := by
      funext y
      simp only [changeOp, unroll, d, Pi.sub_apply, scaleLC_sub, smul_sub]
    rw [s, k, gain_sub m n, harmonic]
  vgrow [e, err.gain_est.at_center]

/-- Actual principal part. -/
def principal : Hy (X → Mat 4 4) :=
  fun y => (D.actual y).a

/-- Auxiliary Q (local definition). -/
def quick : Hy (ℝ → X → LC I ℝ) :=
  fun α => divergenceForm D.principal (D.drift α) D.potential

def bend : Hy (ℝ → X → Drift I) :=
  fun α => tilt (D.changeOp α 0)

def tax : Hy (ℝ → X → Square I) :=
  fun α y => (D.changeOp α 0 y).c

def toll : Hy (ℝ → X → Square I) :=
  fun α => gain (D.changeOp α 0)

omit [Fintype I] [DecidableEq I] in
lemma scaleLC_one (l : LC I ℝ) : scaleLC 1 l = l := by
  simp [scaleLC, LC.a, LC.b, LC.c]

lemma germ_actual (hx : Halo x) (α : Hy ℝ) :
    Ev (∀ᶠ y in 𝓝 x, D.actual y = D.changeOp α 0 y + D.slow α y) := by
  filter_upwards [D.table_actual hx, W.K_pos] with i p k
  filter_upwards [p] with y e
  have g := congrArg (scaleLC W.K) (e α)
  rw [← scaleLC_mul, mul_inv_cancel₀ k.ne', scaleLC_one, scaleLC_smul] at g
  exact sub_eq_iff_eq_add.mp g

lemma principal_symm (hx : Halo x) : Ev (D.principal x).IsSymm :=
  (D.kick_actual hx).mono fun p => p.2

namespace Point
variable {D} {α : Hy ℝ} (h : D.Point α x)
include h

lemma change_sm : Ev (ContDiffAt ℝ ∞ (D.changeOp α 0) x) := by
  obtain ⟨μ, t⟩ := D.tuned h.halo
  exact (t.changeOp_est h 0).sm

lemma actual_sm : Ev (ContDiffAt ℝ ∞ D.actual x) := by
  filter_upwards [D.germ_actual h.halo α, h.change_sm, h.slow_sm] with i e a b
  exact (a.add b).congr_of_eventuallyEq e

lemma principal_sm : Ev (ContDiffAt ℝ ∞ D.principal x) :=
  h.actual_sm.mono fun p => p.fst

lemma principal_eq :
    Ev (D.principal x = (D.changeOp α 0 x).a + D.metric x ∧
      grad D.principal x =
        grad (fun y => (D.changeOp α 0 y).a) x + grad D.metric x) := by
  filter_upwards [D.germ_actual h.halo α, h.change_sm, h.metric_clear.smAt] with i e a b
  have p : D.principal =ᶠ[𝓝 x] (fun y => (D.changeOp α 0 y).a + D.metric y) :=
    e.mono fun _ g => congrArg Prod.fst g
  exact ⟨p.self_of_nhds, (grad_congr p).trans
    (grad_add (a.fst.differentiableAt (by decide)) (b.differentiableAt (by decide)))⟩

lemma quick_eq :
    Ev (D.actual x - D.quick α x = (0, D.bend α x, D.tax α x)) := by
  filter_upwards [h.principal_eq, D.germ_actual h.halo α] with i p e
  rw [e.self_of_nhds]
  simp only [slow, quick, divergenceForm, p.1, p.2, map_add]
  refine Prod.ext (sub_self _) (Prod.ext ?_ (add_sub_cancel_right ..))
  change (D.changeOp α 0 x).b + (_ + _) - (_ + _ + _) = tilt _ _
  rw [tilt]
  abel

lemma principal_diff :
    (‖D.principal x - D.metric x‖ ≲[W.sub] fare) ∧
    (‖grad D.principal x - grad D.metric x‖ ≲[W.sub] W.a / R) := by
  obtain ⟨μ, t⟩ := D.tuned h.halo
  have e : Ev (D.principal x - D.metric x = (D.changeOp α 0 x).a ∧
      grad D.principal x - grad D.metric x = grad (fun y => (D.changeOp α 0 y).a) x) :=
    h.principal_eq.mono fun p => ⟨sub_eq_iff_eq_add.mpr p.1, sub_eq_iff_eq_add.mpr p.2⟩
  have k := (t.changeOp_est h 0).second
  constructor
  · vgrow [e.mono (fun p => p.1), k.at_center]
  · vgrow [e.mono (fun p => p.2), (k.grad t.valid).at_center]

lemma principal_bounds :
    (‖D.principal x - eta 4‖ ≲ R + √W.a) ∧
    (‖grad D.principal x‖ ≲ 1 + √W.a / R) := by
  rw [← Budget.bound_base, ← Budget.bound_base]
  constructor
  · exact plus_bound (.of_forall (sub_add_sub_cancel (D.principal x) (D.metric x) _).symm)
      (by ugrow [h.principal_diff, h.stock]) (by ugrow [h.metric_est.size, h.stock])
  · exact plus_bound (.of_forall (sub_add_cancel (grad D.principal x) (grad D.metric x)).symm)
      (by ugrow [h.principal_diff, h.stock]) (by ugrow [h.metric_grad.size, h.stock])

lemma bend_sm : Ev (ContDiffAt ℝ ∞ (D.bend α) x) :=
  h.change_sm.mono fun p => tilt_sm p

lemma tax_sm : Ev (ContDiffAt ℝ ∞ (D.tax α) x) :=
  h.change_sm.mono fun p => p.snd.snd

lemma toll_sm : Ev (ContDiffAt ℝ ∞ (D.toll α) x) := by
  obtain ⟨μ, t⟩ := D.tuned h.halo
  exact (t.changeOp_est h 0).gain_est.cd t.valid

lemma song_sm : Ev (ContDiffAt ℝ ∞ D.song x) := by
  obtain ⟨μ, t⟩ := D.tuned h.halo
  exact t.pair_sm.mono fun k =>
    cd_wavelet k (contDiffAt_const.mul (contDiff_apply ..).contDiffAt)

lemma lower_cost :
    (‖D.bend α x‖ ≲[W.sub] W.a / R) ∧
    (‖D.tax α x‖ ≲[W.sub] W.a * W.K / R) ∧
    (‖D.toll α x‖ ≲[W.sub] W.a * W.K / R) := by
  obtain ⟨μ, t⟩ := D.tuned h.halo
  have g := t.changeOp_est h 0
  exact ⟨g.tilt_est.at_center.trans (by ugrow []),
    g.value.at_center.trans (by ugrow []), g.gain_est.at_center.trans (by ugrow [])⟩

end Point

lemma tax_eq [UIdx] (α : ℝ) (y : X) (k : W.K ≠ 0) :
    D.tax α y = (W.a * W.K / rr W.K y) • (D.table α 0 y).c := by
  change ticket W y • W.K^2 • _ = _
  rw [smul_smul, ticket, mul_inv]
  congr 1
  rw [div_eq_mul_inv]
  field_simp

end Rig

/-! ### Residual identities -/

abbrev Current (E : Type*) := Fin 4 → E

section
omit [DecidableEq I]

def advect : Drift I →L[ℝ] Current U →L[ℝ] U :=
  bundle₂ (fun b v => ∑ i, b i *ᵥ v i)
    (by intros; simp [Matrix.add_mulVec, Finset.sum_add_distrib])
    (by intros; simp [Matrix.smul_mulVec, Finset.smul_sum])
    (by intros; simp [Matrix.mulVec_add, Finset.sum_add_distrib])
    (by intros; simp [Matrix.mulVec_smul, Finset.smul_sum])

def transfer : Drift I →L[ℝ] U →L[ℝ] Current U :=
  bundle₂ (fun b v i => b i *ᵥ v)
    (fun _ _ _ => funext fun _ => Matrix.add_mulVec ..)
    (fun _ _ _ => funext fun _ => by simp [Matrix.smul_mulVec])
    (fun _ _ _ => funext fun _ => Matrix.mulVec_add ..)
    (fun _ _ _ => funext fun _ => Matrix.mulVec_smul ..)

lemma flux_eq (f : X → Current E) (x : X) :
    flux f x = ∑ i, pd i f x i :=
  divFlux_apply _

lemma transfer_flux {b : X → Drift I} {u : X → I → ℝ} {x : X}
    (hb : DifferentiableAt ℝ b x) (hu : DifferentiableAt ℝ u x) :
    flux (fun y => transfer (b y) (u y)) x =
      flux b x *ᵥ u x + advect (b x) (grad u x) := by
  simp only [flux_eq, pd_bilinear transfer hb hu, Pi.add_apply,
    Finset.sum_add_distrib, Matrix.sum_mulVec]
  rfl

lemma sub_resid (l m : LC I ℝ) (w : Jet2 U) :
    (l-m).resid w = l.resid w - m.resid w := by
  simp only [FCalc.r_res, map_sub, sub_apply]

end

namespace Rig.Point
variable {D : Rig W C} {α : Hy ℝ} (h : D.Point α x)
include h

lemma advective :
    Ev (∀ u, wc (D.quick α) u x - wc D.actual u x =
      advect (D.bend α x) (grad u x) + D.tax α x *ᵥ u x) := by
  filter_upwards [h.quick_eq] with i k u
  rw [← neg_sub, wc, wc, ← sub_resid, k]
  simp only [LC.resid, LC.a, ← boxJetL_apply, map_zero, zero_apply, zero_add, neg_neg]
  rfl

lemma conservative :
    Ev (∀ u, DifferentiableAt ℝ u x → wc (D.quick α) u x - wc D.actual u x =
      flux (fun y => transfer (D.bend α y) (u y)) x + D.toll α x *ᵥ u x) := by
  filter_upwards [h.advective, h.bend_sm] with i k s u g
  have a : D.toll α x = D.tax α x - flux (D.bend α) x := rfl
  rw [k, transfer_flux (s.differentiableAt (by decide)) g, a, Matrix.sub_mulVec]
  abel

lemma wavetable (v : Hy (X → I → ℝ)) :
    Ev (wc D.actual v x - wc (D.slow α) v x =
      (W.a^2 * W.K / R^2) • (D.table α 0 x).resid (Beam.wavJet W v x)) := by
  filter_upwards [D.table_actual h.halo, W.K_pos, W.a_pos, rr_ne W x] with i e k a r
  have g := scale_resid W.K⁻¹ (D.actual x - D.slow α x) (j2 v x)
  rw [e.self_of_nhds α, LC.smul_resid] at g
  apply (smul_right_injective _ (pow_ne_zero 2 (inv_ne_zero k.ne')))
  dsimp only
  rw [wc, wc, ← sub_resid, ← g, Beam.wavJet, LC.resid_smul, smul_smul, smul_smul]
  congr 1
  unfold ticket
  field_simp

end Rig.Point

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
