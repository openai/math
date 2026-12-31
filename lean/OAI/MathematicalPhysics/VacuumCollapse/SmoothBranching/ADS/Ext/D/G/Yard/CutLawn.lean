module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPILawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# Transition waves: laws of the raw calculus

This file begins proving `Yard.Law`. The invariant concerns profiles on
all clocks with both hard clocks and mask clocks. Its closed linearity
is simple in this setup: fixing an outfit through a pose, we get an
arbitrary arc test. Products preserve thanks to the slice-wise satellite
condition (it adds when slice frequencies add), and weather is automatic
in position space. To upgrade to multipliers, we trade for an arc condition
on demodulated amplitudes. This then lets us multiply the profile on Fourier
side; for satellite preservation we require multiplier constant across a
mask frequency when there really is a hard color.

We also derive consequences for the pitch profiles: after demodulation
there is a qualitative width in the spatial variables. For this,
a coherent selection of clock origins (gear choices) comes from linearity:
the gearbox is linear at each fixed sector center, so a flight (with
fixed center) just requires analyticity of the inputs, including W.
Thus we can trade weather to a modewise property, comparing the clock gear
to the actual phases.
One choice here is whether to demodulate the hard frequencies using music
(additive) or song. We do both, using the flight property that keeps
variation of the currency affordable even for very long chords (specific
price computation is in a later file). For that and occupancy, we assume
two explicit properties (`Tailwind`).

See ADS `dann`, F.C2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

open scoped ZoomCalc.ZRead

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom] {ρ : Type} [E.Size] {y : Yard m ρ}

/-! ### Closed linearity -/

section
variable [Finite ρ] [HullTheory] [IntegrationTheory]

private abbrev Fam (m : Menu) (ρ : Type) := Unit → Surface m ρ

private theorem normal_mode (k : Mode m K) :
    Hull.IsNormal (fun (f : Fam m ρ) i => Clock.mode (f i) k) := by
  unfold Clock.mode
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  refine Hull.normal_kernel _ id ?_ ?_
  · intro; exact ((LiftsOn.const _).pairZ (.snd .id)).wave
  · intro; zread

private theorem normal_slice (h : Hue m) (k : Mode m K) :
    Hull.IsNormal (fun (f : Fam m ρ) i => slice h (f i) k) := by
  unfold slice
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  refine Hull.normal_kernel _ id ?_ ?_
  · intro; exact ((LiftsOn.const _).pairZ (.snd .id)).wave
  · intro; zread [lifts_trim h]

theorem stable_grows (day : y.Day) :
    Hull.Stable (fun f : Unit → Surface m ρ => y.Grows (f ())) := by
  let P := fun f : Fam m ρ => y.Grows (f ())
  refine (Hull.stable (P := P)).congr fun f => ⟨fun hf => ?_,
    fun a => Hull.mem a (fun _ => a.lifts)⟩
  refine ⟨hf.lifts (), ?_, ?_, ?_, ?_⟩
  · intro x t k ik
    exact (hf.elim (Hull.stable_eqAt () (t + k, x) () (t, x))
      fun _ a g => ⟨g, a.periodic x t k ik⟩).2
  · intro k ik σ x e
    by_contra h
    apply e
    exact (hf.mapElim (Hull.stable_zeroAt () (σ, x)) (normal_mode k)
      fun _ a g => ⟨(normal_mode k).good g, byContradiction fun b => h (a.has k ik σ x b)⟩).2
  · intro h k ik θ σ x e a wa
    by_contra abs
    apply e
    exact (hf.mapElim (Hull.stable_zeroAt () (θ, σ, x)) (normal_slice h k)
      fun _ gr g => ⟨(normal_slice h k).good g, byContradiction fun b =>
        abs (gr.sat h k ik θ σ x b a wa)⟩).2
  · intro z hz q o θ
    have c : Arc (fun t => (θ - q t, z t)) := ⟨.sub (.const _) o.arc, day.arc hz⟩
    exact (hf.elim (Hull.stable_arc () c) fun _ a g => ⟨g, a.weather z hz q o θ⟩).2
end

variable {f g : Surface m ρ}

/-! ### Algebra -/

section
variable {x : K4} {i j : Mode m K}

theorem Has.add (s : y.Has x i) (t : y.Has x j) : y.Has x (i + j) where
  extras k := by rw [Pi.add_apply, s.extras, t.extras, zero_add]
  knot h p i := (s.knot h p i).add (t.knot h p i)
  tick h p i := (s.tick h p i).add (t.tick h p i)
  mask h := (s.mask h).add (t.mask h)
  patch h n := by
    change score i h + score j h ≠ 0 at n
    by_cases a : score i h = 0
    · rw [a, zero_add] at n; exact t.patch h n
    · exact s.patch h a
  shiny h n := by
    change (score i).hard h + (score j).hard h ≠ 0 at n
    by_cases a : (score i).hard h = 0
    · rw [a, zero_add] at n; exact t.shiny h n
    · exact s.shiny h a

theorem Has.neg (s : y.Has x i) : y.Has x (-i) where
  extras k := by rw [Pi.neg_apply, s.extras, neg_zero]
  knot h p i := (s.knot h p i).neg
  tick h p i := (s.tick h p i).neg
  mask h := (s.mask h).neg
  patch h n := s.patch h (neg_ne_zero.mp n)
  shiny h n := s.shiny h (neg_ne_zero.mp n)
end

private theorem not_conj_zero {w : Mode m K → KC} {k}
    (n : fourierCoeffZ (fun t => star (w t)) k ≠ 0) :
    fourierCoeffZ w (-k) ≠ 0 := by
  intro e
  have h := conj_fourierCoeffZ w (-k)
  rw [neg_neg, e, map_zero] at h
  exact n h.symm

theorem Grows.star (s : y.Grows f) : y.Grows (fun z => star (f z)) where
  lifts := s.lifts.conj
  periodic x t k ik := congrArg Star.star (s.periodic x t k ik)
  has k ik σ x n := by
    rw [← neg_neg k]
    exact (s.has _ ik.neg σ x (not_conj_zero n)).neg
  sat h k ik θ σ x n a wa := by
    rw [← neg_neg k]
    exact (s.sat h _ ik.neg θ σ x (not_conj_zero n) a wa).neg
  weather z hz q o θ := (s.weather z hz q o θ).linear
    (starLinearEquiv K (A := KC)).toLinearMap

theorem lifts_clock (l : Lifts f) (x) : Lifts (fun t => f (t, x)) := by
  zread [l]

theorem lifts_at_trim (l : Lifts f) (h θ x) :
    Lifts (fun t => f (θ + trim h t, x)) := by zread [l, lifts_trim h]

theorem periodic_at_trim (p : Clock.Periodic f) (h θ x) :
    PeriodicZ (fun t => f (θ + trim h t, x)) := by
  intro t k ik
  dsimp only
  rw [trim_add, ← add_assoc]
  exact p _ _ _ (cartInt_trim h ik)

theorem Grows.mul [FourierTheory] (s : y.Grows f) (t : y.Grows g) : y.Grows (f * g) where
  lifts := s.lifts.mul t.lifts
  periodic x z k ik := congrArg₂ (· * ·) (s.periodic x z k ik) (t.periodic x z k ik)
  weather z hz q o θ := (s.weather z hz q o θ).mul (t.weather z hz q o θ)
  has k ik σ x n := by
    obtain ⟨l, il, b⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
      (lifts_clock s.lifts (σ, x)) (s.periodic _)
      (lifts_clock t.lifts (σ, x)) (t.periodic _) ik n
    rw [← add_sub_cancel l k]
    exact (s.has _ il σ x (left_ne_zero_of_mul b)).add
      (t.has _ (ik.sub il) σ x (right_ne_zero_of_mul b))
  sat h k ik θ σ x n a wa := by
    obtain ⟨l, il, b⟩ := exists_of_fourierCoeffZ_bilin_ne (LinearMap.mul KC KC)
      (lifts_at_trim s.lifts h θ (σ, x)) (periodic_at_trim s.periodic _ _ _)
      (lifts_at_trim t.lifts h θ (σ, x)) (periodic_at_trim t.periodic _ _ _) ik n
    rw [← add_sub_cancel l k]
    exact (s.sat h _ il θ σ x (left_ne_zero_of_mul b) a wa).add
      (t.sat h _ (ik.sub il) θ σ x (right_ne_zero_of_mul b) a wa)

/-! ### Fourier weather -/

/-- Switching to demodulated amplitudes over the same pose. -/
theorem weather_mode [FourierTheory] (l : Lifts f) (p : Clock.Periodic f)
    (z : K → (ρ → K) × K4) (q : K → Mode m K) :
    (∀ θ, Arc (fun t => f (θ - q t, z t))) ↔
      ∀ k, CartInt k → Arc (fun t => waveZ k (-q t) * Clock.mode f k (z t)) := by
  refine (arc_iff_fourierCoeffZ (f := fun t θ => f (θ - q t, z t)) ?_ ?_).trans ?_
  · intro t _
    zread [l]
  · intro t _ θ k ik
    dsimp only
    rw [add_sub_right_comm]
    exact p _ _ _ ik
  · refine forall_congr' fun k => forall_congr' fun ik => ?_
    have this (t) := fourierCoeffZ_translate (lifts_clock l (z t)) (p _) (-q t) ik
    simp only [sub_eq_add_neg, this]
    rfl

theorem Grows.mode [FourierTheory] (s : y.Grows f)
    {z} (hz : z ∈ y.poses) {q} (o : y.Outfit z q) {k} (ik : CartInt k) :
    Arc (fun t => waveZ k (-q t) * Clock.mode f k (z t)) :=
  (weather_mode s.lifts s.periodic z q).mp (s.weather z hz q o) k ik

theorem hard_trim (h : Hue m) (k : Mode m K) :
    (score (trim h k)).hard h = (score k).hard h := by
  apply Prod.ext <;> funext p i
  · exact Function.update_of_ne (show clock h (.knot p i) ≠ _ from by simp [clock]) _ _
  · exact Function.update_of_ne (show clock h (.tick p i) ≠ _ from by simp [clock]) _ _

namespace Proper

variable [Finite ρ] [Pen.Press] [Camera] [Flute] [Heads]
variable (h : y.Proper)

include h

omit [E.Size] in
theorem register : y.b.Register y.skin.f := by
  obtain ⟨p, r, b, f, _⟩ := h.setting
  rw [b, f]
  exact r.receipt.well.register

theorem orbit_zero (c θ σ a) : y.Orbit c 0 θ σ a :=
  .zero h.register

theorem has_zero (x) : y.Has x 0 where
  extras _ := rfl
  knot _ _ _ := .zero h.limit_pos.le
  tick c _ _ := .zero (mul_pos (mul_pos h.register.tau_pos
    (h.register.mesh_pos c)) h.limit_pos).le
  mask _ := Price.zero
  patch _ n := False.elim (n rfl)
  shiny _ n := False.elim (n rfl)

variable [FourierTheory]

theorem from_modes (s : y.Grows f) (l : Lifts g) (p : Clock.Periodic g) (fr : From g f) :
    y.Grows g where
  lifts := l
  periodic := p
  has k ik σ x n := by
    obtain ⟨b, d⟩ := fr.modes k ik
    rw [d, Pi.smul_apply, smul_eq_mul] at n
    exact s.has _ ik σ x (right_ne_zero_of_mul n)
  weather z hz q o := by
    refine (weather_mode l p z q).mpr fun k ik => ?_
    obtain ⟨b, d⟩ := fr.modes k ik
    simp only [d, Pi.smul_apply, smul_eq_mul, mul_left_comm _ b]
    exact .mul (.const _) (s.mode hz o ik)
  sat c k ik θ σ x n a wa := by
    by_cases e : (score k).hard c = 0
    · rw [e]; exact h.orbit_zero ..
    obtain ⟨j, ij, rfl, _⟩ := slice_ne_mode c (lifts_clock l _) (p _) ik n
    rw [hard_trim] at e
    obtain ⟨b, d⟩ := fr.mask c j ij e
    rw [slice_multiply c (lifts_clock s.lifts (σ, x)) (s.periodic _)
      (lifts_clock l _) (p _) ik (c := b) (fun k ik e => congrFun (d k ik e.symm) _)] at n
    exact s.sat _ _ ik _ _ _ (right_ne_zero_of_mul n) _ wa

theorem stationary (g : (ρ → K) × K4 → KC) (lift : Lifts g)
    (out : ∀ z ∈ y.poses, ∃ q, y.Outfit z q) :
    y.Grows (fun z => g z.2) ↔ ∀ z ∈ y.poses, Arc (fun t => g (z t)) := by
  refine ⟨fun s z hz => ?_, fun a => ⟨by zread [lift], fun _ _ _ _ => rfl,
    ?_, ?_, fun z hz _ _ _ => a z hz⟩⟩
  · obtain ⟨q, o⟩ := out z hz
    exact s.weather z hz q o 0
  · intro k ik σ x n
    simp only [Clock.mode, fourierCoeffZ_const _ ik] at n
    by_cases e : k = 0
    · rw [e]; exact h.has_zero _
    · exact False.elim (n (ite_eq_right e))
  · intro c k ik θ σ x n a _
    simp only [slice, fourierCoeffZ_const _ ik] at n
    by_cases e : k = 0
    · rw [e]; exact h.orbit_zero ..
    · exact False.elim (n (ite_eq_right e))

end Proper

/-! ### Frequency range -/

theorem Has.whistle {x k} (h : y.Has x k) : whistle k = 0 := h.extras none

omit [E.Size] in
theorem row_nonzero (r : Row m K) (p : r.play) : r ≠ 0 := by
  rintro rfl
  simp [Row.play, Hard.play_zero] at p

omit [E.Size] in
theorem row_play (r : Row m K) (u : r.hard.Unison) (n : r ≠ 0) : r.play := by
  by_contra! d
  simp [Row.play] at d
  exact n (Prod.ext (u.mute d.1) d.2)

theorem Has.row {k x} (h : y.Has x k) (n : k ≠ 0) : ∃ c, score k c ≠ 0 := by
  by_contra! d
  apply n
  funext i
  obtain ⟨(⟨c, p⟩ | j), rfl⟩ := (dial m).surjective i
  · have : (score k c).write p = (0 : Row m K).write p := by rw [d]
    cases p <;> exact this
  · exact h.extras j

theorem Has.patch_hard {k x} (h : y.Has x k) {c} (n : (score k).hard c ≠ 0) :
    x ∈ y.patch c :=
  h.patch c (fun e => n (congrArg Prod.fst e))

namespace Proper
variable [Finite ρ] [Pen.Press] [Camera] [Flute] [Heads] (h : y.Proper)
include h

omit [E.Size] in
theorem clear (c : Hue m) : y.skin.f * c.band.grid < y.skin.f * c.band.pulse :=
  mul_lt_mul_of_pos_left (lt_add_of_pos_right _ c.band.gap_pos) h.register.pos

variable [FourierTheory]

theorem score_range (s : y.Grows f) {k σ x} (ik : CartInt k) (e : Clock.mode f k (σ, x) ≠ 0) :
    y.b.Range y.skin.f (score k) where
  hard c := by
    by_cases n : (score k).hard c = 0
    · rw [n]; exact .zero h.register
    obtain ⟨a, wa⟩ := ((s.has k ik _ _ e).patch_hard n).2.2
    obtain ⟨θ, d⟩ := mode_ne_slice c (lifts_clock s.lifts _) (s.periodic _) ik e
    have sat := s.sat _ _ (cartInt_trim c ik) θ σ x d a wa
    rw [hard_trim] at sat
    exact sat.plays h.register (h.clear c)
  mask c := by
    refine ⟨cartInt_k.mp (cartInt_pi.mp ik (clock c .mask)), ((s.has k ik _ _ e).mask c).mono ?_⟩
    exact neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.mask.2
      c.band.gap_pos.le) h.register.pos.le)

theorem range (s : y.Grows f) {k σ x} (ik : CartInt k) (n : k ≠ 0)
    (e : Clock.mode f k (σ, x) ≠ 0) : y.skin.plan.Has k ∧ x ∈ y.skin.plan.face k := by
  have t := s.has k ik _ _ e
  obtain ⟨c, nc⟩ := t.row n
  have a := h.score_range s ik e
  refine ⟨⟨ik, ⟨a, ?_, fun c p => (t.patch c (row_nonzero _ p)).1, ?_, fun _ => t.extras _⟩⟩,
    (t.patch c nc).2.1, fun q => False.elim (q t.whistle),
    fun d p => (t.patch d (row_nonzero _ p)).2.2⟩
  · by_contra! v
    exact nc (congrFun (Score.mute (fun d => (a.hard d).2) (by simpa using v)) c)
  · rw [t.whistle]
    exact ⟨.zero, fun q => False.elim (q rfl)⟩
end Proper

/-! ### Clock gearbox -/

omit [Zoom] [E.Size] in
theorem sum_pin {R : Type} [AddCommMonoid R] (q : Pin m → R) :
    ∑ i, q i = q .mask + ∑ p, ∑ j, (q (.knot p j) + q (.tick p j)) := by
  let e : Unit ⊕ (Pool m × Fin 23) ⊕ (Pool m × Fin 23) ≃ Pin m :=
    { toFun := Sum.elim (fun _ => .mask) (Sum.elim
        (fun p => .knot p.1 p.2)
        (fun p => .tick p.1 p.2))
      invFun := fun
        | .mask => .inl ()
        | .knot p j => .inr (.inl (p, j))
        | .tick p j => .inr (.inr (p, j))
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }
  simp only [← Equiv.sum_comp e q, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_add_distrib, Fintype.sum_unique]
  rfl

omit [Zoom] in
theorem sum_clock {R : Type} [AddCommMonoid R] (q : Fin (dim m) → R) :
    ∑ i, q i = (∑ h, ∑ j, q (clock h j)) + ∑ i, q (dial m (.inr i)) := by
  rw [← Equiv.sum_comp (dial m) q, Fintype.sum_sum_type, Fintype.sum_prod_type]

section
variable {h h' : Hue m} (q : Pin m → K)

theorem embed_ne (d : h' ≠ h) (p) : embed h q (clock h' p) = 0 := by
  simp [embed, clock, d]

theorem embed_extra (h : Hue m) (i) : embed h q (dial m (.inr i)) = 0 := by
  simp [embed]

theorem dot_embed (k : Mode m K) (h : Hue m) :
    k ⬝ᵥ embed h q = ∑ i, k (clock h i) * q i := by
  rw [dotProduct, sum_clock, Finset.sum_eq_single h]
  · simp [embed_clock, embed_extra]
  · intro _ _ d
    simp [embed_ne _ d]
  · simp

def embedLinear (h : Hue m) : (Pin m → K) →ₗ[K] Mode m K where
  toFun := embed h
  map_add' q q' := by
    funext i
    simp only [embed, Pi.add_apply]
    split
    · split <;> simp
    · simp
  map_smul' r q := by
    funext i
    simp only [embed, Pi.smul_apply]
    split
    · split <;> simp
    · simp
end

section
variable (b : Roll m K) (h : Hue m) (c : K)

omit [E.Size]

def penLinear (p : Pool m) (i : Fin 24) (k t : K) :
    Launch K × Sym K →ₗ[K] K where
  toFun v := b.pen h p i k t (c, v)
  map_add' v w := by
    simp [Roll.pen, Matrix.add_mulVec, dotProduct_add]
    ring
  map_smul' r v := by
    simp [Roll.pen, Matrix.smul_mulVec, dotProduct_smul]
    ring

def maskLinear : Launch K →ₗ[K] K where
  toFun := b.penMask h c
  map_add' := by intros; simp [Roll.penMask]; ring
  map_smul' := by intros; simp [Roll.penMask]; ring

def note (v : Launch K × Sym K) : Pin m → K
  | .mask => maskLinear b h c v.1
  | .knot p i => if i.castSucc ∈ vertexSet p then
      penLinear b h c p i.castSucc 1 0 v / (2 * K.pi) else 0
  | .tick p i => if i.castSucc ∈ vertexSet p then
      penLinear b h c p i.castSucc 0 1 v / (2 * K.pi) else 0

def noteLinear : Launch K × Sym K →ₗ[K] Pin m → K where
  toFun := note b h c
  map_add' v w := by
    funext i
    cases i <;> simp [note, add_div] <;> split <;> simp
  map_smul' r v := by
    funext i
    cases i <;> simp [note, mul_div_assoc]

theorem pen_basis (p : Pool m) (i : Fin 24) (k t : K) (v) :
    b.pen h p i k t (c, v) =
      k * penLinear b h c p i 1 0 v + t * penLinear b h c p i 0 1 v := by
  change _ = k * b.pen h p i 1 0 _ + t * b.pen h p i 0 1 _
  rw [← b.pen_mul, ← b.pen_mul, ← b.pen_add,
    mul_one, mul_zero, mul_one, mul_zero, zero_add, add_zero]
end

def mix (b : Roll m K) (h : Hue m) (c : K) :
    Launch K × Sym K →ₗ[K] Mode m K :=
  (embedLinear h).comp (noteLinear b h c)

theorem dot_mix (k : Mode m K) (b : Roll m K) (h : Hue m) (c : K) (v) :
    k ⬝ᵥ mix b h c v =
      (score k).mask h * b.penMask h c v.1 +
        b.line h (c, v) ((score k).hard h) / (2 * K.pi) := by
  change k ⬝ᵥ embed h (note b h c v) = _
  rw [dot_embed, sum_pin]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [Roll.line, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show vertexSet p = Finset.univ.filter (· ∈ vertexSet p) by simp]
  rw [Finset.sum_filter, Fin.sum_univ_castSucc (n := 23), Label.full_last, Label.full_last,
    b.pen_zero, zero_div, ite_self, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Label.full_castSucc, Label.full_castSucc, note, note]
  split
  · rw [pen_basis, add_div, mul_div_assoc, mul_div_assoc]
    rfl
  · simp

section
variable (y : Yard m ρ) (h : Hue m) (σ : ρ → K)

abbrev center (a : Coord K) := (y.b.spindle h).center a.1

theorem calm_mix (a) :
    calm y.b h a = mix y.b h (y.center h a) (a.1, y.W h a) := rfl

theorem gear_mix (a) :
    y.gear h σ a = mix y.b h (y.center h a) (y.packet h σ a).2 := rfl

theorem dot_calm (a) (k : Mode m K) :
    k ⬝ᵥ calm y.b h a =
      (score k).mask h * y.b.mask h a.1 +
        y.b.music h ((score k).hard h) a / (2 * K.pi) := by
  rw [y.calm_mix, dot_mix]
  rfl

theorem dot_gear (a) (k : Mode m K) :
    k ⬝ᵥ y.gear h σ a =
      (score k).mask h * y.psi h σ a.1 +
        y.b.line h (y.packet h σ a) ((score k).hard h) / (2 * K.pi) := by
  rw [gear_mix, dot_mix]
  rfl

omit [E.Size] in
def breeze (c : K) : K × K →ₗ[K] Launch K × Sym K where
  toFun w := ((y.b.spindle h).delta c w.1 w.2, 0)
  map_add' _ _ := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [Spindle.delta, mul_add]
      abel
    · simp
  map_smul' _ _ := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp [Spindle.delta, mul_add, mul_left_comm]
    · simp

def gustMap (c : K) : K × K →ₗ[K] Mode m K :=
  (mix y.b h c).comp (y.breeze h c)

theorem gear_calm (a) :
    y.gear h σ a = calm y.b h a + y.gustMap h (y.center h a) (y.wind σ) := by
  rw [gear_mix, y.calm_mix, gustMap, LinearMap.comp_apply, ← map_add]
  congr 1
  apply Prod.ext
  · rfl
  · exact (add_zero _).symm

theorem music_gear (a t) (k : Mode m K) :
    k ⬝ᵥ (y.gear h σ (a.1, t) - y.gear h σ a) =
      (y.b.music h ((score k).hard h) (a.1, t) -
        y.b.music h ((score k).hard h) a) / (2 * K.pi) := by
  rw [gear_calm, gear_calm, show y.center h (a.1, t) = y.center h a from rfl,
    add_sub_add_right_eq_sub, dotProduct_sub, y.dot_calm, y.dot_calm, sub_div]
  exact add_sub_add_left_eq_sub ..
end

namespace Proper
variable [Finite ρ] [Flute]
variable (h : y.Proper)
section
omit [E.Size]

/-- Underlying annual choices. -/
def year (h : y.Proper) : Concert m := h.setting.choose

theorem ready : h.year.Ready := h.setting.choose_spec.1
theorem roll : y.b = h.year.roll := h.setting.choose_spec.2.1
theorem scale : y.skin.f = h.year.f := h.setting.choose_spec.2.2.1
theorem skin : y.skin.Setting h.year.A h.year.d := h.setting.choose_spec.2.2.2

variable [Pen.Press] [Camera] [Heads]

theorem receipt : h.year.Receipt := h.ready.receipt

theorem well : y.b.Well y.skin.f h.year.A := by
  rw [h.scale, h.roll]; exact h.receipt.well

theorem copy : y.b.Copy h.year.punch := by
  rw [h.roll]; exact h.receipt.copy

variable (c : Hue m)

include h

theorem lifts_displacement :
    Lifts (fun z : (ρ → K) × Launch K => y.displacement c z.1 z.2) := by
  unfold displacement Spindle.delta pivot
  have s := h.copy.spindle c
  zread [s.center, s.azim, s.tilt, h.wind.lifts]

theorem lifts_packet :
    Lifts (fun z : (ρ → K) × Coord K => y.packet c z.1 z.2) := by
  unfold packet
  zread [h.copy.packet c, h.lifts_displacement c]

theorem lifts_psi :
    Lifts (fun z : (ρ → K) × Launch K => y.psi c z.1 z.2) := by
  unfold psi Roll.penMask
  zread [h.copy.fix c, (h.copy.spindle c).center, h.lifts_displacement c]

theorem lifts_shift (i : Pin m) :
    Lifts (fun z : (ρ → K) × Coord K => y.shift c z.1 z.2 i) := by
  cases i with
  | mask =>
    simp only [shift]
    zread [h.lifts_psi c]
  | knot p i | tick p i =>
    have lift (r s : K) : Lifts (y.b.pen c p i.castSucc r s) :=
      ⟨_, h.copy.pen _ _ _ (.rep r) (.rep s)⟩
    simp only [shift, div_eq_mul_inv]
    unfold Lifts
    split
    · exact ((lift _ _).comp (h.lifts_packet c) (Set.mapsTo_univ _ _)).mul (.const _)
    · exact .const _

end
variable [Pen.Press] [Camera] [Heads] (c : Hue m)
include h

theorem lifts_gear :
    Lifts (fun z : (ρ → K) × Coord K => y.gear c z.1 z.2) := by
  refine .pi (fun i => ?_)
  unfold gear embed
  cases (dial m).symm i with
  | inl t =>
    rcases t with ⟨d, p⟩
    by_cases e : d = c
    · simpa only [ite_eq_left e] using h.lifts_shift c p
    · simp only [ite_eq_right e]; exact .const _
  | inr _ => exact .const _
end Proper

/-! ### Threads

Coherent gear choices along poses. -/

variable {z : K → (ρ → K) × K4}

abbrev ThreadBase (m : Menu) := Hue m → K → Coord K

structure Thread (y : Yard m ρ) (z : K → (ρ → K) × K4) (a : ThreadBase m) : Prop where
  pose : z ∈ y.poses
  flight (h) : (z 0).2 ∈ y.patch h → y.Flight h z (a h)

def dress (y : Yard m ρ) (z : K → (ρ → K) × K4) (a : ThreadBase m)
    (t : K) : Mode m K :=
  ∑ h, if (z 0).2 ∈ y.patch h then y.gear h (z t).1 (a h t) else 0

variable [Finite ρ]
variable {a : ThreadBase m}

omit [E.Size] in
theorem Day.pulled (d : y.Day) (hz : z ∈ y.poses) {t} (ht : t ∈ delta)
    {h} (p : (z t).2 ∈ y.patch h) : (z 0).2 ∈ y.patch h :=
  let ⟨_, w⟩ := d.kin hz ht p
  w.patch 0 zero_mem_delta

omit [E.Size] in
theorem Day.thread (d : y.Day) (hz : z ∈ y.poses) : ∃ a, y.Thread z a := by
  choose! a m using fun h => d.kin (h := h) hz zero_mem_delta
  exact ⟨a, hz, fun h p => (m h p).toFlight⟩

omit [Finite ρ] in
theorem dress_clock {h} (p : (z 0).2 ∈ y.patch h) (t i) :
    y.dress z a t (clock h i) = y.shift h (z t).1 (a h t) i := by
  rw [dress, Finset.sum_apply, Finset.sum_eq_single h]
  · rw [ite_eq_left p, gear, embed_clock]
  · intro c _ n
    split
    · exact embed_ne _ (Ne.symm n) _
    · rfl
  · simp

namespace Proper
variable [Flute]
variable (hy : y.Proper)
include hy

theorem flight_gear {h b} (f : y.Flight h z b) :
    Arc (fun t => y.gear h (z t).1 (b t)) := by
  have q : Arc (fun t => ((b t).1, y.W h (b t))) := ⟨f.arc.fst, f.w⟩
  refine ((q.linear (mix y.b h (y.center h (b 0)))).add
    ((hy.arc_wind f.pose).linear (y.gustMap h (y.center h (b 0))))).congr ?_
  intro t ht
  dsimp only
  rw [gear_calm, y.calm_mix, show y.center h (b t) = _ from f.center t ht]

theorem dress_outfit (q : y.Thread z a) : y.Outfit z (y.dress z a) where
  arc := by
    unfold dress
    apply Arc.sum
    intro c _
    by_cases p : (z 0).2 ∈ y.patch c
    · simp only [ite_eq_left p]
      exact hy.flight_gear (q.flight c p)
    · simp only [ite_eq_right p]; exact .const _
  match_shift t ht h p :=
    let p₀ := hy.day.pulled q.pose ht p
    ⟨a h t, (q.flight h p₀).witness t ht, dress_clock p₀ t⟩

theorem outfit (hz : z ∈ y.poses) : ∃ q, y.Outfit z q :=
  let ⟨_, t⟩ := hy.day.thread hz
  ⟨_, hy.dress_outfit t⟩

end Proper

namespace Day

variable (d : y.Day) {h : Hue m} {x x' : K4}
include d
omit [E.Size]

/-- Traverse a disc, tracking even tiny displacements. -/
theorem traverse (p : x ∈ y.patch h) (σ : ρ → K)
    {r} (w : y.route ≤ r) (m : x' ∈ disc r x) :
    ∃ (u : K → K4) (t : K) (a : K → Coord K),
      y.Flight h (fun t => (σ, u t)) a ∧
      u 0 = x ∧ u t = x' ∧ t ∈ delta ∧ High (r - y.route) t := by
  obtain ⟨s, rs, b⟩ := m
  let t := mon (s - y.route)
  have e : ExactPrice (s - y.route) t := .mon _
  have g := e.high_iff.mpr (sub_lt_sub_right rs y.route)
  have ht := mem_delta.mpr (g.mono (sub_nonneg.mpr w))
  let v := t⁻¹ • (x' - x)
  have pv : Price y.route v := (e.inv.price.smul b).mono (by linarith only)
  let u := fun z : K => x + z • v
  have i : u 0 = x := by simp [u]
  have j : u t = x' := by simp only [u, v, smul_inv_smul₀ e.ne_zero, add_sub_cancel]
  have pose := d.route h σ u (.line ..) (i.symm ▸ p) (by rw [i]; exact mapsTo_line_disc _ pv)
  obtain ⟨a, w⟩ := d.kin (h := h) pose zero_mem_delta (show u 0 ∈ _ from i.symm ▸ p)
  exact ⟨u, t, a, w.toFlight, i, j, ht, g⟩

theorem open_patch (p : x ∈ y.patch h) (m : x' ∈ disc y.route x) : x' ∈ y.patch h := by
  obtain ⟨_, t, _, q, _, rfl, ht, _⟩ := d.traverse p 0 le_rfl m
  exact q.patch t ht

theorem on_route (p : x ∈ y.patch h) (σ : ρ → K)
    {u} (c : Arc u) (m : Set.MapsTo u delta (disc y.route x)) :
    (fun t => (σ, u t)) ∈ y.poses :=
  d.route h σ u c (d.open_patch p (m zero_mem_delta)) (by
    rw [disc_eq (m zero_mem_delta)]
    exact m)

end Day

/-! ### Width of demodulated modes -/

section
variable (y : Yard m ρ)
omit [Finite ρ]

/-- Transported currency on a fixed knot. -/
def cash (h : Hue m) (κ : Knots m K) (d : Hard m K) (a : Coord K) : K :=
  contract (y.W h a) (y.b.bill h κ d)

def anthem (song : Bool) (k : Mode m K) (x : K4) : KC :=
  (if song then y.b.tone (score k) true x else y.b.additive (score k) x) *
    y.b.tone (score k) false x

def stanza (song : Bool) (k : Mode m K) (x : K4) (h : Hue m) : KC :=
  (if ((score k).hard h).play then
    if song then y.b.voice (score k) true h x else y.b.loop (score k) h x
  else 1) *
  (if (score k).mask h ≠ 0 then y.b.voice (score k) false h x else 1)

theorem anthem_prod (song k x) :
    y.anthem song k x = ∏ h, y.stanza song k x h := by
  simp only [stanza, Finset.prod_mul_distrib]
  cases song <;> simp [anthem, Roll.additive, Roll.tone, Score.active, Score.pegs,
    Score.masks, Finset.prod_filter]

theorem stanza_mute (song k x h) (e : score k h = 0) : y.stanza song k x h = 1 := by
  simp [stanza, Score.hard, Score.mask, e, Hard.play_zero]

end

omit [Finite ρ] in
theorem wave_calm (k : Mode m K) (y : Yard m ρ) (h a) :
    waveZ k (calm y.b h a) = KC.phase (y.b.music h ((score k).hard h) a) *
      KC.wave ((score k).mask h * y.b.mask h a.1) := by
  rw [waveZ, pairZ_mode, y.dot_calm, KC.wave_add, mul_comm]
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')]

namespace Proper
variable [Flute] [Pen.Press] [Camera] [Heads]
variable (hy : y.Proper)
include hy

theorem stanza_lit (song : Bool) {k : Mode m K} (r : y.b.Range y.skin.f (score k))
    {h u} (lit : y.b.Lit h u) :
    y.stanza song k ((y.b.chart h).pos u) h =
      (if song then KC.phase (y.cash h ((score k).hard h).knot ((score k).hard h) u) else 1) *
        waveZ k (calm y.b h u) := by
  rw [stanza, y.wave_calm, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ ?_
  · have d := (r.hard h).2
    split
    · split
      · rw [(hy.well.bite.tone _ r true).voice h u lit]
        change KC.phase (y.b.song h _ u) = _
        rw [hy.well.ink.balanced.song_pay h d, KC.phase_add, mul_comm]
        rfl
      · rw [one_mul, (hy.well.radio.decode _ r).matchLine h u lit]
    · rename_i n
      rw [d.mute (by simpa using n), Roll.music_line, map_zero, cash, map_zero, contract_zero,
        KC.phase_zero, ite_self, one_mul]
  · split
    · exact (hy.well.bite.tone _ r false).voice h u lit
    · rename_i n
      rw [not_ne_iff.mp n, zero_mul, KC.wave_zero]

end Proper

theorem wave_neg_sum {ι : Type} (s : Finset ι) (q : ι → Mode m K) (k : Mode m K) :
    waveZ k (-(∑ i ∈ s, q i)) = ∏ i ∈ s, waveZ k (-q i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, neg_zero, waveZ_zero_right, Finset.prod_empty]
  | @insert i s n ih =>
    rw [Finset.sum_insert n, neg_add, waveZ_add_right, ih, Finset.prod_insert n]

/-- Two pieces of geometry used for width, verified later. -/
structure Tailwind (y : Yard m ρ) : Prop where
  lit {h u} : Attached (y.b.wing h) u → y.b.Lit h u
  repay {z h u} : y.Flight h z u → ∀ {d}, y.b.Tight h d →
    Arc (fun t => KC.phase (y.cash h d.knot d (u t)))

namespace Proper
variable [Flute] [Pen.Press] [Camera] [Heads]
variable (hy : y.Proper)
include hy

theorem anthem_arc (w : y.Tailwind) (song : Bool) {k : Mode m K}
    (r : y.b.Range y.skin.f (score k)) (q : y.Thread z a)
    (sky : ∀ t, (z t).1 = (z 0).1)
    (patch : ∀ h, score k h ≠ 0 → (z 0).2 ∈ y.patch h) :
    Arc (fun t => y.anthem song k (z t).2 * waveZ k (-y.dress z a t)) := by
  simp only [anthem_prod, dress, wave_neg_sum, ← Finset.prod_mul_distrib]
  refine Arc.prod_finset fun h _ => ?_
  by_cases p : (z 0).2 ∈ y.patch h
  swap
  · have : score k h = 0 := by_contra fun e => p (patch h e)
    simp only [stanza_mute _ _ _ _ _ this, ite_eq_right p]
    exact .const _
  have f := q.flight h p
  have b : Arc (fun t => if song then
      KC.phase (y.cash h ((score k).hard h).knot ((score k).hard h) (a h t)) else 1) := by
    cases song
    · exact .const _
    · exact w.repay f (r.hard h).1
  refine (b.mul (.const
    (waveZ k (-y.gustMap h (y.center h (a h 0)) (y.wind (z 0).1))))).congr ?_
  intro t ht
  obtain ⟨atc, e⟩ := f.witness t ht
  dsimp only
  rw [ite_eq_left p, sky t, gear_calm, show y.center h (a h t) = _ from f.center t ht,
    ← e, hy.stanza_lit song r (w.lit atc),
    mul_assoc, ← waveZ_add_right, neg_add, add_neg_cancel_left]

end Proper

omit [Finite ρ] in
theorem face_patch {k x} (s : y.skin.plan.Has k) (m : x ∈ y.skin.plan.face k)
    {h} (n : score k h ≠ 0) : x ∈ y.patch h := by
  have l : y.skin.Legal k := s.2
  have p := row_play _ (l.range.hard h).2 n
  exact ⟨l.enjoys h p, m.1, m.2.2 h p⟩

omit [Finite ρ] in
theorem exists_row {k} (s : y.skin.plan.Has k) : ∃ h, score k h ≠ 0 := by
  have l : y.skin.Legal k := s.2
  by_contra! a
  have p := l.play
  rw [show score k = 0 from funext a, Score.play_zero] at p
  contradiction

theorem star_wave_cancel (u v : KC) (k q : Mode m K) :
    star (u * waveZ k q) * (waveZ k q * v) = star u * v := by
  change starRingEnd KC _ * _ = starRingEnd KC _ * v
  rw [map_mul, conj_waveZ, mul_assoc, ← mul_assoc (waveZ (-k) _),
    ← waveZ_add_left, neg_add_cancel, waveZ_zero_left, one_mul]

theorem Proper.width [Flute] [Pen.Press] [Camera] [Heads] [FourierTheory]
    (hy : y.Proper) (w : y.Tailwind) (song : Bool)
    (s : y.Grows f) {k} (hk : y.skin.plan.Has k) (σ) {x} (m : x ∈ y.skin.plan.face k) :
    Hol (fun u => star (y.anthem song k u) * Clock.mode f k (σ, u)) (disc y.route x) := by
  intro u arc moves
  have l : y.skin.Legal k := hk.2
  obtain ⟨h, n⟩ := exists_row hk
  have pose := hy.day.on_route (face_patch hk m n) σ arc moves
  obtain ⟨a, q⟩ := hy.day.thread pose
  have A := hy.anthem_arc w song l.range q (fun _ => rfl)
    (fun _ n => hy.day.open_patch (face_patch hk m n) (moves zero_mem_delta))
  have B := s.mode pose (hy.dress_outfit q) hk.1
  exact ((A.linear (starLinearEquiv K (A := KC)).toLinearMap).mul B).congr
    (fun _ _ => star_wave_cancel _ _ _ _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard
