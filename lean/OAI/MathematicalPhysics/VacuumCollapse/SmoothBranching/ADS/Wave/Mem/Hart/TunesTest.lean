module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Tunes.Scale

/-!
# Harmonic testing and conclusion

First we show frequency separation and prove the harmonic
test, for labels consisting of ordinary integers. All couplings
to outer marks are covered.
Then we saturate to get an unlimited bound on labels. At the
end we tune the stress and assemble the proof of `Hart.Core`.

including ADS locators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.KGrow

section
namespace Tunes
open scoped Static.OTame
open Pack ZoomCalc Point
open scoped ComplexConjugate

variable [Zoom]

open scoped Truss Static.Backing Point.Stage

theorem mistune_mist : mistune ≺ₖ[mist] 1 := by
  unfold mistune
  kgrow [eta_mist, Static.log_bound halo_pos halo_mist.bound .rfl]

theorem mistune_tiny : mistune ≺ₖ 1 := by kgrow [mistune_mist]

theorem tail_gain : eta^2 ≺ₖ mistune := by unfold mistune; kgrow [eta_pos, hum]

theorem split_gain : anis ≺ₖ mistune := by
  unfold anis mistune eta
  kgrow [hum, halo_pos, mu_tiny]

theorem int_pos {x v : K} {n : ℤ} (pv : 0 < v) (p : 0 < x) (ne : n ≠ 0)
    (h : x - n*v ≺ₖ v) : 0 < n := by
  by_contra! a
  have i : 0 < -(n : K)*v := mul_pos (neg_pos.mpr (by exact_mod_cast lt_of_le_of_ne a ne)) pv
  rw [neg_mul] at i
  kgrow [h, int_unit ne, pv, p, i]

namespace Scene

variable (S : Scene) {i : Species} {s e : K}

theorem vb : S.v .broad ≐ₖ 1 := S.broad.ν

theorem vn : 1 ≺ₖ S.v .narrow := by
  unfold v ν
  kgrow [S.narrow.d, S.d_pos S.narrow.pos]

theorem vn_mist : S.v .narrow ≐ₖ[mist] 1 := by
  unfold v ν; kgrow [S.narrow_d, S.sound.ratio_mist]

theorem vs (o : S.P = false) : 1 ≺ₖ[haze] S.v .sat := by
  unfold v ν d
  kgrow [S.sat_tiny o, (S.sat_thin o).pos, S.screen_haze]

theorem main (b) : Species.main b ∈ present S.P :=
  present_of_active (main_active _ _)

theorem vm (b) : 1 ≲ₖ S.v (.main b) ∧ S.v (.main b) ≐ₖ[mist] 1 := by
  cases b
  · exact ⟨S.vn.bound, S.vn_mist⟩
  · exact ⟨S.vb.2, S.vb.1.up, S.vb.2.up⟩

variable {S}

theorem thin_of_ν {t} (g : S.Thin t) (p : 0 < s) (c : S.ν s ≐ₖ S.ν t) : S.Thin s :=
  ⟨p, by kgrow [S.ν_sync p g.pos c, g.tiny]⟩

@[simp] theorem ν_inv (S : Scene) (s) : (S.ν s)⁻¹ = S.d s ^ 2 := inv_inv _
theorem v_inv (S : Scene) (i) : (S.v i)⁻¹ = S.d (S.W i)^2 := S.ν_inv _

/-! ## Pure thin multiples

The same argument covers narrow harmonics (possibly plus a
tail) and pure satellite harmonics. Here again ν is frequency,
Λ is energy in quadratic units:
Λ(s,e) = ν(s) × (e - center).
-/

variable [Truss]

theorem Slim.move (h : S.Slim i) (n : ℤ)
    (d : S.ν s - n*S.v i ≺ₖ 1)
    (l : S.ν s * (e-S.cost i) ≺ₖ (S.v i)⁻¹) :
    S.Λ s e - n * S.Λ (S.W i) (S.cost i) ≺ₖ (S.v i)⁻¹ := by
  have k := h.lim
  unfold Λ at *
  rw [← sub_add_sub_cancel e (S.cost i) _, mul_add, ← mul_assoc, add_sub_assoc, ← sub_mul]
  change _ + (S.ν s - n*S.v i) * _ ≺ₖ _
  change S.v i * _ ≲ₖ 1 at k
  otame [d, l, k, S.v_pos h.mem]

omit [Truss] in
theorem Slim.small (h : S.Slim i) : (S.v i)⁻¹ ≺ₖ 1 := by
  rw [S.v_inv]; kgrow [h.thin.d]

theorem Slim.high (h : S.Slim i) {n : ℤ} (u : 2 ≤ n)
    (g : S.split ≺ₖ (S.v i)⁻¹ ∨ (S.v i)⁻¹ ≺ₖ S.split)
    {x} (px : S.Probe false s e x)
    (t : S.Thin s) (f : S.ν s ≐ₖ S.v i)
    (d : S.ν s - n*S.v i ≺ₖ 1)
    (l : S.ν s * (e-S.cost i) ≺ₖ (S.v i)⁻¹) : False := by
  refine px.high t (.intCast n) (int_lim _) (by exact_mod_cast u) ?_ ?_
  · rw [← S.ν_inv]
    exact g.imp (fun k => by otame [f, k]) (fun k => by otame [f, k])
  have e1 := h.move n d l
  have e2 := h.shift
  rw [← S.v_inv] at e2
  have k := S.ν_pos t.pos
  have j := S.v_pos h.mem
  have e3 : n * (S.ν s)⁻¹ - (S.v i)⁻¹ ≺ₖ (S.ν s)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div (S.v i), div_sub_div _ _ k.ne' j.ne', mul_one,
      ← neg_sub (S.ν s)]
    otame [d, k, h.small, j]
  rw [← S.ν_inv, show S.Λ s e - n*S.γ + Flare.coal * _ * _ =
    (S.Λ s e - n*S.Λ (S.W i) (S.cost i)) +
    n * (S.Λ (S.W i) (S.cost i) - S.γ + Flare.coal * (S.v i)⁻¹ * 2) +
    2*Flare.coal*n*(n*(S.ν s)⁻¹-(S.v i)⁻¹) by ring]
  otame [e1, e2, e3, int_lim n, f, Flare.coal_lim]

/-! ## One main mark plus tail -/

theorem cost_main (S : Scene) (b) (o : S.P = false) : S.cost (.main b) ≲ₖ 1 := by
  cases b
  · exact S.slim.cost_lim o
  · change S.cost .broad ≲ₖ 1
    rw [← sub_add_cancel (S.cost .broad) (K.log (S.W .broad))]
    exact S.sail.lim.add (log_lim S.broad.pos (S.broad.size.trans (S.screen_unit o)))

/-- Approximate detunings for either main mark with a positive
coefficient. Energy is measured relative to mark, but multiplied
by frequency — precise enough to detect a nonempty tail. -/
structure Bite (S : Scene) (b : Bool) (n : ℤ) (s e : K) : Prop where
  split : S.SplitOK
  coeff : 0 < n
  pos : 0 < s
  freq : S.ν s - n * S.v (.main b) ≲ₖ eta^2
  diff : S.ν s * (e - S.cost (.main b)) ≲ₖ mistune

namespace Bite
variable {b : Bool} {n : ℤ}

section
variable (g : S.Bite b n s e)
include g

omit [Truss] in
theorem sync : S.ν s ≐ₖ S.v (.main b) := by
  kgrow [g.freq, int_unit g.coeff.ne', eta_tiny, S.vm b |>.1]

omit [Truss] in
theorem width : s ≐ₖ S.W (.main b) := S.ν_sync g.pos (S.W_pos (S.main b)) g.sync

omit [Truss] in
theorem close : e - S.cost (.main b) ≲ₖ mistune := by kgrow [g.diff, g.sync, S.vm b |>.1]

omit [Truss] in
theorem one (u : n = 1) : S.ν s - S.v (.main b) ≲ₖ eta^2 := by simpa [u] using g.freq
end

section
variable (g : S.Bite true n s e)
include g

omit [Truss] in
theorem broad : S.Broad s := ⟨g.pos, g.width.trans S.broad.size⟩

theorem level_one (u : n = 1) : level s e - (pick false).E ≺ₖ 1 := by
  rw [← sub_add_sub_cancel _ (level (S.W (.main true)) (S.cost (.main true))) _]
  refine KStrict.add ?_ S.sail.like.diff
  rw [level, level, sub_sub_sub_cancel_right, sub_sub_sub_comm]
  have p := S.W_pos (S.main true)
  have k := S.ν_dif g.pos p g.sync
  change _ ≲ₖ (S.ν s - S.v (.main true)) / S.v (.main true) at k
  otame [g.close, mistune_tiny, log_diff_bound g.pos p g.width, k, g.one u, eta_tiny,
    S.vm true |>.1]

theorem wingB : S.Window true s e 1 := by
  refine S.wing_wide g.broad.wide ?_
  rw [← sub_add_sub_cancel _ (S.cost .broad) _]
  refine (g.close.trans mistune_tiny.bound).add ?_
  rw [← sub_add_sub_cancel _ (K.log (S.W .broad)) _]
  exact S.sail.lim.add (by
    have h : s ≐ₖ S.W .broad := g.width
    otame [log_diff_bound S.broad.pos g.pos h.symm, h, g.pos])

omit [Truss] in
theorem highB (u : 2 ≤ n) : Multiple n.toNat (S.W .broad) (S.cost .broad) s e S.ink := by
  let i := Species.main true
  have h : 2 ≤ n.toNat := by omega
  have p := S.W_pos (S.main true)
  have k := Clef.size_root h
  have ν : S.ν (S.W i / K.sqrt n.toNat) = n * S.v i := by
    rw [S.ν_root, show (n.toNat : K) = n from by exact_mod_cast Int.toNat_of_nonneg g.coeff.le]
    rfl
  have c : S.ν s ≐ₖ S.ν (S.W i / K.sqrt n.toNat) := by
    rw [ν]; kgrow [g.sync, int_unit g.coeff.ne']
  refine ⟨h, ?_, g.close.trans_strict ?_⟩
  · change s - S.W i / _ ≺ₖ S.W i * _
    have f := S.ν_dif g.pos (div_pos p k.pos) c
    rw [ν] at f
    kgrow [f, g.freq, eta_mist, S.ink_mist, S.vm true |>.1, int_unit g.coeff.ne', p, k.unit]
  · kgrow [mistune_mist, S.ink_mist]

end

section
variable (g : S.Bite false n s e)
include g

omit [Truss] in
theorem thin : S.Thin s := thin_of_ν S.narrow g.pos g.sync

omit [Truss] in
theorem faint : S.ν s * (e - S.cost .narrow) ≺ₖ (S.v .narrow)⁻¹ :=
  g.diff.trans_strict (by kgrow [mistune_mist, S.vn_mist])

omit [Truss] in
theorem shift : S.ν s - n*S.v .narrow ≺ₖ 1 := g.freq.trans_strict (by kgrow [eta_tiny])

theorem leading : S.Λ s e - n*S.γ ≺ₖ 1 := by
  rw [← sub_add_sub_cancel _ (n * S.Λ (S.W .narrow) (S.cost .narrow)) _, ← mul_sub]
  otame [S.slim.move n g.shift g.faint, S.slim.small, S.slim.lead, int_lim n]

theorem wingN : S.Window false s e (S.ν s) :=
  S.wing_thin g.thin (by otame [g.leading, S.gamma_lim, int_lim n])
end

variable (g : S.Bite b n s e)
include g

theorem normal {x} (px : S.Probe b s e x) :
    n = 1 ∧ S.ν s * (e - S.cost (.main b)) ≺ₖ mistune := by
  have u : n = 1 := by
    by_contra ne
    have m : 2 ≤ n := by have := g.coeff; omega
    cases b
    · exact S.slim.high m (.inl (by otame [g.split.upper, anis_mist, S.vn_mist]))
        px g.thin g.sync g.shift g.faint
    · exact px.no_broad g.broad (g.highB m)
  have overlap : 1 ≲ₖ (kip2 (S.state (.main b)) x).abs := by
    cases b
    · exact S.slim.overlap g.thin px (by simpa [u] using g.leading)
    · exact px.overlap_broad g.broad (g.level_one u)
  have cost : Price 0 s := by
    cases b
    · exact g.thin.price
    · exact g.broad.wide.price
  have py : S.Probe b (S.W (.main b)) (S.cost (.main b)) (S.state (.main b)) := by
    have z := S.carrier (S.main b)
    cases b <;> exact z
  refine ⟨u, ?_⟩
  have p := S.W_pos (S.main b)
  have k := (S.compare_width px py g.pos cost p g.width.symm overlap).trans
    (S.ν_dif p g.pos g.sync.symm)
  rw [← neg_sub (S.ν s), ← v] at k
  rw [← neg_sub]
  otame [k, g.one u, S.ν_pos g.pos, tail_gain]

theorem denied (fail : ¬ S.Pass b s e 1) :
    n = 1 ∧ S.ν s * (e - S.cost (.main b)) ≺ₖ mistune := by
  have νm := (S.vm b).2
  obtain ⟨u, t, k⟩ : ∃ u, S.Window b s e u ∧ u ≲ₖ halo*1 := by
    cases b
    · exact ⟨_, g.wingN, by otame [g.sync, νm, halo_mist]⟩
    · exact ⟨_, g.wingB, by otame [halo_mist]⟩
  obtain ⟨e', x, px, d⟩ := S.extract t one_pos k fail
  have f : S.ν s * (e' - e) ≺ₖ mistune := by otame [d, g.sync, νm, tail_gain, eta_mist]
  have bite : S.Bite b n s e' :=
    ⟨g.split, g.coeff, g.pos, g.freq, by
      rw [← sub_add_sub_cancel e' e _, mul_add]; exact f.bound.add g.diff⟩
  obtain ⟨j, h⟩ := bite.normal px
  refine ⟨j, ?_⟩
  rw [← sub_sub_sub_cancel_left _ _ e', mul_sub]
  exact h.sub f

end Bite

theorem May.plus {m b} {n : ℤ} (f : S.May m) (p : 0 < s) (j : n ≠ 0)
    (νe : S.ν s = n*S.v (.main b) + S.chime m)
    (c : S.ν s * (e - S.cost (.main b)) = S.charge m (S.cost (.main b)))
    (fail : ¬ S.Pass b s e 1) :
    n = 1 ∧ m = 0 := by
  have d : S.ν s - n*S.v (.main b) ≲ₖ eta^2 := by
    rw [νe, add_sub_cancel_left]; exact f.small
  have h : 0 < n := int_pos (S.v_pos (S.main b)) (S.ν_pos p) j (by
    otame [d, eta_tiny, S.vm b |>.1])
  have g : S.Bite b n s e := ⟨f.played.parted S rfl, h, p, d, c ▸ f.volume (S.cost_main b)⟩
  obtain ⟨u, k⟩ := g.denied fail
  rw [c] at k
  exact ⟨u, by_contra fun v => k (f.loud v (S.cost_main b (f.ord v))).2⟩

/-! ## Satellites

Here the share of a narrow-main frequency in the frequency sum
is negligible; but the share of its *charge*, taken relative to
the center of the potential, can be very significant. In particular
that charge contains a quartic shift far larger than all the other
corrections. We use the following hierarchy in the charge:

* level term;
* main shift;
* tail;
* satellite shift.
-/

structure Wing (S : Scene) (m : Tail) (k n : ℤ) (s : K) : Prop extends S.May m where
  o : S.P = false
  pos : 0 < s
  nz : k ≠ 0
  freq : S.ν s = k*S.v .sat + n*S.v .narrow + S.chime m

namespace Wing

def note (S : Scene) (i : Species) := S.Λ (S.W i) (S.cost i)

def chargeSum (S : Scene) (m : Tail) (k n : ℤ) :=
  k * note S .sat + n * note S .narrow + S.charge m S.center

variable {m k n} (w : S.Wing m k n s)
include w

section
omit [Truss]

theorem small : S.ν s - k*S.v .sat ≺ₖ S.v .sat := by
  rw [w.freq, add_assoc, add_sub_cancel_left]
  kgrow [int_lim n, w.toMay.small, S.vn_mist, S.vs w.o, mist_le_haze, eta_tiny]

theorem sync : S.ν s ≐ₖ S.v .sat := by kgrow [w.small, int_unit w.nz]

theorem thin : S.Thin s := thin_of_ν (S.sat_thin w.o) w.pos w.sync

theorem sq : S.d s^2 ≐ₖ (S.v .sat)⁻¹ := by rw [← S.ν_inv]; kgrow [w.sync]

theorem split : S.split ≺ₖ mistune :=
  (w.played.parted S rfl).upper.trans_strict split_gain
end

theorem lim : chargeSum S m k n ≲ₖ 1 := by
  unfold chargeSum note
  otame [int_lim k, int_lim n, S.slim.lim, (S.slim_sat w.o).lim,
    w.toMay.volume S.center_lim, mistune_tiny]

section
variable {x} (px : S.Probe false s e x)
    (a : S.Λ s e - chargeSum S m k n ≺ₖ (S.v .sat)⁻¹)
include a

/-- Dropping satellite-scale corrections. -/
theorem drop :
    S.Λ s e - (↑(k+n) : K) * S.γ -
      (n*(S.Λ (S.W .narrow) (S.cost .narrow)-S.γ) + S.charge m S.center) ≺ₖ mistune := by
  rw [← sub_add_sub_cancel (S.Λ s e) (chargeSum S m k n) _, add_sub_assoc]
  refine KStrict.add (a.trans ?_) ?_
  · otame [tail_gain, S.vs w.o, eta_haze]
  rw [Int.cast_add, add_mul, chargeSum,
    add_sub_right_comm _ (S.charge m _),
    add_sub_add_comm (↑k * note S .sat), ← mul_sub, ← mul_sub, add_assoc]
  unfold note
  rw [add_sub_cancel_right]
  otame [(S.slim_sat w.o).drift, S.v_inv .sat, S.vs w.o, eta_haze, tail_gain, int_lim k]

include px

theorem no_main : n = 0 := by
  by_contra h
  have j := S.slim.drift
  have d : mistune ≺ₖ S.d (S.W .narrow)^2 := by
    otame [mistune_mist, S.vn_mist, S.v_inv .narrow]
  refine px.mismatch w.thin (.intCast (k+n)) (int_lim _) ?_ (w.split.trans d) ?_ ?_
  · otame [S.narrow.d]
  · otame [w.sq, S.vs w.o, d, tail_gain, eta_haze]
  · otame [w.drop a, j, w.toMay.volume S.center_lim, d, int_unit h]

theorem no_tail : m = 0 := by
  by_contra h
  have d := w.drop a
  refine px.mismatch w.thin (.intCast k) (int_lim _) mistune_tiny w.split ?_ ?_
  · otame [w.sq, S.vs w.o, eta_haze, tail_gain]
  · rw [w.no_main px a, add_zero, Int.cast_zero, zero_mul, zero_add] at d
    otame [d, w.toMay.loud h (S.center_lim w.o)]

theorem low : k = 1 := by
  have p := int_pos (S.v_pos (S.sat w.o)) (S.ν_pos w.pos) w.nz w.small
  by_contra u
  have m₀ := w.no_tail px a
  have n₀ := w.no_main px a
  subst m n
  have f : S.ν s = k * S.v .sat := by simpa [chime_zero] using w.freq
  refine (S.slim_sat w.o).high (by omega : 2 ≤ k) (.inr ?_) px w.thin w.sync ?_ ?_
  · otame [(w.played.parted S rfl).lower w.o, anis_haze, S.vs w.o]
  · rw [f, sub_self]; otame []
  · rw [chargeSum, Int.cast_zero, zero_mul, charge_zero, add_zero, add_zero,
      note, Λ, Λ, ← mul_assoc, ← v, ← f, ← mul_sub, sub_sub_sub_cancel_right] at a
    exact a

end

theorem denied (fee : K) (pf : 0 < fee) (h : fee ≐ₖ S.v .sat ^ 2)
    (c : S.Λ s e = chargeSum S m k n)
    (fail : ¬ S.Pass false s e fee) :
    k = 1 ∧ n = 0 ∧ m = 0 := by
  obtain ⟨e', x, px, d⟩ := S.extract (S.wing_thin w.thin (c ▸ w.lim)) pf
    (by otame [w.sync, S.vs w.o, h, halo_mist]) fail
  have a : S.Λ s e' - chargeSum S m k n ≺ₖ (S.v .sat)⁻¹ := by
    rw [← c, Λ, Λ, ← mul_sub, sub_sub_sub_cancel_right]
    otame [d, w.sync, h, pf, eta_tiny]
  exact ⟨w.low px a, w.no_main px a, w.no_tail px a⟩

end Wing
end Scene

/-! ## All standard labels -/

abbrev Word := Species → ℤ
def digits (w : Word) : Label := fun i => w i
def letters (w : Word) : Tail := fun o => w (.outer o)

omit [Zoom] in
theorem tally {A : Type} [AddCommMonoid A] (f : Species → A) :
    ∑ i, f i = f .sat + f .narrow + f .broad + ∑ o, f (.outer o) := by
  let g : Outer ↪ Species := ⟨Species.outer, by intro _ _ h; cases h; rfl⟩
  rw [show (Finset.univ : Finset Species) =
    insert .sat (insert .narrow (insert .broad (Finset.univ.map g))) by decide +revert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_map,
    add_assoc, add_assoc]
  all_goals first | rfl | decide +revert

namespace Scene
variable (S : Scene)

def tick := S.p.screen^2 / S.p.R
def target (f : K) := S.p.R / K.sqrt (S.p.R * f)

def height (n : Label) :=
  (∑ i, n i * S.p.f i S.ψ * S.cost i) / S.p.freq n S.ψ

def beat (w : Word) := ∑ i, w i * S.v i

def drift (w : Word) (z : K) := ∑ i, w i * S.v i * (S.cost i - z)

structure Fixed (w : Word) : Prop where
  played : Played S.k
  off (i) : i ∉ present S.P → w i = 0

theorem tick_pos : 0 < S.tick := div_pos (pow_pos S.screen_pos _) S.sound.r_pos

theorem target_pos {f} (p : 0 < f) : 0 < S.target f :=
  div_pos S.sound.r_pos (K.sqrt_pos.mpr (mul_pos S.sound.r_pos p))

theorem target_ν {f} (p : 0 < f) : S.ν (S.target f) = f * S.tick := by
  have q := S.sound.r_pos
  rw [ν, d, target, tick, div_pow, div_pow, K.sq_sqrt (mul_pos q p).le,
    inv_div, div_div_eq_mul_div]
  field_simp

theorem tick_unit (o : S.P = false) : S.tick ≐ₖ 1 := by
  rw [tick, (S.distant o).radius]
  kgrow [S.screen_unit o]

theorem v_eq {i} (hi : i ∈ present S.P) : S.v i = S.p.f i S.ψ * S.tick :=
  S.target_ν (S.sound.freq_pos hi _)

theorem beat_eq (w) :
    S.beat w = w .sat * S.v .sat + w .narrow * S.v .narrow +
      w .broad * S.v .broad + S.chime (letters w) := tally _

namespace Fixed
variable {S} {w} (g : S.Fixed w)
include g

theorem may : S.May (letters w) :=
  ⟨g.played, fun n => by_contra fun e => n (funext fun o => g.off _ (by
    rw [show S.P = true by simpa using e]; simp [present, active]))⟩

theorem sat (n : w .sat ≠ 0) : S.P = false :=
  by_contra fun e => n (g.off _ (by rw [show S.P = true by simpa using e]; decide))

theorem tick (i) : w i * S.v i = digits w i * S.p.f i S.ψ * S.tick := by
  by_cases m : i ∈ present S.P
  · exact (congrArg (_ * ·) (S.v_eq m)).trans (mul_assoc _ _ _).symm
  · simp [digits, g.off _ m]

theorem freq : S.p.freq (digits w) S.ψ * S.tick = S.beat w := by
  rw [Pairing.freq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (g.tick i).symm

theorem origin (p : S.p.freq (digits w) S.ψ ≠ 0) :
    S.drift w 0 = S.beat w * S.height (digits w) := by
  rw [← g.freq, height, mul_right_comm, mul_div_cancel₀ _ p, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [g.tick, sub_zero, mul_right_comm]

omit g in
theorem peel (n : ℤ) {x y : K} (h : n ≠ 0 → y ≺ₖ x) :
    n*x ≲ₖ n*x+y ∧ y ≲ₖ n*x+y := by
  by_cases a : n = 0
  · rw [a, Int.cast_zero, zero_mul, zero_add]
    exact ⟨KBound.zero, .rfl⟩
  constructor <;> kgrow [h a, int_unit a]

theorem term (i) : w i * S.v i ≲ₖ S.beat w := by
  let z := S.chime (letters w)
  have t : z ≺ₖ 1 := by kgrow [show z ≲ₖ eta^2 from g.may.small, eta_tiny]
  let y := w .broad * S.v .broad + z
  let x := w .narrow * S.v .narrow + y
  have j : y ≲ₖ 1 := by unfold y; kgrow [t, int_lim (w .broad), S.vb]
  have k : x ≲ₖ[mist] 1 := by unfold x; kgrow [j, S.vn_mist, int_lim (w .narrow)]
  have B := peel (w .broad) (x := S.v .broad) (y := z) (fun _ => by kgrow [t, S.vb])
  have N := peel (w .narrow) (x := S.v .narrow) (y := y) (fun _ => by kgrow [j, S.vn])
  have A := peel (w .sat) (x := S.v .sat) (y := x)
    (fun n => by kgrow [k, S.vs (g.sat n), mist_le_haze])
  rw [beat_eq, add_assoc, add_assoc]
  cases i with
  | narrow => exact N.1.trans A.2
  | broad => exact B.1.trans (N.2.trans A.2)
  | sat => exact A.1
  | outer o => exact (g.may.tone o).trans (B.2.trans (N.2.trans A.2))

theorem sep :
    slipRoot * ∑ i, |digits w i * S.p.f i S.ψ| ≤ |S.p.freq (digits w) S.ψ| := by
  have z : ∑ i, |digits w i * S.p.f i S.ψ| ≲ₖ S.p.freq (digits w) S.ψ := by
    refine KBound.sum fun i _ => ?_
    have d := g.term i
    rw [g.tick, ← g.freq] at d
    kgrow [d, S.tick_pos]
  by_contra! h
  kgrow [z, h, slipRoot_tiny]

end Fixed

structure Shape (w : Word) (b : Bool) (s e : K) : Prop extends S.Fixed w where
  single (i) : digits w ≠ Pi.single i 1
  side (i) : w i ≠ 0 → i.side = b
  pos : 0 < s
  pulse : S.ν s = S.beat w
  drift (z) : S.ν s * (e-z) = S.drift w z

variable {S} {w : Word} {b : Bool} {s e : K}

theorem Fixed.shape (g : S.Fixed w)
    (p : 0 < S.p.freq (digits w) S.ψ) (d : ∀ i, i.side ≠ b → digits w i = 0)
    (a : ∀ i, digits w ≠ Pi.single i 1) :
    S.Shape w b (S.target (S.p.freq (digits w) S.ψ)) (S.height (digits w)) := by
  have k := (S.target_ν p).trans g.freq
  refine ⟨g, a, fun i h => by_contra fun t => h (Int.cast_eq_zero.mp (d i t)),
    S.target_pos p, k, fun z => ?_⟩
  rw [k, mul_sub, ← g.origin p.ne', drift, beat, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [sub_zero, mul_sub]

namespace Shape

variable (h : S.Shape w b s e)
include h

theorem on_ruling (f : Species → K) :
    (∑ i, w i * f i) =
      w .sat * f .sat + w (.main b) * f (.main b) +
        ∑ o, w (.outer o) * f (.outer o) := by
  rw [tally]
  have off i (n : i.side ≠ b) : w i = 0 := by_contra fun j => n (h.side i j)
  cases b
  · rw [off .broad (by decide), Int.cast_zero, zero_mul, add_zero]; rfl
  · rw [off .narrow (by decide), Int.cast_zero, zero_mul, add_zero]; rfl

theorem rate :
    S.ν s =
      w .sat * S.v .sat + w (.main b) * S.v (.main b) + S.chime (letters w) :=
  h.pulse.trans (h.on_ruling _)

theorem energy (z) : S.ν s * (e-z) =
    w .sat * (S.v .sat * (S.cost .sat-z)) +
    w (.main b) * (S.v (.main b) * (S.cost (.main b)-z)) +
    S.charge (letters w) z := by
  rw [h.drift]
  simp only [Scene.drift, charge, mul_assoc]
  exact h.on_ruling (fun i => S.v i * (S.cost i - z))

theorem reject (i) (p : w i = 1)
    (sat : Species.sat ≠ i → w .sat = 0)
    (main : Species.main b ≠ i → w (.main b) = 0)
    (out : ∀ o, Species.outer o ≠ i → letters w o = 0) :
    False := by
  refine h.single i (funext fun j => ?_)
  by_cases a : j = i
  · rw [a, Pi.single_eq_same, digits, p, Int.cast_one]
  rw [Pi.single_eq_of_ne a, digits, Int.cast_eq_zero]
  by_contra n
  have t := h.side j n
  subst b
  cases j with
  | outer o => exact n (out o a)
  | sat => exact n (sat a)
  | narrow | broad => exact n (main a)

variable [Truss]

theorem day (a : w .sat = 0) : S.Pass b s e 1 := by
  by_contra n
  have r := h.rate
  have q := h.energy
  simp only [a, Int.cast_zero, zero_mul, zero_add] at r q
  by_cases m : w (.main b) = 0
  · have c := q e
    rw [m, Int.cast_zero, zero_mul, zero_add] at r c
    rw [sub_self, mul_zero] at c
    obtain ⟨o, p, k⟩ := h.may.single h.pos r c.symm (fun i => h.side (.outer i)) n
    exact h.reject (.outer o) p (fun _ => a) (fun _ => m)
      (fun i e => k i (fun d => e (congrArg _ d)))
  · have c := q (S.cost (.main b))
    rw [sub_self, mul_zero, mul_zero, zero_add] at c
    obtain ⟨p, k⟩ := h.may.plus h.pos m r c n
    exact h.reject _ p (fun _ => a) (fun ne => (ne rfl).elim) (fun i _ => congrFun k i)

theorem test : S.Pass b s e (S.p.harmonicFee (digits w) S.ψ) := by
  rw [Pairing.harmonicFee, digits]
  simp only [Int.cast_eq_zero]
  split
  · exact h.day ‹_›
  rename_i a
  have b0 : false = b := h.side _ a
  subst b
  by_contra fail
  have o := h.sat a
  have g : S.Wing (letters w) (w .sat) (w .narrow) s := ⟨h.may, o, h.pos, a, h.rate⟩
  obtain ⟨k, m, t⟩ := g.denied _ (pow_pos (S.sound.freq_pos (S.sat o) _) _)
    (by rw [S.v_eq (S.sat o)]; otame [S.tick_unit o])
    (h.energy S.center) fail
  exact h.reject _ k (fun ne => (ne rfl).elim) (fun _ => m) (fun i _ => congrFun t i)

end Shape
end Scene

/-- Quantitative gap for one chamber, label and longitude, when ruling-side
and sign conditions hold. Also frequency separation even otherwise. -/
structure Result (C : Crew) (P : Bool) (p : Pairing) (n : Label) (ψ : K) : Prop where
  sep : slipRoot * ∑ i, |n i * p.f i ψ| ≤ |p.freq n ψ|
  lower (b) : 0 < p.freq n ψ → (∀ i, i.side ≠ b → n i = 0) →
    (∀ i, n ≠ Pi.single i 1) →
    ∀ (x : Orbital), Gal ceiling x → knorm2 x = 1 → ∀ j,
      sob j x ≤ halo^12 * p.harmonicFee n ψ *
        sob j (kProj ceiling (p.harmonic P (C.branch P p) b n ψ x))

variable [Truss] {c : Parameters} {C : Crew}

theorem standard (ready : Flow.Ready c C) (fits : c.Fits) (played : Played c.kit)
    {P p} (allow : Allowed c P p)
    {n} (i : ∀ j, IntK (n j)) (l : ∀ j, n j ≲ₖ 1)
    (off : ∀ j, j ∉ present P → n j = 0) (ψ) :
    Result C P p n ψ := by
  choose w e using fun j => (limited_iff.mpr (l j)).exists_int (i j)
  have a : n = digits w := funext e
  subst n
  let S : Scene := ⟨c, P, C, ready, fits, p, allow, ψ⟩
  have g : S.Fixed w := ⟨played, fun j k => Int.cast_eq_zero.mp (off j k)⟩
  exact ⟨g.sep, fun _ pos d a x gx h j => (g.shape pos d a).test j x gx h⟩

theorem guard_of
    (h : ∀ P p, Allowed c P p → ∀ n, Small c P n → ∀ ψ, Result C P p n ψ) :
    Flow.Guard c C where
  freq a q ψ := (h _ _ a _ q ψ).sep
  elevated {P p b n ψ v} a t gv j := by
    by_cases z : v = 0
    · rw [z, sob_null]; exact KBound.zero
    have pv := gv.soft.integrableZ.knorm2_pos.mpr z
    have k := (h _ _ a _ t.small ψ).lower _ t.pos t.side t.noncarrier _
      (gv.smulK (knorm2 v)⁻¹) (by
        rw [knorm2_smulK, abs_of_pos (inv_pos.mpr pv), inv_mul_cancel₀ pv.ne']) j
    have f (r : K) :
        p.harmonic P (C.branch P p) b n ψ (r • v) =
        r • p.harmonic P (C.branch P p) b n ψ v := by
      rw [Pairing.harmonic, Pairing.harmonic, Pairing.potential_smul_u, smul_sub,
        smul_comm _ r]
    rw [f, proj_smul, sob_smulK, sob_smulK] at k
    kgrow [k, pv, haze_halo, sob_nonneg j v]

end Tunes
end

/-!
# Uniformity of harmonic tests and conclusion

ADS §§hmem, hcell.

* `saturate`: detectability of failure of the tests, and hence
  success up to one unlimited label bound. The bound is uniform
  over all allowed chambers; in particular no uniform Lipschitz
  constant is needed.
* `plate`: shape bound to use in choosing the scales. This need
  only work for the template states plus an infinitesimal error,
  so can be determined before choosing anything.
* `start_margin`, `root_exists`: finding exact zeros of the stress.
* `Hart.core`: chamber theory.
-/

section
namespace Tunes
open scoped OClear
open Pack ZoomCalc Point
open scoped ComplexConjugate

variable [Zoom]

open scoped Truss Static.Backing Point.Stage

variable {A R B W : Type} [Reps A R] [Reps B W] {s : Set A} {t : Set B}

omit [Zoom] in
theorem project (c : CompactZ t) {g : A → B → Prop}
    (h : DetectOn (s ×ˢ t) (fun a => g a.1 a.2)) :
    DetectOn s (fun a => ∃ b ∈ t, g a b) :=
  let ⟨_, q⟩ := c
  h.exists_compact _ (fun _ => q.sound) (fun _ e =>
    let ⟨_, h, r⟩ := q.complete e
    ⟨_, r, h⟩)

theorem catchall (x : K) : ∃ j : ℕ, |x| < mon (-(j : ℝ)) :=
  let ⟨p, h⟩ := exists_price x
  let ⟨j, a⟩ := exists_nat_gt (-p)
  ⟨j, (h.high (neg_lt.mp a)).abs_lt_mon⟩

/-! ## A single test -/

structure Feed (s : Set A) (P : Bool) (C : Crew) (p : A → Pairing)
    (n : A → Label) (ψ : A → K) : Prop where
  joint : Pairing.Joint p s P
  sound : ∀ a ∈ s, (p a).Sound P
  states (i) : i ∈ present P →
    ClearOn 0 (fun a : A × K => C.branch P (p a.1) i a.2) (s ×ˢ Set.univ)
  label : LiftsOn n s
  ok : ∀ a ∈ s, ∀ i, IntK (n a i)
  off : ∀ a ∈ s, ∀ i, i ∉ present P → n a i = 0
  angle : LiftsOn ψ s

variable {c : Parameters} {P : Bool} {C : Crew} {p : A → Pairing}
    {n : A → Label} {ψ : A → K}

namespace Feed

variable (h : Feed s P C p n ψ)
include h

theorem comp {g : B → A} (l : LiftsOn g t) (m : Set.MapsTo g t s) :
    Feed t P C (p ∘ g) (n ∘ g) (ψ ∘ g) :=
  ⟨h.joint.comp l m, fun _ e => h.sound _ (m e),
   fun i e => (h.states i e).comp ((l.comp LiftsOn.id.fst (fun _ a => a.1)).pair LiftsOn.id.snd)
     (fun _ a => ⟨m a.1, trivial⟩),
   h.label.comp l m, fun _ e => h.ok _ (m e), fun _ e => h.off _ (m e), h.angle.comp l m⟩

theorem mono {r : Set A} (m : r ⊆ s) : Feed r P C p n ψ :=
  h.comp LiftsOn.id m

theorem covered :
    CoveredOn P 0 (fun a => C.branch P (p a)) s :=
  fun i e => h.states i (present_of_active e)

theorem int0 (i) : DetectOn s (fun a => n a i = 0) := by
  refine (DetectOn.lt (h.label.apply i).abs (.const 1)).congr fun a e => ?_
  refine ⟨fun g => ?_, fun g => by rw [g, abs_zero]; exact one_pos⟩
  rcases lt_trichotomy (n a i) 0 with neg|z|pos
  · exfalso; linarith only [(h.ok _ e i).add_one_le .zero neg, (abs_lt.mp g).1]
  · exact z
  · exfalso; linarith only [IntK.zero.add_one_le (h.ok _ e i) pos, (abs_lt.mp g).2]

theorem freqAt (i) (m : i ∈ present P) :
    LiftsOn (fun a => (p a).f i (ψ a)) s :=
  (h.joint.freq i m).comp (LiftsOn.id.pair h.angle) (fun _ e => ⟨e, trivial⟩)

theorem term (i) : LiftsOn (fun a => n a i * (p a).f i (ψ a)) s := by
  by_cases m : i ∈ present P
  · exact (h.label.apply i).mul (h.freqAt i m)
  · exact (LiftsOn.const 0).congr fun a e => by rw [h.off _ e i m, zero_mul]

theorem freq :
    LiftsOn (fun a => (p a).freq (n a) (ψ a)) s :=
  LiftsOn.sum fun i _ => h.term i

theorem fee :
    LiftsOn (fun a => (p a).harmonicFee (n a) (ψ a)) s := by
  unfold Pairing.harmonicFee
  by_cases m : Species.sat ∈ present P
  · refine LiftsOn.glue₂ (h.int0 .sat) (.neK (h.label.apply .sat) (.const 0))
      (fun _ _ => em _) ((LiftsOn.const 1).congr fun _ e => (ite_eq_left e.2).symm) ?_
    exact (((h.freqAt _ m).pow 2).mono (fun _ e => e.1)).congr fun _ e => (ite_eq_right e.2).symm
  · exact (LiftsOn.const 1).congr fun _ e => (ite_eq_left (h.off _ e _ m)).symm

variable [Truss]

theorem shift (pos : ∀ a ∈ s, 0 < (p a).freq (n a) (ψ a)) :
    LiftsOn (fun a => (∑ i, n a i * (p a).f i (ψ a) *
      (p a).cost P (C.branch P (p a)) i (ψ a)) / (p a).freq (n a) (ψ a)) s := by
  refine LiftsOn.div (LiftsOn.sum fun i _ => ?_) h.freq (fun _ e => (pos _ e).ne')
  by_cases m : i ∈ present P
  · exact (h.term i).mul (h.joint.cost h.sound m le_rfl h.covered
      ((h.states _ m).comp (LiftsOn.id.pair h.angle) (fun _ e => ⟨e, trivial⟩)) h.angle)
  · exact (LiftsOn.const 0).congr fun _ e => by rw [h.off _ e _ m, zero_mul, zero_mul]

theorem score (pos : ∀ a ∈ s, 0 < (p a).freq (n a) (ψ a)) {x : A → Orbital}
    (tx : ClearOn 10 x s) (b j) :
    LiftsOn (fun a => halo^12 * (p a).harmonicFee (n a) (ψ a) *
      sob j (kProj ceiling ((p a).harmonic P (C.branch P (p a)) b (n a) (ψ a) (x a)))) s := by
  let d a := K.sqrt ((p a).R * (p a).freq (n a) (ψ a))
  have pd a (e : a ∈ s) : d a ≠ 0 :=
    (K.sqrt_pos.mpr (mul_pos (h.sound _ e).r_pos (pos _ e))).ne'
  let w a := (p a).R / d a
  have l : LiftsOn w s :=
    h.joint.radius.div (h.joint.radius.mul h.freq).sqrt pd
  refine ((LiftsOn.const _).mul h.fee).mul (LiftsOn.glue
    (fun (k : ℕ) a => |w a| < mon (-(k : ℝ)))
    (fun _ => .lt l.abs (.const _)) (fun _ _ => catchall _) (fun k => ?_))
  have m : {a ∈ s | |w a| < mon (-(k : ℝ))} ⊆ s := fun _ e => e.1
  have r := h.mono m
  let q := max 10 (k : ℝ)
  have z : 0 ≤ q := le_sup_of_le_left (by norm_num)
  have t := (tx.mono m).widen (le_max_left 10 (k : ℝ))
  have u := r.joint.potential r.sound le_rfl z r.covered r.covered t (l.mono m) r.angle
    (fun _ e => div_ne_zero (h.sound _ e.1).r_pos.ne' (pd _ e.1))
    (fun a e => (Price.of_mon e.2.le).mono (by rw [zero_sub]; exact neg_le_neg (le_max_right ..))) b
  exact ((u.sub (t.smul ((h.shift pos).mono m))).proj z _).lifts_sob j

omit h [Truss] in
def sphere : Set (MapZ Y KC) := {x | Gal ceiling x ∧ sob 0 x = 1}

theorem low (b) (pos : ∀ a ∈ s, 0 < (p a).freq (n a) (ψ a)) :
    DetectOn s (fun a => ∃ x ∈ sphere, ∃ j,
      halo^12 * (p a).harmonicFee (n a) (ψ a) *
        sob j (kProj ceiling ((p a).harmonic P (C.branch P (p a)) b (n a) (ψ a) x)) < sob j x) := by
  have g : ClearOn 10 (fun z : A × MapZ Y KC => z.2) (s ×ˢ sphere) :=
    ⟨by oclear, fun _ e => e.2.1.band (by norm_num) (by norm_num; exact Price.mon _)⟩
  exact project (compact_gal_sphere ..) (.exists_countable fun j => .lt
    ((h.comp LiftsOn.id.fst (fun _ e => e.1)).score (fun _ e => pos _ e.1) g b j) (g.lifts_sob j))

omit [Truss] in
theorem side (b) :
    DetectOn s (fun a => ∀ i, i.side ≠ b → n a i = 0) := by
  refine .forall_finite fun i => ?_
  by_cases m : i.side ≠ b
  · exact (h.int0 i).congr fun _ _ => ⟨fun x _ => x, fun x => x m⟩
  · exact (DetectOn.const True).congr fun _ _ => ⟨fun _ e => (m e).elim, fun _ => trivial⟩

omit [Truss] in
theorem single :
    DetectOn s (fun a => ∀ i, n a ≠ Pi.single i 1) :=
  .forall_finite fun _ => .ne h.label (.const _)

theorem failure : DetectOn s (fun a => ¬ Result C P (p a) (n a) (ψ a)) := by
  refine ((DetectOn.lt h.freq.abs ((LiftsOn.const slipRoot).mul
      (.sum (s := Finset.univ) fun i _ => (h.term i).abs))).or
    (.exists_countable fun b => (h.side b).and (h.single.and
      ((DetectOn.lt (.const 0) h.freq).and_then ((h.mono (fun _ e => e.1)).low b
        (fun _ e => e.2)))))).congr fun a _ => ⟨?_, ?_⟩
  · rintro (e|⟨b, d, t, m, x, ⟨g, u⟩, j, e⟩) f
    · exact f.sep.not_gt e
    · exact (f.lower b m d t x g ((sob_zero g.soft).symm.trans u) j).not_gt e
  · intro z
    by_contra f
    exact z ⟨not_lt.mp (fun e => f (.inl e)), fun b m d t x g u j => not_lt.mp (fun e =>
      f (.inr ⟨b, d, t, m, ⟨x, g.soft.lifts⟩, ⟨g, (sob_zero g.soft).trans u⟩, j, e⟩))⟩

end Feed

/-! ## Quantifying out label and longitude -/

open Ultra

def gate (P : Bool) (i : Species) : K :=
  if i ∈ present P then K.floor slipRoot⁻¹ + 1 else 0

def roster (P : Bool) : Set Label := {n | ∀ i, IntK (n i) ∧ |n i| ≤ gate P i}

theorem compact_int {r} (h : IntK r) :
    CompactZ {x | IntK x ∧ |x| ≤ r} := by
  obtain ⟨z, a⟩ := h
  refine ⟨{x | |x| ≤ (z : ℝ) ∧ ∃ i : ℤ, x = i}, ?_, ?_⟩
  · intro x hx
    change Ev (|x| ≤ (z : ℝ) ∧ ∃ i : ℤ, x = i) at hx
    have m : Moderate x := a.moderate.of_bound
      (.of_abs_le (hx.mono fun e => e.1.trans (le_abs_self _)))
    obtain ⟨u, t⟩ := m.exists_value
    obtain ⟨i, l⟩ := ev_exists.mp hx.right
    exact ⟨u, ⟨⟨i, t.congr l⟩, t.abs.le a hx.left⟩, t⟩
  · rintro x ⟨⟨i, t⟩, b⟩
    have u : Reads |x| (↑|i|) := by simpa only [Int.cast_abs] using t.abs
    exact ⟨↑i, ((u.le_int_iff a).mp b).mono
      (fun e => ⟨by change |(i : ℝ)| ≤ _; exact_mod_cast e, i, rfl⟩), t⟩

theorem roster_compact [Truss] (P) : CompactZ (roster P) :=
  CompactZ.pi (fun i => compact_int (show IntK (gate P i) by
    unfold gate
    split
    · exact (IntK.floor _).add .one
    · exact .zero))

theorem roster_off {w} (h : w ∈ roster P) (i) (e : i ∉ present P) : w i = 0 := by
  simpa [gate, e] using (h i).2

theorem project_scalar {g : A → K → Prop}
    (h : DetectOn (s ×ˢ Set.univ) (fun a => g a.1 a.2)) :
    DetectOn s (fun a => ∃ ψ, g a ψ) := by
  have d (i : ℕ) :
      DetectOn s (fun a => ∃ ψ ∈ Set.Icc (-mon (-(i : ℝ))) (mon (-(i : ℝ))), g a ψ) :=
    (h.mono (fun _ e => ⟨e.1, trivial⟩)).exists_Icc
  refine (DetectOn.exists_countable d).congr fun a _ => ⟨?_, ?_⟩
  · exact fun ⟨_, ψ, _, e⟩ => ⟨ψ, e⟩
  · rintro ⟨ψ, e⟩
    obtain ⟨j, t⟩ := catchall ψ
    exact ⟨j, ψ, abs_le.mp t.le, e⟩

def Fault (C : Crew) (P : Bool) (p : Pairing) (x : K) : Prop :=
  ∃ w ∈ roster P, ∃ ψ, (∀ i, |w i| < x) ∧ ¬ Result C P p w ψ

theorem fault_detect [Truss] (fit : c.Fits) (law : CrewLaws c C)
    (d : Pairing.Joint p s P) (allowed : ∀ a ∈ s, Allowed c P (p a))
    {v : A → K} (l : LiftsOn v s) :
    DetectOn s (fun a => Fault C P (p a) (v a)) := by
  refine project (roster_compact P) (project_scalar ?_)
  let E := A × Label
  let U : Set (E × K) := (s ×ˢ roster P) ×ˢ Set.univ
  have l1 : LiftsOn (fun a => a.1.1) U := LiftsOn.id.fst.fst
  have l2 : LiftsOn (fun a => a.1.2) U := LiftsOn.id.fst.snd
  have m : Set.MapsTo (fun a => a.1.1) U s := fun _ e => e.1.1
  refine (DetectOn.forall_finite fun i => .lt (l2.apply i).abs (l.comp l1 m)).and
    (Feed.failure ⟨d.comp l1 m, fun _ e => (allowed _ (m e)).sound fit, fun i hi => ?_, l2,
      fun _ e i => (e.1.2 i).1, fun _ e => roster_off e.1.2, LiftsOn.id.snd⟩)
  have b := (law.joint (d.comp l1 m) (fun _ e => allowed _ (m e))).branch i hi
  exact ⟨b.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ e => ⟨e.1.1, trivial⟩),
    fun _ e => ((law.regular (allowed _ (m e.1))).branch.tame i hi _).band⟩

theorem fault_copy [Truss] (law : CrewLaws c C) {p q : Pairing}
    (dp : c.Distant p) (dq : c.Distant q)
    (f : p.f = q.f) (m : ∀ i ∈ active false, p.m i = q.m i)
    {x} : Fault C false q x → Fault C false p x := by
  have r := dp.radius.trans dq.radius.symm
  have near : p.Near q false 0 :=
    ⟨by rw [r, sub_self], fun i _ _ => by rw [f, sub_self, zero_mul],
      fun i e _ => by rw [m i e, sub_self]⟩
  have states : C.branch false p = C.branch false q := by
    funext i ψ y
    have h := (law.near dp dq near i ψ).bound 0 0 y Fin.elim0 (fun i => Fin.elim0 i)
    rw [pow_zero, one_mul, iterZ_zero, Pi.sub_apply] at h
    exact sub_eq_zero.mp (Cart.size_eq_zero.mp (by kgrow [h]))
  have w : p.width = q.width := by unfold Pairing.width Pairing.D; rw [f, r]
  have pot : p.potential false = q.potential false := by
    funext _ _ _ _ _ _
    refine Finset.sum_congr rfl fun i e => ?_
    unfold Pairing.fromOne; rw [w, m i (Finset.mem_filter.mp e).1]
  have cost : p.cost false = q.cost false := by
    unfold Pairing.cost Pairing.op; rw [pot, w]
  have harm : p.harmonic false = q.harmonic false := by
    unfold Pairing.harmonic Pairing.freq; rw [r, f, cost, pot]
  rintro ⟨i, a, ψ, g, n⟩
  refine ⟨i, a, ψ, g, fun t => n ?_⟩
  obtain ⟨s, h⟩ := t
  rw [states, harm] at h
  unfold Pairing.harmonicFee at h
  unfold Pairing.freq at s h
  rw [f] at s h
  exact ⟨s, h⟩

def Issue (c : Parameters) (C : Crew) (P : Bool) (x : K) : Prop :=
  ∃ p, Allowed c P p ∧ Fault C P p x

theorem initial_detect [Truss] (fit : c.Fits) (law : CrewLaws c C) :
    DetectOn Set.univ (Issue c C true) := by
  let X := Set.Icc slipRoot slipRoot⁻¹
  let Y := Set.Icc (slipRoot * slip ^ 2) (slipRoot⁻¹ * slip ^ 2)
  let p (a : ((K × K) × K) × K) := Pairing.doublet a.1.1.2 a.1.2 a.2
  have j : Pairing.Joint p (((Set.univ ×ˢ X) ×ˢ X) ×ˢ Y) true :=
    ⟨LiftsOn.id.fst.fst.snd,
      fun i _ => by unfold p; simp only [Pairing.doublet]; split_ifs <;> oclear,
      fun _ _ => .const _⟩
  have h := fault_detect fit law j
    (fun _ e => ⟨_, _, _, rfl, e.1.1.2, e.1.2, e.2⟩) LiftsOn.id.fst.fst.fst
  refine h.exists_Icc.exists_Icc.exists_Icc.congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨_, a, _, b, _, c, t⟩; exact ⟨_, ⟨_, _, _, rfl, a, b, c⟩, t⟩
  · rintro ⟨_, ⟨_, _, _, rfl, a, b, c⟩, t⟩; exact ⟨_, a, _, b, _, c, t⟩

/-! ## Parameterizing the nonprimary chambers (relevant data)

A countable union of compact parameter spaces with liftable realization.
Scalar curves in symmetric balls for each field about a center; take
even part under translation by π. For mass perturbations, subtract a
constant and rescale by a common factor on the ruling to retain the
pointwise bound.
-/

namespace Studio

def mid (k : Kit) (i : Species) : K :=
  if i ∈ active false then k.freq 1 i else
    (K.logSize ^ 100 + mon (-1/10)) / 2

def spanF (k : Kit) (i : Species) : K :=
  if i ∈ active false then tol * k.freq 1 i else
    (mon (-1/10) - K.logSize ^ 100) / 2

theorem box {k : Kit} (h : k.Plain) (f) :
    k.Tuned f ↔ ∀ i, |f i - mid k i| ≤ spanF k i := by
  have a i (e : i ∈ active false) :
      |f i / k.freq 1 i - 1| ≤ tol ↔ |f i - mid k i| ≤ spanF k i := by
    have t := h.freq_pos i
    rw [mid, spanF, ite_eq_left e, ite_eq_left e, div_sub_one t.ne', abs_div, abs_of_pos t, div_le_iff₀ t]
  have b : |f .sat - mid k .sat| ≤ spanF k .sat ↔
      K.logSize ^ 100 ≤ f .sat ∧ f .sat ≤ mon (-1/10) := by
    rw [mid, spanF, ite_eq_right (sat_inactive _), ite_eq_right (sat_inactive _), abs_le]
    exact and_congr (by constructor <;> intro d <;> linarith only [d])
      (by constructor <;> intro d <;> linarith only [d])
  constructor
  · intro g i
    rcases present_cases (present_false i) with e|⟨_, rfl⟩
    · exact (a i e).mp (g.freq i e)
    · exact b.mpr ⟨g.sat_lo, g.sat_hi⟩
  · exact fun g => ⟨fun i e => (a i e).mpr (g i), (b.mp (g _)).1, (b.mp (g _)).2⟩

theorem tuned_compact [Truss] {k : Kit} (h : k.Plain) :
    CompactZ {f | k.Tuned f} := by
  let s i := Set.Icc (- spanF k i + mid k i) (spanF k i + mid k i)
  have e : {f | k.Tuned f} = {f | ∀ i, f i ∈ s i} :=
    Set.ext fun f => (box h f).trans (forall_congr' fun i => abs_le.trans
      (and_congr le_sub_iff_add_le sub_le_iff_le_add))
  rw [e]
  exact CompactZ.pi fun _ => compact_interval ..

def tape (A : K) (n : ℕ) : Set (MapZ K K) :=
  {f | PeriodicAngle f ∧ (∀ x, |f x| ≤ A) ∧
    ∀ x y, |f x - f y| ≤ mon (-(n : ℝ)) * |x-y|}

def even (f : MapZ K K) (x : K) : K := (f x + f (x + K.pi)) / 2

theorem tape_get {A b : K} {y : K → K} (h : Slow y) (d : ∀ x, |y x - b| ≤ A) :
    ∃ n, ∃ f ∈ tape A n, even f = fun x => y x - b := by
  obtain ⟨L, p⟩ := h.lip
  obtain ⟨n, g⟩ := catchall L
  refine ⟨n, ⟨_, h.lifts.sub (.const b)⟩,
    ⟨h.periodic.sub (.const b), d, fun x z => ?_⟩, ?_⟩
  · change |y x - b - (y z - b)| ≤ _
    rw [sub_sub_sub_cancel_right]
    exact (p x z).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans g.le) (abs_nonneg _))
  · funext x
    change (y x - b + (y _ - b))/2 = _
    rw [h.half, add_self_div_two]

variable {f : MapZ K K} {r : K} {j : ℕ}

theorem bounded (h : f ∈ tape r j) (x) : |even f x| ≤ r := by
  rw [even, abs_div, abs_of_pos (by norm_num : (0 : K)<2), div_le_iff₀ (by norm_num), mul_two]
  exact (abs_add_le ..).trans (add_le_add (h.2.1 _) (h.2.1 _))

theorem slow (h : f ∈ tape r j) : Slow (even f) where
  lifts := by unfold even; oclear; norm_num
  periodic x k hk := by
    unfold even
    rw [h.1 x hk, add_right_comm x, h.1 _ hk]
  half x := by
    unfold even
    rw [show x + K.pi + K.pi = x + 2*K.pi*1 by ring, h.1 _ IntK.one, add_comm]
  lip := ⟨mon (-(j : ℝ)), fun x y => by
    unfold even
    rw [← sub_div, add_sub_add_comm, abs_div, abs_of_pos (by norm_num : (0 : K)<2),
      div_le_iff₀ (by norm_num), mul_two]
    exact (abs_add_le ..).trans (add_le_add (h.2.2 _ _) (by
      simpa only [add_sub_add_right_eq_sub] using h.2.2 (x+K.pi) (y+K.pi)))⟩

theorem vary {g : K → K} (h : Slow g) (r a b : K) :
    Slow (fun x => r * (g x - a) + b) where
  lifts := by oclear [h.lifts]
  periodic x _ k := by dsimp; rw [h.periodic x k]
  half x := by rw [h.half]
  lip :=
    let ⟨L, p⟩ := h.lip
    ⟨|r| * L, fun x y => by
      rw [add_sub_add_right_eq_sub, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (p x y) (abs_nonneg r)⟩

abbrev Cables := Species → MapZ K K
abbrev Board := K × Cables × Cables
abbrev Index := (Species → ℕ) × (Species → ℕ)

def rangeBox (c : Parameters) (e : Index) : Set Board :=
  Set.Icc (-c.margin) c.margin ×ˢ
  {u | ∀ i, u i ∈ tape (spanF c.kit i) (e.1 i)} ×ˢ
  {v | ∀ i, v i ∈ tape tol (e.2 i)}

theorem compact [Truss] (c) (e) : CompactZ (rangeBox c e) :=
  (compact_interval ..).prod ((CompactZ.pi fun _ => compact_scalar_curve ..).prod
    (CompactZ.pi fun _ => compact_scalar_curve ..))

def excess (v : Cables) (b : Bool) : K :=
  (∑ i ∈ (active false).filter (·.side == b), integralZ circleZ (even (v i))) / 3

def temper (u : K) : K := tol / (tol + |u|)

theorem tempered {y : K} (h : |y| ≤ tol) (u : K) : |temper u * (y-u)| ≤ tol := by
  have g := add_pos_of_pos_of_nonneg tol_pos (abs_nonneg u)
  rw [temper, abs_mul, abs_of_pos (div_pos tol_pos g), div_mul_eq_mul_div, div_le_iff₀ g]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left h _)) tol_pos.le

def pair (k : Kit) (a : Board) : Pairing where
  R := 1
  m i x := temper (excess a.2.2 i.side) * (even (a.2.2 i) x - excess a.2.2 i.side)
    + k.frac a.1 i
  f i x := even (a.2.1 i) x + mid k i

theorem total (k) (a) (b) :
    ∑ i ∈ (active false).filter (·.side == b), integralZ circleZ ((pair k a).m i) = 1 := by
  have L i (m : i ∈ (active false).filter (·.side == b)) :
      integralZ circleZ ((pair k a).m i) =
        temper (excess a.2.2 b) * (integralZ circleZ (even (a.2.2 i)) - excess a.2.2 b)
          + k.frac a.1 i := by
    simp only [pair, integralZ_add, integralZ_sub, integralZ_const_mul, circleZ_const,
      beq_iff_eq.mp (Finset.mem_filter.mp m).2]
  rw [Finset.sum_congr rfl L, Finset.sum_add_distrib, k.total,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  have t (x : K) : ∑ _i ∈ (active false).filter (·.side == b), x = 3*x := by
    rw [sum_filter_active_false]; ring
  rw [t, excess, mul_div_cancel₀ _ (by norm_num : (3 : K) ≠ 0), sub_self, mul_zero, zero_add]

theorem in_box (fit : c.Fits) {e a} (m : a ∈ rangeBox c e) :
    c.Distant (pair c.kit a) where
  radius := rfl
  freq i := by
    simpa only [one_mul, sub_zero, pair] using vary (slow (m.2.1 i)) 1 0 (mid c.kit i)
  tuned ψ := (box fit.kit _).mpr fun i => by
    simpa only [pair, add_sub_cancel_right] using bounded (m.2.1 i) ψ
  mass i _ := vary (slow (m.2.2 i)) _ _ _
  total b := total _ _ b
  close := ⟨_, abs_le.mpr m.1, fun i _ ψ => by
    simp only [pair, add_sub_cancel_right]
    exact tempered (bounded (m.2.2 i) ψ) _⟩

theorem liftsFrac (k : Kit) (i) : Lifts (fun z => k.frac z i) := by
  have w (o) : Lifts (fun z => k.weight z o) := by
    unfold Kit.weight; split <;> oclear
  cases i <;> simp only [Kit.frac, Kit.mainFrac] <;> oclear

theorem joint [Truss] (k : Kit) (d : Set Board) :
    Pairing.Joint (pair k) d false := by
  have e (b) : Lifts (fun v => excess v b) := by
    unfold excess even
    oclear <;> norm_num
  have g : Lifts temper := by
    unfold temper
    oclear
    exact (add_pos_of_pos_of_nonneg tol_pos (abs_nonneg _)).ne'
  refine ⟨.const _, fun i _ => ?_, fun i _ => ?_⟩ <;>
    simp only [pair, even] <;> oclear [liftsFrac] <;> norm_num

theorem realize (fit : c.Fits) {p} (h : c.Distant p) :
    ∃ e, ∃ a ∈ rangeBox c e, (pair c.kit a).f = p.f ∧
      ∀ i ∈ active false, (pair c.kit a).m i = p.m i := by
  obtain ⟨z, g, d⟩ := h.close
  choose w u ok move using fun i =>
    tape_get (h.freq i) (fun x => (box fit.kit _).mp (h.tuned x) i)
  have get i : ∃ n, ∃ v ∈ tape tol n,
      i ∈ active false → even v = fun x => p.m i x - c.kit.frac z i := by
    by_cases b : i ∈ active false
    · obtain ⟨n, v, l, t⟩ := tape_get (h.mass i b) (d i b)
      exact ⟨n, v, l, fun _ => t⟩
    · obtain ⟨n, v, l, _⟩ := tape_get (Slow.const 0) (b := 0) (A := tol)
        (fun _ => by simpa using tol_pos.le)
      exact ⟨n, v, l, fun t => (b t).elim⟩
  choose n v q m using get
  have eq (b) : excess v b = 0 := by
    have L i (j : i ∈ (active false).filter (·.side == b)) :
        integralZ circleZ (even (v i)) = integralZ circleZ (p.m i) - c.kit.frac z i := by
      rw [m i (Finset.mem_filter.mp j).1, integralZ_sub, circleZ_const]
    rw [excess, Finset.sum_congr rfl L, Finset.sum_sub_distrib,
      Kit.total, h.total, sub_self, zero_div]
  exact ⟨⟨w, n⟩, (z, u, v), ⟨abs_le.mp g, ok, q⟩, by
    funext i x
    simp only [pair, move, sub_add_cancel],
    fun i b => by funext x; simp [pair, m i b, eq, temper, tol_pos.ne']⟩

end Studio

open Studio in
theorem distant_detect [Truss] (fit : c.Fits) (law : CrewLaws c C) :
    DetectOn Set.univ (Issue c C false) := by
  have d (e) : DetectOn Set.univ
      (fun x => ∃ a ∈ rangeBox c e, Fault C false (pair c.kit a) x) :=
    project (compact c e) (fault_detect fit law ((joint c.kit (rangeBox c e)).comp
      LiftsOn.id.snd (fun _ j => j.2)) (fun _ j => in_box fit j.2) LiftsOn.id.fst)
  refine (DetectOn.exists_countable d).congr fun x _ => ⟨?_, ?_⟩
  · exact fun ⟨_, _, j, t⟩ => ⟨_, in_box fit j, t⟩
  · rintro ⟨_, j, t⟩
    obtain ⟨e, a, k, f, m⟩ := realize fit j
    exact ⟨e, a, k, fault_copy law (in_box fit k) j f m t⟩

/-! ## Saturation -/

theorem escape {D : K → Prop} (h : DetectOn Set.univ D) (g : ∀ r, ¬ D (K.real r)) :
    ∃ x, (∀ r, K.real r < x) ∧ x ≤ slipRoot⁻¹ ∧ ¬ D x := by
  obtain ⟨d, t, m⟩ := h.tests_mono
  obtain ⟨w, u⟩ := exists_reads slipRoot⁻¹
  obtain ⟨n, p, a⟩ := overspill (fun n => (n : ℝ) < w ∧ ¬ d n n)
    (fun n => ((Reads.real n).ev_lt u (slipRoot_large n)).and
      (ev_not.mpr fun e => g n ((t trivial (Reads.real n)).mpr ⟨n, e⟩)))
  have l : Moderate ↑n := u.moderate.of_bound
    (.of_le (.of_forall (Nat.cast_nonneg _)) (a.mono fun e => e.1.le))
  obtain ⟨x, b⟩ := l.exists_value
  refine ⟨x, fun r => ?_, b.le u (a.mono fun e => e.1.le), fun q => ?_⟩
  · obtain ⟨k, j⟩ := exists_nat_gt r
    exact (K.real_strictMono j).trans_le ((Reads.real k).le b
      ((near_atTop.mp p k).mono fun e => by exact_mod_cast e))
  · obtain ⟨k, y⟩ := (t trivial b).mp q
    exact ev_not.mp a.right (((near_atTop.mp p k).and y).mono fun e => m _ e.1 e.2)

theorem recap {p : Pairing} {y} (h : Allowed {c with cap := y} P p) : Allowed c P p := by
  cases P
  · obtain ⟨r, f, t, m, s, z⟩ := h
    exact ⟨r, f, t, m, s, z⟩
  · exact h

theorem saturate [Truss] (fit : c.Fits) (ready : Flow.Ready c C)
    (played : Played c.kit) :
    ∃ y, (∀ r, K.real r < y) ∧ y ≤ slipRoot⁻¹ ∧ Flow.Guard {c with cap := y} C := by
  have h (P) : DetectOn Set.univ (Issue c C P) := by
    cases P
    · exact distant_detect fit ready.laws
    · exact initial_detect fit ready.laws
  have g (r) : ¬ ∃ P, Issue c C P (K.real r) :=
    fun ⟨_, _, a, _, t, _, b, n⟩ => n (standard ready fit played a (fun i => (t i).1)
      (fun i => by kgrow [b i]) (roster_off t) _)
  obtain ⟨x, u, l, e⟩ := escape (.exists_countable h) g
  refine ⟨x-1, fun r => lt_sub_iff_add_lt.mpr (by simpa using u (r+1)),
    (sub_le_self _ zero_le_one).trans l,
    guard_of (fun P p a w t ψ => by_contra fun n =>
      e ⟨P, p, recap a, w, ?_, ψ, (fun i => (t.bound i).trans_lt (sub_lt_self _ one_pos)), n⟩)⟩
  refine fun i => ⟨t.int i, ?_⟩
  rw [gate]
  split
  · exact (t.bound i).trans (((sub_le_self _ zero_le_one).trans l).trans
      (K.lt_floor_add_one _).le)
  · rw [t.off i ‹_›, abs_zero]

/-! ## A uniform pointwise bound for all chambers -/

def weight (u : Orbital) (y : Y) : K :=
  (1 + Cart.size y)^10 * Cart.size (u y)

theorem weight_bound {u : Orbital} {M} (h : SchwartzCap Budget.base M u) (y) :
    weight u y ≲ₖ M := by
  simpa only [iterZ_zero, weight] using h.bound 10 0 y Fin.elim0 (fun i => Fin.elim0 i)

variable [Truss]

theorem template_bound (i : Species) : ∃ A, ∀ y, weight i.template y ≤ K.real A := by
  have h := i.template_tame
  have l : Lifts (weight i.template) :=
    (((LiftsOn.const _).add Cart.lifts_size).pow _).mul
      (Cart.lifts_size.comp h.band.lifts (fun _ _ => trivial))
  let s : Set Y := {y | ∀ j, y j ∈ Set.Icc (-mon (-1)) (mon (-1))}
  have z : (0 : Y) ∈ s := fun _ => abs_le.mp (by simp; exact (mon_pos _).le)
  have c : CompactZ s := CompactZ.pi fun _ => compact_interval ..
  obtain ⟨x, _, g⟩ := c.exists_isMaxOn ⟨_, z⟩ (l.mono (Set.subset_univ _))
  obtain ⟨r, t⟩ := limited_iff.mpr (weight_bound h x)
  refine ⟨r+1, fun y => le_trans ?_ (t.lt (.real _) (lt_add_one r)).le⟩
  by_cases n : i.template y = 0
  · unfold weight
    rw [n, Cart.size_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (add_nonneg zero_le_one (Cart.size_nonneg _)) _)
      (Cart.size_nonneg _)
  · exact g (fun j => abs_le.mp
      ((((h.band.support _ n).apply j).high (by norm_num)).abs_lt_mon.le))

theorem extra {i u} (h : GoodShape i u) (y) :
    weight (u-i.template) y ≤ 1 := by
  let v := u-i.template
  have t (j) := h.approx j
  obtain ⟨x, p, _, b⟩ := escape (.exists_countable fun j =>
    .lt (.const 1) ((LiftsOn.const (sob j v)).mul LiftsOn.id)) (fun r ⟨j, g⟩ => by
      change 1 < sob j (u-i.template) * K.real r at g
      kgrow [g, t j])
  have pos : 0 < x := by simpa using p 0
  have cap : SchwartzCap Budget.base (1/x) v :=
    schwartzCap_iff_sob.mpr ⟨h.band.sub i.template_tame.band, fun j =>
      KBound.of_le (sob_nonneg ..) ((le_div_iff₀ pos).mpr
        (not_lt.mp fun g => b ⟨j, g⟩))⟩
  by_contra! d
  have lim : x ≲ₖ 1 := by
    change 1 < weight v y at d
    kgrow [pos, d, weight_bound cap y]
  obtain ⟨r, m⟩ := limited_iff.mpr lim
  exact (p _).asymm (m.lt (.real _) (lt_add_one r))

theorem plate : ∃ M : ℝ, 2 ≤ M ∧ 10^1000 ≤ K.real M ∧
    ∀ i u, GoodShape i u → ∀ y, weight u y ≤ K.real M := by
  choose a g using template_bound
  obtain ⟨z, t⟩ := (Set.finite_range a).bddAbove
  let M := max (max 2 (10^1000)) (1+z)
  have p : (10 : ℝ)^1000 ≤ M := le_sup_of_le_left (le_max_right ..)
  have q := K.real_strictMono.monotone p
  rw [map_pow, map_ofNat] at q
  refine ⟨M, le_sup_of_le_left (le_max_left ..), q, fun i u h y => ?_⟩
  have d := Cart.size_add_le ((u-i.template) y) (i.template y)
  rw [Pi.sub_apply, sub_add_cancel] at d
  have k : weight u y ≤ weight (u-i.template) y + weight i.template y := by
    unfold weight; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left d (pow_nonneg (add_nonneg zero_le_one (Cart.size_nonneg _)) _)
  refine (k.trans (add_le_add (extra h y) (g i y))).trans ?_
  rw [← map_one K.real, ← map_add]
  exact K.real_strictMono.monotone (le_sup_of_le_right (add_le_add le_rfl (t ⟨i, rfl⟩)))

/-! ## Stress tuning -/

theorem start_margin {k : Kit} (p : k.Plain) (bal : Static.pressure k = 0)
    (r : Flow.Ready ⟨k, slip, 0⟩ C) :
    ∃ m, slip ≤ m ∧ m ≺ₖ 1 ∧ ∀ f, k.Tuned f → mu * C.stress k f 0 ≺ₖ m := by
  by_cases e : Set.Nonempty {f | k.Tuned f}
  · have z : |(0 : K)| ≤ slip := by rw [abs_zero]; exact slip_pos.le
    have l := r.liftStress.comp (U := {f | k.Tuned f})
       (LiftsOn.id.pair (.const (0 : K))) (fun _ h => ⟨h, z⟩)
    change LiftsOn (fun f => C.stress k f 0) _ at l
    obtain ⟨g, h, b⟩ := (Studio.tuned_compact p).exists_isMaxOn e
      (((LiftsOn.const mu).mul l).abs)
    have t : mu * C.stress k g 0 ≺ₖ 1 := by
      have a : _ - Static.pressure k ≺ₖ 1 := r.stress h z
      rwa [bal, sub_zero] at a
    let x := |mu * C.stress k g 0|
    let m := K.sqrt (slip+x)
    have n : 0 ≤ x := abs_nonneg _
    have s := add_pos_of_pos_of_nonneg slip_pos n
    have q : 0 < m := K.sqrt_pos.mpr s
    have a : m^2 = slip+x := K.sq_sqrt s.le
    have v : x ≺ₖ 1 := by unfold x; kgrow [t]
    have y : m ≺ₖ 1 := by kgrow [v, a, slip_tiny]
    refine ⟨m, ?_, y, fun f j => ?_⟩
    · by_contra! d; kgrow [n, a, q, slip_pos, d, y]
    · kgrow [n, a, q, slip_pos, y, show |mu * C.stress k f 0| ≤ x from b j]
  · exact ⟨slip, le_rfl, slip_tiny, fun f j => (e ⟨f, j⟩).elim⟩

theorem slope_pos (p : c.kit.Plain) : 0 < Static.pressureSlope c.kit :=
  mul_pos (mul_pos (by norm_num) (p.scale_pos _)) chi_pos

theorem slope (p : c.kit.Plain) : Static.pressureSlope c.kit ≐ₖ 1 := by
  unfold Static.pressureSlope
  kgrow [p.scale tunedOuter, chi_bound false]

section
variable (pl : c.kit.Plain) (r : Flow.Ready c C) {g}
    (h : c.kit.Tuned g)
include pl r h

theorem increment {x y : K} (a : |x| ≤ c.margin) (b : |y| ≤ c.margin) (l : y < x) :
    C.stress c.kit g y < C.stress c.kit g x ∧
      mu * (C.stress c.kit g x - C.stress c.kit g y) ≐ₖ x-y := by
  have z := r.secant h a b l.ne'
  constructor
  · exact sub_pos.mp (by kgrow [slope pl, slope_pos pl, sub_pos.mpr l, z, mu_pos])
  · kgrow [slope pl, z]

theorem root_exists (m : 0 < c.margin)
    (v : mu * C.stress c.kit g 0 ≺ₖ c.margin) :
    ∃ z, |z| ≤ c.margin / 4 ∧ C.stress c.kit g z = 0 := by
  let x := c.margin / 4
  have d : 0 < x := div_pos m (by norm_num)
  have w : x < c.margin := by unfold x; linarith only [m]
  have z : |(0 : K)| ≤ c.margin := by simpa using m.le
  have l : |x| ≤ c.margin := by rw [abs_of_pos d]; exact w.le
  have y : |-x| ≤ c.margin := by rw [abs_neg]; exact l
  have sx : x ≐ₖ c.margin := by unfold x; kgrow []
  have hi : 0 ≤ C.stress c.kit g x := by
    obtain ⟨a, b⟩ := increment pl r h l z d
    rw [sub_zero] at b
    by_contra! n
    have t := sub_pos.mpr a
    have k : C.stress c.kit g x - C.stress c.kit g 0 < - C.stress c.kit g 0 :=
      sub_lt_iff_lt_add.mpr (by simpa using n)
    kgrow [t, k, b, sx, v]
  have lo : C.stress c.kit g (-x) ≤ 0 := by
    obtain ⟨a, b⟩ := increment pl r h z y (neg_neg_of_pos d)
    rw [zero_sub, neg_neg] at b
    by_contra! n
    kgrow [sub_pos.mpr a, sub_lt_self (C.stress c.kit g 0) n, b, sx, v]
  have e := Set.uIcc_of_le ((neg_neg_of_pos d).trans d).le
  have lift := r.liftStress.comp (U := Set.uIcc (-x) x)
    ((LiftsOn.const g).pair LiftsOn.id) (fun _ t =>
      ⟨h, (abs_le.mpr (e.subset t)).trans w.le⟩)
  change LiftsOn (C.stress c.kit g) _ at lift
  obtain ⟨u, j, f⟩ := intermediate_valueZ lift (Set.Icc_subset_uIcc ⟨lo, hi⟩)
  exact ⟨u, abs_le.mpr (e.subset j), f⟩

end

theorem root_lift (pl : c.kit.Plain) (r : Flow.Ready c C) (m : 0 < c.margin)
    (z : (Species → K) → K)
    (h : ∀ g, c.kit.Tuned g → |z g| ≤ c.margin / 4 ∧ C.stress c.kit g (z g) = 0) :
    LiftsOn z {g | c.kit.Tuned g} := by
  let clip (x : K) := min (max (-c.margin) x) c.margin
  have lo : -c.margin < c.margin := (neg_neg_of_pos m).trans m
  have d x : |clip x| ≤ c.margin :=
    abs_le.mpr ⟨le_min (le_max_left ..) lo.le, min_le_right ..⟩
  have cmp g (t : c.kit.Tuned g) x :
      (C.stress c.kit g (clip x) < 0 ↔ x < z g) ∧
      (0 < C.stress c.kit g (clip x) ↔ z g < x) := by
    have inc : StrictMonoOn (C.stress c.kit g) {u | |u| ≤ c.margin} :=
      fun _ a _ b i => (increment pl r t b a i).1
    have y : |z g| < c.margin := (h g t).1.trans_lt (by linarith only [m])
    obtain ⟨a, b⟩ := abs_lt.mp y
    rw [← (h g t).2, inc.lt_iff_lt (d _) y.le, inc.lt_iff_lt y.le (d _)]
    simp [clip, a, b, not_lt.mpr b.le, not_lt.mpr a.le]
  have l : LiftsOn (fun a => (a.1, clip a.2))
      ({g | c.kit.Tuned g} ×ˢ Set.univ) := by unfold clip; oclear
  have s := r.liftStress.comp l (fun _ e => ⟨e.1, d _⟩)
  exact liftsOn_iff_graph.mpr
    ⟨(DetectOn.lt s (.const 0)).congr (fun _ e => (cmp _ e.1 _).1),
     (DetectOn.lt (.const 0) s).congr (fun _ e => (cmp _ e.1 _).2)⟩

/-! ## Conclusion -/

theorem concert (fit : c.Fits) (ready : Flow.Ready c C) (guard : Flow.Guard c C)
    {M : ℝ} (huge : 10^1000 ≤ K.real M)
    (shape : ∀ i u, GoodShape i u → ∀ y, weight u y ≤ K.real M)
    (gap : ∀ i j : Outer, i.rank < j.rank → K.real M ^ 100 * c.kit.α i < c.kit.α j)
    (cap : c.cap ≤ slipRoot⁻¹) (mp : 0 < c.margin)
    (zero : ∀ f, c.kit.Tuned f → mu * C.stress c.kit f 0 ≺ₖ c.margin) :
    ∃ s, Laws c s := by
  obtain ⟨d, ok⟩ := ready.dye guard
  choose! z hz using fun f t => root_exists fit.kit ready t mp (zero f t)
  exact ⟨⟨C, d, Static.pressureSlope c.kit, z, K.real M⟩,
    ready.laws,
    ok,
    cap,
    huge,
    ⟨_, rfl⟩,
    fun e => (gap _ _ e).le,
    fun a sm => guard.freq a sm,
    fun a i ψ y => shape _ _ (ready.good a i ψ) y,
    slope_pos fit.kit,
    slope fit.kit,
    fun t => ⟨(hz _ t).1, (hz _ t).2, ready.secant t⟩,
    root_lift fit.kit ready mp z hz⟩

theorem solution [Flow.API] : Nonempty Solution := by
  obtain ⟨M, two, huge, shape⟩ := plate
  have big : (1 : ℝ) < M := (by norm_num : (1 : ℝ)<2).trans_le two
  have d : 2 ≤ M ^ 100 :=
    two.trans (le_self_pow₀ big.le (by decide))
  obtain ⟨k, p, played, bal, gap⟩ := choose_kit ((by norm_num : (1 : ℝ)<2).trans_le d)
  have g := K.real_strictMono.monotone d
  rw [map_ofNat] at g
  have sep := @separated _ _ p _ g gap
  rw [map_pow] at gap
  obtain ⟨C, r⟩ := Flow.API.build
  obtain ⟨m, room, t, z⟩ := start_margin p bal (r ⟨p, slip_tiny⟩)
  have f (x) : Parameters.Fits ⟨k, m, x⟩ := ⟨p, t⟩
  obtain ⟨y, l, cap, b⟩ := saturate (f 0) (r (f 0)) played
  obtain ⟨s, h⟩ := concert (f y) (r (f y)) b huge shape gap cap (slip_pos.trans_le room) z
  exact ⟨⟨_, s, h, p, fun n => sep n, room, t, l⟩⟩

end Tunes
end

theorem core [Tunes.Truss] [Flow.API] : Core where
  exists_solution := Tunes.solution

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart
