module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Specialization of generic cuts

Domain and laws. Use with a nonnegative duration h.
A generic cut in the domain (`Dom`) means a cut X hosted on a bundle,
where either the place has extended specialization or X is rational.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR

-- API for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {A B : W.C.Ob} {X Y : W.G.Cut} {U : W.C.Cut} {f : W.C.Arr}
  {h k : ℝ} {v : W.Place}

attribute [wt_fwd] Place.Dom.toHost
attribute [wt low] Place.Extended.dom Reg.dom

/-! ## Domain -/

namespace Place.Dom

@[wt] theorem inf (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊓ Y) :=
  ⟨⟨a.bundle, inf_le_left.trans a.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).inf (b.ok.resolve_left e))⟩

@[wt] theorem sup (a : v.Dom A X) (b : v.Dom A Y) : v.Dom A (X ⊔ Y) :=
  ⟨⟨a.bundle, sup_le a.le b.le⟩, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).sup (b.ok.resolve_left e))⟩

@[wt] theorem mul (a : v.Dom A X) (b : v.Dom B Y) : v.Dom (A * B) (X * Y) :=
  ⟨a.toHost.mul b.toHost, by
    by_cases e : v.Extended
    · exact .inl e
    · exact .inr ((a.ok.resolve_left e).mul (b.ok.resolve_left e))⟩

theorem map (a : v.Dom A X) (b : W.Bundle B) (hf : f :ₒ A ⟶ B) :
    v.Dom B ((W.η.arr f).map X) :=
  ⟨⟨b, by wt⟩, a.ok.imp_right (fun h => h.map b hf)⟩

theorem comap (b : v.Dom B Y) (a : W.Bundle A) (hf : f :ₒ A ⟶ B) :
    v.Dom A ((W.η.arr f).comap Y) :=
  ⟨⟨a, by wt⟩, b.ok.imp_right (fun h => h.comap a hf)⟩

end Place.Dom

theorem Bundle.dom_full (a : W.Bundle A) (v : W.Place) : v.Dom A (W.η.ob A).full :=
  a.reg_full.dom v

theorem Bundle.dom_bot (a : W.Bundle A) (v : W.Place) : v.Dom A ⊥ :=
  a.reg_bot.dom v

/-! ## Rational specialization -/

namespace Reg
variable (a : W.Reg A X)
include a

theorem spec_eq (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.tape h).full * W.sat A X :=
  v.spec_reg p a

theorem spec_eq_reduce (v : W.Place) (p : 0 ≤ h) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.map_reduce h a.sat_le, a.spec_eq v p]

theorem shortExact_red (v : W.Place) (h : ℝ) :
    ShortExact (v.redArr h (W.inc A X)) (v.redArr h (W.proj A X)) :=
  v.shortExact_redArr h (W.shortExact ..) (by rw [tgt_proj]; exact a.bundle_post)

@[wt] theorem mono_red_inc (v : W.Place) (h : ℝ) : (v.redArr h (W.inc A X)).Mono :=
  (a.shortExact_red v h).mono

theorem im_red_inc (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.inc A X)).im = v.spec h A X := by
  rw [v.im_redArr h (W.tgt_inc ..), a.im_inc, a.spec_eq_reduce v p]

theorem ker_red_proj (v : W.Place) (p : 0 ≤ h) :
    (v.redArr h (W.proj A X)).ker = v.spec h A X :=
  (a.shortExact_red v h).eq.symm.trans (a.im_red_inc v p)

theorem spec_mul_killed (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    v.spec h A X * U = W.sat A X * U := by
  rw [a.spec_eq v p, (v.central_tape h).full_comm, mul_assoc, b.tape_mul u]

theorem killed_mul_spec (p : 0 ≤ h) (b : v.Killed h B) (u : U ≤ B.full) :
    U * v.spec h A X = U * W.sat A X := by
  rw [a.spec_eq v p, ← mul_assoc, ← (v.central_tape h).full_comm, b.tape_mul u]

end Reg

namespace Place

theorem spec_full (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  rw [a.reg_full.spec_eq v p, sat_full, red, full_mul]

theorem spec_bot (v : W.Place) (p : 0 ≤ h) (a : W.Bundle A) :
    v.spec h A ⊥ = ⊥ := by
  rw [a.reg_bot.spec_eq v p, a.sat_bot]
  simp

/-! ## Specialization on its domain -/

namespace Dom

@[wt] theorem spec_le (a : v.Dom A X) (p : 0 ≤ h) :
    v.spec h A X ≤ (v.red h A).full := by
  rcases a.ok with e | r
  · exact e.spec_le p a.toHost
  · rw [← r.im_red_inc v p]
    wt

theorem charge_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge (v.spec h A X) = v.weight * h * len X := by
  rcases a.ok with e | r
  · exact e.charge_spec p a.toHost
  · rwₒ [← r.im_red_inc v p,
      W.d_im (A := v.red h (W.pre A X)), v.d_red p r.bundle_pre, r.r_pre]

theorem map_spec (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : f :ₒ A ⟶ B) (le : (W.η.arr f).map X ≤ Y) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.map_spec p a.toHost b.toHost hf le
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rw [r.spec_eq_reduce v p, s.spec_eq_reduce v p, v.map_redArr_reduce h hf]
  exact (v.reduce h B).map_mono (r.map_sat_le s hf le)

theorem mono (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : X ≤ Y) :
    v.spec h A X ≤ v.spec h A Y := by
  have i : (W.η.arr A.id).map X ≤ Y := by
    rw [W.η.arr_idT, map_id, inf_of_le_left a.le]
    exact le
  have j := a.map_spec p b (by wt) i
  rwa [redArr_id, map_id, inf_of_le_left (a.spec_le p)] at j

theorem down_spec (a : v.Dom A X) (p : 0 ≤ k) (le : k ≤ h) :
    (v.down h k A).map (v.spec h A X) = v.spec k A X := by
  rcases a.ok with e | r
  · exact e.down_spec p le a.toHost
  · rw [down, r.spec_eq_reduce v (p.trans le), r.spec_eq_reduce v p, ← map_comp,
      v.reduce_reduce_of_le p le]

theorem spec_mul (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y) :
    v.spec h (A * B) (X * Y) = v.spec h A X * v.spec h B Y := by
  by_cases e : v.Extended
  · exact e.spec_mul p a.toHost b.toHost
  have r := a.ok.resolve_left e
  have s := b.ok.resolve_left e
  rwₒ [(r.mul s).spec_eq_reduce v p, r.spec_eq_reduce v p, s.spec_eq_reduce v p, r.sat_mul s,
    ← reduce_mul_reduce, map_mul_cut]

theorem exchange (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    v.spec h A X * (v.red h B).full ⊓ (v.red h A).full * U = v.spec h A X * U := by
  rcases a.ok with e | r
  · exact e.exchange p a.toHost b u
  · have t := v.killed_red p B
    rw [r.spec_mul_killed p t le_rfl, r.spec_mul_killed p t u, v.red_eq_right h A,
      full_mul, mul_assoc, t.tape_mul u]
    exact r.saturated.exchange u

theorem charge_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (v.spec h A X * U) = len X * W.charge U := by
  rcases a.ok with e | r
  · exact e.charge_mul p a.toHost b u
  · rw [r.spec_mul_killed p (v.killed_red p B) u, r.saturated.charge_mul a.bundle u,
      r.eta_sat, (v.tor_red p B).cut u, Cut.len_bot, mul_zero, add_zero]

theorem exchange' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    U * (v.red h A).full ⊓ (v.red h B).full * v.spec h A X = U * v.spec h A X := by
  have t := congrArg ((v.red h A).swap (v.red h B)).map (a.exchange p b u)
  rwₒ [(mono_swap ..).map_inf, map_swap_mul, map_swap_mul, map_swap_mul] at t
  rwa [inf_comm]

theorem charge_mul' (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (u : U ≤ (v.red h B).full) :
    W.charge (U * v.spec h A X) = W.charge U * len X := by
  rw [W.charge_mul_comm u (a.spec_le p), a.charge_mul p b u, mul_comm]

/-! ## Full cylinders, shifts -/

theorem spec_mul_red_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) = v.spec h A X * (v.red h B).full := by
  rw [a.spec_mul p (b.dom_full v), v.spec_full p b]

theorem spec_red_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) = (v.red h B).full * v.spec h A X := by
  rw [(b.dom_full v).spec_mul p a, v.spec_full p b]

theorem spec_mul_full (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (A * B) (X * (W.η.ob B).full) = v.spec h A X * B.full := by
  rw [a.spec_mul_red_full p b, red, full_mul, ← mul_assoc,
    ← (v.central_tape h).full_comm, (v.killed_red p A).tape_mul (a.spec_le p)]

theorem spec_full_mul (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) :
    v.spec h (B * A) ((W.η.ob B).full * X) = B.full * v.spec h A X := by
  rw [a.spec_red_full_mul p b, red, full_mul, (v.central_tape h).full_comm,
    mul_assoc, (v.killed_red p A).tape_mul (a.spec_le p)]

@[wt] theorem shift (a : v.Dom A X) (w : W.Place) (t : ℝ) :
    v.Dom (w.shift t A) X := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    ((w.bundle_line t).dom_full v).mul a

theorem spec_shift (a : v.Dom A X) (p : 0 ≤ h) (w : W.Place) (t : ℝ) :
    v.spec h (w.shift t A) X = w.shiftCut t (v.spec h A X) := by
  simpa only [eta_line, full_one, one_mul, Place.shift, shiftCut] using
    a.spec_full_mul p (w.bundle_line t)

/-! ## Lipschitz and order inequalities -/

theorem spec_inf_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A (X ⊓ Y) ≤ v.spec h A X ⊓ v.spec h A Y :=
  le_inf ((a.inf b).mono p a inf_le_left) ((a.inf b).mono p b inf_le_right)

theorem le_spec_sup (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    v.spec h A X ⊔ v.spec h A Y ≤ v.spec h A (X ⊔ Y) :=
  sup_le (a.mono p (a.sup b) le_sup_left) (b.mono p (a.sup b) le_sup_right)

theorem gap_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) ≤ v.weight * h * gap X Y := by
  rw [Charge.gap, gap, mul_sub, ← a.charge_spec p, ← (a.inf b).charge_spec p]
  exact sub_le_sub_left
    ((v.tor_red p A).strict.mono_le (by wt) (a.spec_inf_le p b)) _

theorem d1_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) :
    W.charge.d1 (v.spec h A X) (v.spec h A Y) ≤ v.weight * h * d1 X Y := by
  rw [Charge.d1, d1, mul_add]
  exact add_le_add (a.gap_spec_le p b) (b.gap_spec_le p a)

theorem map_spec_le (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B) (hf : f :ₒ A ⟶ B) :
    (v.redArr h f).map (v.spec h A X) ≤ v.spec h B ((W.η.arr f).map X) :=
  a.map_spec p (a.map b hf) hf le_rfl

theorem spec_comap_le (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A) (hf : f :ₒ A ⟶ B) :
    v.spec h A ((W.η.arr f).comap Y) ≤ (v.redArr h f).comap (v.spec h B Y) := by
  have c := b.comap a hf
  rwₒ [← map_le_iff_le_comap]
  exact c.map_spec p b hf (by rw [map_comap]; exact inf_le_right)

theorem map_spec_eq (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom B Y)
    (hf : f :ₒ A ⟶ B) (m : (v.redArr h f).Mono)
    (le : (W.η.arr f).map X ≤ Y) (l : len Y ≤ len X) :
    (v.redArr h f).map (v.spec h A X) = v.spec h B Y := by
  have hle := a.map_spec p b hf le
  by_contra n
  have t := (v.tor_red p B).strict.mono_lt (b.spec_le p) (hle.lt_of_ne n)
  rwₒ [W.charge.map_mono_arr m, a.charge_spec p, b.charge_spec p] at t
  exact t.not_ge (mul_le_mul_of_nonneg_left l (mul_nonneg v.pos.le p))

theorem gap_spec_of_le (a : v.Dom A X) (p : 0 ≤ h) (b : v.Dom A Y) (le : Y ≤ X) :
    W.charge.gap (v.spec h A X) (v.spec h A Y) = v.weight * h * gap X Y := by
  rw [Charge.gap, gap, inf_of_le_right le, inf_of_le_right (b.mono p a le),
    a.charge_spec p, b.charge_spec p, mul_sub]

theorem gap_full_spec (a : v.Dom A X) (p : 0 ≤ h) :
    W.charge.gap (v.red h A).full (v.spec h A X) =
      v.weight * h * gap (W.η.ob A).full X := by
  rw [← v.spec_full p a.bundle]
  exact (a.bundle.dom_full v).gap_spec_of_le p a a.le

theorem spec_map_of_mono (a : v.Dom A X) (p : 0 ≤ h) (b : W.Bundle B)
    (hf : f :ₒ A ⟶ B) (m : (v.redArr h f).Mono) :
    v.spec h B ((W.η.arr f).map X) = (v.redArr h f).map (v.spec h A X) :=
  (a.map_spec_eq p (a.map b hf) hf m le_rfl (len_map_le ..)).symm

theorem spec_comap_of_epi (b : v.Dom B Y) (p : 0 ≤ h) (a : W.Bundle A)
    (hf : f :ₒ A ⟶ B) (e : (v.redArr h f).Epi) :
    v.spec h A ((W.η.arr f).comap Y) = (v.redArr h f).comap (v.spec h B Y) := by
  have le := b.spec_comap_le p a hf
  have c := b.comap a hf
  have gaple : W.charge.gap (v.red h A).full (v.spec h A ((W.η.arr f).comap Y)) ≤
      W.charge.gap (v.red h A).full ((v.redArr h f).comap (v.spec h B Y)) := by
    rwₒ [← W.charge.gap_map, map_full, e.im, (v.redArr_on h hf).tgt,
      c.gap_full_spec p, b.gap_full_spec p, ← Arr.gap_map]
    exact mul_le_mul_of_nonneg_left (gap_mono_left (by wt) _) (mul_nonneg v.pos.le p)
  rwₒ [Charge.gap, Charge.gap, inf_of_le_right, inf_of_le_right, sub_le_sub_iff_left] at gaple
  by_contra n
  exact ((v.tor_red p A).strict.mono_lt (by wt) (le.lt_of_ne n)).not_ge gaple

end Dom
end Place
end OAI.NumberTheory.BSD.RADCOM.Coh
