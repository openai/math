module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Arch.Keyboard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Arch.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductVol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Cyclic box shifts, perturbed via grid translation

A modulated Fourier matrix simultaneously diagonalizes cyclic shifts.
Here we can even define the shifts *as* such diagonals in that basis;
they agree with ordinary shifts off one face of the box.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Invisible

namespace Arch

open _root_.CategoryTheory CategoryTheory Vol Vol.Ban UnitAddTorus Matrix

attribute [-simp] End.one_def End.mul_def

variable {d j : ℕ}

def wave (x : T d) : Mat d j :=
  of fun k a => mFourier (spot a) (x + grid k)

def anti (x : T d) : Mat d j :=
  of fun a k => (((2:ℂ)^j)^d)⁻¹ * mFourier (-(spot a)) (x + grid k)

theorem wave_small (x : T d) (k a : Board d j) : ‖wave x k a‖ ≤ 1 :=
  (chord_norm ..).le

theorem anti_small (x : T d) (a k : Board d j) : ‖anti x a k‖ ≤ 1 := by
  rw [anti, of_apply, norm_mul, norm_inv, norm_pow, norm_pow, chord_norm, mul_one]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))

theorem undo (x : T d) : (anti x : Mat d j) * wave x = 1 := by
  ext a b
  simp only [mul_apply, wave, anti, of_apply, mul_assoc, ← mFourier_add, ← Finset.mul_sum,
    one_apply]
  split
  · rename_i eq
    subst b
    simp only [neg_add_cancel, mFourier_zero, ContinuousMap.one_apply,
      Finset.sum_const, Finset.card_univ, card_box, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (by norm_num)
  · rename_i ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    rw [grid_ortho (i := i), mul_zero] <;>
      simp only [spot, Pi.add_apply, Pi.neg_apply] <;> omega

theorem redo (x : T d) : (wave x : Mat d j) * anti x = 1 := mul_eq_one_comm.mp (undo x)

def modulate (x : T d) : (Board d j → ℂ) →+* Mat d j where
  toFun w := anti x * (diagonalRingHom _ _ w * wave x)
  map_zero' := by rw [map_zero, zero_mul, mul_zero]
  map_one' := by rw [map_one, one_mul, undo]
  map_add' _ _ := by rw [map_add, add_mul, mul_add]
  map_mul' u v := by
    simp only [map_mul, mul_assoc, show ∀ M : Mat d j, wave x * (anti x * M) = M by
      intro M; rw [← mul_assoc, redo, one_mul]]

def values (x : T d) : LP d →+* (Board d j → ℂ) :=
  RingHom.pi (fun k => play (x + grid k))

theorem wave_step (x : T d) (i : Fin d) (a b : Board d j)
    (hs : (b i).val = (a i).val + 1) (hk : ∀ k ≠ i, b k = a k)
    (k : Board d j) :
    values x (LP.X i) k * wave x k a = wave x k b := by
  have eq : spot b = Pi.single i 1 + spot a := by
    funext l
    by_cases h : l = i
    · subst l
      simp [spot, hs, add_comm]
    · simp [spot, hk _ h, h]
  simp only [wave, of_apply, eq, mFourier_add, mFourier_single, values,
    RingHom.pi_apply, play_X]

theorem modulate_step (x : T d) (i : Fin d) (a b : Board d j)
    (hs : (b i).val = (a i).val + 1) (hk : ∀ k ≠ i, b k = a k)
    (l : Board d j) :
    modulate x (values x (LP.X i)) l a = if l = b then 1 else 0 := by
  calc
    _ = (anti (j := j) x * wave (j := j) x) l b := by
      change (anti (j := j) x * (diagonal (values (j := j) x (LP.X i)) * wave (j := j) x)) l a = _
      rw [mul_apply]
      conv_rhs => rw [mul_apply]
      simp only [diagonal_mul, wave_step x i a b hs hk]
    _ = _ := by rw [undo, one_apply]

variable {P : Probe} {X : Ban ℂ P} (D : Desk (End X) d)

def keys (x : T d) : (Board d j → ℂ) →+* End X :=
  (keyboard D).comp (modulate x)

theorem keys_mul (x : T d) (w : Board d j → ℂ) :
    keys D x w = keyboard D (anti x : Mat d j) *
      (chord D w * keyboard D (wave x : Mat d j)) := by
  rw [keys, RingHom.comp_apply]
  change keyboard D (anti (j := j) x * (diagonal w * wave (j := j) x)) = _
  rw [map_mul, map_mul]
  rfl

def cyclic (j : ℕ) (x : T d) : LP d →+* End X :=
  (keys D (j := j) x).comp (values x)

variable [P.Saturated]

theorem keys_dval (hx : X.Finite) (x : T d)
    (w : Board d j → ℂ) (h : ∀ a, w a ≠ 0) :
    dval (keys D x w) = X.dim / ((2:ℝ)^j)^d * ∑ a, Real.log ‖w a‖ := by
  have hw : IsUnit w := (perUnit w h).isUnit
  let b : (Mat d j)ˣ := ⟨wave x, anti x, redo x, undo x⟩
  have u : IsUnit (keyboard D (wave (j := j) x)) := b.isUnit.map (keyboard D)
  rw [← chord_dval D hx w h]
  have eq : keyboard D (wave (j := j) x) * keys D x w =
      chord D w * keyboard D (wave (j := j) x) := by
    rw [keys_mul, ← mul_assoc, ← map_mul, redo, map_one, one_mul]
  have := congrArg dval eq
  rw [dval_mul hx u (hw.map _), dval_mul hx (hw.map _) u,
    add_comm, add_left_inj] at this
  exact this

omit [P.Saturated] in
theorem cyclic_follows (x : T d) : Follows D j (cyclic D j x) := by
  intro i a b hs hk
  rw [← LP.val_X, cyclic, RingHom.comp_apply, keys, RingHom.comp_apply]
  change sound D (modulate (j := j) x (values x (LP.X i))) * _ = _
  rw [sound_tile]
  simp [modulate_step x i a b hs hk, ite_smul]

theorem cyclic_bound (hx : X.Finite) (p : LP d) :
    ∃ C : ℝ, ∀ j x, rval (cyclic D j x p - D.eval p) ≤ C / 2^j := by
  obtain ⟨h,hp⟩ := exists_narrow p
  refine ⟨_, fun j x => boundary D hx _ h (fun a ha => ?_)⟩
  exact (cyclic_follows D x).agree D.follows (Subsingleton.elim ..) hp ha

end Arch
end BSD.P3.Invisible

/-!
## Conclusion: determinant of Laurent polynomials in shifts

Weight estimates for the cyclic approximants in both directions,
application of determinant comparison, and return to real volume.
-/

namespace BSD.P3.Invisible

namespace Arch

open _root_.CategoryTheory CategoryTheory Vol Vol.Ban _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

attribute [-simp] End.one_def End.mul_def

variable {P : Probe} [P.Saturated] {X : Ban ℂ P} {d : ℕ}

def SoundDesk (D : Desk (End X) d) : Prop :=
  ∀ k, Weight (fun t : Tiles => (t.1 : ℝ)) (fun _ => 0)
    (fun t => ((D.col k).e t.1 t.2.1 t.2.2).coeHom)

variable {D : Desk (End X) d}

private theorem tile_weight (h : SoundDesk D)
    {ι : Type} (s : ι → ℕ) (a b : (i : ι) → Board d (s i)) :
    Weight (fun i => (s i : ℝ)) (fun _ => 0)
      (fun i => (tile D (a i) (b i)).coeHom) := by
  induction d with
  | zero =>
    simp only [tile, End.coeHom_one]
    exact ScaledWeight.id
  | succ d ih =>
    simp only [tile, End.coeHom_mul]
    have tail : SoundDesk (D.slice (Fin.succEmb d)) := fun k => h k.succ
    have t := ih tail (fun i => Fin.tail (a i)) (fun i => Fin.tail (b i))
    have hd := (h 0).reindex (fun i => ⟨s i, a i 0, b i 0⟩)
    simpa only [add_zero] using t.comp hd

private theorem card_MOD {ι : Type} (d : ℕ) (s : ι → ℕ) :
    Moderate (fun i => (s i : ℝ)) (fun i => Fintype.card (Board d (s i))) := by
  have eq (i : ι) : (Fintype.card (Board d (s i)) : ℝ) =
      (Real.exp (s i * Real.log 2)) ^ d := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), card_box]
    push_cast
    rfl
  simp_rw [eq]
  exact ((Poly.refl _).mul (Poly.const ..)).exp.pow _

private theorem keyboard_weight (h : SoundDesk D) (M : ∀ j, Mat d j)
    (g : ℕ → ℝ) (hg : Moderate (fun j : ℕ => (j : ℝ)) g)
    (hM : ∀ j a b, ‖M j a b‖ ≤ g j) :
    StageWeight (fun j => keyboard D (M j)) := by
  change StageWeight (fun j => sound D (M j))
  unfold StageWeight sound
  simp only [End.coeHom_sum, End.coeHom_smul]
  refine ScaledWeight.sum (card_MOD d _) ?_
  refine ScaledWeight.sum (card_MOD d _) ?_
  refine ScaledWeight.smul_moderate (tile_weight h _ _ _) ?_
  refine (hg.comp (fun i : (p : (j : ℕ) × Board d j) × Board d p.1 => i.1.1)).of_le (fun i => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hM ..).trans (le_abs_self _)

private theorem keys_weight (h : SoundDesk D) (x : ℕ → T d)
    (w : ∀ j, Board d j → ℂ)
    (g : ℕ → ℝ) (hg : Moderate (fun j : ℕ => (j : ℝ)) g)
    (hw : ∀ j a, ‖w j a‖ ≤ g j) :
    StageWeight (fun j => keys D (x j) (w j)) := by
  have l : StageWeight (fun j => keyboard D (wave (j := j) (x j))) :=
    keyboard_weight h _ _ (Moderate.const _ 1) (fun j => wave_small (x j))
  have r : StageWeight (fun j => keyboard D (anti (j := j) (x j))) :=
    keyboard_weight h _ _ (Moderate.const _ 1) (fun j => anti_small (x j))
  have c : StageWeight (fun j => chord D (w j)) := by
    unfold chord
    refine keyboard_weight h (fun j => Matrix.diagonal (w j)) g hg (fun j a b => ?_)
    rw [Matrix.diagonal_apply]
    split
    · exact hw ..
    · rw [norm_zero]; exact (norm_nonneg _).trans (hw j a)
  simp only [keys_mul, StageWeight, End.coeHom_mul]
  simpa only [add_zero] using (l.comp c).comp r

open Filter Topology

theorem recital (hx : X.Finite) (h : SoundDesk D)
    (p : LP d) (hp : p ≠ 0) (u : IsUnit (D.eval p)) :
    dval (D.eval p) = X.dim * rv p := by
  obtain ⟨s⟩ := sample hp
  let w (j : ℕ) : Board d j → ℂ := values (s.x j) p
  have nonzero (j) (a) : w j a ≠ 0 :=
    norm_pos_iff.mp ((Real.exp_pos _).trans_le (s.floor j a))
  let f (j : ℕ) : (End X)ˣ :=
    Units.map (keys D (s.x j)).toMonoidHom (perUnit (w j) (nonzero j))
  have fw : StageWeight (fun j => (f j).val) := by
    let b : C(T d, ℂ) := ⟨_, continuous_play p⟩
    exact keys_weight h s.x w _ (Moderate.const _ ‖b‖) (fun j a =>
      b.norm_coe_le_norm (s.x j + grid a))
  have iw : StageWeight (fun j => ((f j)⁻¹).val) := by
    refine keys_weight h s.x (fun j => (w j)⁻¹)
      (fun j => Real.exp (s.B * (j + 1)))
      ((Poly.const _ _).mul ((Poly.refl _).add (Poly.const _ _))).exp (fun j a => ?_)
    rw [Pi.inv_apply, norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (nonzero j a))
      (Real.exp_pos _), ← Real.exp_neg]
    exact s.floor j a
  obtain ⟨R, hR⟩ := cyclic_bound D hx p
  have lim : Tendsto (fun j => dval (f j).val) atTop (𝓝 (dval (D.eval p))) :=
    perturb hx u.unit f fw iw R (fun j => hR j (s.x j))
  refine tendsto_nhds_unique lim ((s.limit.const_mul X.dim).congr (fun j => ?_))
  change X.dim * avg (2^j) _ _ = dval (keys D (s.x j) (w j))
  rw [keys_dval D hx _ _ (nonzero j), avg, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← div_eq_mul_inv]
  rfl

theorem finish {W : Lat P} (L : Desk W.A d) (h : L.Healthy)
    (p : LP d) (hp : p ≠ 0)
    (u : IsIso (W.actArchA (L.eval p)).coeHom) :
    logDet (W.actArchA (L.eval p)).coeHom.hom = W.arch.dim * rv p := by
  let c : End W.arch →+* End W.arch.complex := (complexify P).mapEndRingHom W.arch
  let dsk := L.map (c.comp W.actArchA)
  have cw : SoundDesk dsk := fun i => ScaledWeight.complex (h i)
  have eq : dsk.eval p = c (W.actArchA (L.eval p)) := L.map_eval _ p
  have unit : IsUnit (dsk.eval p) := by
    rw [eq]
    exact ((End.isUnit_iff _).mpr u).map c
  have v := recital (finite_complex_iff.mpr W.finite) cw p hp unit
  rw [dim_complex, eq, mul_assoc] at v
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← logDet_complex_endo W.finite]
  exact v

end Arch
end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
