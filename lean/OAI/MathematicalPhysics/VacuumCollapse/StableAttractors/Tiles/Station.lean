module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Codec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Decor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierLift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles.Rapid

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthUltraAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Frame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Weighted
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierOffsetAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# The tile codec

Common language and construction for the seam analysis/synthesis.

We are going to retain high tiles at each seam. The `Codec` (see Fourth.Ultra.Codec)
organizes this retention plus a correction or repair term. Here we set up the codec
generically given two operations encode/decode (a `Radio`); `Dial` constructs those by
Gabor frame and Riccati graphs.

1. Background: spaces and costs in `Rapid`. We work consistently on smooth data: both the
   physical and Gabor data at seams should be genuinely rapidly decreasing, though
   estimates of course use particular Sobolev powers and control along the ultrafilter.
2. Channels of the tile radio.
   Use scales of Fourier coefficients (`Four`) and tiles (`Tape`).
   Both at calibrated frequency floor, and normed at level zero.
   Use two channels, for either displacement/velocity or branches/signs.
   Corresponding spaces `Pair`, `Score`.
   Change of representation:
   * Physical data ≃ Pair by Fourier followed by elliptic weights (`view`).
     Thus Y norm corresponds roughly to norm here.
   * Four injects into Tape isometrically by Gabor (`record`).
3. The codec from a radio: `emit` = (mask to the keep region) ∘ encode; `receive` =
   physical cutoff ∘ decode; also their physical counterparts `send` and `tune`.
   Proof that suitably local/slight-loss radio (`Sound`) gives a `GoodCodec`.
   Here the main issue is that the repair (essential part lost by masking) is low
   frequency modulo negligible error; we use the two spatial cutoffs to justify
   ignoring all discarded non-low tiles.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
open scoped Price

/-!
## Fourier representation of the normalized physical variables
-/

section
open Torus Slab Fourth.Ultra

variable {ι : Type} [Fintype ι]

/-- Sobolev frequency floor. -/
@[expose] def base (v : ℝ) := v ^ (10000000 : ℝ)

/-- Tile spatial resolution. -/
@[expose] def mesh (v : ℝ) : StableAttractors.Grid 3 := StableAttractors.Grid.of (fun _ => v ^ (10000 : ℝ))

abbrev FourS (ι : Type) [Fintype ι] (v : ℝ) := (torR 3 (base v)).pi ι

abbrev Four (ι : Type) [Fintype ι] (v : ℝ) := Rapid (FourS ι v)

private def analysis (v : ℝ) : Sp (ι → ℂ) ≃ₗ[ℝ] Four ι v where
  toFun u := Rapid.mk (coeff u) (fun l =>
    HScale.pi_has_finite.mpr (fun i => by
      rw [torR_has]
      exact (fast_coeff u i).has l))
  map_add' u v := Rapid.ext (map_add coeff u v)
  map_smul' c u := Rapid.ext (map_smul (coeff.restrictScalars ℝ) c u)
  invFun x := synth x.raw
  left_inv := synth_coeff
  right_inv x := Rapid.ext (coeff_synth (fun i => HScale.Fast.torus (fun l => by
    rw [← torR_has _ (base v)]; exact (x.has l).eval i)))

private def climb (v l : ℝ) (x : Four ι v) : Four ι v :=
  Rapid.mk (liftR (base v) l x.raw) (fun s => has_liftR_iff.mpr (x.has (s+l)))

private def shift (v l : ℝ) : Four ι v ≃ₗ[ℝ] Four ι v where
  toFun := climb v l
  invFun := climb v (-l)
  map_add' x y := Rapid.ext ((op_liftR _ _ (base v) 0 l).add (x.has _) (y.has _))
  map_smul' c x := Rapid.ext ((op_liftR _ _ (base v) 0 l).smul (c : ℂ) (x.has _))
  left_inv x := Rapid.ext ((liftR_add ..).symm.trans (by rw [neg_add_cancel, liftR_zero]))
  right_inv x := Rapid.ext ((liftR_add ..).symm.trans (by rw [add_neg_cancel, liftR_zero]))

/-- Single normalized variable (λ(D)^l). -/
def sender (v l : ℝ) : Sp (ι → ℂ) ≃ₗ[ℝ] Four ι v :=
  (analysis v).trans (shift v l)

lemma sender_raw (v l) (u : Sp (ι → ℂ)) :
    (sender v l u).raw = liftR (base v) l (fun i => fc (fun x => u x i)) :=
  congrArg (liftR (base v) l) (funext fun i => coeff_apply u i)

private lemma sender_size (v l) (u : Sp (ι → ℂ)) (s : ℝ) :
    (sender v l u).size s = (analysis v u).size (s+l) :=
  norm_liftR ..

abbrev PairS (ι : Type) [Fintype ι] (v : ℝ) := (FourS ι v).pi Bool
abbrev Pair (ι : Type) [Fintype ι] (v : ℝ) := Rapid (PairS ι v)

@[expose] def pick (e : Bool) : Datum ι →ₗ[ℝ] Sp (ι → ℂ) :=
  match e with
  | false => LinearMap.fst ..
  | true => LinearMap.snd ..

@[expose] def shiftLevel (n : ℕ) := (n:ℝ) - 1

@[expose] def level (n : ℕ) : Bool → ℕ
  | false => n
  | true => n-1

/-- Normalize both variables to level zero. -/
def view (v : ℝ) (n : ℕ) : Datum ι ≃ₗ[ℝ] Pair ι v :=
  let C (e) := sender (ι := ι) v (level n e)
  { toLinearMap := Rapid.collect.comp (LinearMap.pi fun e => (C e).toLinearMap.comp (pick e))
    invFun := fun x => ((C false).symm (Rapid.part false x), (C true).symm (Rapid.part true x))
    left_inv := fun p => Prod.ext ((C false).left_inv p.1) ((C true).left_inv p.2)
    right_inv := fun _ => Rapid.parts_ext fun
      | false => (C false).right_inv _
      | true => (C true).right_inv _ }

lemma part_cast (v : ℝ) (n) (p : Datum ι) (e) :
    Rapid.part e (view v n p) = sender v (level n e) (pick e p) := by rfl

lemma part_raw (v : ℝ) (n) (p : Datum ι) (e) :
    (view v n p).raw e = liftR (base v) (level n e)
      (fun i => fc (fun x => pick e p x i)) := by
  rw [← Rapid.raw_part, part_cast, sender_raw]

/-! ### Costs -/

lemma one_base (k : Scale) [Cur] : 1 ≤ base k.val :=
  Real.one_le_rpow k.one_lt.le (by norm_num)

lemma base_bd (k : Scale) : k.Bd 10000000 (base k.val) := (k.pow_mag _).bd

variable {k : Scale} {a : ℝ} {u : ℋ (Sp (ι → ℂ))}

lemma bd_nn {x y : ℋ ℝ} (hy : k.Bd a y) (h : Ev (0 ≤ x ∧ x ≤ y)) : k.Bd a x :=
  hy.mono_left (h.mono fun ⟨h₁, h₂⟩ =>
    (Real.norm_of_nonneg h₁).le.trans (h₂.trans (le_abs_self _)))

private lemma analysis_back_bd (m : ℕ) (h : Sized k m a (analysis k.val u)) :
    k.Bd a (H m u) := by
  obtain ⟨C, -, hc⟩ := H_le_coeff (ι := ι) m
  refine bd_nn (((k.const_bd C).mul h.size).mono (zero_add _).le)
    (Ev.all ⟨H_nonneg .., hc u _ (fun i => ?_)⟩)
  have h := bd_of_torR (((analysis k.val u).has m).bd.eval i)
  rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg m)), Real.rpow_zero, one_mul] at h
  exact h

private lemma raised {R l a b : ℝ} {x : D 3} (hp : 1 ≤ R) (hl : 0 ≤ l)
    (ha : (tor 3).Bd 0 x a) (hb : (tor 3).Bd l x b) :
    (torR 3 R).Bd l x ((2*R)^l*a + 2^l*b) := by
  rw [← torR_one, bd_torR_iff] at ha hb
  exact bd_torR_iff.mpr (HScale.Sq.toWtR_two id hp hl ha hb)

private lemma analysis_bd (m : ℕ)
    (h₀ : k.Bd (a-10000000*m) (H 0 u)) (h : k.Bd a (H m u)) :
    Sized k m a (analysis k.val u) := by
  obtain ⟨C, -, hc⟩ := coeff_bd (ι := ι) 0
  obtain ⟨D, -, hd⟩ := coeff_bd (ι := ι) m
  simp only [Nat.cast_zero] at hc
  rw [Sized.pi]
  intro i
  refine Sized.bound ?_ (Ev.all
    ((raised (one_base k) (Nat.cast_nonneg m) (hc u i) (hd u i)).norm_le))
  simp only [Real.rpow_natCast]
  apply Scale.Bd.add
  · exact ((((k.const_bd 2).mul (base_bd k)).pow m).mul ((k.const_bd C).mul h₀)).mono (by price)
  · exact ((k.const_bd _).mul ((k.const_bd D).mul h)).mono (by price)

lemma pick_le (p : Datum ι) (e) (m) : H (level m e) (pick e p) ≤ Y m p := by
  cases e
  · exact H_fst_le ..
  · exact H_snd_le ..

variable {m n : ℕ} {p : ℋ (Datum ι)}

private lemma sized_cast (hn : 0 < n) (hm : 0 < m) :
    Sized k (m - (n:ℝ)) a (view k.val n p) ↔
      ∀ e, Sized k (level m e) a (analysis k.val (pick e p)) := by
  rw [Sized.pi]
  refine forall_congr' (fun e => ?_)
  have g : (m - (n:ℝ)) + level n e = level m e := by
    cases e <;> simp only [level, Nat.cast_sub hn, Nat.cast_sub hm] <;> ring
  rw [Sized.iff_size, Sized.iff_size]
  simp only [part_cast, sender_size, g]

lemma bd_of_cast (hn : 0 < n) (h : k.Bd a (view k.val n p)) : k.Bd a (Y n p) := by
  have g := Sized.zero_level.mpr h
  rw [← sub_self (n:ℝ), sized_cast hn hn] at g
  exact (analysis_back_bd _ (g false)).add (analysis_back_bd _ (g true))

lemma negl_of_cast (hn : 0 < n) (h : k.Negl (view k.val n p)) : k.Negl (Y n p) :=
  fun _ => bd_of_cast hn (h _)

/-- Sharper cost for analysis; separate low norm controls the cost of the frequency floor. -/
private lemma sharp (hn : 0 < n) (hm : 0 < m)
    (h₀ : k.Bd (a-10000000*m) (Y 1 p)) (h : k.Bd a (Y m p)) :
    Sized k (m - (n:ℝ)) a (view k.val n p) := by
  rw [sized_cast hn hm]
  intro e
  apply analysis_bd
  · have le : (level m e : ℝ) ≤ m := by
      exact_mod_cast (by cases e <;> simp [level] : level m e ≤ m)
    exact bd_nn (h₀.mono (by price only [le]))
      (Ev.all ⟨H_nonneg .., (H_mono (Nat.zero_le _) _).trans (pick_le ..)⟩)
  · exact bd_nn h (Ev.all ⟨H_nonneg .., pick_le ..⟩)

lemma sized (hn : 0 < n) (hm : 0 < m) (h : k.Bd a (Y m p)) :
    Sized k (m - (n:ℝ)) (a+10000000*m) (view k.val n p) := by
  apply sharp hn hm
  · rw [add_sub_cancel_right]
    exact bd_nn h (Ev.all ⟨Y_nonneg .., Y_mono hm _⟩)
  exact h.mono (by price only)

lemma cast_bd (hn : 0 < n) (h : k.Bd a (Y n p)) : k.Bd (a+10000000*n) (view k.val n p) := by
  have h := sized hn hn h
  rw [sub_self, Sized.zero_level] at h
  exact h

/-- Thus a physical power-anchored band above the floor gives the FreqCap of the same width. -/
lemma cast_cap (hn : 0 < n) {x : ℝ} (hx : 10000000 ≤ x) (h : YBand k x a p) :
    FreqCap k x (view k.val n p) := by
  refine ⟨a+x*(n+1), fun m => ?_⟩
  have diff : ((n+m:ℕ):ℝ)-n = m := by push_cast; ring
  have sh := sharp (a := a+x*(n+1)+m*x) hn (Nat.add_pos_left hn m)
    ((h 1 le_rfl).mono (by price only [hx]))
    ((h _ (Nat.add_pos_left hn m)).mono (by price only [hx]))
  rw [diff] at sh
  exact sh

/-- Transport an endomorphism along a change of representation. -/
def mirror {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (f : E →ₗ[ℝ] E) : F →ₗ[ℝ] F := e.conj f

lemma mirror_apply {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (f : E →ₗ[ℝ] E) (x : E) : e (f x) = mirror e f (e x) := by
  change _ = e (f (e.symm (e x)))
  rw [LinearEquiv.symm_apply_apply]

private lemma view_sub (v n) (p q : Datum ι) :
    view v n (p-q) = view v n p - view v n q := map_sub ..

/-! ### High tail -/

private def highPair (v : ℝ) (n : ℕ) (r : ℝ) : Pair ι v →ₗ[ℝ] Pair ι v :=
  mirror (view v n) (high r)

private lemma high_cast (v : ℝ) (n) (r) (p : Datum ι) :
    view v n (high r p) = highPair v n r (view v n p) := mirror_apply ..

private lemma low_raw (v : ℝ) (n) (p : Datum ι) (r e i q) :
    (view v n (low r p)).raw e i q =
      if wt q ≤ r then (view v n p).raw e i q else 0 := by
  have h : pick e (low r p) = Fourth.Ultra.lp r (pick e p) := by cases e <;> rfl
  rw [part_raw, part_raw, h, liftR, liftR, lp_spec]
  split
  · rfl
  · exact smul_zero _

private lemma high_raw (v : ℝ) (n) (r) (x : Pair ι v) (e i q) :
    (highPair v n r x).raw e i q = if wt q ≤ r then 0 else x.raw e i q := by
  obtain ⟨p, rfl⟩ := (view v n).surjective x
  rw [← high_cast]
  change (view v n (p-low r p)).raw e i q = _
  rw [view_sub, Rapid.raw_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, low_raw]
  split <;> simp

private lemma high_lower (v : ℝ) (n) (r) (x : Pair ι v) : (highPair v n r x).Lower r := by
  rintro ⟨e, i, q⟩ h
  change (highPair v n r x).raw e i q ≠ 0 at h
  erw [high_raw] at h
  split at h
  · contradiction
  next hn => exact (not_le.mp hn).le.trans (wt_le_wtR ..)

private lemma high_fee (r : ℋ ℝ) :
    Fee k 0 (highPair (ι := ι) k.val n r) := by
  apply Fee.contraction
  intro l x
  apply Ev.all
  intro
  apply HScale.Bd.norm_le
  refine ⟨(x.has l).bd.toSq.dom (PairS ι k.val).one_le ?_, fun _ _ => trivial⟩
  rintro ⟨e, i, q⟩
  change ‖(highPair k.val n r x).raw e i q‖ ≤ ‖x.raw e i q‖
  erw [high_raw]
  split
  · rw [norm_zero]
    exact norm_nonneg _
  exact le_rfl

/-- Data approximated in normalized norm by capped frequencies have
negligible physical high tail (at level n), given a positive exponent margin. -/
lemma high_of_cap (hn : 0 < n) {b : ℝ} {x : ℋ (Pair ι k.val)}
    (h : Blur k (view k.val n p) x)
    (hx : FreqCap k a x) (lt : a < b) :
    k.Negl (Y n (high (k.val ^ b) p)) := by
  apply negl_of_cast hn
  simp only [high_cast]
  have f := high_fee (ι := ι) (k := k) (n := n) (k.val ^ b)
  exact (f.close h).negl ((f.cap hx).negl (Ev.all (high_lower _ _ _ _)) lt)

/-! ### Homogeneity -/

lemma vanishes_smul {S : Set (X 3)} {p : Datum ι} (h : Vanishes p S) (c : ℝ) :
    Vanishes (c • p) S := by
  intro x hx
  rw [map_smul, h x hx, smul_zero]

variable {L : ℋ (Datum ι →ₗ[ℝ] Datum ι)} {z : ℋ ℝ}

private lemma normalizeAux {d : ℋ ℝ} (hd : Ev (0 ≤ d ∧ (d = 0 → p = 0)))
    (h : k.g.Dom (Y n (L (d⁻¹ • p))) z) :
    k.g.Dom (Y n (L p)) (z * d) := by
  apply (h.mul_right d).congr
  evt [hd]
  by_cases he : d = 0
  · rw [he, mul_zero, hd.2 he, map_zero, Y_zero]
  rw [map_smul, Y_smul, abs_of_nonneg (inv_nonneg.mpr hd.1),
    mul_right_comm, inv_mul_cancel₀ he, one_mul]

private lemma ratio_bd {d : ℋ ℝ} (le : Ev (k.val ^ a * Y n p ≤ d)) :
    k.Bd (-a) (Y n (d⁻¹ • p)) := by
  apply Scale.Bd.of_le
  evt [le]
  rw [Y_smul]
  price +logs only [le, k.pos, Y_nonneg n p]

lemma normalize
    (h : ∀ c : ℋ ℝ, k.Bd 0 (Y n (c • p)) → k.g.Dom (Y n (L (c • p))) z) :
    k.g.Dom (Y n (L p)) (z * Y n p) := by
  apply normalizeAux (Ev.all ⟨Y_nonneg .., Y_eq_zero.mp⟩)
  apply h
  have b := ratio_bd (k := k) (n := n) (p := p) (d := Y n p) (a := 0) (Ev.all (by simp))
  rwa [neg_zero] at b

lemma normalize_two {b : ℝ}
    (h : ∀ c : ℋ ℝ, k.Bd (-a) (Y 1 (c • p)) → k.Bd (-b) (Y n (c • p)) →
        k.Bd 0 (Y n (L (c • p)))) :
    k.g.Dom (Y n (L p)) (k.val ^ a * Y 1 p + k.val ^ b * Y n p) := by
  apply Gauge.Dom.congr_right _ (Ev.all (one_mul _))
  have left [Cur] := mul_nonneg (Real.rpow_nonneg k.pos.le a) (Y_nonneg 1 p)
  have right [Cur] := mul_nonneg (Real.rpow_nonneg k.pos.le b) (Y_nonneg n p)
  apply normalizeAux
  · apply Ev.all
    intro
    refine ⟨add_nonneg left right, fun he => ?_⟩
    exact Y_eq_zero.mp ((mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg left right).mp he).2).resolve_left
      (Real.rpow_pos_of_pos k.pos _).ne')
  exact Scale.Bd.zero_iff.mp (h _
    (ratio_bd (Ev.all (le_add_of_nonneg_right right)))
    (ratio_bd (Ev.all (le_add_of_nonneg_left left))))

end

/-!
## Seam Gabor tapes

Lift to rapid sequences, with offset scales. Masks.
-/

section

open Torus

variable {ι : Type} [Fintype ι]

abbrev Index (v : ℝ) := (mesh v).Idx

abbrev TapeS (ι : Type) [Fintype ι] (v : ℝ) := ((mesh v).scaleR (base v)).pi ι
abbrev Tape (ι : Type) [Fintype ι] (v : ℝ) := Rapid (TapeS ι v)
abbrev ScoreS (ι : Type) [Fintype ι] (v : ℝ) := (TapeS ι v).pi Bool
abbrev Score (ι : Type) [Fintype ι] (v : ℝ) := Rapid (ScoreS ι v)

/-- Plain scales sans offset. -/
abbrev LTwo (ι : Type) [Fintype ι] := (tor 3).pi ι
abbrev TTwo (ι : Type) [Fintype ι] (g : Grid 3) := g.scale.pi ι

private lemma sq_norm_zero {α : Type} {w v : α → ℝ} (x : α → ℂ) :
    HScale.sqNorm w 0 x = HScale.sqNorm v 0 x := by
  simp [HScale.sqNorm]

lemma four_port (v : ℝ) : Port (FourS ι v) (LTwo ι) where
  has := torR_pi_has ..
  norm := funext fun _ => sq_norm_zero _

lemma tape_port (v : ℝ) : Port (TapeS ι v) (TTwo ι (mesh v)) where
  has := funext fun _ => funext fun _ => propext ((mesh v).has_scaleR_pi ..)
  norm := funext fun _ => sq_norm_zero _

section
variable {v : ℝ}

/-- Gabor frame analysis. -/
def record : Four ι v →ₗ[ℝ] Tape ι v :=
  Rapid.lift _ _ (mesh v).packV

/-- Gabor synthesis. -/
def play : Tape ι v →ₗ[ℝ] Four ι v :=
  Rapid.lift _ _ (mesh v).unpackV

lemma record_raw : ∀ x : Four ι v, (record x).raw = (mesh v).packV x.raw := by
  apply Rapid.lift_spec ((four_port _).symm.push (tape_port _).symm (mesh v).packV_op_zero)
  intro x hx l
  rw [(tape_port _).has]
  obtain ⟨_, op⟩ := (mesh v).pack_op l
  apply (op.pi ι).has
  rw [← (four_port v).has]
  exact hx l

lemma play_raw : ∀ x : Tape ι v, (play x).raw = (mesh v).unpackV x.raw := by
  apply Rapid.lift_spec ((tape_port _).symm.push (four_port _).symm (mesh v).unpackV_op_zero)
  intro x hx l
  rw [(four_port _).has]
  obtain ⟨_, op⟩ := (mesh v).unpack_op l
  apply (op.pi ι).has
  rw [← (tape_port v).has]
  exact hx l

lemma play_record (x : Four ι v) : play (record x) = x := by
  apply Rapid.ext
  rw [play_raw, record_raw]
  exact (mesh v).unpackV_packV ⟨0, (four_port v).rapid x _⟩

lemma norm_record (x : Four ι v) : ‖record x‖ = ‖x‖ := by
  rw [Rapid.norm_def, Rapid.norm_def, record_raw, (tape_port _).norm, (four_port _).norm]
  exact (mesh v).packV_norm ((four_port v).rapid x _)

/-! ### Masks -/

@[expose] def fiber (t : Index v) : Tape ι v →ₗ[ℝ] (ι → ℂ) where
  toFun x := (mesh v).fiber x.raw t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def select (A : Set (Index v)) : Tape ι v →ₗ[ℝ] Tape ι v :=
  Rapid.lift _ _ ((mesh v).maskV A)

lemma select_raw (A) : ∀ x : Tape ι v, (select A x).raw = (mesh v).maskV A x.raw :=
  Rapid.lift_spec ((mesh v).maskVR_op (base v) 0 A)
    (fun _ hx l => ((mesh v).maskVR_op (base v) l A).has (hx _))

lemma fiber_ext {x y : Tape ι v} (h : ∀ t, fiber t x = fiber t y) : x = y :=
  Rapid.ext (funext fun i => funext fun t => congrFun (h t) i)

open Classical in
lemma fiber_select (x : Tape ι v) (A t) :
    fiber t (select A x) = if t ∈ A then fiber t x else 0 := by
  change (mesh v).fiber (select A x).raw _ = _
  rw [select_raw]
  funext i
  change A.indicator (x.raw i) t = _
  split
  · exact Set.indicator_of_mem ‹_› _
  · exact Set.indicator_of_notMem ‹_› _

lemma size_select (x : Tape ι v) (A l) :
    (select A x).size l ≤ x.size l := by
  rw [Rapid.size, select_raw]
  exact (((mesh v).maskVR_op (base v) l A).bd (x.has l).bd).norm_le.trans (one_mul _).le

lemma norm_select (x : Tape ι v) (A) : ‖select A x‖ ≤ ‖x‖ :=
  size_select _ _ 0

@[expose] def amp2 (z : ι → ℂ) := ∑ i, ‖z i‖^2

lemma sum_amp (x : Tape ι v) :
    HasSum (fun t => amp2 (fiber t x)) (‖x‖ ^ 2) := by
  rw [Rapid.norm_def, (tape_port _).norm]
  simpa only [Real.rpow_zero, one_pow, one_mul] using!
    (mesh v).sum_fiber ((tape_port _).rapid x 0)

@[simp] lemma amp2_zero : amp2 (0 : ι → ℂ) = 0 := by simp [amp2]

lemma sum_select (x : Tape ι v) (A : Set (Index v)) :
    HasSum (A.indicator (fun t => amp2 (fiber t x))) (‖select A x‖ ^ 2) := by
  classical
  have e : A.indicator (fun t => amp2 (fiber t x)) =
      fun t => amp2 (fiber t (select A x)) := by
    funext t
    rw [fiber_select]
    split
    · exact Set.indicator_of_mem ‹_› _
    rw [Set.indicator_of_notMem ‹_›, amp2_zero]
  rw [e]
  exact sum_amp _

end

section Mask

variable {E F : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] {S : HScale E} {T : HScale F}

/-- Lift to both signs. -/
def stereo (f : Rapid S →ₗ[ℝ] Rapid T) :
    Rapid (S.pi Bool) →ₗ[ℝ] Rapid (T.pi Bool) :=
  Rapid.collect.comp (LinearMap.pi fun e => f.comp (Rapid.part e))

lemma part_stereo (f : Rapid S →ₗ[ℝ] Rapid T) (x e) :
    Rapid.part e (stereo f x) = f (Rapid.part e x) := by rfl

variable {v : ℝ}

def mask (A : Set (Index v)) : Score ι v →ₗ[ℝ] Score ι v :=
  stereo (select A)

/-- Supported on tape set. -/
@[expose] def Only (A : Set (Index v)) (x : Score ι v) :=
  ∀ e t, t ∉ A → fiber t (Rapid.part e x) = 0

variable {A B : Set (Index v)} {x : Score ι v}

lemma part_mask (A) (x : Score ι v) (e) :
    Rapid.part e (mask A x) = select A (Rapid.part e x) := part_stereo ..

open Classical in
lemma fiber_mask (A) (x : Score ι v) (e t) :
    fiber t (Rapid.part e (mask A x)) =
      if t ∈ A then fiber t (Rapid.part e x) else 0 := by
  rw [part_mask, fiber_select]

lemma only_mask (A) (x : Score ι v) : Only A (mask A x) := by
  intro e t ht
  rw [fiber_mask, ite_eq_right ht]

namespace Only

lemma mono (h : Only A x) (le : A ⊆ B) : Only B x :=
  fun e t ht => h e t (mt (fun h => le h) ht)

lemma fixed (h : Only A x) : mask A x = x := by
  refine Rapid.parts_ext (fun e => fiber_ext (fun t => ?_))
  rw [fiber_mask]
  split
  · rfl
  exact (h e t ‹_›).symm

lemma smul (h : Only A x) (c : ℝ) : Only A (c • x) := by
  intro e t ht
  rw [map_smul, map_smul, h e t ht, smul_zero]

end Only

lemma mask_inter (A B) (x : Score ι v) :
    mask A (mask B x) = mask (A ∩ B) x := by
  classical
  refine Rapid.parts_ext (fun e => fiber_ext (fun t => ?_))
  by_cases h : t ∈ A <;> simp [fiber_mask, h]

lemma mask_compl (A) (x : Score ι v) : mask Aᶜ x = x - mask A x := by
  classical
  refine Rapid.parts_ext (fun e => fiber_ext (fun t => ?_))
  by_cases h : t ∈ A <;> simp [fiber_mask, h]

end Mask

section

variable {E F : ℋ (Type)} [∀ [Cur], AddCommGroup E] [∀ [Cur], Module ℂ E]
  [∀ [Cur], AddCommGroup F] [∀ [Cur], Module ℂ F]
  {S : ℋ (HScale E)} {T : ℋ (HScale F)}
  {k : Scale}

lemma Fee.stereo {f : ℋ (Rapid S →ₗ[ℝ] Rapid T)} {a}
    (h : Fee k a f) : Fee k a (stereo f) := by
  intro l b x hx
  simp only [Sized.pi, part_stereo] at *
  exact fun e => h l b _ (hx e)

lemma select_fee (A : ℋ (Set (Index k.val))) :
    Fee k 0 (select (ι := ι) A) := Fee.contraction (fun _ _ => Ev.all (size_select ..))

lemma mask_fee (A : ℋ (Set (Index k.val))) :
    Fee k 0 (mask (ι := ι) A) := (select_fee A).stereo

lemma res_lower {v : ℝ} (i : Fin 3) : v ^ (10000:ℝ) ≤ (mesh v).res i :=
  Grid.of_N_ge (fun _ => _) i

lemma res_bd (i : Fin 3) : k.Bd 10000 ((mesh k.val).res i) := by
  have h := (k.pow_mag (10000:ℝ)).bd.add ((k.const_bd 5).mono (by norm_num))
  refine bd_nn h (Ev.all ?_)
  intro
  refine ⟨(Real.rpow_nonneg k.pos.le _).trans (res_lower _), ?_⟩
  exact (Grid.of_N_le (fun _ => k.val ^ (10000:ℝ)) i).trans (by price only [k.pos])

private lemma resolution (i : Fin 3) : k.g.Dom ((mesh k.val).res i) (base k.val) :=
  ((res_bd i).mono (by norm_num)).dom

lemma record_fee :
    Fee k 0 (record (ι := ι) (v := k.val)) := by
  refine Fee.of_op ?_ (fun _ => Ev.all (record_raw ..))
  simp only [Real.rpow_zero]
  exact Grid.packV_opR _ (.all (one_base _)) resolution

lemma play_fee :
    Fee k 0 (play (ι := ι) (v := k.val)) := by
  refine Fee.of_op ?_ (fun _ => Ev.all (play_raw ..))
  simp only [Real.rpow_zero]
  exact Grid.unpackV_opR _ (.all (one_base _)) resolution

end

/-! ### Large-parameter slack for geometry at tile centers -/

section

variable {v : ℝ}

/-- Fixed slack. -/
@[expose] def Large (v : ℝ) : Prop := 1 < v ∧ (∀ c : ℝ, c ≤ 1000 → c ≤ v ^ (0.001:ℝ))

lemma large (k : Scale) : Ev (Large k.val) := by
  have h : Ev (1000 ≤ k.val ^ (0.001:ℝ)) := k.large_rpow (by norm_num) _
  exact h.mono fun h => ⟨k.one_lt, fun _ hc => hc.trans h⟩

lemma Large.pos (hv : Large v) : 0 < v := zero_lt_one.trans hv.1

lemma Large.num (hv : Large v) (c : ℝ) (h : c ≤ 1000 := by norm_num) :
    c ≤ v ^ (0.001 : ℝ) := hv.2 c h

lemma Large.box {x y : X 3} (hv : Large v) (h : y ∈ (mesh v).box x 2) :
    ‖y-x‖ ≤ v ^ (-9999 : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hv.pos.le _)).mpr
  intro i
  have a : v ^ (10000 : ℝ) * |y i - x i| ≤ 16 :=
    (mul_le_mul_of_nonneg_right (res_lower i) (abs_nonneg _)).trans
      ((h i).trans (by price only [Real.pi_le_four]))
  change |y i - x i| ≤ _
  price +logs only [hv.num 16, hv.1, a]

end

end

/-!
## Retention by tile masks

With a pair of analysis/synthesis operators satisfying localization
conditions, build a retention codec.
-/

open Fourth.Ultra Slab

/-! ### Spatial gates -/

def paint {ι : Type} [Fintype ι] (f : Sp ℝ) : Datum ι →ₗ[ℝ] Datum ι :=
  (SM.mult f).prodMap (SM.mult f)

variable {ι : Type} [Fintype ι]

lemma at_paint (f) (p : Datum ι) (x) :
    atPt x (paint f p) = f x • atPt x p := by
  rw [paint]
  rfl

lemma at_ext {p q : Datum ι} (h : ∀ x, atPt x p = atPt x q) : p = q :=
  Prod.ext (SM.ext fun x => congrArg Prod.fst (h x)) (SM.ext fun x => congrArg Prod.snd (h x))

/-- Scaled location function. -/
@[expose] def gate (v t : ℝ) (f : St ℝ) : Sp ℝ := v ^ (5 : ℝ) • slice t f

@[expose] def inlet (v : ℝ) (s : Setup ι) (t : ℝ) := gate v t s.inlet
@[expose] def outlet (v : ℝ) (s : Setup ι) (t : ℝ) := gate v t s.outlet

lemma gate_at (v t f x) : gate v t f x = v ^ (5:ℝ) * f (X.cons t x) := by rfl

/-- Smooth gate, 0 through value d, 1 from value d+1. -/
def rise (f : Sp ℝ) (d : ℝ) : Sp ℝ where
  val x := Real.smoothTransition (f x - d)
  smooth := Real.smoothTransition.contDiff.comp (f.smooth.sub contDiff_const)
  per x z := by rw [f.per]

lemma rise_at (f d x) : rise f d x = Real.smoothTransition (f x - d) := by rfl

lemma rise_low {f : Sp ℝ} {x d} (h : f x ≤ d) : rise f d x = 0 := by
  rw [rise_at]
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

lemma rise_high {f : Sp ℝ} {x d} (h : d+1 ≤ f x) : rise f d x = 1 := by
  rw [rise_at]
  exact Real.smoothTransition.one_of_one_le (by price)

/-- Complementary to `rise` at d=1. -/
@[expose] def fall (f : Sp ℝ) : Sp ℝ := SM.const 1 - rise f 1

lemma fall_at (f : Sp ℝ) (x) : fall f x = 1 - rise f 1 x := by rfl

lemma paint_guard {v t : ℝ} {f : St ℝ} {p : Datum ι} (hv : 5 ≤ v)
    (hp : Vanishes p {x | f (X.cons t x) < v ^ (-3:ℝ)}) :
    paint (rise (gate v t f) 4) p = p := by
  apply at_ext
  intro x
  rw [at_paint]
  rcases lt_or_ge (f (X.cons t x)) (v ^ (-3:ℝ)) with h|h
  · rw [hp x h, smul_zero]
  rw [rise_high, one_smul]
  rw [gate_at]
  have hh : 5 ≤ v ^ (5:ℝ) * f (X.cons t x) := by price +logs only [hv, h]
  exact le_trans (by norm_num) hh

lemma paint_support {v : ℝ} (s : Setup ι) (t) (p) (hv : 1 ≤ v) :
    Supported s t (v ^ (-6:ℝ)) (paint (rise (inlet v s t) 1) p) := by
  intro x h
  rw [at_paint, rise_low, zero_smul]
  change s.inlet _ < _ at h
  rw [inlet, gate_at]
  price +logs +defeq only [hv, h]

lemma paint_thin {v : ℝ} (s : Setup ι) (t) (p) (hv : 1 ≤ v) :
    Beyond s t (v ^ (-5:ℝ)) (p - paint (fall (outlet v s t)) p) := by
  intro x h
  rw [map_sub, at_paint, fall_at, rise_low, sub_zero, one_smul, sub_self]
  change s.outlet _ < _ at h
  rw [outlet, gate_at]
  price +logs +defeq only [hv, h]

/-- Effect of physical multiplication in normalized variables. -/
def tint (v : ℝ) (n : ℕ) (f : Sp ℝ) : Pair ι v →ₗ[ℝ] Pair ι v :=
  mirror (view v n) (paint f)

lemma view_paint (v n f) (p : Datum ι) : view v n (paint f p) = tint v n f (view v n p) :=
  mirror_apply ..

lemma tint_diff (v n f) (x : Pair ι v) :
    tint v n (fall f) x = x - tint v n (rise f 1) x := by
  obtain ⟨p, rfl⟩ := (view v n).surjective x
  rw [← view_paint, ← view_paint, ← view_sub]
  apply congrArg
  apply at_ext
  intro x
  rw [at_paint, map_sub, at_paint, fall_at, sub_smul, one_smul]

@[expose] def lowerGate (v : ℝ) (f : Sp ℝ) : Set (Index v) :=
  {i | f ((mesh v).phase i).1 ≤ 3}

@[expose] def clearSet (v : ℝ) (s : Setup ι) (t : ℝ) :=
  lowerGate v (outlet v s t) ∩ (lowerGate v (inlet v s t))ᶜ

@[expose] def freqSet (v x : ℝ) : Set (Index v) :=
  {i | v ^ x ≤ Torus.wtR (base v) i.2}

/-- Tiles retained at a seam. -/
@[expose] def keep (v : ℝ) (s : Setup ι) (t : ℝ) :=
  clearSet v s t ∩ freqSet v 20000000

open Torus in
lemma freq_of_tile {k : Scale} {x y : ℝ} (hx : 10000000 ≤ x) (hy : x < y) :
    Ev (∀ t ∈ freqSet k.val y, k.val ^ x ≤ Ray.freq ((mesh k.val).phase t)) := by
  evt [((base_bd k).mono hx).add (k.pow_mag x).bd y hy] with le
  intro t ht
  have g : base k.val + k.val ^ x ≤ wtR (base k.val) t.2 :=
    (le_abs_self _).trans (le.trans ht)
  rw [wtR, max_eq_right (one_base k)] at g
  have z := g.trans (brR_le ..)
  rw [abs_of_nonneg (zero_le_one.trans (one_base k))] at z
  exact le_of_add_le_add_left z

private lemma active {v} (y : Score ι v) (A e i t)
    (h : (mask A y).raw e i t ≠ 0) : t ∈ A :=
  by_contra fun ht => h (congrFun (only_mask A y e t ht) i)

lemma mask_freq_upper {v x} (y : Score ι v) :
    (mask (freqSet v x)ᶜ y).Upper (v ^ x) :=
  fun ⟨_, _, _⟩ h => le_of_not_ge (active _ _ _ _ _ h)

lemma mask_freq_lower {v x} (y : Score ι v) :
    (mask (freqSet v x) y).Lower (v ^ x) :=
  fun ⟨_, _, _⟩ h => active _ _ _ _ _ h

structure Radio (ι : Type) [Fintype ι] (v : ℝ) where
  encode : ℝ → Pair ι v →ₗ[ℝ] Score ι v
  decode : ℝ → Score ι v →ₗ[ℝ] Pair ι v

structure GateSound (k : Scale) (n : ℕ) (r : ℋ (Radio ι k.val)) (t : ℋ ℝ)
    (F : ℋ (St ℝ)) : Prop where
  fee (d : ℝ) : Fee k 1 (tint (ι := ι) k.val n (rise (gate k.val t F) d))
  /-- Encoding high side to low gates. -/
  low (A : ℋ (Set (Index k.val))) (ha : Ev (A ⊆ lowerGate k.val (gate k.val t F)))
      (x : ℋ (Pair ι k.val)) (hx : k.Modt x) :
    k.Negl (mask A (r.encode t (tint k.val n (rise (gate k.val t F) 4) x)))
  /-- Decoding high gates on low side. -/
  high (y : ℋ (Score ι k.val)) (hy : k.Modt y)
      (only : Ev (Only (lowerGate k.val (gate k.val t F))ᶜ y)) :
    k.Negl (tint k.val n (fall (gate k.val t F)) (r.decode t y))

/-- Soundness of a radio: Sobolev fees on encode/decode and physical cutoffs,
microlocal inversion and leakage estimates for both gates. -/
structure Sound (k : Scale) (n : ℕ) (s : ℋ (Setup ι)) (r : ℋ (Radio ι k.val)) : Prop where
  encode (t : ℋ ℝ) : Fee k 10 (r.encode t)
  decode (t : ℋ ℝ) : Fee k 10 (r.decode t)
  full (t : ℋ ℝ) (x : ℋ (Pair ι k.val)) (hx : k.Modt x) :
    Blur k x (r.decode t (r.encode t x))
  south (t : ℋ ℝ) : GateSound k n r t s.inlet
  north (t : ℋ ℝ) : GateSound k n r t s.outlet

namespace Radio

variable {v : ℝ} (r : Radio ι v) (n : ℕ) (s : Setup ι) (t : ℝ)

@[expose] def emit : Pair ι v →ₗ[ℝ] Score ι v :=
  (mask (keep v s t)).comp (r.encode t)

def receive : Score ι v →ₗ[ℝ] Pair ι v :=
  (tint v n (rise (inlet v s t) 1)).comp (r.decode t)

/-- Tile endpoint analysis with mask. -/
def send : Datum ι →ₗ[ℝ] Score ι v :=
  (r.emit s t).comp (view v n).toLinearMap

/-- Physical synthesis including inlet cutoff. -/
def tune : Score ι v →ₗ[ℝ] Datum ι :=
  (paint (rise (inlet v s t) 1)).comp ((view v n).symm.toLinearMap.comp (r.decode t))

lemma send_eq (p) : r.send n s t p = r.emit s t (view v n p) := by rfl

lemma view_tune (y) : view v n (r.tune n s t y) = r.receive n s t y := by rfl

lemma sent (p) : Only (keep v s t) (r.send n s t p) := only_mask _ _

def retain := (r.tune n s t).comp (r.send n s t)

def fix : Datum ι →ₗ[ℝ] Datum ι :=
  (paint (fall (outlet v s t))).comp (LinearMap.id - r.retain n s t)

def codec : Codec ι where
  R := r.retain n s
  D t := r.fix n s t

lemma codec_R (p) : (r.codec n s).R t p = r.tune n s t (r.send n s t p) := by rfl

lemma retained (hv : 1 ≤ v) (p) :
    Supported s t (v ^ (-6 : ℝ)) (r.retain n s t p) := paint_support s t _ hv

lemma repair (hv : 1 ≤ v) (p) (hp : Supported s t (v ^ (-3:ℝ)) p) :
    Supported s t (v ^ (-6:ℝ)) (r.fix n s t p) ∧
    Beyond s t (v ^ (-5:ℝ)) (p - r.retain n s t p - r.fix n s t p) := by
  refine ⟨?_, paint_thin s t _ hv⟩
  intro x hx
  change atPt x (paint _ (p-r.retain n s t p)) = 0
  rw [at_paint, map_sub, r.retained n s t hv p x hx, hp x, sub_self, smul_zero]
  exact lt_of_lt_of_le hx (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))

lemma fix_view (p) :
    view v n (r.fix n s t p) = tint v n (fall (outlet v s t))
      (view v n p - r.receive n s t (r.emit s t (view v n p))) := by
  change view v n (paint _ (p-r.tune n s t (r.send n s t p))) = _
  rw [view_paint, view_sub, view_tune, send_eq]

end Radio

variable {k : Scale} {n : ℕ} {s : ℋ (Setup ι)} {r : ℋ (Radio ι k.val)}

private lemma GateSound.respects {t : ℋ ℝ} {F : ℋ (St ℝ)}
    (h : GateSound k n r t F)
    {A : ℋ (Set (Index k.val))} (ha : Ev (A ⊆ lowerGate k.val (gate k.val t F)))
    {p : ℋ (Datum ι)} (hp : Ev (Vanishes p {x | F (X.cons t x) < k.val ^ (-3:ℝ)}))
    (m : k.Modt (view k.val n p)) :
    k.Negl (mask A (r.encode t (view k.val n p))) := by
  apply (h.low A ha _ m).congr
  evt [hp, k.large 5] with h le
  rw [← view_paint, paint_guard le h]

namespace Sound

variable (h : Sound k n s r) (t : ℋ ℝ)
include h

lemma emit : Fee k 10 (r.emit s t) := by
  unfold Radio.emit
  exact ((mask_fee _).comp (h.encode t)).mono (by norm_num)

lemma receive : Fee k 11 (r.receive n s t) := by
  unfold Radio.receive
  exact (((h.south t).fee 1).comp (h.decode t)).mono (by norm_num)

lemma outside : Fee k 1 (tint (ι := ι) k.val n (fall (outlet k.val s t))) :=
  ((Fee.identity.mono zero_le_one).sub ((h.north t).fee 1)).congr
    (fun x => Ev.all (tint_diff _ _ _ x).symm)

/-- Negligible error from inlet cutoff when decoding retained tiles. -/
lemma inside (y : ℋ (Score ι k.val)) (hy : k.Modt y)
    (hk : Ev (Only (keep k.val s t) y)) :
    Blur k (r.decode t y) (r.receive n s t y) :=
  ((h.south t).high y hy (hk.mono (fun g => g.mono (fun _ e => e.1.2)))).congr
    (Ev.all (tint_diff ..))

variable {p : ℋ (Datum ι)}

lemma localized (hn : 0 < n) (hp : Ev (Beyond s t (k.val ^ (-3:ℝ)) p))
    (a : ℝ) :
    k.g.Dom (Y n (r.retain n s t p)) (k.val ^ a * Y n p) := by
  apply normalize
  intro c hc
  have en : k.Negl (r.send n s t (c • p)) :=
    (h.north t).respects (A := keep k.val s t) (Ev.all (fun e => e.1.1))
      (hp.mono (fun g => vanishes_smul g _)) (cast_bd hn hc).modt
  have dec : k.Negl (view k.val n (r.tune n s t (r.send n s t (c • p)))) := by
    simp only [Radio.view_tune]
    exact (h.receive t).negl en
  exact (negl_of_cast hn dec a).dom

/-! ### Repair

Repair = physical cutoff `read` (across the outlet) × (id − retention).
After cutoff, id ≈ decode ∘ mask-to-clear ∘ encode: discarded spatial tiles
are negligible by locality on input or output (`clear`).
Retention emits only from high frequencies. Thus repair contains just low
frequencies, modulo negligible (`missing`).
-/

local notation "Xv" => (view k.val n p)
local notation "read" => (tint (ι := ι) k.val n (fall (outlet k.val s t)))
local notation "clearY" => (mask (clearSet k.val s t) (r.encode t Xv))
local notation "lowY" => (mask (freqSet k.val 20000000)ᶜ clearY)

private lemma clear (hp : Ev (Supported s t (k.val ^ (-3:ℝ)) p)) (m : k.Modt Xv) :
    Blur k (read Xv) (read (r.decode t clearY)) := by
  -- Split off first the inlet-bad tiles, then outlet-bad tiles.
  let south := fun [Cur] => lowerGate k.val (inlet k.val s t)
  let y := fun [Cur] => mask southᶜ (r.encode t Xv)
  have my : k.Modt y := (mask_fee _).modt ((h.encode t).modt m)
  have drop : Blur k (r.encode t Xv) y := by
    apply ((h.south t).respects (A := south) (.all id) hp m).congr
    apply Ev.all
    intro
    change mask south (r.encode t Xv) = r.encode t Xv - y
    rw [show y = _ from mask_compl _ _, sub_sub_cancel]
  refine ((h.outside t).close ((h.full t _ m).trans ((h.decode t).close drop))).trans ?_

  let north := fun [Cur] => lowerGate k.val (outlet k.val s t)
  apply ((h.north t).high _ ((mask_fee northᶜ).modt my) (.all (only_mask _ _))).congr
  apply Ev.all
  intro
  rw [mask_compl, show mask north y = clearY from mask_inter .., map_sub, map_sub]
  rfl

/-- Repair ≈ decoding just the clear-set low-frequency tiles (with outside cutoff). -/
private lemma missing (hp : Ev (Supported s t (k.val ^ (-3:ℝ)) p)) (m : k.Modt Xv) :
    Blur k (view k.val n (r.fix n s t p)) (read (r.decode t lowY)) := by
  have eq [Cur] : lowY = clearY - r.emit s t Xv := by
    rw [mask_compl, mask_inter, Set.inter_comm]
    rfl
  simp only [Radio.fix_view, map_sub, eq]
  exact (h.clear t hp m).sub ((h.outside t).close
    (h.inside t _ ((h.emit t).modt m) (.all (only_mask _ _))).symm)

private lemma low (hp : Ev (Supported s t (k.val ^ (-3:ℝ)) p)) (hn : 0 < n)
    {C d : ℝ} (hC : 20000000 < C) (hd : k.Bd d (Y n p)) :
    k.Negl (Y n (high (k.val ^ C) (r.fix n s t p))) ∧
    (k.Bd (-(C*(n+1))) (Y 1 p) → k.Bd 0 (Y n (r.fix n s t p))) := by
  have m := (cast_bd hn hd).modt
  have error := h.missing t hp m
  have upper : Ev ((lowY).Upper (k.val ^ (20000000:ℝ))) := .all (mask_freq_upper _)

  have f := (mask_fee (freqSet k.val 20000000)ᶜ).comp
    ((mask_fee (clearSet k.val s t)).comp (h.encode t))
  have g := (h.outside t).comp (h.decode t)
  refine ⟨high_of_cap hn error (g.cap (.upper (f.modt m) upper)) hC, ?_⟩

  -- Stay at nonpositive level until the low-frequency mask.
  intro h₁
  have u := f _ _ _ (sized hn Nat.zero_lt_one h₁)
  have b := Sized.zero_level.mp (u.upper upper (by price only [hn]))
  exact bd_of_cast hn (error.bd ((g.bd b).mono (by price only [hC, hn])))

theorem codec (hn : 0 < n) {C : ℝ} (hC : 20000000 < C) :
    GoodCodec k s n C (r.codec n s) where
  support := Ev.all (fun _ => r.retained n s _ k.one_lt.le)
  localizes _ _ hp := h.localized _ hn hp
  repair := Ev.all (fun _ => r.repair n s _ k.one_lt.le)
  repair_bound _ _ hp _ := normalize_two fun _ h₁ hc =>
    (h.low _ (hp.mono fun g => vanishes_smul g _) hn hC hc).2 h₁
  repair_tail t _ hp a := normalize (L := (high (k.val ^ C)).comp (r.fix n s t))
    fun _ hc => ((h.low _ (hp.mono fun g => vanishes_smul g _) hn hC hc).1 a).dom

end Sound

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tiles
