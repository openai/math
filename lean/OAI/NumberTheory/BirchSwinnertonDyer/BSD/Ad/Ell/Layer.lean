module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Band

/-!
## Theta knot geometry

The statistics used in the simultaneous exit for the theta trial and activation.
For the transformed label, the integer part gives the step and the fractional
part gives the query.

`Layer`: parameters fixing a grid and theta gate.
`Layer.labels`: label pair to band statistic after integral SL
change (i.e., on arbitrary modular sheet).
`Layer.twist`: translation amounts for a knot.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.Ad.Ell

open Info
open scoped UpperHalfPlane MatrixGroups

structure Layer where
  p : ℕ
  h : ℕ
  le : p ≤ h

namespace Layer

variable (l : Layer)

abbrev P := 2^l.p
abbrev R := 2^l.h
abbrev m := 2^(l.h-l.p)
abbrev N := 2^(l.h+l.p)
abbrev X := Sq l.m
abbrev A := Sq l.N
abbrev D := l.X × l.A
abbrev band := Band.symm l.h
abbrev bs := fun _ : Fin 2 => l.band
abbrev B := l.band.size

lemma RP : l.R = l.m*l.P := by
  unfold R m P
  rw [← pow_add, Nat.sub_add_cancel l.le]

lemma N_eq : l.N = l.P*l.R := by rw [mul_comm]; exact pow_add ..

lemma B_eq : l.B = l.R*l.R := by
  unfold B Band.size R
  rw [← pow_add]
  congr 1
  have hw := l.band.width_cast
  rw [Band.symm_lo, Band.symm_hi] at hw
  omega

lemma B_eq' : l.B = l.m*l.N := by rw [B_eq, N_eq, ← mul_assoc, ← RP]

lemma P_ge : 1 ≤ (l.P:ℝ) := by exact_mod_cast NeZero.pos l.P
lemma P_ne : (l.P:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l.P
lemma R_ne : (l.R:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l.R
lemma m_ne : (l.m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l.m

def base : l.D ≃ Sq l.B := join l.B_eq'

variable (g : SL(2,ℤ))

def labels : l.D ≃ Sq l.B :=
  l.base.trans (MulAction.toPerm (g : SL(2,ZMod l.B)))

def val (d : l.D) : V := Labels.decode l.bs (l.labels g d)

lemma mesh : (2:ℝ)^l.band.lo = (l.R:ℝ)⁻¹ := by simp [band, R]

lemma decode_eq (x : Sq l.B) :
    Labels.decode l.bs x = (l.R:ℝ)⁻¹ • zcast (vals x) := by
  ext i
  rw [Labels.decode_apply]
  dsimp only [bs]
  rw [Band.decode, mesh, Pi.smul_apply, zcast_apply, vals_apply,
    Int.cast_natCast, smul_eq_mul, mul_comm]

lemma encode_eq (z : Z) :
    Labels.encode l.bs ((l.R:ℝ)⁻¹ • zcast z) = res l.B z := by
  ext i
  rw [Labels.encode_apply]
  dsimp only [bs]
  rw [Pi.smul_apply, smul_eq_mul, zcast_apply, mul_comm,
    ← mesh, Band.encode_mul, res_apply]

lemma labels_eq (d : l.D) :
    l.labels g d = Labels.encode l.bs ((g : SL(2,ℝ)) • Labels.decode l.bs (l.base d)) := by
  rw [decode_eq, real_smul_comm, ← zcast_smul, encode_eq, res_smul, res_vals]
  rfl

lemma decode_split (x y : Sq l.R) :
    Labels.decode l.bs (join l.B_eq (x,y)) = tile 0 x + zcast (vals y) := by
  rw [decode_eq, vals_join, map_add, zcast_nsmul, smul_add, inv_smul_smul₀ l.R_ne,
    tile_def, add_zero]

def step (d : l.D) := floors (l.val g d)

lemma step_split (x y : Sq l.R) :
    l.step g ((l.labels g).symm (join l.B_eq (x,y))) = vals y := by
  rw [step, val, Equiv.apply_symm_apply, decode_split, floors_add_zcast,
    ← (zero_small.tile x).frac_eq, floors_frac, zero_add]

lemma vals_step (d : l.D) :
    vals (res l.R (l.step g d)) = l.step g d := by
  obtain ⟨z,rfl⟩ := (l.labels g).symm.surjective d
  obtain ⟨⟨x,y⟩,rfl⟩ := (join l.B_eq).surjective z
  rw [step_split, res_vals]

lemma step_size : shannon (l.step g) = bits (Sq l.R) := by
  rw [← shannon_relabel (l.labels g).symm, ← shannon_relabel (join l.B_eq)]
  have h : (fun z => l.step g ((l.labels g).symm (join l.B_eq z))) =
      (fun z => vals z.2) := by
    funext ⟨x,y⟩
    exact l.step_split g x y
  rw [h, shannon_snd]
  exact shannon_injective (Function.LeftInverse.injective res_vals)



/-- Transformed position on X grid. -/
def f (x : l.X) : V := (g : SL(2,ℝ)) • tile third x

/-- Transformed position on A grid. -/
def w (a : l.A) : V := (g : SL(2,ℝ)) • tile third a

def offset : V := (g : SL(2,ℝ)) • (l.m:ℝ)⁻¹ • third

lemma base_scaled (x : l.X) (a : l.A) :
    (l.P:ℝ) • (l.R:ℝ)⁻¹ • zcast (vals (l.base (x,a))) =
      tile third x - (l.m:ℝ)⁻¹ • third + zcast (vals a) := by
  rw [base, vals_join, map_add, zcast_nsmul, tile_def,
    smul_add _ _ third, add_sub_cancel_right]
  have : (l.P:ℝ) * (l.R:ℝ)⁻¹ = (l.m:ℝ)⁻¹ := by
    rw [l.RP, Nat.cast_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ l.P_ne, one_mul]
  rw [← mul_smul, this, smul_add, inv_smul_smul₀ l.m_ne]


lemma val_scaled (d : l.D) :
    ∃ c : Z,
      (l.P:ℝ) • l.val g d = l.f g d.1 - l.offset g + zcast c ∧
      res l.N c = (g : SL(2,ZMod l.N)) • d.2 := by
  have h : res l.B (vals (l.labels g d)) = res l.B (g • vals (l.base d)) := by
    rw [res_vals, res_smul, res_vals]
    rfl
  obtain ⟨z,hz⟩ := (res_real_eq ..).mp h
  refine ⟨g • vals d.2 + l.N • z,?_,?_⟩
  · have hmul : (l.P:ℝ) * ((l.R:ℝ)⁻¹ * (l.B:ℝ)) = (l.N:ℝ) := by
      rw [B_eq, N_eq, Nat.cast_mul, inv_mul_cancel_left₀ l.R_ne, Nat.cast_mul]
    rw [val, decode_eq, hz, smul_add, smul_add, zcast_smul,
      ← real_smul_comm, ← real_smul_comm, l.base_scaled d.1 d.2]
    rw [← mul_smul _ (l.B:ℝ), ← mul_smul, hmul,
      smul_add, smul_sub, map_add, zcast_smul, zcast_nsmul, f, offset, add_assoc]
  · rw [map_add, res_mul, add_zero, res_smul, res_vals]


def twist (n : l.X → Z) (x : l.X) : l.A :=
  res l.N (g⁻¹ • (floors (l.f g x) + n x))

lemma twist_action (n : l.X → Z) (x : l.X) :
    (g : SL(2,ZMod l.N)) • l.twist g n x = res l.N (floors (l.f g x) + n x) := by
  rw [twist, ← res_smul, smul_inv_smul]

def stat (n : l.X → Z) (d : l.D) : l.A := d.2 + l.twist g n d.1


variable {τ : ℍ} {k : ℕ} {L : ℝ}

def scene (hk : k = l.P^2) (hτ : Bounded τ L) : Scene k L l.X l.D where
  τ := τ
  P := l.P
  var := Prod.fst
  step := l.step g
  start x := ell τ (frac (l.f g x))
  q d := ell τ (frac (l.val g d))
  ell_bound := hτ
  pos := NeZero.pos l.P
  lower := hk.ge
  upper := by omega
  uniform := avg_fst
  start_le _ := (hτ.bound _).trans (mul_le_mul_of_nonneg_left
    ((norm_frac_le _).trans l.P_ge) hτ.pos.le)
  q_le _ := (hτ.bound _).trans (mul_le_of_le_one_right hτ.pos.le (norm_frac_le _))


variable (hk : k = l.P^2) (hτ : Bounded τ L) (n : l.X → Z)

lemma stat_scaled (d : l.D) :
    ∃ c : Z,
      (l.P:ℝ) • (zcast (l.step g d) + (l.scene g hk hτ).T n d) = zcast c - l.offset g ∧
      res l.N c = (g : SL(2,ZMod l.N)) • l.stat g n d := by
  obtain ⟨c,hc,hc'⟩ := l.val_scaled g d
  refine ⟨c + (floors (l.f g d.1) + n d.1),?_,?_⟩
  · have hT := (l.scene g hk hτ).T_mul n d
    change (l.P:ℝ) • _ = (l.P:ℝ) • (ell τ).symm (ell τ _) +
      (_ - (ell τ).symm (ell τ _)) at hT
    rw [smul_add, hT, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    dsimp only [scene]
    rw [← add_assoc, ← smul_add, step, zcast_add_frac, hc, frac_def, map_add, map_add]
    abel
  · rw [map_add, hc', stat, smul_add, twist_action]


lemma stat_eq {d d'} (h : l.stat g n d = l.stat g n d') :
    ∃ z, zcast (l.step g d) + (l.scene g hk hτ).T n d =
      zcast (l.step g d') + (l.scene g hk hτ).T n d' + (l.R:ℝ) • zcast z := by
  obtain ⟨c,hc,hc'⟩ := l.stat_scaled g hk hτ n d
  obtain ⟨c',h2,h2'⟩ := l.stat_scaled g hk hτ n d'
  rw [h, ← h2'] at hc'
  obtain ⟨z,hz⟩ := (res_real_eq ..).mp hc'
  refine ⟨z,smul_right_injective _ l.P_ne ?_⟩
  dsimp only
  rw [hc, smul_add, h2, ← mul_smul, ← Nat.cast_mul, ← N_eq, hz]
  abel


theorem good : (l.scene g hk hτ).Good n (l.stat g n) where
  size := by
    apply (shannon_le_bits _).trans
    change bits (Sq l.N) ≤ shannon (l.step g) + _
    rw [step_size]
    unfold bits
    rw [nat_card_sq, nat_card_sq]
    have hk' : (k:ℝ) ≠ 0 := by rw [hk, Nat.cast_pow]; exact pow_ne_zero _ l.P_ne
    rw [← Real.log_mul (by rw [Nat.cast_pow]; exact pow_ne_zero _ l.R_ne) hk']
    rw [l.N_eq, mul_pow, ← hk, Nat.cast_mul, mul_comm]
  label := by
    intro d d' h
    obtain ⟨z,hz⟩ := l.stat_eq g hk hτ n h
    apply frac_eq.mpr
    refine ⟨l.step g d' + l.R • z - l.step g d,?_⟩
    rw [map_sub, map_add, zcast_nsmul]
    rw [← add_sub_assoc, eq_sub_iff_add_eq, add_comm _ (zcast _), hz]
    abel
  step := by
    intro d d' h
    simp only [both_apply, Prod.mk.injEq] at h
    obtain ⟨z,hz⟩ := l.stat_eq g hk hτ n h.1
    rw [h.2, add_right_comm (zcast (l.step g d')), add_left_inj] at hz
    have : res l.R (l.step g d) = res l.R (l.step g d') :=
      (res_real_eq ..).mpr ⟨z,hz⟩
    apply_fun vals at this
    rw [vals_step, vals_step] at this
    exact this

end Layer
end BSD.Ad.Ell

end
end

/-!
## Geometry for exit comparison on a modular sheet

Base point τ in a fixed compact box and its translate γτ.
Uniform nondegeneracy estimates for elliptic coordinates,
including along the exit arena.
-/

public section
noncomputable section
namespace BSD.Ad.Ell

open Metric Info
open scoped UpperHalfPlane MatrixGroups

@[expose] def box (H : ℝ) : Set ℍ :=
  {τ | 0.85 ≤ τ.im ∧ τ.im ≤ H ∧ |τ.re| ≤ 1}



lemma box_compact (H : ℝ) : IsCompact (box H) := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  let e := Complex.equivRealProdCLM
  rw [e.toHomeomorph.isEmbedding.isCompact_iff, ← Set.image_comp]
  have eq : (⇑e.toHomeomorph ∘ UpperHalfPlane.coe) '' box H =
      (Set.Icc (-1) 1 ×ˢ Set.Icc (0.85) H) := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨τ,⟨h,h',h''⟩,he⟩
      rw [← he]
      exact ⟨abs_le.mp h'',h,h'⟩
    · rintro ⟨hx,hy,hy'⟩
      exact ⟨⟨⟨x,y⟩,lt_of_lt_of_le (by norm_num) hy⟩,⟨hy,hy',abs_le.mpr hx⟩,rfl⟩
  rw [eq]
  exact isCompact_Icc.prod isCompact_Icc

def boxL (H : ℝ) := (exists_bounded (box_compact H)).choose

lemma boxL_ge (H : ℝ) : 1 ≤ boxL H := (exists_bounded (box_compact H)).choose_spec.1

lemma boxL_pos (H : ℝ) : 0 < boxL H := zero_lt_one.trans_le (boxL_ge H)

lemma box_bound {H τ} (h : τ ∈ box H) : Bounded τ (boxL H) :=
  (exists_bounded (box_compact H)).choose_spec.2 τ h


structure Sheet (H : ℝ) where
  τ : ℍ
  γ : SL(2,ℤ)
  mem : τ ∈ box H

variable {H : ℝ}

lemma Sheet.bound (s : Sheet H) : Bounded s.τ (boxL H) := box_bound s.mem

/-- Label change from γτ back to τ. -/
@[expose] def Sheet.g (s : Sheet H) : SL(2,ℤ) := labelSL s.γ⁻¹

namespace Layer

variable (l : Layer) (g : SL(2,ℤ))

lemma f_pos (x : l.X) : 0 < dlat (l.f g x) :=
  dlat_smul_pos _ _ (dlat_tile_pos _)

lemma w_pos (a : l.A) : 0 < dlat ((2:ℝ) • l.w g a) := by
  rw [w, ← real_smul_comm]
  exact dlat_smul_pos _ _ (dlat_tile_double_pos _)

lemma f_depth :
    avg (fun x => depth (l.f g x)^2) ≤ 72 :=
  depth_move g _

lemma w_depth :
    avg (fun a => depth ((2:ℝ) • l.w g a)^2) ≤ 72 :=
  depth_move_double g _

lemma f_grid :
    ∃ (b : V) (_ : Small b) (e : l.X ≃ l.X),
      ∀ x, frac (l.f g x) = tile b (e x) := by
  obtain ⟨e,he⟩ := tile_move (n := l.m) g third
  exact ⟨_, frac_small _, e, he⟩


lemma f_deno (x : l.X) : Deno (3*l.N) (l.f g x) := by
  apply ((third_deno.tile x).move g).of_dvd
  rw [l.N_eq, l.RP]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

lemma w_deno (a : l.A) : Deno (3*l.N) (l.w g a) :=
  (third_deno.tile a).move g

@[simp] lemma f_one (x : l.X) : l.f 1 x = tile third x := by simp [f]

@[simp] lemma w_one (a : l.A) : l.w 1 a = tile third a := by simp [w]


variable (s : Sheet H) {k : ℕ}

@[expose] def run (hk : k = l.P^2) := l.scene s.g hk s.bound

/-- Variable z for each x is based at f' = frac(f); theta uses z
plus a shift, the integer part of f. Here f means transformed f. -/
@[expose] def arg (z : l.X → ℂ) (x : l.X) : ℂ :=
  ell s.τ (zcast (floors (l.f s.g x))) + z x

@[simp] lemma arg_start (hk : k = l.P^2) (x) :
    l.arg s (l.run s hk).start x = ell s.τ (l.f s.g x) := by
  unfold arg
  change _ + ell _ (frac _) = _
  rw [← map_add, zcast_add_frac]

lemma arg_near (hk : k = l.P^2) (z : l.X → ℂ) (n : l.X → Z) (x : l.X) :
    l.arg s z x = (z x - (l.run s hk).knot n x) +
      ell s.τ (zcast (floors (l.f s.g x) + n x)) := by
  rw [arg, Scene.knot, map_add, map_add]
  change _ = (_ - ell s.τ _) + _
  abel

lemma arg_dlat (z : l.X → ℂ) (x : l.X) :
    dlat ((ell s.τ).symm (l.arg s z x)) =
    dlat ((ell s.τ).symm (z x)) := by
  rw [arg, map_add, ContinuousLinearEquiv.symm_apply_apply, add_comm, dlat_add_zcast]

lemma arena_distance (hk : k = l.P^2) {z} (hz : z ∈ (l.run s hk).arena) (x : l.X) :
    Real.exp (-(10*k + depth (l.f s.g x) + boxL H)) ≤
      min (dlat ((ell s.τ).symm (l.arg s z x)))
        (infDist (z x) (lattice s.τ)) := by
  rw [arg_dlat]
  let a := dlat ((ell s.τ).symm (z x))
  let b := infDist (z x) (lattice s.τ)
  let c := depth (l.f s.g x)
  have hc : 0 ≤ c := depth_nonneg _
  have ha : a ≤ boxL H * b := by
    simpa [b] using s.bound.dlat_le ((ell s.τ).symm (z x))
  have hb : b ≤ boxL H * a := by
    simpa [b] using s.bound.lattice_le ((ell s.τ).symm (z x))
  have he : Real.exp (-(10*k + c)) ≤ max a b := by
    have hx := (Exit.mem_arena.mp hz) x
    split at hx
    · have h₀ : (ell s.τ).symm (z x) = frac (l.f s.g x) := by
        rw [hx]
        exact ContinuousLinearEquiv.symm_apply_apply ..
      apply le_max_of_le_left
      apply le_trans (b := Real.exp (-c)) (Real.exp_le_exp.mpr (by linarith))
      dsimp only [a,c]
      rw [exp_neg_depth _ (l.f_pos ..), h₀, frac_def, sub_eq_add_neg, ← map_neg,
        dlat_add_zcast]
      exact dstar_le _
    · exact le_max_of_le_right (le_trans (Real.exp_le_exp.mpr (by linarith)) hx)
  change _ ≤ min a b
  have hm : max a b ≤ boxL H * min a b := by
    rcases le_total a b with h|h
    · rwa [min_eq_left h, max_eq_right h]
    · rwa [min_eq_right h, max_eq_left h]
  rw [neg_add_rev, Real.exp_add, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  apply (he.trans hm).trans
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (boxL H)])
    (le_min (dlat_nonneg _) infDist_nonneg)


lemma arg_pos (hk : k = l.P^2) {z} (hz : z ∈ (l.run s hk).arena) (x : l.X) :
    0 < dlat ((ell s.τ).symm (l.arg s z x)) :=
  ((Real.exp_pos _).trans_le (l.arena_distance s hk hz x)).trans_le (min_le_left ..)

lemma arena_sub_knot (hk : k = l.P^2) {z} (hz : z ∈ (l.run s hk).arena)
    (n : l.X → Z) (x : l.X) :
    Real.exp (-(10*k + depth (l.f s.g x) + boxL H)) ≤
      ‖z x - (l.run s hk).knot n x‖ := by
  rw [← dist_eq_norm]
  have hm : (l.run s hk).knot n x ∈ lattice s.τ := by
    rw [lattice_eq, _root_.Set.mem_ofPred, dlat_eq_zero]
    exact ⟨n x,ContinuousLinearEquiv.symm_apply_apply ..⟩
  exact (l.arena_distance s hk hz x).trans ((min_le_right ..).trans
    (infDist_le_dist_of_mem hm))

end Layer
end BSD.Ad.Ell

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
