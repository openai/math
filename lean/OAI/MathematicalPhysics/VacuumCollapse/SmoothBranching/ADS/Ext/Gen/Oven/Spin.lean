module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven.Planar

/-!
# Circular polarization

A five-point seed and persistence when appending a soft leg, as in
F A3 (odd rank) and the circular polarization calculation of ADS,
`jfabric` (separating events). Instead of controlling complex
phases we observe that the real part of the soft factor is independent
of the new leg's sign and generically nonzero. The five-point seed
starts from the nonzero four-point data in `Planar`. The genericity
engine takes care of approaching soft weight zero (with nonzero weight
and maintaining conservation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven

set_option autoImplicit false

noncomputable section

open Filter Matrix
open Ext.Tree hiding vec
open SW.Rosen hiding mom
open scoped Topology Matrix

open Finset

namespace Swirl

/-! ## Passing from real kinematics to complex amplitudes -/

private abbrev cast {ι : Type} (x : ι → ℝ) (i : ι) : ℂ := x i

private theorem cast_beam (x : V2 ℝ) (b : ℝ) :
    cast (beam x b) = beam (cast x) b := by
  rw [beam_coords, beam_coords]
  funext i
  fin_cases i <;> simp [cast]

private theorem cast_dot (k l : V ℝ) :
    Complex.ofReal (dot (η ℝ) k l) = dot (η ℂ) (cast k) (cast l) := by
  rw [flat_dot, flat_dot]; simp [cast]

private theorem cast_pol (x : V2 ℝ) (j) :
    (pol 1 1 x j).map Complex.ofReal = pol 1 1 (cast x) j := by
  have coe (i a) : ((co 1 1 x i a : ℝ) : ℂ) = co 1 1 (cast x) i a := by
    rw [flat_co, flat_co]
    fin_cases a <;> simp [cast, vec, Pi.single_apply, apply_ite Complex.ofReal]
  unfold pol SW.pols
  split
  · ext a b; simp [vecMulVec_apply, coe]
  · ext a b; simp [EE.sym, coe]

private theorem cast_eta : (η ℝ).map Complex.ofReal = η ℂ := by
  have cv (a : ℝ) (x : V2 ℝ) (b : ℝ) : cast (vec a x b) = vec (a : ℂ) (cast x) b := by
    funext i; fin_cases i <;> rfl
  have cz : cast (0 : V2 ℝ) = 0 := by funext i; exact Complex.ofReal_zero
  have co (i) : cast ((1 : M2 ℝ) i) = (1 : M2 ℂ) i :=
    funext fun j => Matrix.ext_iff.mpr
      (Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one) i j
  ext i j
  change cast (![vec 0 0 (-1), vec 0 ((1 : M2 ℝ) 0) 0,
    vec 0 ((1 : M2 ℝ) 1) 0, vec (-1) 0 0] i) j = _
  fin_cases i <;> simp [η, metric] <;> rw [cv] <;> simp [cz, co]

private theorem symmetric (x : V2 ℝ) (s : ℝ) : (circle x s).IsSymm := by
  rw [circle]
  simp only [cast_pol]
  exact ((pol_symm ..).add ((pol_symm ..).smul _)).smul _

private theorem tt [SW.Theory] (x : V2 ℝ) {b : ℝ} (hb : b ≠ 0) (s) :
    SW.TT (η ℂ) (beam (cast x) b) (gauge (b : ℂ)⁻¹) (circle x s) := by
  have pol := (frame_pol (cast x) (Complex.ofReal_ne_zero.mpr hb)).tt
  simp only [circle, cast_pol]
  exact ((pol 0).add ((pol 1).smul _)).smul _

variable {σ : Type}

private abbrev Seats (σ : Type) := (σ → V2 ℝ) × (σ → ℝ)

private abbrev ray (z : Seats σ) := p z.1 z.2
private abbrev rayC (z : Seats σ) (i) := cast (ray z i)
private abbrev polC (s : σ → ℝ) (z : Seats σ) (i) := circle (z.1 i) (s i)

variable {L : Finset σ} {z : Seats σ}

private theorem momentum (z : Seats σ) (L) :
    mom (rayC z) L = cast (mom (ray z) L) := by
  funext a
  simp [mom, rayC, cast]

private theorem gap (z : Seats σ) (L) :
    Tree.sq (η ℂ) (mom (rayC z) L) ≠ 0 ↔ Tree.sq (η ℝ) (mom (ray z) L) ≠ 0 := by
  rw [Tree.sq, momentum, ← cast_dot, Complex.ofReal_ne_zero]
  rfl

private theorem hard (hr : Regular L z.1 z.2) :
    Hard (η ℂ) (rayC z) L (channel L) :=
  fun I hi hc hn => (gap z I).mpr (hr.hard I hi hc hn)

private theorem through {L : Finset σ} (hc : mom (ray z) L = 0) :
    mom (rayC z) L = 0 := by
  rw [momentum, hc]; funext a; exact Complex.ofReal_zero

private theorem shellC [SW.Theory] (hr : Regular L z.1 z.2) (hn : 4 ≤ L.card) (s) :
    Shell (η ℂ) (rayC z) (polC s z) L := by
  refine ⟨⟨flat _, fun _ _ => symmetric .., ?_⟩, through hr.conserve, hard hr⟩
  intro i hi
  have hw := weight_ne hr hn i hi
  rw [rayC, ray, p_apply, cast_beam]
  exact symbol_tt (Complex.ofReal_ne_zero.mpr hw) (tt _ hw _)

private theorem polar [SW.Theory] {i} (hw : z.2 i ≠ 0) (s) :
    Polar (η ℂ) (rayC z i) (polC s z i) := by
  rw [rayC, ray, p_apply, cast_beam]
  exact polar_tt (tt _ hw _)

private theorem pair_circles (x : V2 ℝ) :
    circle x 1 + circle x (-1) = (pol 1 1 x 0).map Complex.ofReal := by
  simp only [circle, Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_mul, neg_smul]
  rw [← smul_add, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

private def Signed (s : σ → ℝ) : Prop := ∀ i, s i = 1 ∨ s i = -1

private theorem signed_test [Tree.Theory] [Fintype σ]
    (test : row 1 1 1 z.1 z.2 L 0 ≠ 0) :
    ∃ s, Signed s ∧ circular z.1 z.2 L s ≠ 0 := by
  classical
  by_contra! h
  apply Complex.ofReal_ne_zero.mpr test
  let f a := amp (η ℂ) (rayC z) a L
  let H := basis 1 1 z.1 0
  let m : Tree.Map Complex.ofRealHom L (η ℝ) (η ℂ) (ray z) (rayC z) :=
    ⟨cast_eta, fun _ _ => rfl⟩
  have hf : Multi ℂ L f := (treeFacts ..).multi_amp
  let bit (a : Fin 2) : ℝ := if a = 0 then 1 else -1
  let c (i : σ) (a : Fin 2) : ℂ := if i ∈ L ∨ a = 0 then 1 else 0
  calc
    _ = f (fun i => (H i).map Complex.ofReal) :=
      m.amp (h := H) (fun _ _ => rfl)
    _ = f (fun i => ∑ a, c i a • circle (z.1 i) (bit a)) := by
      apply hf.congr
      intro i hi
      simp [H, basis, Fin.sum_univ_two, c, hi, bit, pair_circles]
    _ = 0 := by
      have hc : ∀ i, i ∉ L → ∑ a, c i a = 1 := by intro i hi; simp [c, hi]
      rw [expand hf (fun i a => circle (z.1 i) (bit a)) c hc]
      refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ (h (fun i => bit (r i)) ?_)
      intro i; simp only [bit]; split
      · left; rfl
      · right; rfl

/-! ## Regularity -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private structure Ink (x : X) (g : X → Seats σ) : Prop where
  vel (i j) : Reg x (fun y => (g y).1 i j)
  weight (i) : Reg x (fun y => (g y).2 i)

namespace Ink
variable {x : X} {g : X → Seats σ} (h : Ink x g)
include h

private theorem motion (i a) : Reg x (fun y => ray (g y) i a) :=
  Reg.reg_beam (h.vel i) (h.weight i) a

private theorem shade (L) : Reg x (fun y => Tree.sq (η ℝ) (mom (ray (g y)) L)) :=
  Reg.reg_sq (Reg.reg_mom h.motion L)

private theorem field (s) (i a b) : Reg x (fun y => polC s (g y) i a b) := by
  have r := Reg.reg_pol (h.vel i)
  exact (Reg.const (2⁻¹ : ℂ)).mul ((r 0 a b).ofReal.add
    ((Reg.const (s i * Complex.I)).mul (r 1 a b).ofReal))

private theorem circle_reg [Finite σ] [Tree.Theory]
    (hr : Regular L (g x).1 (g x).2) (s) :
    Reg x (fun y => circular (g y).1 (g y).2 L s) :=
  Reg.reg_amp (q := fun y => rayC (g y)) (fun i a => (h.motion i a).ofReal)
    (h := fun y => polC s (g y)) (h.field s) (hard hr)

end Ink
end

section
variable [Fintype σ]

private theorem raw (z : Seats σ) : Ink z (fun y => y) where
  vel i j := Reg.clm ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (σ → V2 ℝ) (σ → ℝ))))
  weight i := Reg.clm ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (σ → V2 ℝ) (σ → ℝ)))

private theorem persistent [Tree.Theory] (hr : Regular L z.1 z.2)
    {s} (test : circular z.1 z.2 L s ≠ 0) :
    ∀ᶠ y in 𝓝 z, mom (ray y) L = 0 →
      Regular L y.1 y.2 ∧ circular y.1 y.2 L s ≠ 0 := by
  have h : ∀ᶠ y in 𝓝 z, Hard (η ℝ) (ray y) L (channel L) := by
    simp only [Hard, eventually_all]
    exact fun I hi hc hn =>
      ((raw z).shade I).continuous.eventually_ne (hr.hard I hi hc hn)
  filter_upwards [h, ((raw z).circle_reg hr s).continuous.eventually_ne test] with y g t
  exact fun hc => ⟨⟨hc, g⟩, t⟩

end

/-! ## Soft factor

The real part of each summand contains a directional cosine doubled
in angle: approach the hard direction from two transverse sides. -/

private def wide (x y : V2 ℝ) := (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2
private def tilt (x y : V2 ℝ) := (y 0 - x 0) ^ 2 - (y 1 - x 1) ^ 2

private def term (x y : V2 ℝ) (b : ℝ) : ℝ := -(b / 2) * (tilt x y / wide x y)

private abbrev unit (x : V2 ℝ) := cast (beam x 1)

private theorem denom (x y : V2 ℝ) (b : ℝ) :
    2 * dot (η ℂ) (unit x) (cast (beam y b)) = Complex.ofReal (-(b * wide x y)) := by
  rw [unit, ← cast_dot, beam_dot, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  congr 1
  unfold wide
  ring

private theorem cast_mv (A : M ℝ) (v : V ℝ) :
    A.map Complex.ofReal *ᵥ cast v = cast (A *ᵥ v) :=
  (funext (Complex.ofRealHom.map_mulVec A v)).symm

private theorem plus (v : V ℝ) (x : V2 ℝ) (s : ℝ) :
    (cast v ⬝ᵥ (circle x s *ᵥ cast v)).re = (v ⬝ᵥ (pol 1 1 x 0 *ᵥ v)) / 2 := by
  have c (w : V ℝ) : cast v ⬝ᵥ cast w = Complex.ofReal (v ⬝ᵥ w) :=
    (Complex.ofRealHom.map_dotProduct ..).symm
  simp only [circle, smul_mulVec, add_mulVec, cast_mv, dotProduct_smul, dotProduct_add,
    c, smul_eq_mul]
  rw [← div_eq_inv_mul, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]
  simp

private theorem co_beam (x y : V2 ℝ) (b : ℝ) (i) :
    (η ℝ *ᵥ beam y b) ⬝ᵥ co 1 1 x i = b * (y i - x i) := by
  rw [beam_vec, mulVec_smul, flat_vec, flat_co, smul_dotProduct, vec_dot,
    dotProduct_single]
  simp [sub_eq_add_neg]

private theorem measure (x y : V2 ℝ) (b : ℝ) :
    let v := η ℝ *ᵥ beam y b
    v ⬝ᵥ (pol 1 1 x 0 *ᵥ v) = b ^ 2 * tilt x y := by
  have e (u v : V ℝ) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (v ⬝ᵥ u) ^ 2 := by
    rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, dotProduct_comm u v,
      smul_eq_mul, pow_two]
  dsimp only
  rw [pol, SW.pols, ite_eq_left rfl, sub_mulVec, dotProduct_sub,
    e, e, co_beam, co_beam, mul_pow, mul_pow, ← mul_sub]
  rfl

private theorem one_term (x y : V2 ℝ) (s) {b : ℝ} (hb : b ≠ 0) :
    let r := (η ℂ)⁻¹ *ᵥ cast (beam y b)
    ((r ⬝ᵥ (circle x s *ᵥ r)) / (2 * dot (η ℂ) (unit x) (cast (beam y b)))).re =
      term x y b := by
  have e : (η ℂ)⁻¹ *ᵥ cast (beam y b) = cast (η ℝ *ᵥ beam y b) := by
    rw [eta_inv, ← cast_eta, cast_mv]
  dsimp only
  rw [denom, Complex.div_ofReal_re, e, plus, measure]
  rw [div_neg, pow_two, mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hb, term]
  ring

private def Noise (z : Seats σ) (L : Finset σ) (x : V2 ℝ) : Prop :=
  (∀ i ∈ L, x ≠ z.1 i) ∧ ∑ i ∈ L, term x (z.1 i) (z.2 i) ≠ 0

private theorem wide_ne {x y : V2 ℝ} (h : x ≠ y) : wide x y ≠ 0 := by
  intro e
  rw [wide, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at e
  apply h
  funext i; symm; apply sub_eq_zero.mp
  fin_cases i
  · exact sq_eq_zero_iff.mp e.1
  · exact sq_eq_zero_iff.mp e.2

namespace Noise
variable {x : V2 ℝ}

private theorem dot (h : Noise z L x) (hw : ∀ i ∈ L, z.2 i ≠ 0) (i) (hi : i ∈ L) :
    Tree.dot (η ℂ) (unit x) (rayC z i) ≠ 0 :=
  right_ne_zero_of_mul <| (denom x _ _).trans_ne <|
    Complex.ofReal_ne_zero.mpr <| neg_ne_zero.mpr <|
      mul_ne_zero (hw i hi) (wide_ne (h.1 i hi))

private theorem factor (h : Noise z L x) (hw : ∀ i ∈ L, z.2 i ≠ 0) (s) :
    softFactor (η ℂ) (rayC z) L (unit x) (circle x s) ≠ 0 := by
  intro e
  have e' := congrArg Complex.re e
  rw [softFactor, Complex.re_sum, Complex.zero_re] at e'
  refine h.2 ((sum_congr rfl ?_).trans e')
  intro i hi
  exact (one_term x _ s (hw i hi)).symm

private theorem reg {y} (h : x ≠ y) (b) : Reg x (fun w => term w y b) := by
  have s (i) : Reg x (fun w => (y i - w i) ^ 2) :=
    ((Reg.const _).sub
      (Reg.clm (ContinuousLinearMap.proj i : V2 ℝ →L[ℝ] ℝ))).pow_two
  exact (Reg.const _).mul (((s 0).sub (s 1)).div ((s 0).add (s 1)) (wide_ne h))

private theorem axis (y : V2 ℝ) (b : ℝ) (i : Fin 2) :
    ∃ᶠ x in 𝓝 y, x ≠ y ∧ term x y b = if i = 0 then -(b / 2) else b / 2 := by
  let p (t : ℝ) := y - t • (Pi.single i 1 : V2 ℝ)
  have lim : Tendsto p (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
    have t : Tendsto (fun t => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, sub_zero] using
      (tendsto_const_nhds (x := y)).sub (t.smul_const (Pi.single i 1 : V2 ℝ))
  refine lim.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  constructor
  · intro e
    have := congrFun e i
    simp [p, ht] at this
  · fin_cases i <;> simp [term, tilt, wide, p, ht]

private theorem exists_noise (hr : Regular L z.1 z.2) (hn : 4 ≤ L.card) :
    ∃ x, Noise z L x := by
  classical
  obtain ⟨j, hj⟩ := card_pos.mp ((by decide : 0 < 4).trans_le hn)
  let f x := ∑ i ∈ L.erase j, term x (z.1 i) (z.2 i)
  have rest (i) (hi : i ∈ L.erase j) : z.1 j ≠ z.1 i :=
    (distinct hr hn).ne hj (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
  have cont : ContinuousAt f (z.1 j) :=
    (Reg.sum fun i hi => reg (rest i hi) _).continuous
  have sep : ∀ᶠ x in 𝓝 (z.1 j), ∀ i ∈ L.erase j, x ≠ z.1 i :=
    (eventually_all_finset _).mpr fun i hi => eventually_ne_nhds (rest i hi)
  let c (i : Fin 2) := if i = 0 then -(z.2 j / 2) else z.2 j / 2
  obtain ⟨i, hi⟩ : ∃ i, c i + f (z.1 j) ≠ 0 := by
    by_contra! h
    have h0 : -(z.2 j / 2) + f (z.1 j) = 0 := h 0
    have h1 : z.2 j / 2 + f (z.1 j) = 0 := h 1
    apply weight_ne hr hn j hj
    linear_combination h1 - h0
  have e : ∀ᶠ x in 𝓝 (z.1 j), c i + f x ≠ 0 := (cont.const_add _).eventually_ne hi
  obtain ⟨x, ⟨ne, hx⟩, se, ok⟩ :=
    ((axis (z.1 j) (z.2 j) i).and_eventually (sep.and e)).exists
  refine ⟨x, ?_, ?_⟩
  · intro k hk
    by_cases h : k = j
    · exact h.symm ▸ ne
    · exact se k (mem_erase.mpr ⟨h, hk⟩)
  · rw [← add_sum_erase _ _ hj, hx]
    exact ok

private theorem generic (hr : Regular L z.1 z.2) (hn : 4 ≤ L.card) :
    ∀ᶠ x in general (V2 ℝ), Noise z L x := by
  obtain ⟨x, sep, test⟩ := exists_noise hr hn
  refine Eventually.and ((eventually_all_finset _).mpr ?_)
    ((Reg.sum fun i hi => reg (sep i hi) _).witness test)
  intro i _
  change Dense (interior {z.1 i}ᶜ)
  rw [isOpen_compl_singleton.interior_eq]
  exact dense_compl_singleton _

end Noise

/-! ## Appending a leg -/

variable [DecidableEq σ] {j : σ}

private theorem more (hj : j ∉ L) (hc : mom (ray z) (insert j L) = 0)
    (g : Hard (η ℂ) (rayC z) L {I | I ⊂ L}) : Regular (insert j L) z.1 z.2 := by
  have size := card_insert_of_notMem hj
  have old (S) (hs : S ⊆ insert j L) (hne : j ∉ S)
      (h2 : 2 ≤ S.card) (hl : S.card < L.card) :
      Tree.sq (η ℝ) (mom (ray z) S) ≠ 0 := by
    have sub : S ⊆ L := fun i hi =>
      (mem_insert.mp (hs hi)).resolve_left (ne_of_mem_of_not_mem hi hne)
    have strict : S ⊂ L := ⟨sub, fun e => hl.not_ge (card_le_card e)⟩
    exact (gap z S).mp (g S sub strict h2)
  refine ⟨hc, ?_⟩
  intro S hs ha h2
  have := ha.2
  by_cases h : j ∈ S
  · have := card_sdiff_of_subset hs
    exact (sq_compl hc hs _).symm.trans_ne
      (old _ sdiff_subset (fun e => (mem_sdiff.mp e).2 h) (by omega) (by omega))
  · exact old S hs h h2 (by omega)

private theorem balanceC (hj : j ∉ L) (hc : mom (ray z) (insert j L) = 0) :
    mom (rayC z) L + (z.2 j : ℂ) • unit (z.1 j) = 0 := by
  have h := through hc
  rw [mom_insert hj, rayC, ray, p_apply, cast_beam] at h
  rw [unit, cast_beam, Complex.ofReal_one, beam_one, add_comm]
  exact h

variable [Fintype σ] {s : σ → ℝ}

private structure Hit (L : Finset σ) (s : σ → ℝ) (z : Seats σ) : Prop where
  reg : Regular L z.1 z.2
  test : circular z.1 z.2 L s ≠ 0

section
variable [SW.Theory] [Tree.Theory] [Tree.Cuts]

/-- At zero new weight, assume a hit on L and a nontrivial noise from the
new velocity. It suffices to open up that weight and maintain conservation. -/
private theorem unmute (hn : 4 ≤ L.card) (hj : j ∉ L)
    (h : Hit L s z) (zero : z.2 j = 0) (ns : Noise z L (z.1 j)) :
    ∀ᶠ y in 𝓝 z, mom (ray y) (insert j L) = 0 → y.2 j ≠ 0 → Hit (insert j L) s y := by
  let l := 𝓝[{y | mom (ray y) (insert j L) = 0 ∧ y.2 j ≠ 0}] z
  have ev : ∀ᶠ y in l, mom (ray y) (insert j L) = 0 ∧ y.2 j ≠ 0 := self_mem_nhdsWithin
  -- Continuous ingredients in this limit
  have cont {X : Type} [TopologicalSpace X] {f : Seats σ → X} (hc : ContinuousAt f z) :
      Tendsto f l (𝓝 (f z)) := hc.continuousWithinAt
  have p : Tendsto rayC l (𝓝 (rayC z)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      cont ((raw z).motion i a).ofReal.continuous
  have W : Tendsto (polC s) l (𝓝 (polC s z)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      tendsto_pi_nhds.mpr fun b => cont ((raw z).field s i a b).continuous
  have q : Tendsto (fun y => unit (y.1 j)) l (𝓝 (unit (z.1 j))) :=
    tendsto_pi_nhds.mpr fun a =>
      cont (Reg.reg_beam ((raw z).vel j) (Reg.const 1) a).ofReal.continuous
  have t : Tendsto (fun y => (y.2 j : ℂ)) l (𝓝 0) := by
    have g := cont ((raw z).weight j).ofReal.continuous
    rwa [zero, Complex.ofReal_zero] at g
  -- Varying inputs as the soft weight goes to zero
  have hw := weight_ne h.reg hn
  have polarizations : ∀ᶠ y in l, ∀ i ∈ L, Polar (η ℂ) (rayC y i) (polC s y i) := by
    rw [eventually_all_finset]
    intro i hi
    exact ((cont ((raw z).weight i).continuous).eventually_ne (hw i hi)).mono
      (fun y ne => polar (z := y) ne _)
  obtain ⟨hard, law⟩ := Tree.Cuts.soft hn hj p W (shellC h.reg hn s)
    (fun i hi => polar (hw i hi) _) q (ns.dot hw) t
    ((ev.and polarizations).mono fun _ ha =>
      ⟨Complex.ofReal_ne_zero.mpr ha.1.2, balanceC hj ha.1.1, ha.2⟩)
    (v := fun _ => 0) (v₀ := 0) (fun _ _ _ => tendsto_const_nhds)
    (tendsto_pi_nhds.mp W j) (symmetric ..) (Eventually.of_forall fun _ => symmetric ..)
  -- The soft law gives nonzero tests on the current.
  -- These are exactly the new amplitudes by the missing-leg identity.
  suffices hit : ∀ᶠ y in l, Hit (insert j L) s y from
    (eventually_nhdsWithin_iff.mp hit).mono fun _ e m n => e ⟨m, n⟩
  have new := law.eventually_ne (mul_ne_zero h.test (ns.factor hw (s j)))
  filter_upwards [hard, ev, new] with y g e test
  have hr := more hj e.1 g
  have h4 : 4 ≤ (insert j L).card := by rw [card_insert_of_notMem hj]; omega
  have eq := ((shellC hr h4 s).shellFacts (by omega)).tip (mem_insert_self j L) 0
  rw [erase_insert hj, pair_comm] at eq
  exact ⟨hr, eq.symm.trans_ne (right_ne_zero_of_mul test)⟩

end

private def out (z : Seats σ) (j : σ) (x : V2 ℝ) : Seats σ :=
  (Function.update z.1 j x, Function.update z.2 j 0)

private theorem renew [Tree.Theory] (hj : j ∉ L) (h : Hit L s z)
    {x} (ns : Noise z L x) :
    let y := out z j x
    Hit L s y ∧ y.2 j = 0 ∧ Noise y L (y.1 j) := by
  intro y
  have v (i) (hi : i ∈ L) : y.1 i = z.1 i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
  have w (i) (hi : i ∈ L) : y.2 i = z.2 i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
  have p (i) (hi : i ∈ L) : ray y i = ray z i := by
    rw [ray, ray, p_apply, p_apply, v i hi, w i hi]
  have share (I) (hi : I ⊆ L) : mom (ray y) I = mom (ray z) I :=
    sum_congr rfl fun i e => p i (hi e)
  have m : Tree.Map (RingHom.id ℂ) L (η ℂ) (η ℂ) (rayC y) (rayC z) :=
    ⟨rfl, fun i hi => congrArg cast (p i hi)⟩
  refine ⟨⟨⟨(share L Subset.rfl).trans h.reg.conserve, ?_⟩, ?_⟩, Function.update_self .., ?_⟩
  · intro I hi hc hn
    change Tree.sq _ (mom (ray y) _) ≠ 0
    rw [share I hi]
    exact h.reg.hard I hi hc hn
  · have e := m.amp (h := polC s y) (h' := polC s z) (by
      intro i hi
      rw [polC, polC, v i hi]
      rfl)
    rw [RingHom.id_apply] at e
    change amp (η ℂ) (rayC y) (polC s y) L ≠ 0
    rw [e]
    exact h.test
  · rw [show y.1 j = x from Function.update_self ..]
    refine ⟨?_, (sum_congr rfl ?_).trans_ne ns.2⟩
    · intro i hi
      rw [v i hi]; exact ns.1 i hi
    · intro i hi
      rw [v i hi, w i hi]

private theorem append [Tree.Theory] [SW.Theory] [Tree.Cuts]
    (hn : 4 ≤ L.card) (hj : j ∉ L) (h : Hit L s z) {x} (ns : Noise z L x) :
    ∀ᶠ y in 𝓝 (out z j x), mom (ray y) (insert j L) = 0 →
      y.2 j ≠ 0 → Hit (insert j L) s y :=
  let r := renew hj h ns
  unmute hn hj r.1 r.2.1 r.2.2

/-! ## Rank-four chart -/

private def panel (L : Finset σ) : Chart (σ → V2 ℝ) (Fin 4) σ where
  rows t := of fun a i => if i ∈ L then beam (t i) 1 a else 0
  reg := by
    intro z a i
    by_cases h : i ∈ L
    · simp only [of_apply, ite_eq_left h]
      exact Reg.reg_beam ((raw z).vel i) (Reg.const _) a
    · simp only [of_apply, ite_eq_right h]; exact Reg.const _

private theorem eval (L : Finset σ) (t w) : (panel L).rows t *ᵥ w = mom (p t w) L := by
  funext a
  simp only [mulVec, dotProduct, panel, of_apply, ite_mul, zero_mul,
    sum_ite_mem, univ_inter, mom, Finset.sum_apply, p_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  exact congrFun (beam_one ..) a

private theorem rank_iff : Rank ((panel L).rows z.1) ↔ Full L z.1 := by
  rw [Rank, show ((panel L).rows z.1).mulVec = _ from funext (eval L z.1)]
  rfl

private abbrev Valid (L : Finset σ) (z : Seats σ) := (panel L).Valid z.1 z.2

private theorem valid_iff : Valid L z ↔ Full L z.1 ∧ mom (ray z) L = 0 := by
  rw [← rank_iff, ray, ← eval]
  exact ⟨fun h => ⟨h.rank, h.balance⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem paint (v : Valid L z) : Ink z (panel L).proj :=
  ⟨(raw z).vel, (panel L).regProj v.rank⟩

private theorem generic_hit [Tree.Theory] (v : Valid L z) (h : Hit L s z) :
    ∀ᶠ y in (panel L).generic, Full L y.1 ∧ Hit L s y := by
  have test := v.witness (fun t w => circular t w L s) h.test
    ((paint v).circle_reg (by rw [v.fix]; exact h.reg) s)
  have hard : ∀ᶠ y in (panel L).generic, Hard (η ℝ) (ray y) L (channel L) := by
    simp only [Hard, eventually_all]
    intro I hi hc hn
    exact v.witness (fun t w => Tree.sq (η ℝ) (mom (p t w) I))
      (h.reg.hard I hi hc hn) ((paint v).shade I)
  filter_upwards [Chart.valid v.rank, hard, test] with y a b c
  obtain ⟨full, hc⟩ := valid_iff.mp a
  exact ⟨full, ⟨hc, b⟩, c⟩

/-- Four planar legs, and a fifth leg off-plane, of weight zero. -/
private theorem basepoint {u w : σ → ℝ} (hj : j ∉ L)
    (hn : 4 ≤ L.card) (hr : Regular L (line u) w)
    {x : V2 ℝ} (hx : x 1 ≠ 0) : Valid (insert j L) (out (line u, w) j x) := by
  let t := Function.update (line u) j x
  have step (g : σ → ℝ) (b : ℝ) :
      mom (p t (Function.update g j b)) (insert j L) =
        beam x b + mom (P u g) L := by
    rw [mom_insert hj, p_apply]
    simp only [t, Function.update_self]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
      simp only [p_apply, Function.update_of_ne (ne_of_mem_of_not_mem hi hj)])
  refine valid_iff.mpr ⟨?_, ?_⟩
  · have rank : 3 ≤ (L.image u).card := by
      rw [card_image_iff.mpr (plane_distinct hr hn)]
      omega
    change Full (insert j L) t
    intro m
    let b := m 2 / x 1
    have e : (m - beam x b) 2 = 0 := by simp [beam_coords, b, hx]
    obtain ⟨g, hg⟩ := realize rank e
    exact ⟨_, (step g b).trans (by rw [hg, add_sub_cancel])⟩
  · refine (step w 0).trans ?_
    rw [beam_vec, zero_smul, zero_add]
    exact hr.conserve

variable [Tree.Theory] [SW.Theory] [Tree.Cuts]

/-- Every weight is generically nonzero. For the fifth weight, just build
another basepoint in which a different weight is zero. -/
private theorem opens (hn : L.card = 5) (hj : j ∈ L) :
    ∀ᶠ z in (panel L).generic, z.2 j ≠ 0 := by
  have four (i) (hi : i ∈ L) : (L.erase i).card = 4 := by
    rw [card_erase_of_mem hi, hn]
  obtain ⟨i, hi⟩ := card_pos.mp
    (show 0 < (L.erase j).card by rw [four j hj]; decide)
  obtain ⟨e, hi⟩ := mem_erase.mp hi
  obtain ⟨u, w, hr, -⟩ := light (L.erase i) (by rw [four i hi]; decide) (four i hi).ge 0
  let x : V2 ℝ := fun _ => 1
  have v := basepoint (notMem_erase _ _) (four i hi).ge hr (x := x) one_ne_zero
  rw [insert_erase hi] at v
  refine v.witness (fun _ w => w j) ?_ ((paint v).weight j)
  rw [out]
  exact (Function.update_of_ne e.symm _ _).trans_ne
    (weight_ne hr (four i hi).ge j (mem_erase.mpr ⟨e.symm, hj⟩))

private theorem hit5 (hn : L.card = 5) :
    ∃ z s, Valid L z ∧ Signed s ∧ Hit L s z := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < L.card by omega)
  have h4 : (L.erase j).card = 4 := by rw [card_erase_of_mem hj, hn]
  -- Nonzero four-point data, then some choice of four signs.
  obtain ⟨u, w, hr, test⟩ := light _ (by rw [h4]; decide) h4.ge 0
  let z : Seats σ := (line u, w)
  obtain ⟨s, hs, amp⟩ := signed_test (z := z) test
  have hit : Hit (L.erase j) s z := ⟨hr, amp⟩
  -- Take a new direction off-plane.
  have off : ∀ᶠ x in general (V2 ℝ), x 1 ≠ 0 :=
    (Reg.clm (x := fun _ => 1)
      (ContinuousLinearMap.proj 1 : V2 ℝ →L[ℝ] ℝ)).witness one_ne_zero
  obtain ⟨x, hx, ns⟩ :=
    (general_dense (off.and (Noise.generic hit.reg h4.ge))).nonempty
  have v := basepoint (notMem_erase _ _) h4.ge hr hx
  have ev := append h4.ge (notMem_erase _ _) hit ns
  rw [insert_erase hj] at v ev
  obtain ⟨y, ⟨vy, ne⟩, g⟩ :=
    ((v.near ((Chart.valid v.rank).and (opens hn hj))).and_eventually ev).exists
  exact ⟨y, s, vy, hs, g (valid_iff.mp vy).2 ne⟩

end Swirl

open Swirl

public theorem spin [Tree.Theory] [SW.Theory] [Tree.Cuts] : Spin where
  five := by
    intro σ _ L hn t w hf hc
    classical
    let := Fintype.ofFinite σ
    have v : Valid L (t, w) := valid_iff.mpr ⟨hf, hc⟩
    obtain ⟨z, s, vz, hs, hit⟩ := hit5 hn
    exact (v.near (generic_hit vz hit)).mono fun _ g =>
      ⟨g.1, g.2.reg, s, hs, g.2.test⟩
  soft := by
    intro σ _ _ L hn j hj t w hr
    let := Fintype.ofFinite σ
    refine ⟨interior {x | Noise (t, w) L x}, isOpen_interior, Noise.generic (z := (t, w)) hr hn, ?_⟩
    intro x hx s _ amp
    have ns := interior_subset hx
    filter_upwards [Swirl.append hn hj (z := (t, w)) (x := x) (s := s) ⟨hr, amp⟩ ns] with y g
    intro hc ne
    exact ⟨(g hc ne).reg, (g hc ne).test⟩
  persistent := by
    intro σ _ L t w hr s amp
    let := Fintype.ofFinite σ
    exact Swirl.persistent (z := (t, w)) hr amp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Gen.Oven.spin

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Oven
