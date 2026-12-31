module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall

/-!
# Rendering the tests

Here is how we can shuttle the geometry of equation tests between the zoomed and real levels
without assuming any continuity. We keep margins when passing the boundary
of a tested region or cone. In one direction, since inequalities on representatives
imply inequalities after zoom, we don't even have to do that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Ultra

namespace TestRender

variable {ι : Type} [Fintype ι]

section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : ι → R)

private theorem sq_le_dot (i : ι) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
private theorem dot_pos (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (sq_pos_of_ne_zero hi).trans_le (sq_le_dot _ _)

private theorem coord_unit (h : x ⬝ᵥ x = 1) (i : ι) : |x i| ≤ 1 := by
  simpa only [abs_one] using
    sq_le_sq.mp ((sq_le_dot x i).trans (le_of_eq (h.trans (one_pow 2).symm)))

end

variable [Zoom]
  {x y : ι → K} {xs ys : Hy (ι → ℝ)}

theorem exactPrice_unit (h : x ⬝ᵥ x = 1) : ExactPrice 0 x := by
  refine ⟨price_pi_iff.mpr (fun i => Price.of_mon ?_), fun g => ?_⟩
  · simpa only [mon_zero] using coord_unit x h i
  have d : High 0 (x ⬝ᵥ x) :=
    High.sum fun i _ => by simpa only [zero_add] using (g.apply i).mul (g.apply i)
  exact ExactPrice.one.low (h ▸ d)

theorem reads_dot (hx : Reads x xs) (hy : Reads y ys) :
    Reads (x ⬝ᵥ y) ((xs : ι → ℝ) ⬝ᵥ ys) :=
  Reads.sum (g := fun [_] i => xs i * ys i) fun i _ => (hx.apply i).mul (hy.apply i)

theorem eq_unit (hx : Reads x xs) (h : Ev ((xs : ι → ℝ) ⬝ᵥ xs = 1)) :
    x ⬝ᵥ x = 1 :=
  (reads_dot hx hx).eq .one h

theorem exists_unit (h : Ev ((xs : ι → ℝ) ⬝ᵥ xs = 1)) :
    ∃ x : ι → K, Reads x xs ∧ x ⬝ᵥ x = 1 := by
  have hx : Reads (fun i => K.of (xs i)) xs := by
    refine reads_pi_iff.mpr fun i => Moderate.reads ?_
    refine (Moderate.const 1).of_bound (.of_abs_le (h.mono fun g => ?_))
    exact (coord_unit _ g i).trans (le_abs_self _)
  exact ⟨_, hx, eq_unit hx h⟩

theorem exists_raw_unit (h : x ⬝ᵥ x = 1) :
    ∃ xs : Hy (ι → ℝ), Reads x xs ∧ Ev ((xs : ι → ℝ) ⬝ᵥ xs = 1) := by
  let xs : Hy (ι → ℝ) := rep x
  have hx : Reads x xs := .rep x
  have hd := reads_dot hx hx
  rw [h] at hd
  have hs := hd.sqrt
  rw [K.sqrt_one] at hs
  have hm := (hs.inv one_ne_zero).smul hx
  rw [inv_one, one_smul] at hm
  refine ⟨_, hm, (hd.ev_pos one_pos).mono fun hg => ?_⟩
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']

variable {ξ : Fin 3 → K} {ps : Hy (Fin 3 → ℝ)}
    {z : Fin 4 → K} {zs : Hy (Fin 4 → ℝ)}

theorem length_pos (h : ξ ≠ 0) : 0 < length ξ :=
  K.sqrt_pos.mpr (dot_pos _ h)

theorem reads_length (h : Reads ξ ps) :
    Reads (length ξ) (length (ps : Fin 3 → ℝ)) := (reads_dot h h).sqrt

theorem reads_spatial (h : Reads z zs) :
    Reads (spatialPart z) (spatialPart (zs : Fin 4 → ℝ)) :=
  reads_pi_iff.mpr fun i => h.apply i.succ

theorem reads_radius (h : Reads z zs) :
    Reads (radius z) (radius (zs : Fin 4 → ℝ)) := reads_length (reads_spatial h)

theorem exists_coord {t r : Hy ℝ} (ht : Moderate t) (hr : Moderate r)
    (ht' : Ev (|zs 0| ≤ t)) (hr' : Ev (radius (zs : Fin 4 → ℝ) ≤ r)) :
    ∃ z : Fin 4 → K, Reads z zs := by
  refine ⟨fun i => K.of (zs i), reads_pi_iff.mpr fun i => Moderate.reads ?_⟩
  cases i using Fin.cases with
  | zero => exact ht.of_bound (.of_abs_le (ht'.mono fun h => h.trans (le_abs_self _)))
  | succ i =>
    refine hr.of_bound (.of_abs_le (hr'.mono fun h => le_trans ?_ (h.trans (le_abs_self _))))
    exact (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact sq_le_dot (spatialPart zs) i))

theorem reads_radial (hz : Reads z zs) (hξ : Reads ξ ps)
    (hr : radius z ≠ 0) (hp : ξ ≠ 0) :
    Reads (radial z ξ) (radial (zs : Fin 4 → ℝ) ps) :=
  (reads_dot (reads_spatial hz) hξ).div
    ((reads_radius hz).mul (reads_length hξ)) (mul_ne_zero hr (length_pos hp).ne')

theorem reads_pPhi (hz : Reads z zs) (hξ : Reads ξ ps) :
    Reads (pPhi z ξ) (pPhi (zs : Fin 4 → ℝ) ps) :=
  ((hz.apply 1).mul (hξ.apply 1)).sub ((hz.apply 2).mul (hξ.apply 0))

theorem reads_inclination (hz : Reads z zs) (hξ : Reads ξ ps)
    (hr : radius z ≠ 0) (hp : ξ ≠ 0) :
    Reads (inclination z ξ) (inclination (zs : Fin 4 → ℝ) ps) :=
  (reads_pPhi hz hξ).neg.div ((reads_radius hz).mul (reads_length hξ))
    (mul_ne_zero hr (length_pos hp).ne')

variable {X θ : K} {Xs θs : Hy ℝ}

theorem reads_rim (hX : Reads X Xs) (hθ : Reads θ θs) (hp : X ≠ 0) :
    Reads (rim X θ) (rim (Xs : ℝ) θs) := by
  exact (Reads.one.div (.ofNat 20) (show (20 : K) ≠ 0 by norm_num)).add
    (((Reads.ofNat 2).sub hθ).div hX hp)

theorem reads_collar [Request] [Design] (hX : Reads X Xs) (hp : X ≠ 0) :
    Reads (collar X) (collar (Xs : ℝ)) :=
  ((hX.pow _).inv (pow_ne_zero _ hp)).pow _

theorem reads_front [Request] [Design] (hX : Reads X Xs) (hθ : Reads θ θs) (hp : X ≠ 0) :
    Reads (front X θ) (front (Xs : ℝ) θs) :=
  (Reads.one.add (hθ.div (.ofNat 2) (show (2 : K) ≠ 0 by norm_num))).mul
    ((reads_collar hX hp).div (.ofNat 1000000) (show (1000000 : K) ≠ 0 by norm_num))

theorem rim_strictAnti (hp : 0 < X) : StrictAnti (rim X) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right (sub_lt_sub_left h _) hp) _

theorem coneWidth_strictAnti (h : Hall K) (hp : 0 < X) : StrictAnti (h.coneWidth X) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right (sub_lt_sub_left h _) hp) _

theorem front_strictMono [Request] [Design] (hp : 0 < X) : StrictMono (front X) :=
  fun _ _ h => mul_lt_mul_of_pos_right
    (add_lt_add_right (div_lt_div_of_pos_right h zero_lt_two) _) (by unfold collar; positivity)

end TestRender

open TestRender
variable [Zoom]

/-- What we'll need to transfer tests. -/
structure TestLink (h : Hall K) (a : Hy (Hall ℝ)) : Prop where
  lane : Ev (a.lane = h.lane)
  level : ModelsOn h.level a.level Set.univ
  off : ModelsOn h.off a.off Set.univ
  eta : Reads h.eta a.eta
  s : Reads h.s a.s
  ne : h.s ≠ 0

namespace TestLink

variable {h : Hall K} {a : Hy (Hall ℝ)} (L : TestLink h a)
    {ξ : Fin 3 → K} {ps : Hy (Fin 3 → ℝ)}
    {z : Fin 4 → K} {zs : Hy (Fin 4 → ℝ)}
    {X θ : K} {Xs θs : Hy ℝ}

include L

theorem R (hz : Reads z zs) : Reads (h.R z) (a.R zs) :=
  ((reads_radius hz).sub (.ofNat 3)).div L.s L.ne

theorem floor (hz : Reads z zs) : Reads (h.floor z) (a.floor zs) :=
  ((((reads_radius hz).sub (.ofNat 3)).abs.mul (.ofNat 4)).sub .one).max
    (L.off (Set.mem_univ _) hz)

theorem width (hX : Reads X Xs) (hθ : Reads θ θs) (hp : X ≠ 0) :
    Reads (h.coneWidth X θ) (a.coneWidth Xs θs) :=
  L.eta.add (((Reads.ofNat 2).sub hθ).div hX hp)

theorem signal (hz : Reads z zs) (hξ : Reads ξ ps)
    (hr : radius z ≠ 0) (hp : ξ ≠ 0) :
    Reads (h.signal z ξ) (a.signal zs ps) := by
  have c := reads_inclination hz hξ hr hp
  have b := L.R hz
  exact ((reads_radial hz hξ hr hp).abs.div L.s L.ne).max
    ((b.sub c).abs.min
      ((b.sub (Reads.one.div (.ofNat 200) (show (200 : K) ≠ 0 by norm_num))).abs.max
        (Reads.one.sub c.abs)))

variable {μ m : K} {μs : Hy ℝ}

theorem cone (hz : Reads z zs) (hξ : Reads ξ ps)
    (hr : radius z ≠ 0) (hp : ξ ≠ 0) (hμ : Reads μ μs)
    (hc : Ev (a.Cone μs zs ps)) : h.Cone μ z ξ :=
  ⟨hp, (L.signal hz hξ hr hp).le hμ (hc.mono fun h => h.2)⟩

theorem ev_cone (hz : Reads z zs) (hξ : Reads ξ ps)
    (hr : radius z ≠ 0) (hμ : Reads μ μs)
    (hc : h.Cone m z ξ) (hle : m < μ) :
    Ev (a.Cone μs zs ps) := by
  have s := (L.signal hz hξ hr hc.1).ev_lt hμ (hc.2.trans_lt hle)
  have u : Ev ((ps : Fin 3 → ℝ) ≠ 0) :=
    ev_not.mpr fun e => hc.1 (hξ.eq .zero e)
  exact (u.and s).mono fun h => ⟨h.1,h.2.le⟩

theorem exists_unit (hz : Reads z zs) (hu : ξ ⬝ᵥ ξ = 1)
    (hr : radius z ≠ 0) (hμ : Reads μ μs)
    (hc : h.Cone m z ξ) (hle : m < μ) :
    ∃ ps : Hy (Fin 3 → ℝ), Reads ξ ps ∧ Ev ((ps : Fin 3 → ℝ) ⬝ᵥ ps = 1 ∧ a.Cone μs zs ps) := by
  obtain ⟨_,r,u⟩ := exists_raw_unit hu
  exact ⟨_,r,u.and (L.ev_cone hz r hr hμ hc hle)⟩

variable [Request] [Design] {d : K}

theorem scan (hz : Reads z zs) (hX : Reads X Xs) (hθ : Reads θ θs)
    (hp : X ≠ 0) (hh : Ev (a.Scan Xs θs zs)) :
    h.Scan X θ z :=
  ⟨(reads_front hX hθ hp).le (L.level (Set.mem_univ _) hz) (hh.mono fun h => h.1),
   fun hl => (L.floor hz).le (reads_rim hX hθ hp)
    ((hh.and L.lane).mono fun h => h.1.2 (h.2.trans hl))⟩

theorem ev_scan (hz : Reads z zs) (hX : Reads X Xs) (hθ : Reads θ θs)
    (hp : 0 < X) (hs : h.Scan X d z) (hle : θ < d) :
    Ev (a.Scan Xs θs zs) := by
  have hf := (reads_front hX hθ hp.ne').ev_lt (L.level (Set.mem_univ _) hz)
    ((front_strictMono hp hle).trans_le hs.1)
  refine Ev.and (hf.mono fun h => h.le) (ev_imp.mpr fun hm => ?_)
  have hl : h.lane = .main :=
    ev_const.mp ((hm.and L.lane).mono fun h => h.2.symm.trans h.1)
  exact ((L.floor hz).ev_lt (reads_rim hX hθ hp.ne')
    ((hs.2 hl).trans_lt (rim_strictAnti hp hle))).mono fun h => h.le

end TestLink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall
