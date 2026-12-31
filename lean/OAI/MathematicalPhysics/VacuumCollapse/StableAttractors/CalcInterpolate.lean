module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartition -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Taylor bounds and renewal of symbols

* Elementary Taylor estimate along lines (`taylor_norm`, via
  differentiation and telescoping). In gauges we get symbol
  Taylor estimates in terms of just a `TopBound`.
* Interpolation on `Rich` sets: enough inward rays at the scale of
  the box to span axes. Recover full `Sym` bounds from value and
  top derivative bounds by univariate interpolation along these
  rays to get the first derivatives, then iteration.
* Infinite-order interpolation in the subpower gauge: renew a
  symbol estimate using a better value bound. This also helps
  control reserve (lower costs on certain derivatives).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology Set
open scoped FastAdditive

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor polynomial with terms of degree strictly less than `n`. -/
def radPoly (n : ℕ) (f : E → F) (x v : E) : F :=
  ∑ j ∈ Finset.range n, (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x (fun _ => v)

section Taylor
open Extensions

variable {n : ℕ} {f : E → F} {x v : E}

-- begin internal

private def factor (j : ℕ) (t : ℝ) := (j.factorial : ℝ)⁻¹ * (1-t)^j

private theorem factor_succ_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (factor (j+1)) (-factor j t) t := by
  unfold factor
  convert! (((hasDerivAt_id' t).const_sub 1).pow (j+1)).const_mul ((j+1).factorial : ℝ)⁻¹ using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev,
    add_tsub_cancel_right, mul_neg, mul_one, neg_inj]
  field_simp

private theorem telescope {a : ℕ → ℝ → F} {m : ℕ} {t : ℝ}
    (ha : ∀ j ≤ m, HasDerivAt (a j) (a (j+1) t) t) :
    HasDerivAt (fun t => ∑ j ∈ Finset.range (m+1), factor j t • a j t)
      (factor m t • a (m+1) t) t := by
  induction m with
  | zero => simpa [factor] using ha 0 le_rfl
  | succ m ih =>
    simp_rw [Finset.sum_range_succ _ (m+1)]
    have hd := (ih fun j hj => ha j (Nat.le_succ_of_le hj)).add
      ((factor_succ_deriv m t).smul (ha _ le_rfl))
    simpa using! hd

private theorem term_deriv {t : ℝ}
    (hf : CAt n f (x+t • v)) (j : ℕ) (hj : j < n) :
    HasDerivAt (fun s => iteratedFDeriv ℝ j f (x+s • v) (fun _ => v))
      (iteratedFDeriv ℝ (j+1) f (x+t • v) (fun _ => v)) t := by
  have hd := hf.differentiableAt_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  rw [hd.iteratedFDeriv_succ_apply_left']
  exact (hd.continuousMultilinear_apply_const _).along_path (hasDerivAt_affine ..) rfl

-- end internal

/-- Taylor estimate with a harmless factor 2 (1 would suffice). -/
theorem taylor_norm (hf : ∀ t : ℝ, t ∈ Icc 0 1 → CAt n f (x+t • v)) :
    ∃ t : ℝ, t ∈ Icc 0 1 ∧
      ‖f (x+v) - radPoly n f x v‖ ≤ 2 * ‖iteratedFDeriv ℝ n f (x+t • v) (fun _ => v)‖ := /-impl-/ by
  cases n with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    simp [radPoly, two_mul]
  | succ m =>
    let a (j : ℕ) (t : ℝ) := iteratedFDeriv ℝ j f (x+t • v) (fun _ => v)
    let g (t : ℝ) := ∑ j ∈ Finset.range (m+1), factor j t • a j t
    obtain ⟨t, ht, h⟩ := mvt_uIcc_norm (a := 0) (b := 1) (f := g)
      (fun t ht => (telescope (a := a) fun j hj =>
        term_deriv (hf t (by simpa using ht)) j (Nat.lt_succ_of_le hj)).hasDerivWithinAt)
    have he₁ : g 1 = f (x+v) := by
      simp [g, Finset.sum_range_succ', factor, a]
    have he₀ : g 0 = radPoly (m+1) f x v := by simp [g, factor, a, radPoly]
    rw [he₁, he₀, sub_zero, abs_one, one_mul, norm_smul] at h
    have ht : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    have hp := sub_nonneg.mpr ht.2
    have hfac : ‖factor m t‖ ≤ 1 := by
      unfold factor
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left
        (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast m.factorial_pos))).trans (pow_le_one₀ hp (sub_le_self _ ht.1))
    exact ⟨t, ht, h.trans (mul_le_mul_of_nonneg_right
      (hfac.trans (by norm_num)) (norm_nonneg _))⟩

theorem radPoly_smul (n : ℕ) (f : E → F) (x v : E) (t : ℝ) :
    radPoly n f x (t • v) =
      ∑ j : Fin n, t^j.val • ((j.val.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ j.val f x (fun _ => v)) := by
  unfold radPoly
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => t) (fun _ => v), smul_comm]
  simp

theorem iter_expansion [Axes E ι] [Fintype ι]
    (hf : CAt n f x) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x v = ∑ a : Fin n → ι,
      (∏ j, Axes.coord (a j) (v j)) • pds (List.ofFn a) f x := by
  conv_lhs => rw [← funext (fun j => Axes.expansion (v j))]
  rw [ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [ContinuousMultilinearMap.map_smul_univ, iter_axis hf]
end Taylor

namespace Gauge

variable {P : Gauge} {n : ℕ} {f : ℋ (E → F)} {x : ℋ E}
  {c : ℋ (ι → ℝ)} {s r : ℋ ℝ}

theorem Dom.taylor_norm {v : ℋ E}
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      Ev (CAt n f (x+t • v)) ∧
      P.Dom (iteratedFDeriv ℝ n f (x+t • v) (fun _ => v)) s) :
    P.Dom (f (x+v) - radPoly n f x v) s := by
  have he : Ev (∀ t : ℝ, t ∈ Icc 0 1 → CAt n f (x+t • v)) :=
    Ev.forall_imp.mpr fun t ht => (hf t ht).1
  obtain ⟨t, ht, hb⟩ := Ev.exists_and.mp (he.mono fun h => StableAttractors.taylor_norm h)
  exact ((hf t ht).2.norm.const_mul 2).mono_left (hb.mono fun h => h.trans (le_abs_self _))

variable [Axes E ι]

/-- Version of `Sym` with bounds at just the top order. -/
structure TopBound (P : Gauge) (n : ℕ) (f : ℋ (E → F)) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (s : ℋ ℝ) : Prop where
  reg : Ev (CAt n f x)
  bound (w : List ι) (_ : w.length = n) : P.Dom (pds w f x) (s * (w.map c).prod)

theorem Sym.topBound (hf : P.Sym n f x c s) : P.TopBound n f x c s :=
  ⟨hf.uc.ev_nat, fun w hw => hf.bound w (by rw [hw])⟩

namespace TopBound

theorem mono (hf : P.TopBound n f x c s) (h : P.Dom s r) :
    P.TopBound n f x c r :=
  ⟨hf.reg, fun w hw => (hf.bound w hw).trans (h.mul_right _)⟩

theorem pd (hf : P.TopBound (n+1) f x c s) (i : ι) :
    P.TopBound n (pd i f) x c (s * c i) := by
  refine ⟨hf.reg.mono (fun h => h.pd i (by simp)), fun w hw => ?_⟩
  simp_rw [← pds_snoc]
  refine (hf.bound _ (by simp [hw])).congr_right (Ev.all ?_)
  intro; simp [mul_assoc, mul_comm, mul_left_comm]

variable [Fintype ι]

theorem iter (hf : P.TopBound n f x c s) {u : ℋ (Fin n → E)}
    (hu : ∀ j, P.Box c (u j) r) : P.Dom (iteratedFDeriv ℝ n f x u) (s*r^n) := by
  refine Dom.congr ?_ (hf.reg.mono fun h => (iter_expansion h _).symm)
  refine Dom.sum _ fun a _ =>
    (Dom.refl.smul (hf.bound _ (List.length_ofFn))).trans ?_
  have h := Dom.fintype_prod fun j => hu j (a j)
  simpa [Finset.prod_mul_distrib, List.prod_ofFn, Function.comp_def, mul_assoc, mul_comm,
    mul_left_comm] using h.mul_left s

theorem taylor {v : ℋ E}
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → P.TopBound n f (x+t • v) c s)
    (hv : P.Box c v r) :
    P.Dom (f (x+v) - radPoly n f x v) (s*r^n) :=
  Dom.taylor_norm fun t ht => ⟨(hf t ht).reg, (hf t ht).iter fun _ => hv⟩
end TopBound

theorem Sym.of_pd (hf : UCAt (n+1) f x) (hv : P.Dom (f x) s)
    (hp : ∀ i, P.Sym n (StableAttractors.pd i f) x c (s*c i)) :
    P.Sym (n+1) f x c s :=
  (Drift.of_pd_succ hf hp).sym hv

theorem TopBound.zero (h : P.TopBound 0 f x c s) : P.Sym 0 f x c s := by
  refine ⟨UCAt.of_ev h.reg, fun w hw _ => h.bound w ?_⟩
  simpa using hw

variable [Fintype ι] {v : ℋ E}

theorem Sym.move (h : P.Sym n f x c s) (hv : P.Box c v 1)
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → P.TopBound n f (x+t • v) c s) :
    P.Sym n f (x+v) c s := by
  have hb : P.TopBound n f (x+v) c s := by
    simpa using hf 1 (Ev.all (by simp))
  induction n generalizing f s with
  | zero => exact hb.zero
  | succ n ih =>
    rw [Nat.cast_succ]
    refine of_pd (by rw [← Nat.cast_succ]; exact UCAt.of_ev hb.reg) ?_ fun i => ?_
    · have hp : P.Dom (radPoly (n+1) f x v) s := by
        refine Dom.sum _ fun j hj => ?_
        have hj : (j : ℕ∞) ≤ (n.succ : ℕ∞) := Nat.cast_le.mpr (Finset.mem_range.mp hj).le
        simpa only [one_pow, mul_one, one_mul] using
          (Dom.const (j.factorial : ℝ)⁻¹).smul ((h.lower hj).topBound.iter fun _ => hv)
      have hr := TopBound.taylor hf hv
      simp only [one_pow, mul_one] at hr
      simpa using hr.add hp
    · exact ih (h.pd i (by simp)) (fun t ht => (hf t ht).pd i) (hb.pd i)

/-- One-dimensional interpolation on an inward segment. -/
theorem iter_ray
    (hv : P.Box c v 1)
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      P.TopBound n f (x+t • v) c s ∧ P.Dom (f (x+t • v)) s)
    (j : ℕ) (hj : j ≤ n) :
    P.Dom (iteratedFDeriv ℝ j f x (fun _ => v)) s := by
  rcases hj.eq_or_lt with rfl | hj
  · have ht : P.TopBound j f x c s := by simpa using (hf 0 (Ev.all (by simp))).1
    simpa using ht.iter (fun _ => hv)
  cases n with
  | zero => omega
  | succ n =>
    have hp (t : ℝ) (ht : t ∈ Icc 0 1) : P.Dom (radPoly (n+1) f x (t • v)) s := by
      have hv' : P.Box c (t • v) 1 := by simpa using Box.smul (Dom.const t) hv
      have hr := TopBound.taylor (n := n+1) (s := s) (f := f) (x := x)
        (fun u hu => by
          simp_rw [smul_smul]
          apply (hf _ _).1
          exact hu.mono fun h => ⟨mul_nonneg h.1 ht.1, (mul_le_of_le_one_left ht.1 h.2).trans ht.2⟩)
        hv'
      simp only [one_pow, mul_one] at hr
      simpa using (hf t (Ev.all ht)).2.sub hr
    -- Extract coefficients using the dual-node formula.
    let a : ℋ (Fin (n+1) → F) := fun i => (i.val.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ i.val f x (fun _ => v)
    have ha (i : Fin (n+1)) : P.Dom (a i) s := by
      refine Dom.congr ?_ (Ev.all (Poly.dual_extract (Poly.node_injective n) a i))
      refine Dom.sum _ fun k _ => ?_
      change P.Dom (Poly.dual _ i k • ∑ l : Fin (n+1), Poly.node n k ^ l.val •
        ((l.val.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ l.val f x (fun _ => v))) s
      simp_rw [← radPoly_smul]
      simpa only [one_mul] using
        (Dom.const _).smul (hp _ (Poly.node_mem n k))
    have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
    simpa only [a, smul_smul, mul_inv_cancel₀ hfac, one_smul, one_mul] using
      (Dom.const (j.factorial : ℝ)).smul (ha ⟨j, hj⟩)

def Inward (P : Gauge) (c : ℋ (ι → ℝ)) (S : Set (ℋ E)) (wt : ℋ (E → ℝ)) (x v : ℋ E) : Prop :=
  P.Box c v 1 ∧ ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
    (x + t • v : ℋ E) ∈ S ∧ P.Dom (wt (x+t • v)) (wt x)

/-- Availability of inward-pointing segments, at the given widths, throughout
the set. Their endpoint differences realize the axis directions. -/
def Rich (P : Gauge) (c : ℋ (ι → ℝ)) (S : Set (ℋ E)) (wt : ℋ (E → ℝ)) : Prop :=
  ∀ x : ℋ E, (x : ℋ E) ∈ S → ∀ i : ι, ∃ (v : ℋ E) (a : ℋ ℝ),
    P.Inward c S wt x v ∧ P.Inward c S wt x (v + a • axis E i) ∧ P.Dom (1 : ℋ ℝ) (c i * a)

variable {S : Set (ℋ E)} {wt : ℋ (E → ℝ)}

theorem Rich.sym (hr : P.Rich c S wt)
    (hf : ∀ x : ℋ E, (x : ℋ E) ∈ S →
      P.TopBound n f x c (wt x * s) ∧ P.Dom (f x) (wt x * s))
    (hx : (x : ℋ E) ∈ S) : P.Sym n f x c (wt x * s) := by
  induction n generalizing f s x with
  | zero => exact (hf x hx).1.zero
  | succ n ih =>
    rw [Nat.cast_succ]
    refine Sym.of_pd (by rw [← Nat.cast_succ]; exact UCAt.of_ev (hf x hx).1.reg)
      (hf x hx).2 fun i => ?_
    simp_rw [mul_assoc]
    refine ih (fun y hy => ?_) hx
    simp_rw [← mul_assoc]
    refine ⟨(hf y hy).1.pd i, ?_⟩
    obtain ⟨v, a, hv, hw, ha⟩ := hr y hy i
    have hd (v : ℋ E) (hv : P.Inward c S wt y v) :
        P.Dom (fderiv ℝ f y v) (wt y * s) := by
      simpa using iter_ray (n := n+1) hv.1 (fun t ht => by
        obtain ⟨hm, hw⟩ := hv.2 t ht
        exact ⟨(hf _ hm).1.mono (hw.mul_right s), (hf _ hm).2.trans (hw.mul_right s)⟩)
        1 (Nat.succ_pos _)
    have hp : P.Dom (a • pd i f y) (wt y * s) := by
      simpa only [map_add, map_smul, add_sub_cancel_left, pd] using (hd _ hw).sub (hd _ hv)
    have hq : P.Dom ‖pd i f y‖ ((c i*a) * ‖pd i f y‖) := by
      simpa using ha.mul_right ‖pd i f y‖
    refine Dom.of_norm (hq.trans ?_)
    have hh := (Dom.refl (a := c i)).smul hp
    simp only [smul_smul] at hh
    apply Dom.congr_right _ (Ev.all (mul_comm ..))
    apply hh.norm.mono_left
    evt []
    simp [norm_smul]

omit [Fintype ι] in
theorem rich_width (hn : ∀ i, Ev (c i ≠ 0))
    (h : ∀ y : ℋ E, (y : ℋ E) ∈ S → ∀ v : ℋ E, P.Box c v 1 →
      (y+v : ℋ E) ∈ S ∧ P.Dom (wt (y+v)) (wt y)) :
    P.Rich c S wt := by
  intro y hy i
  have hi (v : ℋ E) (hv : P.Box c v 1) : P.Inward c S wt y v := by
    refine ⟨hv, fun t ht => h y hy _ ?_⟩
    have hd : P.Dom t 1 := Dom.of_le (ht.mono fun h => by
      simpa [abs_of_nonneg h.1] using h.2)
    simpa using Box.smul hd hv
  have he := (hn i).mono fun hi => mul_inv_cancel₀ hi
  refine ⟨0, (c i)⁻¹, hi 0 .zero, hi _ ?_,
    Dom.refl.congr_right (he.mono fun h => h.symm)⟩
  simp only [zero_add]
  exact (Box.smul Dom.refl (Box.axis i)).mono
    (Dom.refl.congr_right (he.mono fun h => (mul_comm ..).trans h))

/-- Isotropic richness from an inward cone with center bounded and
aperture bounded below (in gauge). -/
theorem rich_cone (hs : Ev (0 < s))
    (h : ∀ y : ℋ E, (y : ℋ E) ∈ S →
      ∃ (v : ℋ E) (δ : ℋ ℝ), P.Dom v 1 ∧ Ev (0 < δ) ∧ P.Dom (1 : ℋ ℝ) δ ∧
        ∀ u : ℋ E, Ev (dist u v ≤ δ) →
          ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 s⁻¹) →
            (y+t • u : ℋ E) ∈ S ∧ P.Dom (wt (y+t • u)) (wt y)) :
    P.Rich (fun _ => s) S wt := by
  intro y hy i
  obtain ⟨v, δ, hv, hp, hd, hu⟩ := h y hy
  have hi (u : ℋ E) (hu' : P.Dom u 1) (he : Ev (dist u v ≤ δ)) :
      P.Inward (fun _ => s) S wt y (s⁻¹ • u) := by
    refine ⟨(Box.iso (hs.mono fun h => h.ne')).mpr (Dom.refl.smul hu'), fun t ht => ?_⟩
    simp_rw [smul_smul]
    apply hu u he
    evt [ht, hs]
    exact ⟨mul_nonneg ht.1 (by positivity), mul_le_of_le_one_left (by positivity) ht.2⟩
  obtain ⟨d, hpd, hdd, hd1, h1d⟩ :
      ∃ d : ℋ ℝ, Ev (0 < d) ∧ Ev (d ≤ δ) ∧ P.Dom d 1 ∧ P.Dom (1 : ℋ ℝ) d := by
    by_cases h : Ev (1 ≤ δ)
    · exact ⟨1, Ev.all one_pos, h, .refl, .refl⟩
    · refine ⟨δ, hp, Ev.all le_rfl, Dom.of_le ?_, hd⟩
      evt [hp, Ev.not_iff.mpr h] with hp hn
      simpa [abs_of_pos hp] using (lt_of_not_ge hn).le
  let c := ‖axis E i‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hq : P.Dom (c⁻¹*d) 1 := hd1.const_mul _
  refine ⟨_, s⁻¹ * (c⁻¹*d), hi v hv (hp.mono fun h => by simpa using h.le), ?_, ?_⟩
  · have hh := hi (v + (c⁻¹*d) • axis E i)
      (hv.add (by simpa using hq.smul (Dom.const (axis E i)))) (by
        evt [hdd, hpd]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        refine le_trans ?_ hdd
        rw [mul_right_comm]
        apply mul_le_of_le_one_left hpd.le
        rw [inv_mul_le_iff₀ hc, mul_one]
        exact le_add_of_nonneg_right zero_le_one)
    simpa only [smul_add, smul_smul] using hh
  · refine h1d.trans (((Dom.refl.const_mul c).congr
      (Ev.all (mul_inv_cancel_left₀ hc.ne' _))).congr_right ?_)
    exact hs.mono fun h => (mul_inv_cancel_left₀ h.ne' _).symm

variable {K : Scale}

omit [Fintype ι] in
private theorem prod_dilate (w : List ι) (c : ι → ℝ) (t : ℝ) :
    (w.map fun i => c i*t).prod = (w.map c).prod * t^w.length := by
  rw [List.prod_map_mul]
  simp

omit [Fintype ι] in
theorem Sym.close_cost {k : ℕ∞} {m : Mask ι}
    (h : ∀ ε : ℝ, 0 < ε → K.g.Sym k f x (fun i => c i * K.val ^ ε) s m) :
    K.g.Sym k f x c s m := by
  refine ⟨(h 1 one_pos).uc, fun w hw hm ε hε => ?_⟩
  let δ := ε / (1 + w.length)
  have hd : 0 < δ := by unfold δ; positivity
  evt [(h δ hd).bound w hw hm δ hd] with hb
  have he : δ + δ * w.length = ε := by unfold δ; field_simp
  rw [prod_dilate, ← mul_assoc, abs_mul, ← Real.rpow_mul_natCast K.pos.le,
    abs_of_pos (Real.rpow_pos_of_pos K.pos _), mul_comm |s * _|, ← mul_assoc,
    ← Real.rpow_add K.pos, he] at hb
  exact hb

/-- If one already has symbol bounds to all orders, one can improve
their size by an arbitrary fixed power by improving just the value
bound, on a rich domain (we only need richness at slightly inflated
costs; close the costs after interpolation). -/
theorem renew
    (hr : ∀ ε : ℝ, 0 < ε → K.g.Rich (fun i => c i * K.val ^ ε) S wt)
    (h : ∃ d : ℝ, ∀ y : ℋ E, (y : ℋ E) ∈ S →
      K.g.Sym ⊤ f y c ((wt y * s) * K.val ^ d))
    (hb : ∀ y : ℋ E, (y : ℋ E) ∈ S → K.g.Dom (f y) (wt y * s))
    (hx : (x : ℋ E) ∈ S) :
    K.g.Sym ⊤ f x c (wt x * s) := by
  obtain ⟨d, h⟩ := h
  refine Sym.close_cost fun ε hε => Sym.of_fin fun n _ => ?_
  obtain ⟨n', hn'⟩ := exists_nat_gt (d / ε)
  let m := max n n'
  have hm : d ≤ ε * m := (div_le_iff₀' hε).mp
    (hn'.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ((hr ε hε).sym (n := m) (fun y hy => ⟨?_, hb y hy⟩) hx).lower
    (Nat.cast_le.mpr (le_max_left _ _))
  refine ⟨(h y hy).uc _ le_top, fun w hw => ((h y hy).bound w le_top).mono ?_⟩
  evt []
  rw [prod_dilate, hw, ← Real.rpow_mul_natCast K.pos.le, ← mul_assoc, mul_right_comm _ (K.val ^ d)]
  simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
  have := K.one_lt.le
  gcongr

theorem renew_box
    (hn : ∀ i, Ev (c i ≠ 0))
    (h : ∃ d : ℝ, ∀ y : ℋ E, K.g.Box c (y-x) 1 →
      K.g.Sym ⊤ f y c (s * K.val ^ d))
    (hb : ∀ y : ℋ E, K.g.Box c (y-x) 1 → K.g.Dom (f y) s) :
    K.g.Sym ⊤ f x c s := by
  rw [show (fun [Cur] => s) = (fun [Cur] => 1 * s) by simp]
  refine renew (S := {y : ℋ E | K.g.Box c (y-x) 1}) (wt := fun _ => 1)
    ?_ (by simpa) (by simpa) (by simpa using Box.zero)
  intro ε hε
  refine rich_width
    (fun i => (hn i).mono fun hi => mul_ne_zero hi (Real.rpow_pos_of_pos K.pos _).ne')
    (fun y hy v hv => ⟨?_, Dom.refl⟩)
  have hv' : K.g.Box c v 1 := by
    intro i
    apply (hv i).mono_left
    evt []
    rw [mul_right_comm _ (K.val ^ ε), norm_mul _ (K.val ^ ε)]
    exact le_mul_of_one_le_right (norm_nonneg _)
      ((Real.one_le_rpow K.one_lt.le hε.le).trans (le_abs_self _))
  exact ((show K.g.Box c (y-x) 1 from hy).add hv').congr (Ev.all (sub_add_eq_add_sub ..))

variable {c' : ℋ (ι → ℝ)}

omit [Fintype ι] in
private theorem size_dilate (w : List ι) (s : ℋ ℝ) {d : ℝ}
    (hd : ∀ i, K.g.Dom (c i) (c' i * K.val ^ d)) :
    K.g.Dom (s * (w.map c).prod) (s * (w.map c').prod * K.val ^ (d * w.length)) := by
  refine ((Dom.list_prod w fun i _ => hd i).mul_left _).congr_right (Ev.all ?_)
  intro
  rw [prod_dilate, Real.rpow_mul_natCast K.pos.le, mul_assoc]

theorem reserve_box
    (hn : ∀ i, Ev (c i ≠ 0))
    (hgap : ∃ d : ℝ, ∀ i, K.g.Dom (c i) (c' i * K.val ^ d))
    (h : ∀ y : ℋ E, K.g.Box c (y-x) 1 → K.g.Sym ⊤ f y c s)
    (w : List ι)
    (hb : ∀ y : ℋ E, K.g.Box c (y-x) 1 →
      K.g.Dom (pds w f y) (s * (w.map c').prod)) :
    K.g.Sym ⊤ (pds w f) x c (s * (w.map c').prod) := by
  obtain ⟨d, hd⟩ := hgap
  refine renew_box hn ⟨d*w.length, fun y hy => ((h y hy).pds w le_top).mono ?_⟩ hb
  exact size_dilate _ _ hd

section Params
variable {D κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ]
  {p : ℋ D} {d : ℋ (κ → ℝ)} {m : Mask κ} {f : ℋ (D × E → F)}

omit [Fintype ι] in
private theorem mask_pair (u : List κ) (v : List ι) :
    v.map Sum.inr ++ u.map Sum.inl ∈ m.left ↔ u ∈ m := by
  rw [Mask.mem_via]
  simp

omit [Fintype ι] in
theorem Sym.slice_left (hf : P.Sym ⊤ f (p, x) (Sum.elim d c) s m.left)
    (u : List κ) (hu : u ∈ m) :
    P.Sym ⊤ (fun y => StableAttractors.pds (u.map Sum.inl) f (p, y)) x c (s * (u.map d).prod) := by
  have ht := hf.pds_mask (u.map Sum.inl) (l := ⊤) le_top
    (m' := m.left.after _ ((mask_pair u []).mpr hu)) (fun _ h => h)
  simpa [Function.comp_def] using ht.curryRight (n := ⊤) (fun w _ => (mask_pair _ _).mpr hu)

omit [Fintype ι] in
theorem sym_of_slices (hf : UCAt ⊤ f (p, x))
    (h : ∀ u ∈ m, P.Sym ⊤ (fun y => pds (u.map Sum.inl) f (p, y)) x c (s * (u.map d).prod)) :
    P.Sym ⊤ f (p, x) (Sum.elim d c) s m.left := /-impl-/ by
  refine ⟨hf, fun w _ hw => ?_⟩
  let u := w.filterMap Sum.getLeft?
  let v := w.filterMap Sum.getRight?
  have hp : w.Perm (v.map Sum.inr ++ u.map Sum.inl) := perm_join' w
  have hu := (mask_pair ..).mp (m.left.perm hp hw)
  refine (((h u hu).bound v le_top).congr ?_).congr_right ?_
  · evt [hf w.length le_top] with h
    rw [pds_perm hp h, pds_append]
    exact pds_right _ (h.pds _ (by simp [hp.length_eq]))
  · evt []
    rw [(hp.map _).prod_eq]
    simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, List.prod_append]
    ac_rfl

omit [Fintype ι] in
/-- Pay for a size gain with higher parameter costs.
Need the gain on the parameter-order-zero slice. -/
theorem Sym.trade_left {t : ℋ ℝ} {d' : ℋ (κ → ℝ)}
    (hf : P.Sym ⊤ f (p, x) (Sum.elim d c) s m.left)
    (hd : ∀ i, P.Dom (d i) (d' i)) (hs : ∀ i, P.Dom (s * d i) (t * d' i))
    (hb : P.Sym ⊤ (fun y => f (p, y)) x c t) :
    P.Sym ⊤ f (p, x) (Sum.elim d' c) t m.left := /-impl-/ by
  refine sym_of_slices hf.uc ?_
  rintro (_ | ⟨i, w⟩) hw
  · simpa using hb
  · refine (hf.slice_left _ hw).mono ?_
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    exact (hs i).mul_real (Dom.list_prod _ fun j _ => hd j)

/-- Parameter version of `renew_box`. Need the better value bound on
each permitted parameter derivative; then recover space derivatives.
Only hypotheses over space box at this fixed parameter. -/
theorem renew_left (hn : ∀ i, Ev (c i ≠ 0))
    (h : ∃ a : ℝ, ∀ y : ℋ E, K.g.Box c (y-x) 1 →
      K.g.Sym ⊤ f (p, y) (Sum.elim d c) (s * K.val ^ a) m.left)
    (hb : ∀ y : ℋ E, K.g.Box c (y-x) 1 → ∀ u ∈ m,
      K.g.Dom (pds (u.map Sum.inl) f (p, y)) (s * (u.map d).prod)) :
    K.g.Sym ⊤ f (p, x) (Sum.elim d c) s m.left := by
  obtain ⟨a, h⟩ := h
  refine sym_of_slices (h x (by simpa using Box.zero)).uc fun u hu =>
    renew_box hn ⟨a, fun y hy => ?_⟩ (fun y hy => hb y hy u hu)
  exact ((h y hy).slice_left u hu).mono (Dom.refl.congr_right (Ev.all (mul_right_comm ..)))

omit [Fintype ι] in
theorem Sym.space (h : P.Sym ⊤ f (p, x) (Sum.elim d c) s m.left) (w : List ι) :
    P.Sym ⊤ (StableAttractors.pds (w.map Sum.inr) f) (p, x) (Sum.elim d c) (s * (w.map c).prod) m.left := by
  have hm (u : List (κ ⊕ ι)) (hu : u ∈ m.left) : u ++ w.map Sum.inr ∈ m.left := by
    rw [Mask.mem_via] at hu ⊢
    simpa
  simpa [Function.comp_def] using h.pds_mask _ (l := ⊤) le_top hm

theorem reserve_left {k : ℕ∞} (hn : ∀ i, Ev (c i ≠ 0))
    (hgap : ∃ a : ℝ, ∀ i, K.g.Dom (c i) (c' i * K.val ^ a))
    (h : ∀ y : ℋ E, K.g.Box c (y-x) 1 →
      K.g.Sym ⊤ f (p, y) (Sum.elim d c) s m.left)
    (hb : ∀ y : ℋ E, K.g.Box c (y-x) 1 →
      K.g.Sym k f (p, y) (Sum.elim d c') s m.left)
    (w : List ι) (hw : ∀ u ∈ m, u.length + (w.length : ℕ∞) ≤ k) :
    K.g.Sym ⊤ (pds (w.map Sum.inr) f) (p, x) (Sum.elim d c) (s * (w.map c').prod) m.left := by
  obtain ⟨a, ha⟩ := hgap
  refine renew_left hn ⟨a*w.length, fun y hy => ((h y hy).space w).mono ?_⟩ ?_
  · exact size_dilate _ _ ha
  · intro y hy u hu
    simp_rw [← pds_append]
    refine ((hb y hy).bound _ (by simpa using hw u hu) ?_).congr_right ?_
    · rw [Mask.mem_via]
      simpa
    · evt []
      simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl,
        Sum.elim_inr, List.prod_append]
      ac_rfl
end Params

end Gauge

open Gauge
variable [Axes E ι]

/-- If `f` is a symbol at cost `R`, and through order `k` even
at unit cost (on a suitable box), obtain bounds on any higher
derivative paying cost `R` only for derivatives beyond `k`. -/
theorem Scale.reserve [Fintype ι] {k : ℕ∞} (K : Scale) {R s : ℋ ℝ}
    {x : ℋ E} {f : ℋ (E → F)}
    (hn : Ev (R ≠ 0)) (hm : ∃ a : ℝ, K.g.Dom R (K.val ^ a))
    (h : ∀ y : ℋ E, K.g.Dom (y-x) R⁻¹ →
      K.g.Sym ⊤ f y (fun _ => R) s ∧ K.g.Sym k f y (fun _ => 1) s)
    (w : List ι) (hw : w.length ≤ k) :
    K.g.Sym ⊤ (pds w f) x (fun _ => R) s := by
  obtain ⟨a, ha⟩ := hm
  have h' (y : ℋ E) (hy : K.g.Box (fun _ => R) (y-x) 1) :=
    h y (by simpa using (Box.iso hn).mp hy)
  simpa using reserve_box (c' := fun _ => 1) (fun _ => hn) ⟨a, fun _ => by simpa⟩
    (fun y hy => (h' y hy).1) w (fun y hy => (h' y hy).2.bound w hw)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
