module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Halo.Translate

/-!
# Reaching the boundary

Wide horizontal annuli over fields. Combining the estimates.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.LocalEps.North

open BSD.P6.LocalEps.Window

namespace Horizon

variable {ε : ℝ}

structure Deep (b : Band ℤ) (r : Radius ℤ) (ε : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < 1
  gap (i : ℤ) : i ≠ 0 → ∃ e, r.w i ≤ ε * (b.edge e).w i

lemma Deep.within {b : Band ℤ} {r : Radius ℤ} (h : Deep b r ε) : b.within r := by
  intro i
  by_cases hi : i = 0
  · exact ⟨true, by rw [hi, Radius.zero, Radius.zero]⟩
  obtain ⟨e,he⟩ := h.gap i hi
  exact ⟨e, he.trans (mul_le_of_le_one_left ((b.edge e).pos _).le h.lt.le)⟩

section
variable {K : Type} [NormedField K]
open AddMonoidAlgebra

lemma Deep.price {b : Band ℤ} {r : Radius ℤ} (h : Deep b r ε)
    (f : K[ℤ]) (i) (hf : ∀ e, ‖f.coeff i‖ * (b.edge e).w i = (b.edge e).gauss f) :
    r.gauss (f - single i (f.coeff i)) ≤ ε * (‖f.coeff i‖ * r.w i) := by
  apply r.gauss_le
  intro j
  rw [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply]
  by_cases he : i = j
  · simpa [he] using mul_nonneg h.pos.le (mul_nonneg (norm_nonneg (f.coeff j)) (r.pos j).le)
  rw [_root_.ite_eq_right he, sub_zero]
  obtain ⟨d,rfl⟩ : ∃ d, j = d+i := ⟨j-i,by omega⟩
  obtain ⟨e,he⟩ := h.gap d (by omega)
  have hh := ((b.edge e).bound f (d+i)).trans (hf e).ge
  rw [Radius.add, ← mul_assoc, mul_le_mul_iff_left₀ ((b.edge e).pos _)] at hh
  rw [Radius.add, ← mul_assoc, ← mul_assoc, mul_le_mul_iff_left₀ (r.pos _)]
  apply (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh h.pos.le
end

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- On radii far from both edges, annular units approximately monomial. -/
lemma monomial {b : Band ℤ} (M : Model K b) (u : M.Rˣ) (ep : 0 < ε) (el : ε < 1) :
    ∃ (a : K) (_ : a ≠ 0) (i : ℤ), ∀ x : Model.Point K b,
      Deep b x.r ε → ‖x.val (.ofAdd i)‖ = x.r.w i →
      Near ε (M.eval x u) (a * x.val (.ofAdd i)) := by
  let v : M.R := (↑(u⁻¹))
  have openf : IsOpen {y | ‖y * v - 1‖ < ε} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨f,hf⟩ := M.dense.exists_mem_open openf ⟨u, by simpa [v]⟩
  change ‖M.ι f * v - 1‖ < ε at hf
  have openg : IsOpen {y | ‖M.ι f * y - 1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨g,hg⟩ := M.dense.exists_mem_open openg ⟨v,hf.trans el⟩
  have hh : b.N (f*g - 1) < 1 := by
    rw [← M.norm_ι, map_sub, map_mul, map_one]
    exact hg
  obtain ⟨i,hi,he⟩ := b.monomial hh
  refine ⟨_,hi,i,fun x h hx => Near.trans (y := M.eval x (M.ι f)) ?_ ?_⟩
  · have hsmall : Near ε (M.eval x (M.ι f * v)) 1 := .of_bound el (by
      rw [norm_one, mul_one, ← map_one (M.eval x), ← map_sub]
      exact (M.eval_le _ _).trans hf.le)
    have := hsmall.symm.mul_right (M.eval x u)
    rwa [one_mul, ← map_mul, mul_assoc, show v * u = 1 from u.inv_mul, mul_one] at this
  · apply Near.of_bound el
    rw [norm_mul, hx, ← M.eval_term, ← smul_eq_mul, ← map_smul, ← Model.ι_single,
      ← map_sub, ← map_sub]
    exact (M.eval_ι_le ..).trans (h.price f i fun e => (he _ fun _ => ⟨e,le_rfl⟩).2)

lemma widen {ι : Type} [Finite ι] (f : ι → Size) (ep : 0 < ε) (el : ε < 1) :
    ∃ b, ∀ j, Deep b (f j).t ε := by
  let g := fun j => max (f j).d (f j).d⁻¹
  obtain ⟨a,ha⟩ := (Set.finite_range g).bddAbove
  let r : Size := ⟨max a 1 / ε, by positivity⟩
  refine ⟨⟨fun e => if e then r.t else r⁻¹.t⟩, fun j => ⟨ep,el,fun i hi => ?_⟩⟩
  have h {x} (hx : 0 < x) (hg : x ≤ g j) {i : ℤ} (hi : 0 < i) :
      x ^ i ≤ ε * r.d ^ i := by
    have h : x ≤ ε * r.d := by
      rw [show r.d = max a 1 / ε from rfl, mul_div_cancel₀ _ ep.ne']
      exact hg.trans ((ha ⟨j,rfl⟩).trans (le_max_left _ _))
    refine (zpow_le_zpow_left₀ hi.le hx.le h).trans ?_
    rw [mul_zpow]
    have := zpow_le_zpow_right_of_le_one₀ ep el.le (show 1 ≤ i by omega)
    rw [zpow_one] at this
    exact mul_le_mul_of_nonneg_right this (zpow_pos r.pos _).le
  rcases hi.symm.lt_or_gt with ih | ih
  · exact ⟨true,h (f j).pos (le_max_left ..) ih⟩
  refine ⟨false, ?_⟩
  change (f j).d ^ i ≤ ε * r.d⁻¹ ^ i
  simpa [inv_zpow] using h (inv_pos.mpr (f j).pos) (le_max_right ..) (neg_pos.mpr ih)

variable {p : Nat.Primes} {T : Finset ℕ}

lemma row (p : Nat.Primes) (pn : (p : K) ≠ 0) (T : Finset ℕ)
    (ep : 0 < ε) (el : ε < 1) :
    ∃ (b : Band ℤ) (M : Model K b) (f : T → M.R →A[K] K),
      (∀ t : T, f t M.w = (p : K) ^ t.val) ∧
      (∀ u : M.Rˣ, ∃ (c : K) (_ : c ≠ 0) (j : ℤ), ∀ t : T,
        Near ε (f t u) (c * (p : K) ^ (t.val * j : ℤ))) := by
  let s (t : T) : Size :=
    ⟨‖(p : K) ^ t.val‖, norm_pos_iff.mpr (pow_ne_zero _ pn)⟩
  obtain ⟨b,hb⟩ := widen s ep el
  obtain ⟨M⟩ := Model.exists_model K b
  let x (t : T) := Model.spot ((p : K) ^ t.val) (pow_ne_zero _ pn) (s t) rfl (hb t).within
  refine ⟨b,M,fun t => M.eval (x t), fun t => ?_, fun u => ?_⟩
  · exact (M.eval_term ..).trans (zpow_one ((p : K) ^ t.val))
  · obtain ⟨c,hc,j,h⟩ := monomial M u ep el
    refine ⟨c,hc,j,fun t => ?_⟩
    rw [zpow_mul, zpow_natCast]
    exact h (x t) (hb t) (norm_zpow ((p : K) ^ t.val) _)

-- Here and below we apply the criterion and package the results as in [Realization](../Window/Realization.lean).
lemma bottom (p : Nat.Primes) (T : Finset ℕ) (ep : 0 < ε) (el : ε < 1) :
    ∃ L : Reel p T,
      ∀ u : L.Rˣ, ∃ (c : ℚ_[p]) (_ : c ≠ 0) (j : ℤ), ∀ t ht,
        Near ε (L.spec t ht u) (c * (p : ℚ_[p]) ^ ((t : ℕ) * j : ℤ)) := by
  obtain ⟨b,M,f,hf,hw⟩ := row (K := ℚ_[p]) p (Nat.cast_ne_zero.mpr p.2.ne_zero) T ep el
  have := M.nontrivial
  have hc := M.criterion 1 (fun j => by
    rcases le_total 0 j with hj|hj
    · exact ⟨j.toNat, Or.inl (by simp [hj])⟩
    · exact ⟨(-j).toNat, Or.inr (by simp [hj])⟩)
  refine ⟨{
    R := { carrier := M.R }
    dom := hc.dom
    pid := hc.pid
    punch := Criterion.punch (k := Common.Hodge.base p) hc
    a := M.w
    spec t ht := f ⟨t,ht⟩
    spec_a t ht := hf ⟨t,ht⟩
  }, fun u => ?_⟩
  obtain ⟨c,hc,j,h⟩ := hw u
  exact ⟨c,hc,j,fun t ht => h ⟨t,ht⟩⟩

lemma high (D : Lens p) (T : Finset ℕ) (ep : 0 < ε) (el : ε < 1) :
    ∃ (H : SkyRow D T) (_ : ‖H.const D.w‖ < 1),
      ∀ u : H.Rˣ, ∃ (c : D.F) (_ : c ≠ 0) (j : ℤ), ∀ t ht,
        Near ε (H.spec t ht u) (c * (p : D.F) ^ ((t : ℕ) * j : ℤ)) := by
  let : NontriviallyNormedField D.F := ⟨by
    obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm ℚ_[p]
    exact ⟨algebraMap _ _ x, by rwa [norm_algebraMap']⟩⟩
  have pn : (p : D.F) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] D.F)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  obtain ⟨b,M,f,hf,hw⟩ := row p pn T ep el
  let := NormedAlgebra.restrictScalars ℚ_[p] D.F M.R
  let : IsScalarTower ℚ_[p] D.F M.R := .of_algebraMap_eq fun _ => rfl
  refine ⟨{
    R := { carrier := M.R }
    const := {
      __ := IsScalarTower.toAlgHom ℚ_[p] D.F M.R
      cont := continuous_algebraMap _ _ }
    a := M.w
    spec t ht := (f ⟨t,ht⟩).restrictScalars ℚ_[p]
    spec_a t ht := hf ⟨t,ht⟩
    spec_const t ht := (f ⟨t,ht⟩).commutes
  }, (norm_algebraMap' M.R _).trans_lt D.small, fun u => ?_⟩
  obtain ⟨c,hc,j,h⟩ := hw u
  exact ⟨c,hc,j,fun t ht => h ⟨t,ht⟩⟩

end Horizon
end BSD.P6.LocalEps.North

/-! ## Amalgamating the rows and columns -/

namespace BSD.P6.LocalEps.North.Amalgam

variable {p : Nat.Primes}

structure Node (p : Nat.Primes) where
  R : Keg p
  x : R
  small : ‖x‖ < 1
  a : Rˣ

/-- A single node covering the prescribed nodes. -/
structure Roof {ι : Type} (N : ι → Node p) extends Node p where
  pr (i) : R →A[ℚ_[p]] (N i).R
  pr_x (i) : pr i x = (N i).x
  pr_a (i) : pr i a = (N i).a
  meet {A : Type} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
    (i j) (f : (N i).R →A[ℚ_[p]] A) (g : (N j).R →A[ℚ_[p]] A)
    (hx : f (N i).x = g (N j).x) (ha : f (N i).a = g (N j).a)
    (y) : f (pr i y) = g (pr j y)

open IsUltrametricDist

lemma exists_roof {ι : Type} [Fintype ι] [Nonempty ι] (N : ι → Node p) :
    Nonempty (Roof N) := by
  let x := fun i => (N i).x
  let a := fun i => (N i).a.val
  let b := fun i => ((N i).a⁻¹).val
  let S := (Algebra.adjoin ℚ_[p] {x,a,b}).topologicalClosure
  have mem (y) (hy : y ∈ ({x,a,b} : Set _)) : y ∈ S :=
    Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin hy)
  let u : Sˣ := {
    val := ⟨a, mem a (by simp)⟩
    inv := ⟨b, mem b (by simp)⟩
    val_inv := Subtype.ext (funext fun i => (N i).a.mul_inv)
    inv_val := Subtype.ext (funext fun i => (N i).a.inv_mul) }
  have : IsUltrametricDist S := by
    apply isUltrametricDist_of_forall_norm_add_le_max_norm
    intro y z
    change ‖y.val + z.val‖ ≤ max ‖y.val‖ ‖z.val‖
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (norm_add_le_max ..).trans (max_le_max (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
  refine ⟨{
    R := {
      carrier := S
      one := ⟨norm_one (α := ∀ i, (N i).R)⟩
      complete := (Subalgebra.isClosed_topologicalClosure _).completeSpace_coe }
    a := u
    x := ⟨x, mem _ (by simp)⟩
    small := (pi_norm_lt_iff (x := x) zero_lt_one).mpr fun i => (N i).small
    pr i := {
      toFun y := y.val i
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      commutes' _ := rfl
      cont := (continuous_apply i).comp continuous_subtype_val }
    pr_x _ := rfl
    pr_a _ := rfl
    meet := ?_ }⟩
  rintro A _ _ i j f g hx ha ⟨y,hy⟩
  change f (y i) = g (y j)
  have closed : IsClosed {z : ∀ i, (N i).R | f (z i) = g (z j)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  change y ∈ closure (Algebra.adjoin ℚ_[p] {x,a,b} : Set (∀ i, (N i).R)) at hy
  refine closure_minimal ?_ closed hy
  intro z hz
  change f (z i) = g (z j)
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl|rfl|hz
    · exact hx
    · exact ha
    · obtain rfl : z = b := hz
      have h : Units.map f.toMonoidHom (N i).a = Units.map g.toMonoidHom (N j).a :=
        Units.ext ha
      exact congr_arg (fun u => (u⁻¹).val) h
  | algebraMap r => exact (f.commutes r).trans (g.commutes r).symm
  | add _ _ _ _ h k => simp [h,k]
  | mul _ _ _ _ h k => simp [h,k]

open Brand

lemma assemble (D : Lens p) (T : Finset ℕ) {ε : ℝ} (ep : 0 < ε) (el : ε < 1)
    (law : ∀ (m : ℤ) (g : D.F), g ≠ 0 →
      ∃ (c : ℚ_[p]) (_ : c ≠ 0) (u : (Λ p)ˣ), ∀ n : ℤ,
        Near ε (D.ct (D.move (n-m) g)) (c * ev p n u)) :
    ∃ S : Stage p T, S.D = D ∧ S.Deep ε := by
  obtain ⟨L,low⟩ := Horizon.bottom p T ep el
  obtain ⟨H,small,high⟩ := Horizon.high D T ep el
  have u : IsUnit (p : D.R) := by
    rw [← map_natCast (algebraMap ℚ_[p] D.R)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).map _
  let N : Option (Option T) → Node p
    | none => ⟨L.R, 0, by simp, L.a⟩
    | some none => ⟨H.R, _, small, H.a⟩
    | some (some t) => ⟨D.R, D.X, D.Xsmall, (u.pow t.val).unit⟩
  obtain ⟨F⟩ := exists_roof N
  refine ⟨{
    D := D, L := L, H := H
    R := F.R, a := F.a, x := F.x, small := F.small
    low := F.pr none
    high := F.pr (some none)
    low_a := F.pr_a _
    high_a := F.pr_a _
    low_x := F.pr_x _
    high_x := F.pr_x _
    col t ht := F.pr (some (some ⟨t,ht⟩))
    col_x _ _ := F.pr_x _
    col_a _ _ := F.pr_a _
    low_eq t ht := F.meet none (some (some ⟨t,ht⟩)) (L.spec t ht) D.bot ?_ ?_
    high_eq t ht := F.meet (some none) (some (some ⟨t,ht⟩)) (H.spec t ht) D.top ?_ ?_
  }, rfl, ⟨law,low,high⟩⟩
  · exact (map_zero (L.spec t ht)).trans D.bot_X.symm
  · change L.spec t ht L.a = D.bot (p^t)
    rw [L.spec_a, map_pow, map_natCast]
  · exact (H.spec_const t ht D.w).trans D.top_X.symm
  · change H.spec t ht H.a = D.top (p^t)
    rw [H.spec_a, map_pow, map_natCast]

end BSD.P6.LocalEps.North.Amalgam

namespace BSD.P6.LocalEps.North

open BSD.P6.LocalEps.Window

lemma vertical {p : Nat.Primes} (h : Halo p) {ε : ℝ} (e : Halo.Full p ε h.s.d)
    (T : Finset ℕ) :
    ∃ S : Stage p T, ‖S.D.w‖ = h.s.d ∧ S.Deep ε := by
  have := h.D.nontrivial
  let D : Lens p := {
    R := { carrier := h.D.R }
    dom := h.D.crit.dom
    pid := h.D.crit.pid
    X := h.D.term 1
    Xsmall := h.D.norm_X.trans_lt h.below
    bot := h.D.center
    bot_X := h.D.center_X
    aux := h.D.see _ h.above.le
    aux_X := h.D.see_term _ _
    ker := h.D.center_ker
    balance _ u := pitch_congr p ((h.D.center_norm u).trans (h.D.norm_eval_unit _ u).symm)
    F := h.F
    w := h.w
    small := h.norm_w.trans_lt h.below
    top := h.top
    top_X := h.top_X
    inj := h.top_inj
    move := h.move
    move_w := h.move_w
    ct := h.ct
    ct_near := h.ct_near
    ct_top _ := h.ct_top }
  obtain ⟨S,hD,hS⟩ := Amalgam.assemble D T e.pos e.lt (h.translate e)
  exact ⟨S, by rw [hD]; exact h.norm_w, hS⟩

public theorem Window.reach (p : Nat.Primes) : Reach p := by
  intro T ε ep el
  obtain ⟨s,hs,e⟩ := Halo.full p ep el
  refine ⟨s,hs,fun r hr hr1 solo => ?_⟩
  have full := e r hr hr1
  let t : Size := ⟨r, (Halo.tiny_pos p).trans full.above⟩
  obtain ⟨C⟩ := Model.exists_model ℚ_[p] t.t.band
  obtain ⟨D⟩ := Model.exists_model ℚ_[p] t.c.band
  obtain ⟨B⟩ := Model.exists_model ℚ_[p] t⁻¹.c.band
  exact vertical ⟨t,full.above,hr1,solo,C,D,B⟩ full T

end BSD.P6.LocalEps.North

end OAI.NumberTheory.BirchSwinnertonDyer
