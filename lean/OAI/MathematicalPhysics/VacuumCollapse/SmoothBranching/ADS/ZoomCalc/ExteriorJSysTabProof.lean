module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Linear algebra and rounding on tables: proofs

We construct `TableTheory`. Only the generic integration contract is
needed; no analytic properties specific to the waves enter.

* Square invertibility from kernel. Get approximate solutions via
  ordinary finite-dimensional linear algebra on representatives,
  normalized there to guarantee nonvanishing. Use injectivity in
  the zoom field to rescale.
* Decoder. Gram inverse, block structure and redundant orthogonal
  projection. The gain follows from testing on (rescaled) rows of
  the decoder itself; these are localized to single blocks.
* Rounding. Minimize projected error on the compact set of liftable
  sign choices. Test against one-bit flips; sum using the trace.
  Apply this with the decoder.

See the black-hole-formation manuscript, `jbelt` discussion of
prices and rounding. This file concerns the
convexification-and-rounding step with repeated detections, not
the whole iteration or the monitoring of signal errors. As there,
detection by testing linear functionals ensures that the leading
signals have enough room: the desired cancellation lies in their
convexified range. Then pass to actual discrete choices; the price
loss is sufficiently small compared to the gain from repetition.

Here the choices are signs. Quantitatively we implement the first
part by a Gram decoder on a projected row space, the second by
one-bit optimality for a quadratic objective instead of a vertex of
a constrained polytope. So we don't seek the particularly sharp
discrepancy bound from having only few fractional digits left; we
bound error by Cauchy–Schwarz and trace. This short variant works
directly on liftable tables: it requires no infinite-dimensional
separation theorem, affine rank count or attainment of linear
programming vertices over the zoom field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

noncomputable section

section
namespace TabOp
open scoped KArith
open Ultra Function

/-! ## Square invertibility -/

variable {A B R S T : Type}

theorem column_unit [Fintype R] (L : (R → ℝ) →ₗ[ℝ] R → ℝ) (j : R) :
    ∃ x, (∑ k, x k ^ 2) = 1 ∧ ∀ i, i ≠ j → L x i = 0 := by
  classical
  obtain ⟨x,hx,h⟩ : ∃ x, x ≠ 0 ∧ ∀ i, i ≠ j → L x i = 0 := by
    by_cases hi : Injective L
    · obtain ⟨x,e⟩ := LinearMap.surjective_of_injective hi (fun i => if i = j then 1 else 0)
      refine ⟨x, ?_, fun i ne => by rw [e]; exact ite_eq_right ne⟩
      rintro rfl
      simpa using congrFun e j
    · rw [injective_iff_map_eq_zero] at hi
      push Not at hi
      obtain ⟨x,h,hx⟩ := hi
      exact ⟨x,hx,fun _ _ => congrFun h _⟩
  have hp : 0 < ∑ k, x k ^ 2 := by
    rw [Ne, funext_iff] at hx
    obtain ⟨k,hk⟩ := not_forall.mp hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩
  refine ⟨(Real.sqrt (∑ k, x k ^ 2))⁻¹ • x, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · intro i ne
    rw [map_smul, Pi.smul_apply, h i ne, smul_zero]

theorem columns (t : Finset R) (m : R × R → ℝ) :
    ∃ x : R × R → ℝ, ∀ j ∈ t,
      (∑ k ∈ t, x (j, k) ^ 2) = 1 ∧
      (∀ i ∈ t, i ≠ j → (∑ k ∈ t, m (i, k) * x (j, k)) = 0) ∧
      (∀ k ∈ t, |x (j, k)| ≤ |1|) := by
  classical
  let L := Matrix.mulVecLin (Matrix.of (fun i k : t => m (i, k)))
  choose y hp hk using column_unit L
  let x (p : R × R) := if h : p.1 ∈ t ∧ p.2 ∈ t then y ⟨_,h.1⟩ ⟨_,h.2⟩ else 0
  refine ⟨x, fun j hj => ?_⟩
  have key (k : t) : x (j, k) = y ⟨j,hj⟩ k := dite_eq_left ⟨hj,k.2⟩
  have he : (∑ k ∈ t, x (j, k) ^ 2) = 1 := by
    rw [← Finset.sum_coe_sort]
    simp only [key]
    exact hp _
  refine ⟨he, fun i hi ne => ?_, fun k hk => ?_⟩
  · rw [← Finset.sum_coe_sort]
    simp only [key]
    exact hk ⟨j,hj⟩ ⟨i,hi⟩ (fun e => ne (congrArg Subtype.val e))
  · rw [← sq_le_sq, one_pow, ← he]
    exact Finset.single_le_sum (f := fun i => x (j, i) ^ 2) (fun _ _ => sq_nonneg _) hk

section
variable [Zoom] [GenericTheory] [Reps A R] [Tabular A] {M : A → A → K}

theorem unit_solutions (h : Lifts (uncurry M)) :
    ∃ X : A → A → K, Lifts (uncurry X) ∧ ∀ j,
      (∫ᶻ k, (X j k) ^ 2 ∂tabZ A) = 1 ∧
      ∀ i, i ≠ j → mv M (X j) i = 0 := by
  obtain ⟨m,hm⟩ := h
  let x : Hy (R × R → ℝ) := (columns (tableZ A) m).choose
  have hx : Ev (∀ j ∈ tableZ A,
      (∑ k ∈ tableZ A, x (j, k) ^ 2) = 1 ∧
      (∀ i ∈ tableZ A, i ≠ j → (∑ k ∈ tableZ A, m (i, k) * x (j, k)) = 0) ∧
      (∀ k ∈ tableZ A, |x (j, k)| ≤ |1|)) := .of_forall (columns _ _).choose_spec
  obtain ⟨X,hX⟩ : ∃ X : A × A → K, Models X x := by
    refine models_of_tabular x fun p hp => ?_
    obtain ⟨q,hq⟩ := (tabulates (A × A)).sound hp
    have : Moderate (x p) := by
      refine (Moderate.const 1).of_bound (.of_abs_le ?_)
      filter_upwards [hx, hq.fst.mem_tableZ, hq.snd.mem_tableZ] with _ hx hj hk
      exact (hx _ hj).2.2 _ hk
    exact ⟨_,this.reads⟩
  refine ⟨curry X,hX.lifts,fun j => ?_⟩
  have hj := Reads.rep j
  constructor
  · have hh : Models (fun k => X (j,k) ^ 2) (fun k => x (rep j,k) ^ 2) :=
      fun _ _ _ hk => (hX.reads_univ (hj.pair hk)).pow _
    exact hh.reads_tabInt.eq Reads.one
      ((hx.and hj.mem_tableZ).mono fun h => (h.1 _ h.2).1)
  · intro i ne
    have hi := Reads.rep i
    have hh : Models (fun k => M i k * X (j,k)) (fun k => m (rep i,k) * x (rep j,k)) :=
      fun _ _ _ hk =>
        (hm.reads_univ (hi.pair hk)).mul (hX.reads_univ (hj.pair hk))
    have hn : Ev (rep i ≠ rep j) := ev_not.mpr ((hi.eq_iff hj).not.mp ne)
    refine hh.reads_tabInt.eq Reads.zero ?_
    filter_upwards [hx, hi.mem_tableZ, hj.mem_tableZ, hn] with _ hx hi hj hn
    exact (hx _ hj).2.1 _ hi hn

theorem square_inverse (h : Lifts (uncurry M))
    (hk : ∀ u, Lifts u → mv M u = 0 → u = 0) :
    ∃ N, Lifts (uncurry N) ∧ mm M N = eye A ∧ mm N M = eye A := by
  obtain ⟨X,hX,hu⟩ := unit_solutions h
  let d j := mv M (X j) j
  have hd : Lifts d := (h.tabMVFam hX).tabDiag
  have hn (j) : d j ≠ 0 := by
    intro e
    have he : X j = 0 := by
      refine hk _ (hX.tabRow j) (funext fun i => ?_)
      by_cases hij : i = j
      · subst i; exact e
      · exact (hu j).2 i hij
    simpa [he] using (hu j).1
  let Y j := (d j)⁻¹ • X j
  have hY : Lifts (uncurry Y) := (LiftsOn.id.fst.post (hd.inv fun j _ => hn j)).mul hX
  let N := tm Y
  have hN : Lifts (uncurry N) := hY.tabTM
  have hr : mm M N = eye A := by
    funext i j
    change mv M ((d j)⁻¹ • X j) i = _
    rw [mv_smul, Pi.smul_apply, smul_eq_mul]
    by_cases e : i = j
    · subst i
      exact (inv_mul_cancel₀ (hn j)).trans (eye_eq _).symm
    · rw [(hu j).2 i e, mul_zero, eye_ne e]
  refine ⟨N,hN,hr,sub_eq_zero.mp ?_⟩
  have he : mm M (mm N M - eye A) = 0 := by
    rw [mm_sub, ← mm_assoc h hN h, hr, eye_mm, mm_eye, sub_self]
  have hs := (hN.tabMM h).tabSub lifts_eye
  exact funext fun i => funext fun j =>
    congrFun (hk _ (hs.tabCol j) (by rw [← mm_col, he]; rfl)) i
end

section
variable [Zoom] [GenericTheory] [Reps A R] [Tabular A] [Reps B S] [Tabular B]

/-! ## Replication -/

theorem replica_bound {f : A → K} {ρ : A → B} {p q : ℝ}
    (hf : Lifts f) (hr : Lifts ρ) (hc : Low q (tabCard B))
    (h : ∀ j, ∃ i, ρ i = j ∧ Low p (f i)) :
    Low (2*p + q) (dot f f) := by
  classical
  let g j i := if ρ i = j then f i * f i else 0
  have hg : Lifts (uncurry g) :=
    ((LiftsOn.id.snd.post hr).eq LiftsOn.id.fst).if_then_else
      (LiftsOn.id.snd.post (hf.mul hf)) (.const _)
  have h₀ (j i) : 0 ≤ g j i := by
    dsimp only [g]
    split
    · exact mul_self_nonneg _
    · exact le_rfl
  rw [dot, ← tabInt_fiberwise hr (hf.mul hf), add_comm, two_mul]
  refine low_tabInt hc hg.tabInt (fun j => tabInt_nonneg (hg.tabRow j) (h₀ j)) ?_
  intro j
  obtain ⟨i,e,hi⟩ := h j
  have hl : Low (p+p) (g j i) := by unfold g; rw [ite_eq_left e]; exact hi.mul hi
  apply hl.of_abs_le
  rw [abs_of_nonneg (h₀ j i)]
  exact (le_tabInt (hg.tabRow j) (h₀ j) i).trans (le_abs_self _)

/-! ## Pseudoinverse -/

variable {I : Type} {a : A → I} {b : B → I}
variable {G : A → A → K} {V : A → B → K} {W : B → A → K}
variable {unit : (A → K) → Prop} {r : ℝ}

/-- Moore–Penrose inverse in the given blocks. -/
structure Pseudo (a : A → I) (b : B → I) (G : A → A → K) (V : A → B → K)
    (W : B → A → K) : Prop where
  lifts : Lifts (uncurry W)
  blocks : Blocks b a W
  mul : mm V W = G
  range : mm W G = W
  symm : tm (mm W V) = mm W V

namespace Detects

omit [GenericTheory] in
theorem proj (h : Detects a b G V unit r) : IsProj G :=
  ⟨h.lifts_G, h.symm, h.idem⟩

omit [GenericTheory] in
/-- No left kernel on the projected subspace. -/
theorem ker (h : Detects a b G V unit r) {x : A → K}
    (hx : Lifts x) (he : mv G x = x) (hz : mv (tm V) x = 0) :
    x = 0 := by
  funext k
  let i := a k
  let u := cut a i x
  have hu : Lifts u := lifts_cut (h.cuts i) hx
  have hg : mv G u = u := by unfold u; rw [h.blocks_G.mv_cut, he]
  have hv : mv (tm V) u = 0 := by unfold u; rw [h.blocks_V.transpose.mv_cut, hz, cut_zero]
  suffices u = 0 from (cut_eq x (show a k = i from rfl)).symm.trans (congrFun this k)
  by_contra hn
  obtain ⟨c,_,hc⟩ := h.scale i u hu hg (fun _ e => cut_ne _ e) hn
  have hl := h.lower (c • u) ((LiftsOn.const c).mul hu) (by rw [mv_smul,hg]) hc
  exact hl.ne_zero (by rw [mv_smul, hv, smul_zero, dot_zero])

theorem pseudo (h : Detects a b G V unit r) : ∃ W, Pseudo a b G V W := by
  -- Invert the Gram matrix regularized on the complement.
  let J := eye A - G
  have jp : IsProj J := h.proj.compl
  have jv : mm J V = 0 := by unfold J; rw [sub_mm, eye_mm, h.range_V, sub_self]
  have vj : mm (tm V) J = 0 := by
    rw [← jp.symm, ← tm_mm, jv, tm_zero]
  have lv := h.lifts_V
  have lt := lv.tabTM
  let M := mm V (tm V) + J
  have lm : Lifts (uncurry M) := (lv.tabMM lt).tabAdd jp.lifts
  have ms : tm M = M := by unfold M; rw [tm_add, tm_mm, tm_tm, jp.symm]
  have jm : mm J M = J := by
    unfold M
    rw [mm_add, jp.idem, ← mm_assoc jp.lifts lv lt, jv, zero_mm, zero_add]
  have mk x (hx : Lifts x) (e : mv M x = 0) : x = 0 := by
    have jx : mv J x = 0 := by rw [← jm, ← mv_mv jp.lifts lm hx, e, mv_zero]
    apply h.ker hx
    · unfold J at jx
      rw [sub_mv, eye_mv] at jx
      exact (sub_eq_zero.mp jx).symm
    · unfold M at e
      rw [add_mv, jx, add_zero, ← mv_mv lv lt hx] at e
      exact mv_gram_zero lt hx e
  obtain ⟨N,ln,mn,nm⟩ := square_inverse lm mk
  have hp : InversePair M N := ⟨lm,ln,mn,nm⟩
  have ns := hp.symm ms
  have jn : mm J N = J :=
    (congrArg (fun X => mm X N) jm.symm).trans
      (by rw [mm_assoc jp.lifts lm ln, mn, mm_eye])
  have nj : mm N J = J := by rw [← ns, ← jp.symm, ← tm_mm, jn]
  -- The pseudoinverse is VᵀN.
  refine ⟨mm (tm V) N, lt.tabMM ln, ?_, ?_, ?_, ?_⟩
  · have bv := h.blocks_V.transpose
    have bm : Blocks a a M :=
      (h.blocks_V.mul bv).add (Blocks.eye_blocks.sub h.blocks_G)
    exact bv.mul (bm.inverse hp h.cuts)
  · rw [← mm_assoc lv lt ln, show mm V (tm V) = M - J from (add_sub_cancel_right ..).symm,
      sub_mm, mn, jn]
    exact sub_sub_cancel _ _
  · have e : G = eye A - J := (sub_sub_cancel ..).symm
    rw [e, mm_sub, mm_eye, mm_assoc lt ln jp.lifts, nj, vj, sub_zero]
  · rw [tm_mm, tm_mm, ns, tm_tm, mm_assoc lt ln lv]

end Detects

namespace Pseudo

theorem proj (k : Pseudo a b G V W) (lv : Lifts (uncurry V)) :
    IsProj (mm W V) where
  lifts := k.lifts.tabMM lv
  symm := k.symm
  idem := by
    rw [← mm_assoc (k.lifts.tabMM lv) k.lifts lv, mm_assoc k.lifts lv k.lifts, k.mul, k.range]

omit [GenericTheory] in
theorem row_in (k : Pseudo a b G V W) (gs : tm G = G) (j) :
    mv G (W j) = W j := by
  rw [← gs, ← mm_row, k.range]

theorem gain (k : Pseudo a b G V W) (h : Detects a b G V unit r)
    {y : A → K} {s : ℝ}
    (hy : ∀ u, Lifts u → mv G u = u → unit u → Price s (dot u y))
    (j : B) : Price (s + 0.98*r) (mv W y j) := by
  by_cases hz : W j = 0
  · rw [mv_apply, hz, zero_dot]
    exact .zero
  -- Normalize this very row of W as a probe.
  obtain ⟨c,cn,cu⟩ := h.scale (b j) (W j) (k.lifts.tabRow j) (k.row_in h.symm j)
    (fun _ e => k.blocks _ _ e.symm) hz
  have cl : Lifts (c • W j) := (LiftsOn.const c).mul (k.lifts.tabRow j)
  have cg : mv G (c • W j) = c • W j := by rw [mv_smul, k.row_in h.symm]
  have lo := h.lower _ cl cg cu
  have up := h.upper _ cl cg cu j
  -- The squared norm under test is c² times a diagonal entry of WV,
  -- since this is an orthogonal projection.
  rw [mv_smul, ← mm_row] at lo up
  rw [smul_dot, dot_smul, (k.proj h.lifts_V).diag_eq] at lo
  have lc : Low (-(0.98*r)) c := fun hc =>
    lo ((hc.mul_price up).mono (by karith [h.pos]))
  have t := hy _ cl cg cu
  rw [smul_dot] at t
  have q := t.div lc
  rw [sub_neg_eq_add, mul_div_cancel_left₀ _ cn] at q
  exact q

end Pseudo
end

/-! ## Compactness of the sign cube -/

structure Vertex (A : Type) {R : Type} [Reps A R] where
  s : A → Bool
  lifts : Lifts s

namespace Vertex
variable [Reps A R]

instance : Nonempty (Vertex A) := ⟨⟨_,.const true⟩⟩

instance : Reps (Vertex A) (R → Bool) where
  Reads v x := Models v.s x
  exists_reads v := v.lifts
  unique := by
    rintro x ⟨s,_⟩ ⟨t,_⟩ h k
    have e : s = t := funext fun i => (ModelsOn.uniq h k (Set.mem_univ i))
    cases e
    rfl
  congr h e := ModelsOn.congr_raw h e

theorem eval : Lifts (fun p : Vertex A × A => p.1.s p.2) :=
  ⟨fun q => q.1 q.2, fun _ _ x h => ModelsOn.reads_univ (g := x.1) (x := x.2) h.fst h.snd⟩

variable [Zoom] [Tabular A]

theorem compact : CompactZ (Set.univ : Set (Vertex A)) := by
  refine ⟨Set.univ, ?_, fun {v} _ => ⟨_, .of_forall (Set.mem_univ _), .rep v⟩⟩
  intro x _
  obtain ⟨s,h⟩ := models_of_tabular (A := A) (B := Bool) x
    (fun _ _ => ev_const_of_finite _)
  exact ⟨⟨s,h.lifts⟩, Set.mem_univ _, h⟩

theorem minimize [GenericTheory] (E : (A → Bool) → K)
    (h : Lifts (fun v : Vertex A => E v.s)) :
    ∃ s, Lifts s ∧ ∀ t, Lifts t → E s ≤ E t :=
  let ⟨v, _, hv⟩ := compact.exists_isMinOn Set.univ_nonempty h
  ⟨_, v.lifts, fun t ht => hv (Set.mem_univ (⟨t,ht⟩ : Vertex A))⟩

end Vertex

/-! ## Rounding on projections -/

variable [Zoom]

theorem flip_bound {s x p u : K} (hs : s = 1 ∨ s = -1)
    (hx : |x| ≤ 1) (hp : 0 ≤ p)
    (h : 0 ≤ 2*(2*s)*u + (2*s)^2 * p) :
    u * (x - s) ≤ 2*p := by
  obtain ⟨l,r⟩ := abs_le.mp hx
  rcases hs with rfl|rfl
  · karith [l*hp, h*r]
  · karith [r*hp, h*l]

theorem sign_cases (s : A → Bool) (i) : signVec s i = 1 ∨ signVec s i = -1 := by
  unfold signVec
  split
  · exact .inl rfl
  · exact .inr rfl

variable [Reps A R] [Tabular A]

theorem exists_flip {s : A → Bool} (hs : Lifts s) (i : A) :
    ∃ t : A → Bool, Lifts t ∧ signVec t = signVec s - (2*signVec s i) • eye A i := by
  classical
  refine ⟨fun j => if j = i then !(s j) else s j,
    ((LiftsOn.id.eq (.const i)).if_then_else (hs.standard Bool.not) hs), ?_⟩
  funext j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  unfold signVec
  dsimp only
  by_cases e : j = i
  · subst j
    simp only [↓reduceIte, eye_eq]
    cases s i <;> simp <;> karith
  · simp only [ite_eq_right e, eye_ne (Ne.symm e), mul_zero, sub_zero]

variable [GenericTheory]

namespace IsProj

variable {P : A → A → K} {x : A → K}

theorem delta (h : IsProj P) (hx : Lifts x) (c : K) (i) :
    let y := x + c • eye A i
    dot (mv P y) y - dot (mv P x) x = 2*c*mv P x i + c^2*P i i := by
  dsimp only
  rw [mv_add, mv_smul, add_dot, dot_add, dot_add, dot_smul, smul_dot, smul_dot,
    dot_smul, dot_eye, dot_eye, ← h.dot_commute (lifts_eye.tabRow i) hx,
    eye_dot, mv_eye, h.symm]
  karith

theorem min_vertex (h : IsProj P) (hx : Lifts x) :
    ∃ s : A → Bool, Lifts s ∧ ∀ t, Lifts t →
      dot (mv P (x - signVec s)) (x - signVec s) ≤ dot (mv P (x - signVec t)) (x - signVec t) := by
  let f (v : Vertex A) := x - signVec v.s
  have hf : Lifts (uncurry f) := (LiftsOn.id.snd.post hx).sub Vertex.eval.tabSignVec
  exact Vertex.minimize (fun s => dot (mv P (x - signVec s)) (x - signVec s))
    ((h.lifts.tabMVFam hf).tabDot hf)

theorem round (h : IsProj P) (hx : Lifts x) (hb : ∀ i, |x i| ≤ 1) :
    ∃ s : A → Bool, Lifts s ∧
      dot (mv P (x - signVec s)) (mv P (x - signVec s)) ≤ 2 * trace P := by
  obtain ⟨s,hs,hmin⟩ := h.min_vertex hx
  refine ⟨s,hs,?_⟩
  have he : Lifts (x - signVec s) := hx.sub hs.tabSignVec
  rw [h.dot_proj he he, trace, ← integralZ_const_mul]
  refine tabInt_mono ((h.lifts.tabMV he).mul he)
    ((LiftsOn.const 2).mul h.lifts.tabDiag) fun i => ?_
  rw [Pi.sub_apply]
  apply flip_bound (sign_cases s i) (hb i) (h.diag_nonneg i)
  obtain ⟨t,ht,hts⟩ := exists_flip hs i
  rw [← h.delta he, sub_nonneg, sub_add, ← hts]
  exact hmin t ht

end IsProj

/-! ## Measured rounding error -/

theorem dot_price_of_cauchy {x y : A → K} (hx : Lifts x) (hy : Lifts y)
    {p q s : ℝ} (hp : Price p (dot x x)) (hq : Price q (dot y y))
    (hs : s+s ≤ p+q) :
    Price s (dot x y) := by
  have h := ((hp.mul hq).of_le (sq_nonneg _) (dot_cauchy hx hy)).mono hs
  rw [sq] at h
  by_contra hn
  obtain ⟨t,ht,hl⟩ := not_price_iff.mp hn
  exact (hlt ht) (h.le (hl.mul hl))
where
  hlt {t s : ℝ} (ht : t < s) : ¬s+s ≤ t+t := (add_lt_add ht ht).not_ge

variable [Reps B S] [Tabular B]
variable {I : Type} {a : A → I} {b : B → I}
variable {G : A → A → K} {V : A → B → K} {W : B → A → K}
variable {unit : (A → K) → Prop} {r : ℝ}

theorem Pseudo.error_identity (k : Pseudo a b G V W) (h : Detects a b G V unit r)
    {u y : A → K} {z : B → K}
    (hu : Lifts u) (hg : mv G u = u) (hy : Lifts y) (hz : Lifts z) :
    dot u (y - mv V z) =
      dot (mv (tm V) u) (mv (mm W V) (mv W y - z)) := by
  have lv := h.lifts_V
  have lp := k.lifts.tabMM lv
  have e : Lifts (mv W y - z) := (k.lifts.tabMV hy).sub hz
  rw [← dot_mv lv hu (lp.tabMV e), mv_mv lv lp e,
    ← mm_assoc lv k.lifts lv, k.mul, h.range_V,
    mv_sub, mv_mv lv k.lifts hy, k.mul,
    dot_sub, dot_sub, h.proj.dot_commute hu hy, hg]

theorem round_sign (h : Detects a b G V unit r)
    (ha : Price (-0.001*r) (tabCard A)) (hb : Price (-1.09*r) (tabCard B))
    {y : A → K} (ly : Lifts y)
    (hy : ∀ u, Lifts u → mv G u = u → unit u → Price (-0.9*r) (dot u y)) :
    ∃ s, Lifts s ∧ ∀ u, Lifts u → mv G u = u → unit u →
      Price (-0.55*r) (dot u (y - mv V (signVec s))) := by
  obtain ⟨W,k⟩ := h.pseudo
  let P := mm W V
  let x := mv W y
  have hp : IsProj P := k.proj h.lifts_V
  have lx : Lifts x := k.lifts.tabMV ly
  have hx (j) : |x j| ≤ 1 :=
    mon_zero ▸ ((k.gain h hy j).high (by karith [h.pos])).abs_lt_mon.le
  obtain ⟨s,ls,he⟩ := hp.round lx hx
  refine ⟨s,ls,fun u hu hg ht => ?_⟩
  rw [k.error_identity h hu hg ly ls.tabSignVec]
  have tr : trace P = trace G :=
    (trace_mm_comm k.lifts h.lifts_V).trans (congrArg trace k.mul)
  have t := ha.of_le h.proj.trace_nonneg h.proj.trace_le
  rw [← tr] at t
  have le : Lifts (mv P (x - signVec s)) :=
    hp.lifts.tabMV (lx.sub ls.tabSignVec)
  have lv := h.lifts_V.tabTM.tabMV hu
  have px := h.upper _ hu hg ht
  exact dot_price_of_cauchy lv le
    (price_tabInt hb (lv.mul lv) (fun j => (px j).mul (px j)))
    (((Price.ofNat 2).mul t).of_le (dot_nonneg le) he)
    (by karith [h.pos])

end TabOp
end

section

open TabOp

public theorem makeTableTheory [GenericTheory] : TableTheory where
  square_inv := square_inverse
  replica := replica_bound
  decoder h :=
    let ⟨_,k⟩ := h.pseudo
    ⟨_,k.lifts,k.blocks,k.mul,k.range,k.symm,fun _ _ _ => k.gain h⟩
  sign_round := round_sign

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.makeTableTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
