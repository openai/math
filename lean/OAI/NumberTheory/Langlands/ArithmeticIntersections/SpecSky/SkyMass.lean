module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Sky
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.RealGrid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Selectors
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SkyBasic
import OAI.NumberTheory.Langlands.FourierConj

/-!
# Atom mass estimates via real grids
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate



namespace SpecSky

open Matrix
open scoped Analysis.Langlands.Frobenius InnerProductSpace

section

variable {n : Type*} [Fintype n]

structure UnitProj (A : Matrix n n ℂ) : Prop where
  sq : A * A = A
  herm : Aᴴ = A
  tr : A.trace = 1

theorem trSq (A : Matrix n n ℂ) :
    ‖A‖^2 = (A * Aᴴ).trace.re := by
  rw [trace_square, ← Complex.ofReal_pow, Complex.ofReal_re]

variable {A B : Matrix n n ℂ}

theorem UnitProj.norm_sq (h : UnitProj A) : ‖A‖^2 = 1 := by
  rw [trSq, h.herm, h.sq, h.tr, Complex.one_re]

/-- Second-vs-fourth trace bound for a sum of two trace-one projections. -/
theorem fourth (h : UnitProj A) (k : UnitProj B) :
    0 < ‖A+B‖^2 ∧ (‖A+B‖^2)^2 ≤ 2 * ‖(A+B)*(A+B)‖^2 := by
  let c := (A*B).trace.re
  have c₁ : 0 ≤ c := by
    have := sq_nonneg ‖A*B‖
    rwa [trSq, conjTranspose_mul, k.herm, h.herm, ← mul_assoc,
      mul_assoc A B B, k.sq, trace_mul_comm, ← mul_assoc, h.sq] at this

  have c₂ : c ≤ 1 := by
    have := sq_nonneg ‖A-B‖
    rw [trSq, conjTranspose_sub, h.herm, k.herm, sub_mul, mul_sub, mul_sub, h.sq, k.sq,
      trace_sub, trace_sub, trace_sub, h.tr, k.tr, trace_mul_comm B A] at this
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have e : ‖A+B‖^2 = 2 + 2*c := by
    rw [trSq, conjTranspose_add, h.herm, k.herm, add_mul, mul_add, mul_add, h.sq, k.sq,
      trace_add, trace_add, trace_add, h.tr, k.tr, trace_mul_comm B A]
    simp only [Complex.add_re, Complex.one_re, c]
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  let D := A*B+B*A
  have g : (D*(A+B)).trace.re = 4*c := by
    unfold D
    rw [add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_cycle A B A,
      trace_mul_cycle B A B, mul_assoc A B B, mul_assoc B A A, h.sq, k.sq, trace_mul_comm B A]
    simp only [Complex.add_re, c]
    ring
  have add_sq (X Y : Matrix n n ℂ) (hx : Xᴴ = X) (hy : Yᴴ = Y) :
      ‖X+Y‖^2 = ‖X‖^2 + ‖Y‖^2 + 2 * (Y*X).trace.re := by
    rw [trSq, trSq, trSq, conjTranspose_add, hx, hy, add_mul, mul_add, mul_add,
      trace_add, trace_add, trace_add, trace_mul_comm X Y]
    simp only [Complex.add_re]
    ring
  have e₂ : (A+B)*(A+B) = (A+B) + D := by
    rw [add_mul, mul_add, mul_add, h.sq, k.sq]
    unfold D
    abel
  have d : Dᴴ = D := by simp [D,h.herm,k.herm,add_comm]
  rw [e₂, add_sq _ _ (by rw [conjTranspose_add,h.herm,k.herm]) d, e, g]
  nlinarith [sq_nonneg ‖D‖]

def projector (v : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  vecMulVec v.ofLp (star v.ofLp)

theorem projector_trace [DecidableEq n] (v : EuclideanSpace ℂ n) (R : Matrix n n ℂ) :
    (projector v * R).trace = ⟪v, toEuclideanLin R v⟫_ℂ := by
  rw [trace_mul_comm, projector, mul_vecMulVec, trace_vecMulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

theorem projector_unit (v : EuclideanSpace ℂ n) (hv : ‖v‖ = 1) : UnitProj (projector v) := by
  have e : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hv]
    simp
  constructor
  · rw [projector, vecMulVec_mul_vecMulVec, e, one_smul]
  · rw [projector, conjTranspose_vecMulVec, star_star]
  · rw [projector, trace_vecMulVec, dotProduct_comm,e]

end

variable {G : Type*} [Group G] [TopologicalSpace G] {X Y : UDual G}

theorem real_proj (hr : HasRealType X) :
    ∃ A : X.Mat, UnitProj A ∧ ∀ g, conj (X.poly A g) = X.poly A g := by
  obtain ⟨J,hJ,add,smul,norm,act⟩ := hr
  have : NeZero X.dim := ⟨X.dim_pos.ne'⟩
  obtain ⟨w,hwn⟩ := exists_ne (0 : X.Space)
  obtain ⟨u,hu,hn⟩ : ∃ u, J u = u ∧ u ≠ 0 := by
    by_cases hz : w + J w = 0
    · exact ⟨Complex.I • w, by rw [smul, Complex.conj_I,
        show J w = -w by rw [eq_neg_iff_add_eq_zero,add_comm,hz]]; simp, smul_ne_zero Complex.I_ne_zero hwn⟩
    · exact ⟨w + J w, by rw [add, hJ, add_comm], hz⟩
  let v := ((‖u‖⁻¹:ℝ):ℂ) • u
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn]
  have eq : J v = v := by simp only [v, smul, hu, Complex.conj_ofReal]
  refine ⟨projector v, projector_unit v hv, fun g => ?_⟩
  rw [UDual.poly_apply, map_mul, map_natCast, projector_trace]

  let z := X.act g v
  have hz : J z = z := by rw [show z = X.act g v from rfl, act, eq]
  suffices conj ⟪v,z⟫_ℂ = ⟪v,z⟫_ℂ from congrArg ((X.dim:ℂ) * ·) this
  have h := congrArg (· ^ 2) (norm (v + Complex.I • z))
  rw [add, eq, smul, hz, Complex.conj_I, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ),
    inner_smul_right, inner_smul_right] at h
  simp at h
  exact Complex.conj_eq_iff_im.mpr (by linarith)

theorem exists_proj (X : UDual G) : ∃ A : X.Mat, UnitProj A :=
  ⟨_, projector_unit (EuclideanSpace.single ⟨0,X.dim_pos⟩ 1) (by simp)⟩

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem proj_partner {A : X.Mat} (h : UnitProj A)
    (hc : ∀ g, conj (X.char g) = Y.char g) :
    ∃ B : Y.Mat, UnitProj B ∧ ∀ g, conj (X.poly A g) = Y.poly B g := by
  let B := Y.fourier (fun g => conj (X.poly A g))
  have e : X.urep.ConjPair Y.urep A B := by
    have v := URep.conjPair_fourier X.urep Y.urep (integrable_haarProb_continuous
      (X.poly A).continuous)
    change X.urep.ConjPair Y.urep (X.fourier (X.poly A)) B at v
    rwa [UDual.fourier_poly] at v
  refine ⟨B, ⟨?_,?_,?_⟩,fun g => ?_⟩
  · have v := e.mul e
    rw [h.sq] at v
    exact v.right_unique hc e
  · have v := e.star
    rw [show star A = A from h.herm] at v
    exact v.right_unique hc e
  · rw [← e.trace hc, h.tr, map_one]
  · have hd : X.dim = Y.dim := by
      simpa [UDual.char, URep.char, UDual.dim] using hc 1
    rw [UDual.poly_apply, UDual.poly_apply, map_mul, map_natCast, hd]
    exact congrArg ((Y.dim:ℂ) * ·) ((e.mul (.ρ g)).trace hc)


variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable (s : SpecSky E S h)

theorem wt_mate (p) : s.wt (mate p) = s.wt p := by
  rw [wt, wt, mate_dim, ← s.reflect p.1 _ (fun g => (mate_char p g).symm)]
  rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg
    (measurableSet_singleton _),
    show Neg.neg ⁻¹' {(mate p).2} = {p.2} by ext; simp [mate]]

open scoped Classical Real

theorem wt_pos (p) (hp : 0 < s.M p.1 {p.2}) : 0 < s.wt p := by
  have d := p.1.dim_pos
  unfold wt
  exact mul_pos (by positivity) (ENNReal.toReal_pos hp.ne' (measure_singleton_lt_top.ne))

variable [SecondCountableTopology G] [T2Space G]

theorem bound_grid {T} (ht : closedSet T) (x : Grid G)
    (hx : Supported x T)
    (hr : ∀ p ∈ T, ∀ g, conj (p.1.poly (x p) g) = (mate p).1.poly (x (mate p)) g) :
    ∑ p ∈ T, s.wt p * ‖x p * x p‖^2 ≤ (∑ p ∈ T, s.wt p * ‖x p‖^2)^2 := by
  have xr : RealGrid x := by
    intro p g
    by_cases hp : p ∈ T
    · exact (hr p hp g).symm
    · rw [hx p hp, hx _ (mt (ht p).mp hp)]
      simp
  have xx : Supported (x*x) T := fun p hp => by change x p * x p = 0; rw [hx _ hp, mul_zero]
  have h := s.exact_energy.q_mul (s.selects x T xr hx ht)
  rw [← pow_two (s.q x), hx.sum_q, xx.sum_q] at h
  exact h

theorem bound_single (p : StarIndex G) (hp : mate p = p)
    (A : p.1.Mat) (hr : ∀ g, conj (p.1.poly A g) = p.1.poly A g) :
    s.wt p * ‖A*A‖^2 ≤ (s.wt p * ‖A‖^2)^2 := by
  let x : Grid G := Pi.single p A
  have ht : closedSet {p} := fun q => by
    simp only [Finset.mem_singleton]
    exact ⟨fun e => by rw [← mate_mate q, e, hp], fun e => by rw [e, hp]⟩
  have h := s.bound_grid ht x (fun q hq => Pi.single_eq_of_ne (by simpa using hq) _)
    (by intro q hq g; obtain rfl := Finset.mem_singleton.mp hq; rw [hp]; simpa [x] using hr g)
  simpa [x] using h

theorem bound_pair (p : StarIndex G) (hp : p ≠ mate p) :
    2 * s.wt p ≤ (2 * s.wt p)^2 := by
  obtain ⟨A,hA⟩ := exists_proj p.1
  obtain ⟨B,hB,f⟩ := proj_partner hA (fun g => (mate_char p g).symm)
  let x : Grid G := Pi.single p A + Pi.single (mate p) B
  have xp : x p = A := by simp [x,Pi.single_eq_of_ne hp]
  have xm : x (mate p) = B := by simp [x,Pi.single_eq_of_ne hp.symm]
  have ht : closedSet {p,mate p} := by simpa [close] using closed_close {p}
  have h := s.bound_grid ht x (by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hq
    simp [x,Pi.single_eq_of_ne hq.1,Pi.single_eq_of_ne hq.2]) (by
      intro q hq g
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl
      · rw [xp,xm,f]
      · rw [mate_mate,xp,xm,← f]
        simp)
  simpa [Finset.sum_pair hp, xp,xm,hA.sq,hB.sq,hA.norm_sq,hB.norm_sq,
    wt_mate, ← two_mul] using h

theorem bound_all (p : StarIndex G) (pos : 0 < s.wt p) :
    1 ≤ 2 * s.wt p := by
  by_cases hp : p = mate p
  · obtain ⟨A,hA⟩ := exists_proj p.1
    obtain ⟨B,hB,f⟩ := proj_partner (Y := p.1) hA (fun g => by
      have k := mate_char p g
      rw [← hp] at k; exact k.symm)
    have e := s.bound_single p hp.symm (A+B) (by
      intro g
      rw [UDual.poly_add, ContinuousMap.add_apply, map_add, ← f]
      simp [add_comm])
    obtain ⟨npos,four⟩ := fourth hA hB
    apply le_of_mul_le_mul_right _ (mul_pos pos (sq_pos_of_pos npos))
    nlinarith only [mul_le_mul_of_nonneg_left four pos.le, e]
  · exact le_of_mul_le_mul_right (by nlinarith [s.bound_pair p hp]) pos

theorem bound_real (X : UDual G) (hr : HasRealType X) (pos : 0 < s.wt (X,0)) :
    1 ≤ s.wt (X,0) := by
  obtain ⟨A,hA,r⟩ := real_proj hr
  have hp : mate (X,0) = (X,0) := by
    apply Prod.ext _ (neg_zero)
    obtain ⟨B,hB,f⟩ := proj_partner hA (fun g => (mate_char (X,0) g).symm)
    have e : X.poly A = (mate (X,0)).1.poly B :=
      ContinuousMap.ext fun g => by rw [← f,r]
    by_contra ne
    have z := X.fourier_poly A
    rw [e,X.fourier_poly_ne (Ne.symm ne)] at z
    have := hA.tr
    rw [← z, trace_zero] at this
    exact zero_ne_one this
  have e := s.bound_single _ hp A r
  rw [hA.sq,hA.norm_sq,mul_one] at e
  exact le_of_mul_le_mul_right (by nlinarith [e]) pos

public theorem heavy : s.Heavy where
  mass X t pos := by
    have h := s.bound_all (X,t) (s.wt_pos _ pos)
    unfold wt at h
    field_simp at h
    linarith
  mass_zero X r pos := by
    have h := s.bound_real X r (s.wt_pos _ pos)
    unfold wt at h
    field_simp at h
    linarith

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
