module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Reduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Uniform
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Tate

/-!
# Uniform density on projected sheets

Nowhere-zero Tate restrictions are units among Tate restrictions by
the Nullstellensatz. Thus closure gives an arena; then approximate
Tate by polynomials.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

namespace Projection

open AlgebraicGeometry.Langlands

open Polynomial Study

variable {p : ℕ} [Fact p.Prime]
variable {S : Study (Tilt p (Cp p))} {A : S.Star} {L : Sheet A}
variable (π : Projection L)
local notation "I" => Option Bool
local notation "R" => TateAlg (Option Bool) (Cp p)

private def coord (x : SheetDom A) : I → Cp p
  | none => π.t x
  | some false => L.z x
  | some true => L.u x

private lemma integral (x : SheetDom A) : ∀ i, ‖coord π x i‖ ≤ 1
  | none => π.norm_t x
  | some false => L.norm_z x
  | some true => L.norm_u x

private def ev (x : SheetDom A) : R →ₐ[Cp p] Cp p :=
  TateAlg.eval _ (coord π x) (fun i => .of_norm_le_one (integral π x i))

private lemma ev_X (x : SheetDom A) (i) : ev π x (TateAlg.X i) = coord π x i :=
  TateAlg.eval_X ..

private lemma bound (x : SheetDom A) (f) : ‖ev π x f‖ ≤ ‖f‖ :=
  TateAlg.norm_eval_le _ _ _ (integral π x) _

private lemma lift (F : Polynomial (Cp p)[X]) (i j : I) :
    ∃ f, ∀ h : R →ₐ[Cp p] Cp p,
      h f = (baseEval F (h (TateAlg.X i))).eval (h (TateAlg.X j)) := by
  refine ⟨∑ k ∈ Finset.range (F.natDegree + 1),
    (∑ l ∈ Finset.range ((F.coeff k).natDegree + 1),
      algebraMap _ _ ((F.coeff k).coeff l) * TateAlg.X i ^ l) * TateAlg.X j ^ k, fun h => ?_⟩
  rw [baseEval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [map_sum, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_map, coe_evalRingHom, eval_eq_sum_range]

private lemma unit (f : R) (hf : ∀ x, ev π x f ≠ 0) :
    ∃ g, ∀ x, ev π x g = (ev π x f)⁻¹ := by
  let J : Ideal R :=
    { carrier := {a | ∃ b, ∀ x, ev π x a = ev π x f * ev π x b}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a a' ⟨b,h⟩ ⟨b',h'⟩
        exact ⟨b+b',by simp [h,h',mul_add]⟩
      smul_mem' := by
        rintro c a ⟨b,h⟩
        exact ⟨c*b,fun x => by rw [smul_eq_mul, map_mul, map_mul, h, mul_left_comm]⟩ }
  by_cases hJ : J = ⊤
  · have hm : (1 : R) ∈ J := by rw [hJ]; trivial
    obtain ⟨g,hg⟩ := hm
    refine ⟨g,fun x => ?_⟩
    exact mul_left_cancel₀ (hf x) (by rw [← hg,map_one,mul_inv_cancel₀ (hf x)])
  obtain ⟨z,hz,h⟩ := tate_exists_zero J hJ
  have transfer (F : Polynomial (Cp p)[X]) (i j : I)
      (he : ∀ x, (baseEval F (coord π x i)).eval (coord π x j) = 0) :
      (baseEval F (z i)).eval (z j) = 0 := by
    obtain ⟨g,hg⟩ := lift F i j
    have hm : g ∈ J := ⟨0,fun x => by rw [hg, ev_X, ev_X, he, map_zero, mul_zero]⟩
    have := h g hm
    rwa [hg,TateAlg.eval_X,TateAlg.eval_X] at this
  obtain ⟨x,h₀,h₁,h₂⟩ := π.surj (hz none)
    (transfer π.P none (some false) π.equation)
    (transfer L.F (some false) (some true) L.equation)
  have eq : coord π x = z := by
    ext (_|(_|_))
    · exact h₀
    · exact h₁
    · exact h₂
  subst z
  exact (hf x (h f ⟨1,by simp⟩)).elim

private def Uniform (f : SheetDom A → Cp p) :=
  ∀ ε : ℝ, 0 < ε → ∃ g, ∀ x, dist (f x) (ev π x g) ≤ ε

private lemma bdd {f} (h : Uniform π f) : ∃ M, 0 < M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨g,hg⟩ := h 1 zero_lt_one
  exact ⟨max 1 ‖g‖,by positivity,fun x => Ultra.via
    ((hg x).trans (le_max_left ..)) ((bound π x g).trans (le_max_right ..))⟩

private def arena : Arena (Cp p) (SheetDom A) where
  Reg := Uniform π
  bdd h := by obtain ⟨M,-,b⟩ := bdd π h; exact ⟨M,b⟩
  const x ε hε := ⟨algebraMap _ _ x, fun _ => by simpa using hε.le⟩
  approx h ε hε := by
    obtain ⟨g,hg,hd⟩ := h ε hε
    obtain ⟨q,hq⟩ := hg ε hε
    exact ⟨q,fun x => Ultra.trans (hd x) (hq x)⟩
  add hf hg ε hε := by
    obtain ⟨u,hu⟩ := hf ε hε
    obtain ⟨v,hv⟩ := hg ε hε
    exact ⟨u+v,fun x => by rw [map_add]; exact Ultra.dist_add (hu x) (hv x)⟩
  mul hf hg ε hε := by
    obtain ⟨M,hM,b⟩ := bdd π hf
    obtain ⟨v,hv⟩ := hg (ε/M) (by positivity)
    obtain ⟨N,hN⟩ := exists_gt ‖v‖
    have pn := (norm_nonneg _).trans_lt hN
    obtain ⟨u,hu⟩ := hf (ε/N) (by positivity)
    refine ⟨u*v,fun x => ?_⟩
    rw [map_mul]
    exact Ultra.dist_mul
      ((mul_le_mul_of_nonneg_right (b x) dist_nonneg).trans ((le_div_iff₀' hM).mp (hv x)))
      ((mul_le_mul_of_nonneg_left ((bound π x v).trans hN.le) dist_nonneg).trans
        ((le_div_iff₀ pn).mp (hu x)))
  inv {f c} hf hc h ε hε := by
    obtain ⟨g,hg⟩ := hf (min (c/2) (ε*(c*c))) (by positivity)
    have eq x : ‖ev π x g‖ = ‖f x‖ := Ultra.norm_eq
      ((dist_comm ..).trans_lt (((hg x).trans (min_le_left ..)).trans_lt
        ((half_lt_self hc).trans_le (h x))))
    have pos x := hc.trans_le (h x)
    have nz x : ev π x g ≠ 0 := norm_pos_iff.mp ((eq x).symm ▸ pos x)
    obtain ⟨q,hq⟩ := unit π g nz
    refine ⟨q,fun x => ?_⟩
    rw [hq, dist_inv_inv₀ (norm_pos_iff.mp (pos x)) (nz x), eq,
      div_le_iff₀ (mul_pos (pos x) (pos x))]
    exact ((hg x).trans (min_le_right ..)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (h x) (h x) hc.le (norm_nonneg _)) hε.le)

private lemma control_coord (i) : ∃ n, π.Control n (fun x => coord π x i) := by
  rcases i with _|(_|_)
  · exact ⟨_,π.control_t⟩
  · exact ⟨_,π.control_z⟩
  · exact ⟨_,π.control_u⟩

private lemma control_poly (P : MvPolynomial I (Cp p)) :
    ∃ n, π.Control n (fun x => ev π x (TateAlg.ofPoly P)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [TateAlg.ofPoly_C, AlgHom.commutes]
    exact ⟨0,.const _⟩
  | add _ _ hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨m,hm⟩ := hq
    simp only [map_add]
    exact ⟨max n m, (hn.mono (le_max_left ..)).add (hm.mono (le_max_right ..))⟩
  | mul_X _ i h =>
    obtain ⟨_,h⟩ := h
    obtain ⟨_,hi⟩ := control_coord π i
    simp only [map_mul,TateAlg.ofPoly_X,ev_X]
    exact ⟨_,h.mul hi⟩

lemma approx_synth {f} (h : L.Reg f) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q, ∀ x, dist (f x) (π.synth Q x) ≤ ε := by
  have co i : (arena π).Reg (fun x => coord π x i) :=
    fun _ hd => ⟨TateAlg.X i,fun x => by rw [ev_X,dist_self]; exact hd.le⟩
  obtain ⟨g,hg⟩ := L.generates (arena π) (co (some false)) (co (some true)) h ε hε
  obtain ⟨_,⟨P,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (TateAlg.denseRange_ofPoly g) ε hε
  obtain ⟨_,hp⟩ := control_poly π P
  obtain ⟨Q,-,he⟩ := hp.form
  refine ⟨Q,fun x => Ultra.trans (hg x) ?_⟩
  rw [← he, dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hd
  exact (bound π x _).trans hd.le

end Projection

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
