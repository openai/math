module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Bezoutian
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection.Density

/-!
# Two-denominator division on a sheet

Suppose h not regular but hf and hg regular, where f and g are regular with
uniformly separated vanishing. Fix polynomial approximations P,Q of f,g
in projection coordinates. Enlarge coordinates with error variables u,v
such that f=P+εu, g=Q+εv. The ideal of Tate functions whose restriction
multiplied by h is regular is proper, so has a zero. Its first coordinates
lift to an actual point on the sheet, where P,Q are then small; contradiction.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open AlgebraicGeometry.Langlands

open Filter Topology

open Study Polynomial
variable {p : ℕ} [Fact p.Prime]
local notation "K" => Cp p
variable {S : Study (Tilt p (Cp p))} {A : S.Star}

private lemma lift₂ (F : Polynomial K[X]) (i j : Fin 5) :
    ∃ H : TateAlg (Fin 5) K, ∀ e : TateAlg (Fin 5) K →ₐ[K] K,
      e H = (baseEval F (e (TateAlg.X i))).eval (e (TateAlg.X j)) := by
  refine ⟨∑ n ∈ Finset.range (F.natDegree+1),
    (∑ m ∈ Finset.range ((F.coeff n).natDegree+1),
      algebraMap _ _ ((F.coeff n).coeff m) * TateAlg.X i ^ m) * TateAlg.X j ^ n, fun e => ?_⟩
  rw [baseEval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [map_sum, map_mul, map_pow, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_map, coe_evalRingHom, eval_eq_sum_range]

private lemma residual {L : Sheet A} (π : Projection L) {f} (hf : L.Reg f)
    {a : K} (ha : 0 < ‖a‖) :
    ∃ u : SheetDom A → K, L.Reg u ∧ (∀ s, ‖u s‖ ≤ 1) ∧
      ∃ H, ∀ s (e : TateAlg (Fin 5) K →ₐ[K] K),
        e (TateAlg.X 0) = π.t s → e (TateAlg.X 1) = L.z s → e (TateAlg.X 2) = L.u s →
        f s = e H + a * u s := by
  obtain ⟨Q,hQ⟩ := π.approx_synth hf ha
  refine ⟨fun s => (f s - π.synth Q s) * a⁻¹,
    L.arena.mul (L.arena.sub hf (L.arena.sum fun _ _ => L.arena.mul
      (L.arena.mul (L.arena.pow L.reg_z _) (L.arena.pow L.reg_u _))
      (L.arena.poly_eval π.reg _))) (L.arena.const _), fun s => ?_, ?_⟩
  · rw [norm_mul,norm_inv,← div_eq_mul_inv,div_le_one ha,← dist_eq_norm]
    exact hQ s
  · refine ⟨∑ b, TateAlg.X 1 ^ b.1.val * TateAlg.X 2 ^ b.2.val *
      ∑ m ∈ Finset.range ((Q b).natDegree+1),
        algebraMap _ _ ((Q b).coeff m) * TateAlg.X 0 ^ m, fun s e h₀ h₁ h₂ => ?_⟩
    dsimp only
    rw [mul_comm _ a⁻¹, ← mul_assoc a, mul_inv_cancel₀ (norm_pos_iff.mp ha), one_mul]
    simp only [map_sum,map_mul,map_pow,AlgHom.commutes,h₀,h₁,h₂,
      Algebra.algebraMap_self,RingHom.id_apply,
      Projection.synth,Projection.term,eval_eq_sum_range,add_sub_cancel]

lemma Sheet.divides (L : Sheet A) : L.arena.Divides := by
  intro f g h hf hg hf' hg' r hr hd
  rcases isEmpty_or_nonempty (SheetDom A) with hem | ⟨⟨s⟩⟩
  · convert L.arena.const 0
  obtain ⟨π,-⟩ := projection L s Set.univ isOpen_univ (Set.subset_univ _)
  obtain ⟨a,ha,ha'⟩ := NormedField.exists_norm_lt K hr
  obtain ⟨u,ru,nu,F,hF⟩ := residual π hf ha
  obtain ⟨v,rv,nv,G,hG⟩ := residual π hg ha
  let c s : Fin 5 → K := ![π.t s,L.z s,L.u s,u s,v s]
  have hc s i : ‖c s i‖ ≤ 1 := by
    fin_cases i
    · exact π.norm_t s
    · exact L.norm_z s
    · exact L.norm_u s
    · exact nu s
    · exact nv s
  have rc i : L.Reg (fun s => c s i) := by
    fin_cases i
    · exact π.reg
    · exact L.reg_z
    · exact L.reg_u
    · exact ru
    · exact rv
  by_contra hn
  let e s := TateAlg.eval K (c s) (fun i => .of_norm_le_one (hc s i))
  have eX s i : e s (TateAlg.X i) = c s i := TateAlg.eval_X ..
  obtain ⟨x,hx,hz⟩ := Arena.div_zero e (Arena.reg_tate c hc rc) hn
  let φ := TateAlg.eval K x (fun i => .of_norm_le_one (hx i))
  have phi i : φ (TateAlg.X i) = x i := TateAlg.eval_X ..
  have eqn (P : Polynomial K[X]) i j
      (he : ∀ s, (baseEval P (c s i)).eval (c s j) = 0) :
      (baseEval P (x i)).eval (x j) = 0 := by
    obtain ⟨H,hH⟩ := lift₂ P i j
    rw [← phi i, ← phi j, ← hH]
    apply hz
    simp only [hH,eX,he,mul_zero]
    exact L.arena.const _
  obtain ⟨w,hw₀,hw₁,hw₂⟩ := π.surj (hx 0) (eqn _ 0 1 π.equation) (eqn _ 1 2 L.equation)
  have small (f) (hh : L.Reg (h*f)) (i : Fin 5) (F)
      (he : ∀ s, f s = e s F + a * c s i)
      (hw : f w = φ F + a * c w i) : ‖f w‖ ≤ ‖a‖ := by
    have zero : φ (F + algebraMap _ _ a * TateAlg.X i) = 0 := by
      apply hz
      simp only [map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,eX,← he]
      exact hh
    simp only [map_add,map_mul,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,phi] at zero
    rw [hw,eq_neg_of_add_eq_zero_left zero]
    apply Ultra.add _ (Ultra.right le_rfl (hc w i))
    rw [norm_neg]
    exact Ultra.right le_rfl (hx i)
  rw [← phi] at hw₀ hw₁ hw₂
  exact ha'.not_ge ((hd w).trans (max_le
    (small f hf' 3 F (fun s => hF s _ (eX s 0) (eX s 1) (eX s 2))
      (hF w φ hw₀.symm hw₁.symm hw₂.symm))
    (small g hg' 4 G (fun s => hG s _ (eX s 0) (eX s 1) (eX s 2))
      (hG w φ hw₀.symm hw₁.symm hw₂.symm))))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
