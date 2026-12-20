module
public import OAI.NumberTheory.BSD.C05.Frame.Perturb.Matrix
public import OAI.NumberTheory.BSD.C05.Frame.StudioAPI
import OAI.NumberTheory.BSD.C05.Frame.Perturb.Bundle
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory WithLp
namespace OAI.NumberTheory.BSD.GFrame.Perturb
open Matrix
open scoped Matrix.Norms.Frobenius
open HeckeWeil.AR
open scoped RealInnerProductSpace
set_option synthInstance.maxSize 512
open Filter
open scoped Studio.Fast

section
variable [Palette]

private theorem res_lip {T : Studio} (s : T.State) (x y : s.F) :
    dist (s.res x) (s.res y) ≤ dist x y := by
  rw [Real.dist_eq]
  cash [s.res_triangle x y,s.res_triangle y x,dist_comm x y]

private theorem Bundle.centralize [Refinery] {m : ℕ} [NeZero m] {T : Studio} {s : T.State}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {B δ L σ η κ : ℝ} (P : Bundle m E s.F B δ L)
    (hk : 0 < κ) (hsmall : κ ≤ 1)
    (w : Params m B δ L σ η) (hc : cost m B L σ η ≤ κ)
    {X : T.P.Swatch} (hX : 0 ≤ X)
    (ok : ∀ A, s.ok (P.f A))
    (hY : ∀ A, P.Y A = s.prox X (P.f A)) :
    ∃ (t : T.State) (r : Travel s t),
      size (t.G X) ≤ √κ*L + κ ∧
      av (white (Fin m)) (fun x => t.res (r.move (P.f ((m:ℝ)⁻¹ • vecMulVec x x)))^2)
        ≤ 36*κ := by
  obtain ⟨n,hn⟩ := P.select hk hsmall w hc
  have bnd : 0 ≤ B*m := by cash only [w.b]
  obtain ⟨tmax,hmax,tangent⟩ := (nhdsGT_basis 0).eventually_iff.mp
    (Refinery.tangent n bnd hk)
  obtain ⟨h,A,Q,hh,hh',hQ,hd,goal⟩ := hn tmax hmax
  have close (i) :
      dist (P.f (A+h • Q i)) (P.f A) ≤ h * size (P.f (Q i)) := by
    refine (P.fdist ..).trans_eq ?_
    rw [map_add,map_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hh,P.fsize]
  obtain ⟨t,r,slope,err⟩ := tangent (show h ∈ Set.Ioo _ _ from ⟨hh,hh'⟩) s hX
    (Fintype.card_fin n).le (P.f A) (fun i => P.f (A+h • Q i)) (fun i => P.f (Q i))
    (ok _) (fun i => ok _) (fun i => (P.fsize _).le.trans (hQ i)) close
  rw [hY] at hd
  refine ⟨t,r,slope.trans (add_le_add hd le_rfl),
    goal (fun M => t.res (r.move (P.f M))) ?_ ?_ ?_⟩
  · intro a ha M; rw [P.radial ha,r.move_dil ha,t.res_dil ha]
  · intro M N
    exact (res_lip t _ _).trans ((r.dist_move ..).trans (P.fdist ..))
  · intro i
    rw [P.D_eq hh,hY,hY,← P.fsize,add_comm κ]
    exact err i

variable {T : Studio} (s : T.State) {X : T.P.Swatch} {L : ℝ}

private theorem slope_scale (hX : 0 ≤ X) (hl : 0 ≤ L) :
    size (s.G (L • X)) = L * size (s.G X) := by
  rw [s.G_smul hl hX,size_dil hl]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem upper (hX : 0 ≤ X) {R : ℝ} (hR : size (s.G X) ≤ R)
    {x : s.F} (ok : s.ok x) (v : E) (hx : size x = ‖v‖) :
    pair (s.prox X x) x - ⟪v, v⟫ + dist (s.prox X x) x ^ 2 ≤ R*size (s.prox X x) := by
  refine le_trans ?_ ((s.D_le hX (s.ok_prox hX ok)).trans
    (mul_le_mul_of_nonneg_right hR (size_nonneg _)))
  rw [real_inner_self_eq_norm_sq,dist_sq_eq,hx,pair_comm]
  cash only [s.prox_hit hX ok]

private theorem lower (hX : 0 ≤ X) (hl : 0 ≤ L)
    {x y : s.F} (okx : s.ok x) (oky : s.ok y)
    (v w : E) (hx : size x = ‖v‖) (hy : size y = ‖w‖)
    (hd : dist x y ≤ ‖v-w‖)
    {δ : ℝ} (h : -δ*‖w‖ ≤ s.D y X) :
    -(L*δ*‖w‖) ≤ pair (s.prox (L • X) x) y - ⟪v, w⟫ := by
  have a := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_sq_eq,hx,hy,norm_sub_sq_real] at a
  have b := s.prox_support (T.P.smul_nonneg hl hX) okx oky
  rw [map_smul,smul_eq_mul] at b
  cash

end

public theorem perturb [Palette] [Refinery] {B ε : ℝ}
    (hb : 1 ≤ B) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∃ δ : ℝ, 0 < δ ∧
      ∀ {T : Studio} (s : T.State) (X : T.P.Swatch), 0 ≤ X →
        size (s.G X) ≤ B/√m →
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (C : Mat m →ₗ[ℝ] E) (f : Mat m → s.F),
        (∑ i, ∑ j, ‖C (single i j 1)‖ ^ 2 ≤ (B*m)^2) →
        ‖C 1‖ ≤ B*√m →
        (∀ A, size (f A) = ‖C A‖) →
        (∀ A A', dist (f A) (f A') ≤ ‖C A - C A'‖) →
        (∀ r : ℝ, 0 ≤ r → ∀ A, f (r • A) = dil r (f A)) →
        (∀ A, s.ok (f A)) →
        (∀ A, -δ * ‖C A‖ ≤ s.D (f A) X) →
        (∀ (x : Fin m → ℝ) (A : Mat m), x ⬝ᵥ x = 1 → Aᵀ = A → A *ᵥ x = 0 →
          ‖A‖ ≤ 4*m →
          pair (f (vecMulVec x x)) (f A) - ⟪C (vecMulVec x x), C A⟫ ≤ δ) →
        ∃ (t : T.State) (r : Travel s t), size (t.G X) ≤ ε ∧
          av (white (Fin m)) (fun x => t.res (r.move (f ((m:ℝ)⁻¹ • vecMulVec x x)))^2) ≤ ε := by
  obtain ⟨κ,hk,hk1,hk2,hk3⟩ :
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ √κ + κ ≤ ε ∧ 36*κ ≤ ε := by
    let a := min 1 (ε/36)
    have ha : 0 < a := by positivity
    refine ⟨a^2,by positivity,by cash,?_,by cash⟩
    rw [Real.sqrt_sq ha.le]
    cash
  filter_upwards [eventually_params hb hk] with m h
  obtain ⟨δ,L,σ,η,w,hc⟩ := h
  have : NeZero m := ⟨by cash only [w.l,w.dim]⟩
  refine ⟨δ,w.δpos,?_⟩
  intro T s X hX hs E _ _ _ C f hhs ht hsize hd hom ok hlow orth
  have hl := zero_le_one.trans w.l
  have hLX := T.P.smul_nonneg hl hX
  have slope : size (s.G (L • X)) ≤ L*B/√m := by
    rw [slope_scale s hX hl,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs hl
  let P : Bundle m E s.F B δ L := {
    C := C
    f := f
    Y := fun A => s.prox (L • X) (f A)
    hs := hhs
    trace := ht
    fsize := hsize
    fdist := hd
    radial := hom _
    orth := orth
    Ydist := fun A A' => (s.dist_prox hLX (ok A) (ok A')).trans (hd A A')
    lower := fun A Q => lower s hX hl (ok A) (ok Q) _ _ (hsize A) (hsize Q)
      (hd A Q) (hlow Q)
    upper := fun A => upper s hLX slope (ok A) _ (hsize A)
  }
  obtain ⟨t,r,hs',hr⟩ := P.centralize hk hk1 w hc hLX ok (fun _ => rfl)
  rw [slope_scale t hX hl] at hs'
  exact ⟨t,r,by cash only [hs',w.l,hk,hk2],hr.trans hk3⟩

end OAI.NumberTheory.BSD.GFrame.Perturb
