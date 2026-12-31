module

public import OAI.NumberTheory.Langlands.ED.Code.Heisenberg

/-!
# The positive-width dimension

Descend from a diagonalizing isogeny, computing the descended
space by the Heisenberg lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix


variable {B S : Mat}

lemma det_perp (B : Mat) (p : Dir) : det₂ p (perp B p) = deg B p := by
  simp [det₂, perp, deg, turn, dotProduct, Fin.sum_univ_two, add_comm]

lemma perp_dot (B : Mat) (p : Dir) : perp B p ⬝ᵥ B *ᵥ p = 0 := by
  simp [perp, turn, dotProduct, Fin.sum_univ_two, mul_comm]

lemma dot_perp (hs : B.IsSymm) (p : Dir) : p ⬝ᵥ B *ᵥ perp B p = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm, perp_dot]

lemma deg_perp (hs : B.IsSymm) (p : Dir) : deg B (perp B p) = B.det * deg B p := by
  have h : B *ᵥ perp B p = B.det • turn p := by
    funext i
    fin_cases i <;>
      simp [perp, turn, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two, hs.apply 1 0] <;> ring
  rw [deg, h, dotProduct_smul, dotProduct_comm, ← det₂, det_perp, smul_eq_mul]

/-- Frame diagonalizing a symmetric width. -/
def frame (B : Mat) (p : Dir) : Mat := cols p (perp B p)

lemma frame_det (B : Mat) (p) : (frame B p).det = deg B p := by
  rw [frame, cols_det, det_perp]

def diagonal₂ (d e : ℤ) : Mat := !![d,0;0,e]

lemma frame_pull (hs : B.IsSymm) (p) :
    (frame B p)ᵀ * B * frame B p = diagonal₂ (deg B p) (deg B (perp B p)) := by
  rw [mul_assoc]
  ext i j : 1
  fin_cases i <;> fin_cases j
  · rfl
  · exact dot_perp hs p
  · exact perp_dot B p
  · rfl

open Module

variable [Phases] [Division] [TorsionData] [UnaryLaws]

lemma diagonal_prod {d e f g} (hf : f ∈ code d 0) (hg : g ∈ code e 0) :
    (fun x => f (x 0) * g (x 1)) ∈ multiCode (diagonal₂ d e) 0 := by
  let p : Dir := Pi.single 0 1
  let q : Dir := Pi.single 1 1
  have := multi_mul (multi_direction hf p) (multi_direction hg q)
  have hm : d • vecMulVec p p + e • vecMulVec q q = diagonal₂ d e := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [diagonal₂, vecMulVec, p, q]
  rw [hm] at this
  simpa [p,q,Pi.mul_def] using this

lemma diagonal_dim {d e : ℤ} (hd : 0 < d) (he : 0 < e) :
    (finrank K0 (multiCode (diagonal₂ d e) 0) : ℤ) = d*e := by
  let ι := Fin d.toNat
  have : NeZero d.toNat := ⟨by omega⟩
  obtain ⟨t,ht,hg⟩ := exists_generic_sum ι gen_not_period
  have hi : Function.Injective (eval d 0 t) := by
    rw [eval_injective_iff _ ht (by rw [Fintype.card_fin]; omega), zero_add]
    exact hg
  have surj : Function.Surjective (eval d 0 t) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
    simp [UnaryLaws.finrank hd, ι]
  let V := multiCode (diagonal₂ d e) 0
  have h0 (f : V) (y) : (fun x => f.val ![x,y]) ∈ code d 0 := by
    let p : Dir := ![1,0]
    have h (x) : along p ![0,y] x = ![x,y] := by
      funext i; fin_cases i <;> simp [along,p]
    have := f.property p ![0,y]
    simp_rw [h] at this
    simpa [twist,deg,p,mulVec,dotProduct,Fin.sum_univ_two,diagonal₂] using this
  have h1 (f : V) (x) : (fun y => f.val ![x,y]) ∈ code e 0 := by
    let p : Dir := ![0,1]
    have h (y) : along p ![x,0] y = ![x,y] := by
      funext i; fin_cases i <;> simp [along,p]
    have := f.property p ![x,0]
    simp_rw [h] at this
    simpa [twist,deg,p,mulVec,dotProduct,Fin.sum_univ_two,diagonal₂] using this
  let E : V →ₗ[K0] ι → code e 0 :=
    ⟨⟨fun f i => ⟨_, h1 f (t i)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hb : Function.Bijective E := by
    constructor
    · intro f g h
      apply Subtype.ext
      funext z
      have h' : (⟨_, h0 f (z 1)⟩ : code d 0) = ⟨_, h0 g (z 1)⟩ :=
        hi (funext fun i => congrFun (congrArg Subtype.val (congrFun h i)) (z 1))
      rw [show z = ![z 0,z 1] by funext i; fin_cases i <;> rfl]
      exact congrFun (congrArg Subtype.val h') (z 0)
    · intro g
      choose b hb using fun i : ι => surj (Pi.single i 1)
      let F (i) : V := ⟨_, diagonal_prod (b i).property (g i).property⟩
      refine ⟨∑ i, F i, funext fun j => Subtype.ext (funext fun y => ?_)⟩
      change (∑ i, F i).val ![t j,y] = _
      have hb' (i) : (b i).val (t j) = if i = j then 1 else 0 := by
        rw [← eval_apply, hb, Pi.single_apply]
        simp only [eq_comm]
      simp [F, hb']
  rw [(LinearEquiv.ofBijective E hb).finrank_eq, finrank_pi_fintype]
  simp [UnaryLaws.finrank he, ι, Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg he.le]

variable [PhaseLaws]

open scoped Classical in
/-- Heisenberg operator on surface sections. -/
def surfaceT (B : Mat) (x : Plane) : End K0 (multiCode B 0) :=
  if hx : Periods (mp B *ᵥ x) then
    { toFun := fun f => ⟨(fun z => f.val (z+x)) * pairing (-(mp B *ᵥ x)),
        by simpa using multi_phase (multi_shift f.property x) hx.neg⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => add_mul ..)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => mul_assoc ..) }
  else 0

lemma surfaceT_apply {x} (hx : Periods (mp B *ᵥ x)) (f : multiCode B 0) (z) :
    (surfaceT B x f).val z = f.val (z+x) / pairing (mp B *ᵥ x) z := by
  classical
  simp [surfaceT, hx, div_eq_mul_inv]

lemma surfaceHeis (hs : B.IsSymm) : Heis B (surfaceT B) where
  zero := by
    ext f z
    rw [surfaceT_apply (by simp)]
    simp
  mul {x y} hx hy := by
    have ha : Periods (mp B *ᵥ (x+y)) := by rw [mulVec_add]; exact hx.add hy
    ext f z
    rw [End.mul_apply, surfaceT_apply hx, surfaceT_apply hy, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, surfaceT_apply ha]
    rw [add_assoc, pairing_add_right, mulVec_add, pairing_add_left, smul_eq_mul,
      pairing_swap (mp B *ᵥ y) x]
    field_simp [pairing_ne]
  period {x} hx := by
    ext f z
    rw [surfaceT_apply (hx.mulVec _), multi_deck hs f.property z hx, deck, add_zero,
      pairing_mp_mulVec, (mp_symm hs).eq]
    change _ = parity B x * f.val z
    field_simp [pairing_ne]

/-- Character condition is exactly the deck translation rule for the pullback. -/
lemma mem_surface_desc (hs : B.IsSymm) {f : multiCode (Sᵀ * B * S) 0} :
    f ∈ descended B S (surfaceT _) ↔
      ∀ x, Periods (mp S *ᵥ x) → ∀ z,
        f.val (z+x) = deck B 0 (mp S *ᵥ x) (mp S *ᵥ z) * f.val z := by
  rw [mem_descended]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [Subtype.ext_iff, funext_iff]
  refine forall_congr' fun z => ?_
  rw [surfaceT_apply (periods_pull (hx.mulVec B)), Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, div_eq_iff (pairing_ne _ _), deck, add_zero]
  have hs' : (Sᵀ * B * S).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hs.eq, mul_assoc]
  rw [pairing_mp_mulVec, (mp_symm hs').eq, pairing_pull, mul_right_comm]

lemma multi_descend (hd : S.det ≠ 0) {f : Plane → K0}
    (hp : (fun x => f (mp S *ᵥ x)) ∈ multiCode (Sᵀ * B * S) 0)
    (he : ∀ l, Periods l → ∀ x, f (x+l) = deck B 0 l x * f x) :
    f ∈ multiCode B 0 := by
  intro p a
  refine code_descend ?_ hd ?_
  · intro s l hl
    dsimp only
    rw [along_add, along, he _ ((Periods.of_vp _).smul hl), deck_along _ _ _ _ hl]
  let q := S.adjugate *ᵥ p
  have hq : S *ᵥ q = S.det • p := by
    unfold q; rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rw [← mulVec_zero (mp S)ᵀ] at hp
  have := hp q (unpull S a)
  rw [deg_pull, twist_pull, mp_unpull hd, hq] at this
  simp_rw [along_pull, mp_unpull hd, hq] at this
  have hv : vp (S.det • p) = (S.det : P) • vp p := by
    rw [vp_smul, Int.cast_smul_eq_zsmul]
  have hd' : deg B (S.det • p) = S.det^2 * deg B p := by
    rw [deg, mulVec_smul, dotProduct_smul, smul_dotProduct, deg]
    simp [sq, mul_assoc]
  have ht : twist B 0 (S.det • p) a = S.det * twist B 0 p a := by
    rw [twist, hv, smul_dotProduct, smul_eq_mul, twist]
  have ha x : along (S.det • p) a x = along p a (S.det*x) := by
    rw [along, hv, smul_smul, mul_comm x, along]
  simpa only [hd', ht, ha] using this

lemma multi_isogeny (hs : B.IsSymm) (hb : B.det ≠ 0) (hd : S.det ≠ 0) :
    (finrank K0 (multiCode (Sᵀ * B * S) 0) : ℤ) =
      S.det ^ 2 * finrank K0 (multiCode B 0) := by
  have hs' : (Sᵀ * B * S).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hs.eq, mul_assoc]
  let V := multiCode (Sᵀ * B * S) 0
  let H := descended B S (surfaceT (Sᵀ * B * S))
  have hf (f : multiCode B 0) : (fun x => f.val (mp S *ᵥ x)) ∈ V := by
    simpa only [mulVec_zero] using multi_pull f.property S
  have hp (f : multiCode B 0) : (⟨_, hf f⟩ : V) ∈ H := by
    rw [mem_surface_desc hs]
    intro x hx z
    change f.val (mp S *ᵥ (z+x)) = _
    rw [mulVec_add]
    exact multi_deck hs f.property _ hx
  have hi (g : H) : (fun x => g.val.val (unpull S x)) ∈ multiCode B 0 := by
    apply multi_descend hd
    · simpa only [unpull_mp hd] using g.val.property
    · intro l hl x
      have h := (mem_surface_desc hs).mp g.property (unpull S l)
        (by rwa [mp_unpull hd]) (unpull S x)
      rwa [← unpull_add, mp_unpull hd, mp_unpull hd] at h
  let e : multiCode B 0 ≃ₗ[K0] H := {
    toFun f := ⟨_, hp f⟩
    invFun g := ⟨_, hi g⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv f := Subtype.ext (funext fun x => congrArg f.val (mp_unpull hd x))
    right_inv g := Subtype.ext (Subtype.ext (funext fun x => congrArg g.val.val (unpull_mp hd x))) }
  rw [e.finrank_eq]
  exact (surfaceHeis hs').finrank_mul hs hb hd

omit [UnaryLaws] [PhaseLaws] in
lemma multi_twist_dim (hb : B.det ≠ 0) (u) :
    finrank K0 (multiCode B 0) = finrank K0 (multiCode B u) := by
  let e : multiCode B 0 ≃ₗ[K0] multiCode B u := {
    toFun f := ⟨fun x => f.val (x + unpull B u),
      by simpa only [mp_unpull hb, zero_add] using multi_shift f.property (unpull B u)⟩
    invFun f := ⟨fun x => f.val (x + -unpull B u),
      by simpa [mulVec_neg, mp_unpull hb] using multi_shift f.property (-unpull B u)⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv f := Subtype.ext (funext fun x => congrArg f.val (by simp))
    right_inv f := Subtype.ext (funext fun x => congrArg f.val (by simp)) }
  exact e.finrank_eq

lemma multi_positive (hs : B.IsSymm) (hb : 0 < B.det) {p} (hp : 0 < deg B p) (u) :
    finrank K0 (multiCode B u) = B.det.toNat := by
  have h := multi_isogeny (S := frame B p) hs hb.ne' (by rw [frame_det]; exact hp.ne')
  rw [frame_pull hs, deg_perp hs, diagonal_dim hp (mul_pos hb hp), frame_det,
    mul_left_comm, ← sq, mul_comm B.det, multi_twist_dim hb.ne' u] at h
  have := mul_left_cancel₀ (pow_ne_zero 2 hp.ne') h
  omega
end OAI.NumberTheory.Langlands.ED.Code
