module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Det
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Weil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.ProjectSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.API
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.AdicCoord
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.PicTate
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts

/-!
# Picard correction for the L-function

Identify the action of Frobenius on `H¹(1)` via the Picard variety.
Its characteristic polynomial at 1 counts points on that variety
and is therefore positive.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Correction

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma bijective_tate {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hi : Injective f) {m : ℕ} (hm : m ≠ 0)
    (hs : ∀ y, IsOfFinAddOrder y → m • y ∈ f.range) :
    Bijective (Tate.map ℓ f) := by
  refine ⟨Tate.map_injective _ hi, ?_⟩
  intro y
  obtain ⟨q,y,rfl⟩ := (Tate.tower H ℓ).exists_smul_toRat y
  have lift (n) : ∃ x, (Tate.towerMap ℓ f).f n x = (m • y) n := by
    obtain ⟨x,hx⟩ := hs (y n).1 (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨ℓ ^ n,pow_pos (Fact.out (p := ℓ.Prime)).pos _,(y n).2⟩)
    change f x = ((m • y) n).1 at hx
    refine ⟨⟨x,hi ?_⟩,Subtype.ext hx⟩
    rw [map_nsmul,hx,map_zero]
    exact ((m • y) n).2
  choose x hx using lift
  have compat {n j} (h : n ≤ j) : (Tate.tower G ℓ).map h (x j) = x n := by
    have inj : Injective ((Tate.towerMap ℓ f).f n) :=
      fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
    apply inj
    rw [← (Tate.towerMap ℓ f).comm,hx,hx,(m • y).compat]

  let v : Tate.T G ℓ := ⟨x,compat⟩
  have hv : (Tate.towerMap ℓ f).lim v = m • y := Deep.ATower.Lim.ext hx
  refine ⟨(q / m) • (Tate.tower G ℓ).toRat v, ?_⟩
  rw [map_smul,Tate.map_toRat,hv,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[ℓ],
    smul_smul,div_mul_cancel₀ _ (by exact_mod_cast hm)]


variable {k Ω : Type} [Field k] [Field Ω] [Finite k] [IsAlgClosed Ω]

open FFPoly

lemma rdim {S : Scheme.{0}} [ConnectedSpace S] {G : AGp S} (h : G.Good) :
    ∃ d, ∀ x, G.alg.π.rdim x = d := by
  have := h.smooth
  have := h.geo
  have := GeometricallyConnected.connectedSpace G.alg.π G.alg.π.isOpenMap
  exact ⟨_, fun x => G.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x
    (Classical.ofNonempty)⟩

variable [FFPoly.Available]

open Polynomial PolyFrac in
private lemma ghost {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module.Finite ℚ_[ℓ] V]
    (F : Module.End ℚ_[ℓ] V) {A : AGp (Sp k)} (h : A.AbVar)
    (hf : (arithPoly A).map (algebraMap ℚ ℚ_[ℓ]) = F.charpoly) :
    ∃ L : PolyFrac ℚ, 0 < L.eval 1 ∧
      ∀ n, 0 < n → (L.ghost n : ℚ_[ℓ]) = -LinearMap.trace ℚ_[ℓ] _ (F ^ n) := by
  let b := Module.finBasis ℚ_[ℓ] V
  let M := LinearMap.toMatrix b b F
  have g : (arithPoly A).reverse.map (algebraMap ℚ ℚ_[ℓ]) = M.charpolyRev := by
    rw [Spectral.map_reverse,hf,← F.charpoly_toMatrix b,Matrix.reverse_charpoly]
  have h0 : (arithPoly A).reverse.eval 0 = 1 := by
    apply (algebraMap ℚ ℚ_[ℓ]).injective
    rw [← Polynomial.eval_map_apply,g,map_zero,Matrix.eval_charpolyRev,map_one]

  let L := ofPoly _ h0
  refine ⟨L,?_,fun n hn => ?_⟩
  · obtain ⟨d,hd⟩ := rdim h.toGood
    change 0 < (arithPoly A).reverse.eval 1 / (1 : ℚ[X]).eval 1
    rw [eval_one,div_one,Spectral.eval_one_reverse,(FFPoly.result h.toGood).arithPoly_eval_one h hd]
    have := finite_abs_pt A.alg.π k
    have : Finite A.ratPt := Finite.of_injective (fun x => x.val) Subtype.val_injective
    exact_mod_cast Nat.card_pos
  · change algebraMap ℚ ℚ_[ℓ] (L.ghost n) = _
    have e : L.map (algebraMap ℚ ℚ_[ℓ]) = PolyFrac.det M :=
      PolyFrac.ext g (Polynomial.map_one _)
    rw [← ghost_map,e,ghost_det _ hn,LinearMap.trace_eq_matrix_trace _ b,
      ← LinearMap.toMatrix_pow]


/-- A rational correction with contribution equal to minus the
degree-one trace multiplied by q. -/
lemma correction [PicCore.PicVar] (X : SchFT k)
    [Smooth X.π] [IsProjective X.π] [GeometricallyConnected X.π]
    (x : PicCore.star k ⟶ X)
    {i : k →+* Ω} {Y : SchFT Ω} [UniversallyClosed Y.π]
    (c : SFT.Cart (Sp.map i) Y X)
    (σ : Ω →+* Ω) (hσ : ∀ a, σ a = a ^ Nat.card k)
    (hℓ : (ℓ : k) ≠ 0) [Module.Finite ℚ_[ℓ] (Et.cohomQ Y.X ℓ 1)] :
    ∃ (f : Y.X ⟶ Y.X) (L : PolyFrac ℚ), f ≫ c.hom = c.hom ∧ f ≫ Y.π = Y.π ≫ Sp.map σ ∧
      0 < L.eval 1 ∧
      ∀ n, 0 < n → (L.ghost n : ℚ_[ℓ]) =
        -(Nat.card k : ℚ_[ℓ]) ^ n *
        LinearMap.trace ℚ_[ℓ] _ ((Et.pullQ ℓ 1 f : Module.End _ _) ^ n) := by
  have h := FFPoly.fixes_arith i σ hσ
  let t := c.act (Sp.map σ) (congrArg Scheme.pt.hom h)
  let F : Module.End _ _ := Et.pullQ ℓ 1 t.hom
  let D := (Nat.card k : ℚ_[ℓ]) • F
  obtain ⟨A,ha,u⟩ := PicCore.PicVar.exists_var X x
  obtain ⟨g,m,hg,gσ,hm,hs⟩ := u (Sp.pt i) c
  let T := Tate.map ℓ (A.map σ h)
  have hℓ' : (ℓ : Ω) ≠ 0 := by simpa using i.injective.ne hℓ
  obtain ⟨z⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtBasis.nonempty hℓ'
  let e := Mu.expQ z Y.π 1
  let p := LinearEquiv.ofBijective _ (Mu.toPicQ_bijective Y.π (Mu.Good.of_field Y.π hℓ'))
  let b := LinearEquiv.ofBijective _ (bijective_tate (ℓ:=ℓ) g hg hm hs)
  let a := (e.trans p).trans b.symm
  have sq (x) : a (D x) = T (a x) := by
    have twist : e (D x) = Mu.pullQ ℓ 1 t.hom (e x) := by
      have := Mu.semilinear_expQ z σ 1 (Nat.card k) (by simpa using fun _ u _ => hσ u)
        t.hom t.pb.w x
      rw [one_smul,← map_nsmul] at this
      rw [show D x = Nat.card k • F x by exact Nat.cast_smul_eq_nsmul ℚ_[ℓ] _ (F x)]
      exact this.symm
    have comm y : b (T y) = Tate.map ℓ t.hom.picMap (b y) := Tate.map_comm ℓ (gσ σ h) y
    have eq x : b (a x) = p (e x) := b.apply_symm_apply _
    apply b.injective
    rw [eq,comm,eq,twist]
    exact Mu.toPicQ_pull _ _
  have con : a.conj D = T := by
    apply LinearMap.ext; intro x
    change a (D (a.symm x)) = _
    rw [sq,a.apply_symm_apply]
  have r := FFPoly.result ha.toGood
  have := r.finiteV i ℓ hℓ
  obtain ⟨L,hL,gh⟩ := ghost D ha (by
    rw [← a.charpoly_conj D,con]; exact r.arith i ℓ hℓ σ hσ h)
  refine ⟨t.hom,L,c.act_hom ..,t.pb.w,hL,fun n hn => ?_⟩
  rw [gh n hn]
  unfold D
  rw [smul_pow,map_smul,smul_eq_mul,neg_mul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Correction
