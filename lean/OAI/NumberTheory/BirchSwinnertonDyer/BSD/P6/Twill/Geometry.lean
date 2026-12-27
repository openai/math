module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.TwillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalPoints
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GeoMap

/-!
# The abelian variety tensor twist
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Twill


open _root_.CategoryTheory CategoryTheory Function Patch Common

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Ω" => AlgebraicClosure ℚ

/-- An integral tensor twist of `E` with chosen splitting.
Projection vector `proj` transforms with the inverse of ρ. -/
structure Weave (E : EC ℚ) (A : AV ℚ) (ρ : RepMat Γ I ℤ) where
  proj : I → A.HomOver E.toGS Ω
  incl : I → E.HomOver A.toGS Ω
  proj_incl i k : incl k ≫ proj i = if i = k then 𝟙 _ else 0
  incl_proj : ∑ i, (proj i ≫ incl i) = 𝟙 _
  descent g i : (proj i).gal g = act (ρ g⁻¹) proj i

namespace Weave

/-- Arrays of vectors satisfying the regular-label law are just vectors. -/
lemma array {G : Type} [Group G] {M : Type} [AddCommGroup M]
    (t : RepMat G I ℤ)
    {X : Type} (c : X → G → I → M) (bc : Bijective c)
    (Q : X → Prop)
    (hc : ∀ y, Q y ↔ ∀ g h, c y (h*g) = act (t g⁻¹) (c y h)) :
    Bijective fun y : {y // Q y} => c y.val 1 := by
  have out (y : {y // Q y}) (g : G) : c y.val g = act (t g⁻¹) (c y.val 1) := by
    simpa using (hc _).mp y.property g 1
  constructor
  · intro y y' e
    dsimp only at e
    apply Subtype.ext
    apply bc.1
    funext g
    rw [out y,out y',e]
  · intro x
    obtain ⟨y,hy⟩ := bc.2 (fun g => act (t g⁻¹) x)
    refine ⟨⟨y,(hc _).mpr ?_⟩, ?_⟩
    · intro g h; simp only [hy,mul_inv_rev,map_mul,mul_act]
    · simp [hy]

open GS

variable (Y : GS ℚ) [Y.IsAV]
variable {F : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [IsGalois ℚ F]
variable (t : RepMat Gal(F/ℚ) I ℤ) (a : F →ₐ[ℚ] (AlgebraicClosure ℚ))

local notation "W" => GS.res ℚ (Y.bc (algebraMap ℚ F))
local notation "P" => GS.pi (fun _ : I => W)
local notation "η" => algebraMap ℚ Ω

/-- Equations in the ambient power of the Weil restriction. -/
def cut : P ⟶ GS.pi (fun _ : Gal(F/ℚ) => P) :=
  piLift fun g => piLift fun i =>
    (piπ _ i ≫ Y.resLabel F g) - act (t g⁻¹) (piπ _) i

abbrev twist : GS ℚ := ker (cut Y t)

def label (g : Gal(F/ℚ)) : GS.HomOver W Y Ω :=
  Y.resBCoord _ _ (a.comp g.toAlgHom).comp_algebraMap

def readAt (g : Gal(F/ℚ)) (i : I) : (twist Y t).HomOver Y Ω :=
  (kerι (cut Y t) ≫ piπ _ i).baseChange Ω ≫ label Y a g

variable {S : Type} [CommRing S] (f : (AlgebraicClosure ℚ) →+* S)

lemma label_bij : Bijective fun x g => (label Y a g).app f x :=
  (isoPt (Y.resBSplit (labels_split a)) f).bijective

def read (x : (P).pt (f.comp η)) (h : Gal(F/ℚ)) (i : I) :=
  (label Y a h).app f (x i)

omit [DecidableEq I] in
lemma read_bij : Bijective (read (I:=I) Y a f) := by
  exact (Equiv.piComm (fun _ : I => fun _ : Gal(F/ℚ) => (Y.bc η).pt f)).bijective.comp
    (Function.Bijective.piMap fun _ => label_bij Y a f)

omit [DecidableEq I] in
lemma app_act {R : Type} [CommRing R] {A B : GS R}
    (D : Matrix I I ℤ) (p : I → (A ⟶ B)) (i : I) (l : R →+* S) (x : A.pt l) :
    (act D p i).app l x = act D (fun k => (p k).app l x) i :=
  map_bill (((AddMonoidHom.eval x).comp (evalHom A B l)).toIntLinearMap) _ _

omit [IsGalois ℚ F] in
lemma read_cut (x : (P).pt (f.comp η)) (g h : Gal(F/ℚ)) :
    read Y a f ((cut Y t).app _ x g) h =
      read Y a f x (h*g) - act (t g⁻¹) (read Y a f x h) := by
  funext i
  change (label Y a h).app f (((Y.resLabel F g).app (f.comp η)) (x i) -
    (act (t g⁻¹) (piπ _) i).app (f.comp η) x) = _
  rw [app_act,map_sub]
  apply congrArg₂
  · exact congrArg (fun u : GS.HomOver W Y Ω => u.app f (x i))
      (Y.resLabel_resBCoord g (a.comp h.toAlgHom).comp_algebraMap)
  · exact map_bill ((label Y a h).app f).toIntLinearMap _ _

lemma law (x : (P).pt (f.comp η)) :
    (cut Y t).app _ x = 0 ↔
    ∀ g h, read Y a f x (h*g) = act (t g⁻¹) (read Y a f x h) := by
  change ((cut Y t).app _ x = fun _ => 0) ↔ _
  have hz h : read (I:=I) Y a f 0 h = 0 := funext fun _ => map_zero _
  rw [funext_iff]; apply forall_congr'; intro g
  rw [← (read_bij Y a f).1.eq_iff,funext_iff]
  simp only [read_cut,hz,sub_eq_zero]

/-- After base change, read just the first coordinate. -/
def split : (twist Y t).bc η ≅ GS.pi (fun _ : I => Y.bc η) :=
  isoOfBijective (piLift (readAt Y t a 1)) fun f =>
    array t _ (read_bij Y a f) _ (law Y t a f)

lemma readAt_eq (g : Gal(F/ℚ)) (i : I) :
    readAt Y t a g i = act (t g⁻¹) (readAt Y t a 1) i := by
  apply hom_ext; intro S _ f x
  rw [app_act]
  have := (law Y t a f x.val).mp x.property g 1
  rw [one_mul] at this
  exact congrFun this i

lemma label_gal (g : Γ) : (label Y a 1).gal g = label Y a (GalAbs.quotient a g) := by
  have aux (i j : F →+* Ω) (hi : i.comp (algebraMap ℚ F) = η)
      (b : Ω →+* Ω) (f : ℚ →+* Ω)
      (hf : b.comp η = f)
      (hj : j.comp (algebraMap ℚ F) = f) (eq : j = b.comp i) :
      (Y.resBCoord _ _ hi).bcMap b hf = Y.resBCoord _ _ hj := by
    subst j f
    exact Y.resBCoord_bc _ _
  apply aux
  exact RingHom.ext (GalAbs.quotient_apply a g)

lemma readAt_gal (g : Γ) (i : I) :
    (readAt Y t a 1 i).gal g =
      act (t (GalAbs.quotient a (g⁻¹))) (readAt Y t a 1) i := by
  rw [map_inv, ← readAt_eq, readAt, readAt]
  rw [NatHom.comp_gal,NatHom.baseChange_gal,label_gal]

theorem twist_av : (twist Y t).IsAV := by
  obtain ⟨a⟩ : Nonempty (F →ₐ[ℚ] Ω) := ⟨IsAlgClosed.lift⟩
  have := IsAV.of_iso (split Y t a)
  exact IsAV.of_bc _ η

variable (E : EC ℚ)

def ofSplit (A : AV ℚ) (ρ : RepMat Γ I ℤ)
    (u : A.toGS.bc η ≅ GS.pi (fun _ : I => E.toGS.bc η))
    (hu : ∀ g i, (u.hom ≫ piπ _ i).gal g =
      act (ρ g⁻¹) (fun k => u.hom ≫ piπ _ k) i) :
    Weave E A ρ where
  proj i := u.hom ≫ piπ (fun _ : I => E.toGS.bc η) i
  incl i := piι (fun _ : I => E.toGS.bc η) i ≫ u.inv
  proj_incl i k := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    split_ifs with h
    · subst k; exact piι_π_same ..
    · exact piι_π_ne _ (Ne.symm h)
  incl_proj := by
    have h := congrArg (fun t => u.hom ≫ t ≫ u.inv)
      (pi_total (fun _ : I => E.toGS.bc η))
    simpa only [Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc,
      Category.id_comp,Iso.hom_inv_id] using h
  descent := hu

theorem exists_twist (ρ : RepMat Γ I ℤ) (c : Continuous ρ) :
    ∃ A, Nonempty (Weave E A ρ) := by
  obtain ⟨F,t,rfl⟩ := GalAbs.exists_factor ρ (c.isOpen_preimage _ (isOpen_discrete {1}))
  let A : AV ℚ := ⟨twist E.toGS t,twist_av E.toGS t⟩
  exact ⟨A,⟨ofSplit E A _ (split E.toGS t F.val) (readAt_gal E.toGS t F.val)⟩⟩

end Weave
end BSD.P6.Twill

namespace BSD.P6.Twill.Weave

open _root_.CategoryTheory CategoryTheory Patch Common _root_.Matrix Matrix
open Module hiding Finite
open Nat (Primes)
variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {A : AV ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {e : ℤ} {y : E.cofShape → ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ} {j : Warp p}
local notation "Ω" => AlgebraicClosure ℚ
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "H" => I × E.cofShape
variable (w : Weave E A ρ)

/-- Betti frame of the tensor twist and its inverse. -/
def D : Matrix H A.cofShape ℤ := of fun i => (w.proj i.1).geoMat i.2

def F : Matrix A.cofShape H ℤ := of fun i k => (w.incl k.1).geoMat i k.2

lemma DF : w.D * w.F = 1 := by
  ext ⟨i,a⟩ ⟨k,b⟩
  rw [one_apply]
  change ((w.proj i).geoMat * (w.incl k).geoMat) a b = _
  rw [← GS.NatHom.comp_geoMat, proj_incl]
  split_ifs <;> simp_all [one_apply]

def geoMatHom (X Y : GS ℚ) [X.IsAV] [Y.IsAV] :
    X.HomOver Y Ω →+ Matrix Y.cofShape X.cofShape ℤ :=
  ⟨⟨_,GS.NatHom.zero_geoMat⟩,GS.NatHom.add_geoMat⟩

lemma FD : w.F * w.D = 1 := by
  have h := congrArg (geoMatHom A.toGS A.toGS) w.incl_proj
  rw [map_sum] at h
  change (∑ i, (w.proj i ≫ w.incl i).geoMat) = GS.NatHom.geoMat _ at h
  rw [GS.NatHom.id_geoMat] at h
  rw [← h]
  ext a b; rw [mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  apply Finset.sum_congr rfl; intro i _
  rw [GS.NatHom.comp_geoMat]; rfl

lemma descent' (g : Γ) : act (ρ g) (fun i => (w.proj i).gal g) = w.proj := by
  rw [funext (w.descent g), ← mul_act, ← map_mul,mul_inv_cancel,map_one,one_act]

variable (p)

lemma twist_proj (g : Γ) (i : I) :
    (w.proj i).geoMat.castInt R * A.cof.act p g =
      ∑ k, ρ g i k • (E.cof.act p g * (w.proj k).geoMat.castInt R) := by
  let f : A.HomOver E.toGS Ω →+ Matrix E.cofShape A.cofShape R :=
    AddMonoidHom.comp ⟨⟨_,castInt_zero R⟩,castInt_add R⟩ (geoMatHom _ _)
  change f (w.proj i) * _ = _
  rw [← congrFun (w.descent' g) i, act, bill, map_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [map_zsmul, Matrix.smul_mul]
  apply congrArg
  exact ((w.proj k).geoCof.spec p g).symm

/-- The frame intertwines Tate action with tensor action. -/
lemma twist_D (g : Γ) :
    w.D.castInt R * A.cof.act p g = tensor E p ρ g * w.D.castInt R := by
  ext ⟨i,a⟩ b
  change ((w.proj i).geoMat.castInt R * A.cof.act p g) a b = _
  rw [twist_proj,Matrix.sum_apply,mul_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.smul_apply,mul_apply,zsmul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  exact (_root_.mul_assoc _ _ _).symm

variable (T : Type) [CommRing T]

lemma DF_cast : w.D.castInt T * w.F.castInt T = 1 := by
  rw [← castInt_mul,DF,castInt_one]

lemma FD_cast : w.F.castInt T * w.D.castInt T = 1 := by
  rw [← castInt_mul,FD,castInt_one]

def frame : (A.cofShape → T) ≃ₗ[T] (H → T) where
  __ := (w.D.castInt T).mulVecLin
  invFun := (w.F.castInt T).mulVec
  left_inv x := (mulVec_mulVec x (w.F.castInt T) (w.D.castInt T)).trans (by rw [FD_cast,one_mulVec])
  right_inv x := (mulVec_mulVec x (w.D.castInt T) (w.F.castInt T)).trans (by rw [DF_cast,one_mulVec])

lemma frame_apply (x) : w.frame T x = w.D.castInt T *ᵥ x := rfl

lemma unframe_apply (x) : (w.frame T).symm x = w.F.castInt T *ᵥ x := rfl

lemma frame_proj (x) (i k) :
    w.frame T x (i,k) = ((w.proj i).geoMat.castInt T *ᵥ x) k := rfl

lemma frame_act (g x) :
    w.frame R (A.cof.act p g *ᵥ x) = tensor E p ρ g *ᵥ w.frame R x := by
  rw [frame_apply,frame_apply,mulVec_mulVec,mulVec_mulVec,twist_D]

variable {T} {U : Type} [CommRing U]

lemma cast_map {a b : Type} (f : T →+* U) (X : Matrix a b ℤ) :
    (X.castInt T).map f = X.castInt U := by
  ext i k; exact map_intCast f (X i k)

lemma frame_map (f : T →+* U) (x) :
    w.frame U (f ∘ x) = f ∘ (w.frame T x) := by
  rw [frame_apply,frame_apply]; funext i
  rw [Function.comp_apply, f.map_mulVec,cast_map]

lemma unframe_map (f : T →+* U) (x) :
    (w.frame U).symm (f ∘ x) = f ∘ ((w.frame T).symm x) := by
  apply (w.frame U).injective
  rw [LinearEquiv.apply_symm_apply,frame_map,LinearEquiv.apply_symm_apply]

end BSD.P6.Twill.Weave

end OAI.NumberTheory.BirchSwinnertonDyer
