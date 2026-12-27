module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pairings and internal Hom
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open scoped TensorProduct

namespace ExtQ

variable (k : Type) [Field k] [CharZero k]
variable {V W Z : Type}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]

/-- Evaluation of curried pairing at scalar extension. -/
theorem arrows_bc [Module.Finite ℚ W] (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) (x y) :
    arrows k W Z (f.baseChange k x) y = ext₂ k f x y := by
  induction x using induction_emb <;> simp [*, arrows_emb]
  induction y using induction_emb <;> simp [*]

theorem ext₂_flip_apply (f : V →ₗ[ℚ] W →ₗ[ℚ] Z) (y x) :
    ext₂ k f.flip y x = ext₂ k f x y := by
  induction x using induction_emb with
  | add | smul => simp [*]
  | emb => induction y using induction_emb <;> simp [*]

end ExtQ
open ExtQ Function

namespace Cord
variable {G H : Mesh} {A B C X Y Z : Cord G}

theorem homObj_fly_apply (X Y : Cord G) {v w} (e : G.E v w) (f x) :
    arrows ℂ _ _ ((X.homObj Y).fly e f) (X.fly e x) = Y.fly e (arrows ℂ _ _ f x) := by
  simp [homObj]

theorem Pair.curry {f} (hf : X.Pair Y Z f) : X.Hom (Y.homObj Z) f where
  comm {v w} e x := by
    apply (arrows ℂ (Y w) (Z w)).injective
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := (Y.fly e).surjective y
    erw [homObj_fly_apply, arrows_bc, arrows_bc, hf.comm]

theorem Hom.uncurry {f} (hf : X.Hom (Y.homObj Z) f) : X.Pair Y Z f where
  comm e x y := by erw [← arrows_bc, hf.comm, homObj_fly_apply, arrows_bc]

theorem pair_eval (X Y : Cord G) :
    (X.homObj Y).Pair X Y (fun _ => LinearMap.id) :=
  (hom_id _).uncurry

theorem Hom.fixed_map {f} (hf : X.Hom Y f) : (X.homObj Y).Fixed f where
  eq {v w} e := by
    apply (arrows ℂ (X w) (Y w)).injective
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := (X.fly e).surjective x
    erw [homObj_fly_apply, arrows_emb, arrows_emb, hf.comm]

theorem Fixed.asHom {f} (hf : (X.homObj Y).Fixed f) : X.Hom Y f where
  comm _ _ := by erw [← arrows_emb, ← hf.eq, homObj_fly_apply, arrows_emb]

theorem Pair.flip {f} (hf : X.Pair Y Z f) : Y.Pair X Z (fun v => (f v).flip) where
  comm _ _ _ := by rw [ext₂_flip_apply, ext₂_flip_apply, hf.comm]

theorem Pair.congr {f f'} (hf : X.Pair Y Z f) (eq : ∀ v, f v = f' v) :
    X.Pair Y Z f' := (funext eq : f = f') ▸ hf

theorem Pair.congr_apply {f f'} (hf : X.Pair Y Z f)
    (eq : ∀ v x y, f v x y = f' v x y) : X.Pair Y Z f' :=
  hf.congr fun v => LinearMap.ext fun x => LinearMap.ext (eq v x)

theorem Pair.pre {f a} (hf : X.Pair Y Z f) (ha : A.Hom X a) :
    A.Pair Y Z (fun v => f v ∘ₗ a v) :=
  (hf.curry.comp ha).uncurry

theorem Pair.left {f x} (hf : X.Pair Y Z f) (hx : X.Fixed x) :
    Y.Hom Z (fun v => f v (x v)) :=
  (hf.curry.fixed hx).asHom

theorem Pair.fixed {f x y} (hf : X.Pair Y Z f) (hx : X.Fixed x) (hy : Y.Fixed y) :
    Z.Fixed (fun v => f v (x v) (y v)) :=
  (hf.left hx).fixed hy

theorem Pair.compl₂ {f b} (hf : X.Pair Y Z f) (hb : B.Hom Y b) :
    X.Pair B Z (fun v => (f v).compl₂ (b v)) :=
  (hf.flip.pre hb).flip

theorem Pair.compl₁₂ {f a b} (hf : X.Pair Y Z f) (ha : A.Hom X a) (hb : B.Hom Y b) :
    A.Pair B Z (fun v => (f v).compl₁₂ (a v) (b v)) :=
  (hf.pre ha).compl₂ hb

private theorem ext₂_post (v : G.V) (f : X v →ₗ[ℚ] Y v →ₗ[ℚ] Z v) (c : Z v →ₗ[ℚ] C v) (x y) :
    ext₂ ℂ (f.compr₂ c) x y = c.baseChange ℂ (ext₂ ℂ f x y) := by
  simpa using (ext₂_nat f (f.compr₂ c) LinearMap.id LinearMap.id c (fun _ _ => rfl) x y).symm

theorem Pair.compr₂ {f c} (hf : X.Pair Y Z f) (hc : Z.Hom C c) :
    X.Pair Y C (fun v => (f v).compr₂ (c v)) where
  comm _ _ _ := by rw [ext₂_post, ext₂_post, hf.comm, hc.comm]

theorem Hom.pair_of_injective {c} (hc : Z.Hom C c) (inj : ∀ v, Injective (c v))
    {f} (hf : X.Pair Y C (fun v => (f v).compr₂ (c v))) :
    X.Pair Y Z f where
  comm {_ w} _ _ _ := by
    apply (BC.injective_bc ℂ).mpr (inj w)
    rw [hc.comm, ← ext₂_post, ← ext₂_post, hf.comm]

theorem Hom.pair_of_surjective {a} (ha : A.Hom X a) (surj : ∀ v, Surjective (a v))
    {f} (hf : A.Pair Y Z (fun v => f v ∘ₗ a v)) : X.Pair Y Z f :=
  (ha.of_surjective surj hf.curry).uncurry

theorem Hom.pair_of_surjective₂ {b} (hb : B.Hom Y b) (surj : ∀ v, Surjective (b v))
    {f} (hf : X.Pair B Z (fun v => (f v).compl₂ (b v))) : X.Pair Y Z f := by
  have h : Y.Pair X Z (fun v => (f v).flip) := by
    apply hb.pair_of_surjective surj
    exact hf.flip
  exact h.flip

theorem Hom.lcomp {f} (hf : X.Hom Y f) (Z : Cord G) :
    (Y.homObj Z).Hom (X.homObj Z) (fun v => (f v).lcomp ℚ _) :=
  ((pair_eval Y Z).compl₂ hf).curry

theorem Hom.dualMap {f} (hf : X.Hom Y f) :
    Y.dual.Hom X.dual (fun v => (f v).dualMap) :=
  hf.lcomp (unit G)

theorem over_evalEquiv (X : Cord G) :
    X.Over X.dual.dual (fun v => Module.evalEquiv ℚ (X v)) :=
  (pair_eval X (unit G)).flip.curry

theorem Pair.restrict {f} (hf : X.Pair Y Z f) (m : H.Map G) :
    (X.restrict m).Pair (Y.restrict m) (Z.restrict m) (fun v => f (m.vert v)) where
  comm e := hf.comm (m.edge e)

theorem Pair.twist {f} (hf : X.Pair Y Z f)
    (a b c) (h : a+b=c) :
    (X.twist a).Pair (Y.twist b) (Z.twist c) f where
  comm _ _ _ := by
    simp [twist_fly, smul_smul, ← h, zpow_add₀, mul_comm]
    erw [hf.comm]
    rfl

theorem Pair.twistLeft {f} (hf : X.Pair Y Z f) (a) :
    (X.twist a).Pair Y (Z.twist a) f where
  comm _ _ _ := by
    simp [twist_fly]
    erw [hf.comm]
    rfl

theorem Pair.twistRight {f} (hf : X.Pair Y Z f) (a) :
    X.Pair (Y.twist a) (Z.twist a) f where
  comm _ _ _ := by
    simp [twist_fly]
    erw [hf.comm]
    rfl

theorem over_homObj_twist (X Y : Cord G) (a b c) (h : c+a=b) :
    ((X.homObj Y).twist c).Over ((X.twist a).homObj (Y.twist b)) (fun _ => .refl _ _) :=
  ((pair_eval X Y).twist c a b h).curry

theorem over_dual_twist (X : Cord G) (a) :
    (X.dual.twist (-a)).Over (X.twist a).dual (fun _ => .refl _ _) := by
  have h := (pair_eval X (unit G)).twist (-a) a 0 (neg_add_cancel _)
  exact (h.compr₂ (over_twist_zero _)).curry

theorem pair_zero (X Y Z : Cord G) : X.Pair Y Z 0 := (hom_zero _ _).uncurry

theorem Pair.add {f g} (hf : X.Pair Y Z f) (hg : X.Pair Y Z g) : X.Pair Y Z (f+g) :=
  (hf.curry.add hg.curry).uncurry

theorem Pair.smul {f} (hf : X.Pair Y Z f) (a : ℚ) : X.Pair Y Z (a • f) :=
  (hf.curry.smul a).uncurry

theorem pair_lsmul (X : Cord G) : (unit G).Pair X X (fun _ => LinearMap.lsmul ℚ _) :=
  (hom_from_const (fun a => ((hom_id X).smul a).fixed_map)).uncurry

end Cord

namespace ExtQ
variable (k : Type) [Field k] [CharZero k]
variable {V W Z : Type}
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z]

/-- Composition. Isolate inference of semilinear parameters. -/
abbrev post (V W Z : Type) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup Z] [Module ℚ Z] :
    (W →ₗ[ℚ] Z) →ₗ[ℚ] (V →ₗ[ℚ] W) →ₗ[ℚ] (V →ₗ[ℚ] Z) := LinearMap.llcomp ℚ V W Z

theorem arrows_post [Module.Finite ℚ V] [Module.Finite ℚ W] (f g x) :
    arrows k V Z (ext₂ k (post V W Z) f g) x =
      arrows k W Z f (arrows k V W g x) := by
  induction f using induction_emb with
  | add | smul => simp [*]
  | emb f =>
    induction g using induction_emb with
    | add | smul => simp [*]
    | emb g =>
      rw [ext₂_emb, arrows_emb, arrows_emb, arrows_emb]
      change (f ∘ₗ g).baseChange k x = _
      rw [LinearMap.baseChange_comp]; rfl

variable [Module.Finite ℚ V]

theorem arrows_eval (f x) :
    ext₂ k (LinearMap.id : (V →ₗ[ℚ] W) →ₗ[ℚ] (V →ₗ[ℚ] W)) f x =
      arrows k V W f x := by
  rw [← arrows_bc, LinearMap.baseChange_id]; rfl

/-- Comparison on duals. -/
def covectors (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] :
    k ⊗[ℚ] Module.Dual ℚ V ≃ₗ[k] Module.Dual k (k ⊗[ℚ] V) :=
  arrows k V ℚ ≪≫ₗ LinearEquiv.arrowCongr (.refl _ _) (aug k)

theorem covectors_apply (f x) :
    covectors k V f x = aug k (arrows k V ℚ f x) := rfl

theorem covectors_emb (f : Module.Dual ℚ V) :
    covectors k V (emb k f) = BC.row f := by
  apply LinearMap.ext; intro x; rw [covectors_apply, arrows_emb]; rfl

end ExtQ

namespace Cord
variable {G : Mesh}

theorem pair_comp (X Y Z : Cord G) :
    (Y.homObj Z).Pair (X.homObj Y) (X.homObj Z) (fun v => post (X v) (Y v) (Z v)) where
  comm {v w} e _ _ := by
    apply (arrows ℂ (X w) (Z w)).injective
    apply LinearMap.ext; intro x
    obtain ⟨x,rfl⟩ := (X.fly e).surjective x
    erw [homObj_fly_apply, arrows_post, arrows_post, homObj_fly_apply, homObj_fly_apply]

theorem dual_fly_apply (X : Cord G) {v w} (e : G.E v w) (f x) :
    covectors ℂ (X w) (X.dual.fly e f) (X.fly e x) = covectors ℂ (X v) f x := by
  exact congrArg (aug ℂ) (homObj_fly_apply X (unit G) e f x)

end Cord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
