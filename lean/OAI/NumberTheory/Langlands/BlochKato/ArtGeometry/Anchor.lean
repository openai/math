module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Heights
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Laws
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Certificate

/-!
# Comparison via a common complex theory on smooth proper varieties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


open Function

structure Anchor (K : Type) [Field K] where
  H {X : Over (spec K)} : SP X → GAlg ℂ
  pull {X Y : Over (spec K)} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) :
    (H hy).Hom (H hx)
  c {X : Over (spec K)} (hx : SP X) (l : Pic X.left) : H hx 2

namespace Anchor

variable {K : Type} [Field K]

structure Receives (A : Anchor K) (T : HTheory K ℂ) where
  f {X : Over (spec K)} (hx : SP X) : (T.H X).Hom (A.H hx)
  bijective {X : Over (spec K)} (hx : SP X) (i) : Bijective (f hx i)
  pull {X Y : Over (spec K)} (hx : SP X) (hy : SP Y) (g : X ⟶ Y) (i z) :
    f hx i (T.pull g i z) = A.pull hx hy g i (f hy i z)
  t : ℂ
  ne : t ≠ 0
  pic {X : Over (spec K)} (hx : SP X) (l : Pic X.left) :
    A.c hx l = t • f hx _ (T.c X l)

variable {A : Anchor K} {T U : HTheory K ℂ}

lemma link (a : A.Receives T) (b : A.Receives U) :
    ∃ c : Rescale (RingHom.id ℂ) T U, ∀ {X} (hx : SP X) i, Bijective (c.f hx i) := by
  let e {X} (hx : SP X) i :=
    LinearEquiv.ofBijective _ (a.bijective hx i) ≪≫ₗ
      (LinearEquiv.ofBijective _ (b.bijective hx i)).symm
  have he {X} (hx : SP X) i z : b.f hx i (e hx i z) = a.f hx i z :=
    (LinearEquiv.ofBijective _ (b.bijective hx i)).apply_symm_apply _
  let f {X} (hx : SP X) : GAlg.Hom (T.H X) (U.H X) :=
    { f := fun i => (e hx i).toLinearMap
      map_one := (b.bijective hx 0).injective (by simp [he])
      map_cup := by
        intro i j k p x y
        apply (b.bijective hx k).injective
        simp [he] }
  refine ⟨⟨a.t⁻¹ * b.t, mul_ne_zero (inv_ne_zero a.ne) b.ne,
    fun hx => .of (f hx), ?_, ?_⟩, fun hx i => (e hx i).bijective⟩
  · intro X Y hx hy g i z
    change e hx i (T.pull g i z) = U.pull g i (e hy i z)
    apply (b.bijective hx i).injective
    rw [he,b.pull hx hy,a.pull hx hy,he]
  · intro X hx l
    change e hx _ _ = _ • U.c X l
    apply (b.bijective hx _).injective
    rw [he,map_smul,mul_smul,← b.pic,a.pic,inv_smul_smul₀ a.ne]

section

variable [Concrete]

def Available (K : Type) [Field K] : Prop :=
  ∃ A : Anchor K, ∀ (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] ℂ] (w : Mu.Wheel (spec K) p),
    Nonempty (A.Receives ((theory w).baseChange ℂ))

attribute [local instance] etaleCohomology

lemma Available.descend {L : Type} [Field L] [IsAlgClosed K] [CharZero K] [IsAlgClosed L]
    [FiniteDimensionality] [Var.GeometricBC] (φ : K →+* L)
    (h : Available L) : Available K := by
  obtain ⟨B,hB⟩ := h
  let d := Change.std φ
  let s {X} (hx : SP X) := sp_change hx (d X)
  let A : Anchor K :=
    { H := fun hx => B.H (s hx)
      pull := fun hx hy g => B.pull (s hx) (s hy) ((d _).map (d _) g)
      c := fun hx l => B.c (s hx) (Pic.pull (d _).top l) }
  refine ⟨A, ?_⟩
  intro p _ _ v
  let w := v.pull (sp φ)
  obtain ⟨b⟩ := hB p w
  let t (X) := (toc v w (d X)).baseChange ℂ
  refine ⟨⟨fun hx => (b.f (s hx)).comp (t _), ?_, ?_, b.t,b.ne,?_⟩⟩
  · intro X hx i
    exact (b.bijective (s hx) i).comp
      ((LinearEquiv.ofBijective _ (toc_bijective v w hx (d _) i)).baseChange _ _ _ _).bijective
  · intro X Y hx hy g i z
    let f := (d X).map (d Y) g
    change b.f _ i (t X i _) =
      B.pull _ _ f i (b.f (s hy) i (t Y i z))
    rw [← b.pull]
    congr 1
    unfold t
    induction z using GAlg.baseChange_induction with
    | inc =>
      rw [baseChange_pull_inc,GAlg.Hom.baseChange_inc,GAlg.Hom.baseChange_inc,baseChange_pull_inc]
      exact congrArg _ (toc_sq v w _ _ ((d X).map_top _ g) i _)
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
    | smul _ _ h => rw [map_smul,map_smul,map_smul,map_smul,h]
  · intro X hx l
    change B.c (s hx) (Pic.pull (d X).top l) = b.t • b.f _ 2 (t X 2 _)
    rw [b.pic,baseChange_c,baseChange_c]
    unfold t
    rw [GAlg.Hom.baseChange_inc,shift_one v φ (d X) hx,one_smul]

end
end Anchor

attribute [local instance] etaleCohomology

theorem Normalization.conjugate {F : Type} [Field F] [NumberField F]
    [Concrete] [FiniteDimensionality] [Var.GeometricBC]
    [ProjectiveFacts F] [ProjectiveFacts (AlgClosure F)] (front : HasFronts (AlgClosure F))
    (ζ : Normalization F) (u : Anchor.Available ℂ)
    (h : ζ.setup.Facts) : ζ.rule.Conjugate := by
  have : Algebra.IsAlgebraic ℚ (AlgClosure F) := .trans _ F _
  let φ : AlgClosure F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨A,hA⟩ := u.descend φ.toRingHom
  intro p q _ _ _ _
  let s := ζ.setup p
  let t := ζ.setup q
  obtain ⟨a⟩ : Nonempty (A.Receives s.U) := hA p (ζ p).wheel
  obtain ⟨b⟩ : Nonempty (A.Receives t.U) := hA q (ζ q).wheel
  obtain ⟨r,hr⟩ := Anchor.link a b
  let e (x : Piece F) : s.U.H x.geo x.i ≃ₗ[ℂ] t.U.H x.geo x.i :=
    LinearEquiv.ofBijective _ (hr x.geo_spd.toSP x.i) ≪≫ₗ
      LinearEquiv.smulOfNeZero _ _ _ (pow_ne_zero x.j (inv_ne_zero r.ne))
  refine ⟨fun x => s.across x ≪≫ₗ e x ≪≫ₗ (t.across x).symm, ?_⟩
  intro x y w z
  simp only [LinearEquiv.trans_apply]
  apply (t.across y).injective
  rw [LinearEquiv.apply_symm_apply]
  change e y (s.across y ((s.act w).baseChange ℂ z)) =
    t.across y ((t.act w).baseChange ℂ _)
  rw [s.across_act front (h.numerical p), t.across_act front (h.numerical q),
      LinearEquiv.apply_symm_apply]
  exact (w.rescale front ((h.numerical p).baseChange ℂ front)
    ((h.numerical q).baseChange ℂ front) r _).symm

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
