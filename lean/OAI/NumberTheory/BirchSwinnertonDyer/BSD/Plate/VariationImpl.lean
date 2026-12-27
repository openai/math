module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SailOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Invariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.GKit.Grades

/-!
# Variation via total classes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath QP
open scoped Common.Analytic

variable {R k V : Type} [CommRing R] [Field k]


namespace Sail

variable (a : k →+* R) (ha : a.Smooth) [(spec a ha).AffCurve]
variable (b : V → k →+* Qbar) (d : ℕ)
variable (x y z : (Sch.spec a).pt (.id k))

variable (D : Dia (QP R)) (t : ∀ v, D.Threaded (.spec a (arch (b v))))

/-- Pair a total class with a path from x to y. -/
abbrev pen (v : V) :
    ((cargo a ha d x D).cordTotal a ha b) v →ₗ[ℚ]
      (specPath a ha b d x y) v →ₗ[ℚ] (D.cordFiber y.1 b) v :=
  (unpack a ha b d x y D v).toLinearMap ∘ₗ
    ((cargo a ha d x D).toFiber (.spec a (arch (b v))) ℚ (specTip a b v y)).overQ

lemma pen_pair :
    ((cargo a ha d x D).cordTotal a ha b).Pair (specPath a ha b d x y)
      (D.cordFiber y.1 b) (pen a ha b d x y D) :=
  (pair_unpack a ha b d x y D).pre ((cargo a ha d x D).cord_toFiber a ha b y)

abbrev initial (v : V) :=
  (pen a ha b d x x D v).flip (1 : P ℚ d (specTip a b v x) (specTip a b v x))

lemma initial_hom :
    ((cargo a ha d x D).cordTotal a ha b).Hom (D.cordFiber x.1 b)
      (initial a ha b d x D) :=
  (pen_pair a ha b d x x D).flip.left ((spec a ha).path_one b d _)

variable (v : V)


lemma pen_cls (q : PathQ (specTip a b v x) (specTip a b v y)) (w) :
    pen a ha b d x y D v w (cls ℚ d q) =
      (t v).step q (initial a ha b d x D v w) := by
  let one : P ℚ d (specTip a b v x) (specTip a b v x) := 1
  have h : append q one = cls ℚ d q := by
    rw [show one = 1 from rfl, ← cls_refl, append_cls, Path.Homotopic.Quotient.refl_trans]
  let s := (thread a ha x _ d).tensor (t v)
  refine Eq.trans ?_ (unpack_step a ha b d x x y D v (t v) q
    ((cargo a ha d x D).toFiber (.spec a (arch (b v))) ℚ (specTip a b v x) w) one)
  exact (congrArg₂ (fun z p => unpack a ha b d x y D v z p)
    (s.motionQ_toFiber ℚ q w) h).symm

include t
lemma initial_hit
    (u : (D.cordFiber x.1 b) v)
    (f : P ℚ d (specTip a b v x) (specTip a b v x) →ₗ[ℚ] (D.cordFiber x.1 b) v)
    (hf : ∀ q, f (cls ℚ d q) = (t v).step q u) :
    ∃ w, initial a ha b d x D v w = u := by
  let E : _ ≃ₗ[ℚ] (P ℚ d (specTip a b v x) (specTip a b v x) →ₗ[ℚ] (D.cordFiber x.1 b) v) := unpack a ha b d x x D v
  obtain ⟨z,hz⟩ := E.surjective f
  let s := (thread a ha x _ d).tensor (t v)
  have he : ∀ q : PathQ (specTip a b v x) (specTip a b v x), s.step q z = z := by
    intro q
    apply E.injective

    apply LinearMap.ext
    intro p
    obtain ⟨p,rfl⟩ := (append q).surjective p
    refine (unpack_step a ha b d x x x D v (t v) q z p).trans ?_
    change (t v).step q (E z p) = _
    rw [hz]
    induction p with
    | zero => simp
    | cls p => rw [append_cls, hf, hf, Dia.Threaded.step_trans]
    | add _ _ ih ig => rw [map_add, map_add, ih, ig, map_add, map_add]
    | smul _ _ ih => rw [map_smul, map_smul, ih, map_smul, map_smul]
  have rose : Bar.Rose ((spec a ha).pt (arch (b v))) := Bar.rose ..
  have : TopologicalSpace.MetrizableSpace ((Sch.spec a).pt (arch (b v))) :=
    rose.metrizable
  obtain ⟨w,hw⟩ := s.exists_toFiber_fixed (a := specTip a b v x) rose.bouquet he
  let one : P ℚ d (specTip a b v x) (specTip a b v x) := 1
  refine ⟨w, (congrArg (fun k => E k one) hw).trans ?_⟩
  rw [hz, show one = 1 from rfl, ← cls_refl, hf, Dia.Threaded.step_refl]

/-- Variation principle, allowing either whole or a degree via the projections. -/
lemma script {X Y : Cord (Mesh.geo b)}
    {m : ∀ v, X v →ₗ[ℚ] (specPath a ha b d x y) v →ₗ[ℚ] Y v}
    {px py} (hx : (D.cordFiber x.1 b).Hom X px) (hy : (D.cordFiber y.1 b).Hom Y py)
    (agree : ∀ v u (q : PathQ (specTip a b v x) (specTip a b v y)),
      m v (px v u) (cls ℚ d q) = py v ((t v).step q u))
    (lift : ∀ v r, ∃ u, px v u = r ∧
      ∃ f : P ℚ d (specTip a b v x) (specTip a b v x) →ₗ[ℚ] (D.cordFiber x.1 b) v,
        ∀ q, f (cls ℚ d q) = (t v).step q u) :
    X.Pair (specPath a ha b d x y) Y m := by
  apply (hx.comp (initial_hom a ha b d x D)).pair_of_surjective
  · intro v r
    obtain ⟨u,rfl,f,hf⟩ := lift v r
    obtain ⟨w,rfl⟩ := initial_hit a ha b d x D t v u f hf
    exact ⟨w,rfl⟩
  · apply ((pen_pair a ha b d x y D).compr₂ hy).congr
    intro v
    apply LinearMap.ext
    intro w
    apply TruncPath.ext (a := specTip a b v x) (b := specTip a b v y) (d := d)
    intro q
    exact (congrArg (py v) (pen_cls a ha b d x y D t v q w)).trans (agree v _ q).symm

end Sail

namespace Dia

variable (D : Dia (QP R))
variable (a : k →+* R) (ha : a.Smooth) [(spec a ha).AffCurve]
variable (b : V → k →+* Qbar)
variable (d : ℕ) (x y : (Sch.spec a).pt (.id k))
variable (t : ∀ v, D.Threaded (.spec a (arch (b v))))

theorem impl_variation
    (hn : ∀ v, (t v).Index (specTip a b v x) (d+1)) :
    (D.cordFiber x.1 b).Pair (specPath a ha b d x y) (D.cordFiber y.1 b)
      (fun v => (t v).action d (specTip a b v x) (specTip a b v y)) := by
  apply Sail.script a ha b d x y D t (Cord.hom_id _) (Cord.hom_id _)
  · intro v u q
    exact (t v).action_cls (hn v) u q
  · intro v u
    exact ⟨u, rfl, _, (t v).action_cls (hn v) u⟩

/-- Transport in an algebraic family, unipotent of low enough index,
defines a morphism of cords as a linear function of the truncated path. -/
theorem impl_variationN (n : ℤ)
    (hn : ∀ v, (t v).IndexN n (specTip a b v x) (d+1)) :
    (D.cordFiberN x.1 b n).Pair (specPath a ha b d x y) (D.cordFiberN y.1 b n)
      (fun v => (t v).actionN n d (specTip a b v x) (specTip a b v y)) := by
  apply Sail.script a ha b d x y D t
    ((D.cordFiberKit x.1 b).proj n) ((D.cordFiberKit y.1 b).proj n)
  · intro v u q
    refine ((t v).actionN_cls (hn v) _ q).trans ?_
    have e := ((t v).motionQ ℚ q).map_part n u
    rw [add_zero] at e
    exact Subtype.ext e
  · intro v r
    let j := ((D.pt (fiberArch x.1 (b v))).B ℚ).sliceIn ℚ n
    exact ⟨r.1, Subtype.ext (DG.mem_slice.mp r.2).eq,
      j ∘ₗ (t v).actionN n d (specTip a b v x) (specTip a b v x) r,
      fun q => congrArg j ((t v).actionN_cls (hn v) r q)⟩

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
