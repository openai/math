module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import Mathlib.Topology.Homotopy.Lifting

/-!
# Along straight segments in the face
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open scoped unitInterval ContinuousMap

variable (B)

lemma leg_eq (y : B.D.Mark) (a : ι → ℂ) (s : ℂ) (z : B.D.Mark)
    (p : Path y z)
    (hp : ∀ i, center B (p i) = center B y + ((i : ℝ)*s : ℂ) • a) :
    leg B y a s = z := by
  obtain ⟨q,hq⟩ : ∃ q : Path y (leg B y a s),
      ∀ i, center B (q i) = center B y + ((i : ℝ)*s : ℂ) • a :=
    Classical.epsilon_spec (show ∃ t, ∃ q : Path y t, ∀ i,
      center B (q i) = center B y + ((i : ℝ)*s : ℂ) • a from ⟨z,p,hp⟩)
  have h := B.D.covering.eq_of_comp_eq q.continuous p.continuous
    (funext fun i => B.face.injective_coord ((hq i).trans (hp i).symm))
    0 (q.source.trans p.source.symm)
  exact q.target.symm.trans ((congrFun h 1).trans p.target)

lemma leg_start (y : B.D.Mark) (a : ι → ℂ) : leg B y a 0 = y :=
  leg_eq B _ _ _ _ (.refl y) (fun _ => by simp)

lemma leg_family {S : Type} [TopologicalSpace S]
    {y : S → B.D.Mark} {a : S → (ι → ℂ)} {s : S → ℂ}
    (hy : Continuous y) (ha : Continuous a) (hs : Continuous s)
    (h : ∀ t (i : I), center B (y t) + ((i : ℝ)*s t : ℂ) • a t ∈ B.face.good) :
    Continuous (fun t => leg B (y t) (a t) (s t)) ∧
      ∀ t, ∃ p : Path (y t) (leg B (y t) (a t) (s t)),
        ∀ i, center B (p i) = center B (y t) + ((i : ℝ)*s t : ℂ) • a t := by
  let f : C(I × S, B.D.Pt) :=
    ⟨fun p => B.face.point _ (h p.2 p.1), by
      apply B.face.continuous_of_coord
      simp_rw [B.face.coord_point]
      exact ((continuous_center B).comp (hy.comp continuous_snd)).add <|
        ((Complex.continuous_ofReal.comp continuous_fst.subtype_val).mul
          (hs.comp continuous_snd)).smul (ha.comp continuous_snd)⟩
  have init (t) : f (0,t) = B.D.loc (y t) := by
    apply B.face.injective_coord
    simp [f,B.face.coord_point,center]
  let g := B.D.covering.liftHomotopy f ⟨y,hy⟩ init
  have e0 (t) : g (0,t) = y t := B.D.covering.liftHomotopy_zero ..
  have pl (i t) : B.D.loc (g (i,t)) = f (i,t) :=
    congrFun (B.D.covering.liftHomotopy_lifts ..) _
  let p (t : S) : Path (y t) (g (1,t)) :=
    ⟨⟨fun i => g (i,t), g.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      e0 t, rfl⟩
  have hp t i : center B (p t i) = center B (y t) + ((i : ℝ)*s t : ℂ) • a t :=
    (congrArg _ (pl i t)).trans (B.face.coord_point _ (h t i))
  simp_rw [show ∀ t, leg B (y t) (a t) (s t) = g (1,t)
    from fun t => leg_eq B _ _ _ _ (p t) (hp t)]
  exact ⟨g.continuous.comp (continuous_const.prodMk continuous_id), fun t => ⟨p t,hp t⟩⟩

lemma leg_point (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (h : ∀ i : I, center B y + ((i : ℝ)*s : ℂ) • a ∈ B.face.good) :
    ∃ p : Path y (leg B y a s),
        ∀ i, center B (p i) = center B y + ((i : ℝ)*s : ℂ) • a :=
  (leg_family B continuous_const continuous_const continuous_const (fun _ => h)).2 ()

lemma center_leg (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (h : ∀ i : I, center B y + ((i : ℝ)*s : ℂ) • a ∈ B.face.good) :
    center B (leg B y a s) = center B y + s • a := by
  obtain ⟨p,hp⟩ := leg_point B y a s h
  simpa using hp 1

lemma continuousOn_leg (y : B.D.Mark) (a : ι → ℂ) {S : Set ℂ}
    (h : ∀ s ∈ S, ∀ i : I, center B y + ((i : ℝ)*s : ℂ) • a ∈ B.face.good) :
    ContinuousOn (leg B y a) S :=
  continuousOn_iff_continuous_domRestrict.mpr
    (leg_family B (y := fun _ : S => y) (a := fun _ => a) (s := fun s => s.val)
      continuous_const continuous_const continuous_subtype_val
      (fun s => h s s.prop)).1

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
