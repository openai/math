module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.Mean
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Player
import OAI.NumberTheory.Langlands.MeanBasic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Bridge rules, including image comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open CategoryTheory.Langlands

open Rack Jensen BLine Filter Set Topology

variable {K V : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [Fintype V] {E : Edge K V} {b : Batch E}

structure Comparison (E : Edge K V) (f : Parts K V → ℝ) : Prop where
  wpsh (v) : WPSHOn (E.U v) (f ∘ read v)
  le : E.Comp f

lemma Test.compare (T : Test b) (f : Parts K V → ℝ)
    (h : ∀ v, WPSHOn (E.U v) (f ∘ read v))
    (s : f (spot b T.center) ≤ T.source (f ∘ spot b)) :
    E.Comparison f := by
  refine ⟨h, ?_⟩
  rw [T.edge f h, T.center_eq] at s
  exact s

lemma Comparison.sub [IsAlgClosed K] [CompleteSpace K]
    {f g} (hf : E.Comparison f) (hg : E.Prescribe g) :
    E.Comparison (fun z => f z - g z) := by
  obtain ⟨b⟩ := E.batch
  obtain ⟨T⟩ := test b
  refine T.compare _ ?_ ?_
  · simp only [sub_eq_add_neg]
    exact fun v => (hf.wpsh v).add (hg.harm v).neg.wpshOn
  · change _ ≤ T.source (fun z => (f ∘ spot b) z - (g ∘ spot b) z)
    rw [Mean.sub, T.edge f hf.wpsh, T.edge g (fun v => (hg.harm v).wpshOn),
      T.center_eq, ← hg.center]
    exact sub_le_sub hf.le le_rfl

open BF Wings LForm
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] [FBComplement C]
  [LMS.CompletionTheory.{0}]
  {A B : Row (FB C)} {P Q : FG C} {L : LForm P} {M : LForm Q}

lemma Soft.image [BringAPI.{0, 0}] {Ω : Type} {J : JensenTest Ω}
    {g : Gens (FB.system C) Ω}
    {x : Ω → Cell L} (hx : Soft J g .pos x)
    {y : Ω → Cell M} (hy : Soft J g .pos y)
    (c : L.Coord A) (d : M.Coord B) {f} (p : CastMember J g f) :
    Soft J g .pos (fun z => addImage c d (f z) (x z) (y z)) := by
  refine hx.map hy zero_lt_one _ ?_ ?_
  · intro u v hu hv
    rw [cellSigned_coord d]
    simp only [addImage, d.place.symm_apply_apply]
    exact BringAPI.image p (hu.coord c) (hv.coord d)
  · intro z a b x y
    rw [one_mul]
    exact rdist_addImage ..

variable [IsAlgClosed K] [CompleteSpace K] [NatTransferWorks.{0, 0}]
  {g : Gens (FB.system C) (Parts K V)} {i : Side}

/-- Apply after forming expressions of positive sign, in particular
joins of images using `Soft.image`. Given the caller's collar comparison
and gap formula V(image join floor) - V(floor). -/
lemma Strong.marginal (h : E.Strong g i) (T : Test b)
    (x y : Parts K V → Cell L)
    (hx : Soft T.toJensenTest (pull g (spot b)) .pos (x ∘ spot b))
    (col : ∀ v, WPSHOn (E.U v) (fun z => rk (x (read v z))))
    (hy : E.Prescribe (fun z => rk (y z))) :
    E.Comparison (fun z => rk (x z) - rk (y z)) :=
  (T.compare (fun z => rk (x z)) col (hx.rank (h.joint T))).sub hy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge
