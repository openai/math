module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Definition
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Split
import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Products
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
Over a finite étale map, restriction of an abelian scheme
is proper with geometrically connected fibers.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes

open Res

variable {X Y T U : Scheme.{0}} {f : Y ⟶ X} {R : AGp X} {G : AGp Y}

private lemma refine_pb (r : WeilRes f R G) [Etale f] (av : G.AbVar)
    {i : U ⟶ R.alg.X} {g : U ⟶ T} {t : T ⟶ X} (sq : IsPullback i g R.alg.π t)
    {V : Scheme.{0}} (j : V ⟶ T)
    {I : Type} [Finite I] {u : I → (V ⟶ Y)} (s : Sheets f (j ≫ t) u) :
    ∃ (Z : Scheme.{0}) (k : Z ⟶ U) (p : Z ⟶ V), IsPullback k p g j ∧
      IsProper p ∧ GeometricallyConnected p := by
  let c := R.cart (j ≫ t)
  let d i := G.cart (u i)
  let prod : OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.ProductAV (fun i => G.baseChange (u i)) :=
    ⟨_, _, r.bijective_projections s c d⟩
  have h := prod.av (fun i => av.baseChange _)
  have e := c.alg.pb.w.trans (Category.assoc _ _ _).symm
  exact ⟨_, sq.lift _ _ e, _, IsPullback.of_right
    (by rw [sq.lift_fst]; exact c.alg.pb) (sq.lift_snd ..) sq, h.proper, h.geo⟩

public lemma proper (r : WeilRes f R G) [Etale f] [IsFinite f] (av : G.AbVar) :
    IsProper R.alg.π := by
  have : UniversallyClosed R.alg.π := by
    constructor
    intro U T i t g sq C hC
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨V,v,_,⟨y,hy⟩,I,_,u,s⟩ := sheets_local f (t x)
    obtain ⟨z,hz,-⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    let j := pullback.fst t v
    have h := s.comp (pullback.snd t v)
    rw [← pullback.condition] at h
    obtain ⟨Z,k,p,pb,_,-⟩ := r.refine_pb av sq.flip j h
    have hop : IsOpen (j ⁻¹' (g '' C)ᶜ) := by
      rw [Set.preimage_compl, ← Scheme.image_preimage_eq_of_isPullback pb]
      exact (p.isClosedMap _ (hC.preimage k.continuous)).isOpen_compl
    rw [← hz] at hx
    exact ⟨_, Set.image_preimage_subset j _, j.isOpenMap _ hop, ⟨z, hx, hz⟩⟩
  exact {}

public lemma geo (r : WeilRes f R G) [Etale f] [IsFinite f] (av : G.AbVar) :
    GeometricallyConnected R.alg.π := by
  constructor
  intro K _ t U i g sq
  let j := Sp.map (algebraMap K (AlgebraicClosure K))
  obtain ⟨I,_,u,s⟩ := sheets_geom f (j ≫ t)
  obtain ⟨Z,k,p,pb,-,_⟩ := r.refine_pb av sq j s
  have := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : Surjective j := ⟨fun _ => ⟨default, Subsingleton.elim ..⟩⟩
  have : Surjective k :=
    MorphismProperty.of_isPullback (P := @Surjective) pb.flip inferInstance
  exact k.surjective.connectedSpace k.continuous

end OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRes
