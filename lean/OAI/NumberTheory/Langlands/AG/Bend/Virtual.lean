module

public import OAI.NumberTheory.Langlands.AG.Bend.Space
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy

/-!
# Virtual orientation of stamp deformation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable (s : QIdeal.Stamp X)

abbrev sectionMap := s.sec.toTotal
abbrev dir := (dual s).totalProj
abbrev cyl := (bundle s).totalProj
abbrev down := QC.totalPull (b X) (dual s)

lemma square :
    IsPullback (root s) (eqn s).ι (sectionMap s) (scale s) := by
  refine isPullback_of_app ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · exact Space.hom_ext fun _ v => congrArg (Sigma.mk _) v.property.symm
  · intro A x y e
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    exact ⟨⟨y, e.eq.symm⟩, rfl, rfl⟩

lemma cylinder : IsPullback (down s) (cyl s) (dir s) (b X) := QC.isPullback_total ..

def corner : (dual s).total ⟶ (bundle s).total where
  app {A} w := ⟨⟨w.1, (1 : A)⟩, w.2⟩
  naturality {_ B} φ w :=
    congrArg (fun t : B => (⟨⟨X.map φ w.1, t⟩,
      (dual s).map φ rfl w.2⟩ : (bundle s).total B)) (map_one φ.hom).symm

lemma scale_corner : corner s ≫ scale s = 𝟙 _ := by
  apply Space.hom_ext
  intro A
  rintro ⟨x, w⟩
  exact congrArg (Sigma.mk x) (one_smul A w)

lemma cylinder_corner : IsPullback (corner s) (dir s) (cyl s) (atOne X) := by
  exact IsPullback.of_right (show IsPullback (𝟙 _) (dir s) (dir s) (𝟙 _) from .id_horiz _)
    rfl (cylinder s)

lemma square_corner : IsPullback (one s) (sectionMap s) (eqn s).ι (corner s) := by
  refine IsPullback.of_right ?_ rfl (square s)
  rw [scale_corner]
  exact .id_horiz _

lemma fiber_one : IsPullback (one s) (𝟙 _) (proj s) (atOne X) :=
  (square_corner s).paste_vert (cylinder_corner s)

lemma fiber_zero :
    IsPullback (start s).ι ((start s).ι ≫ root s) (proj s) (atZero X) := by
  refine isPullback_of_app ?_ (fun _ _ _ e _ => Subtype.ext e) ?_
  · exact Space.hom_ext fun _ v =>
      show (proj s).app _ = (atZero X).app _ from congrArg (Sigma.mk _) v.property
  · intro A v y e
    have r : x s v = y := congrArg Sigma.fst e
    exact ⟨⟨v, congrArg (fun z : base X A => (z.2 : A)) e⟩, rfl, r⟩

variable [ChowBM k] [Biv (Space k)]

lemma base_return {S T : Space k} {f : X ⟶ Y} {g : S ⟶ T}
    {a : S ⟶ X} {b : T ⟶ Y} {c : X ⟶ S} {d : Y ⟶ T}
    (sq : IsPullback a g f b) (sq' : IsPullback c f g d)
    (e : c ≫ a = 𝟙 X) (e' : d ≫ b = 𝟙 Y) (x : Op f) :
    (x.base sq).base sq' = x := by
  rw [Op.base_base]
  generalize_proofs h
  revert h
  rw [e, e']
  exact fun _ => x.base_id

variable [Orientation k]

def graphOp : Op (sectionMap s) :=
  (flatOp (dir s)).divide (show sectionMap s ≫ dir s = 𝟙 X from rfl) (Op.unit X)

def virtual : Op (proj s) :=
  ((flatOp (dir s)).base (cylinder s)).thenAs ((graphOp s).base (square s)) rfl

variable [BMLaws (Space k)] [AffineHomotopyAPI k]

lemma section_rep : BRep (sectionMap s) :=
  (total_homotopy s.L.dual.isLine).rep.of_section rfl

lemma sub_rep : BRep (eqn s).ι := (section_rep s).base (square s)

omit [BMLaws (Space k)] in
lemma cyl_rep : BRep (cyl s) :=
  (total_homotopy s.L.dual.isLine).rep.base (cylinder s)

lemma proj_rep : BRep (proj s) := (sub_rep s).comp (cyl_rep s)

lemma virtual_one : (virtual s).base (fiber_one s) = Op.unit X := by
  refine (Op.thenAs_base ((flatOp (dir s)).base (cylinder s))
    ((graphOp s).base (square s)) (e := (show _ = proj s from rfl))
    (cyl_rep s) (sub_rep s) (cylinder_corner s) (square_corner s)
    (show _ = 𝟙 X from rfl) (fiber_one s)).trans ?_
  rw [base_return (cylinder s) (cylinder_corner s) rfl rfl,
    base_return (square s) (square_corner s) rfl (scale_corner s)]
  exact (total_homotopy s.L.dual.isLine).toStrong.then_divide (section_rep s) rfl (Op.unit X)

end Bend
end OAI.NumberTheory.Langlands.AG
