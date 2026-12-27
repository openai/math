module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Vase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Extension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.CutGrid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.DensityProof

/-!
# Right extension by subdivision
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

namespace Proof

def receivers (p : Aster ι G → Prop) (A : Aster ι G) (B : Subtype p) := A ≤ B.val

lemma below (p : Aster ι G → Prop) {A B : Aster ι G} (l : A ≤ B) :
    receivers p B ≤ receivers p A := fun _ => l.trans

variable {X : Subtype p ⥤ C} {Y : Subtype q ⥤ C}

/-- At a star in the small locus, representation is immediate. -/
def initialVase (X : Subtype p ⥤ C) (A : Subtype p) : Vase X (receivers p A.val) where
  obj := X.obj A
  leg :=
    { proj := fun _ h => X.map (homOfLE h)
      w := fun _ _ _ => (X.map_comp ..).symm }
  rep :=
    { hom_ext := fun {T f g} h => by
        have k : f ≫ X.map (𝟙 A) = g ≫ X.map (𝟙 A) := h A le_rfl
        simpa using k
      liftExists := fun x => ⟨x.proj A le_rfl,fun _ h => x.w _ _ h⟩ }

lemma initialVase_res {A B : Subtype p} (f : A ⟶ B) :
    (initialVase X A).res (initialVase X B) (below p (leOfHom f)) = X.map f := by
  apply (initialVase X B).injective
  rw [Vase.res_leg]
  exact Section.ext_iff_proj.mpr (fun _ h => X.map_comp f (homOfLE h))


variable {d : ℝ} (h : Span b p q d)

lemma span_receivingUP (y : Subdivision Y) : ReceivingUP Y h.incl := by
  intro A
  exact ((initialVase Y A).leg.narrow_represents h.incl le_rfl (h.narrow y _
    (fun _ _ l t => le_trans l t.le))).mpr (initialVase Y A).rep

lemma receivingUP (hp : Domain b p) (hq : Domain b q) (le : p ≤ q) (y : Subdivision Y) :
    ReceivingUP Y le := by
  obtain ⟨_,s⟩ := hp
  exact span_receivingUP (s.span' hq le) y

/-- Gluing sections on small receivers across a uniform cut. -/
lemma receiversMatch (hp : Habitat b p) (hx : Subdivision X)
    {c : BinaryCut ι G} (u : c.Uniform) :
    Vase.Match X (below p c.toLeft) (below p c.toRight)
      (below p c.leftMeet) (below p c.rightMeet) := by
  refine Vase.match_of_thick hp hx ?_ (fun _ => c.meet_le)
    (fun _ _ l r => le_trans l r) (fun _ _ l r => le_trans l r)
  obtain ⟨d,pos,k⟩ := u.split b
  exact
    { sub := fun _ => Or.rec c.toLeft.trans c.toRight.trans
      trim := fun _ _ l t => le_trans l t.le
      short := fun _ l => ⟨d,pos,fun _ t => k _ (le_trans l t.le)⟩ }

include h in
lemma vase_exists [HasPullbacks C] (hx : Subdivision X) :
    ∀ A : Subtype q, Nonempty (Vase X (receivers p A.val)) := by
  refine h.large.uniform h.pos _
    (fun A s => ⟨initialVase X ⟨_,h.cover A.property s⟩⟩) ?_
  rintro c k u ⟨l⟩ ⟨r⟩ ⟨m⟩
  exact l.exists_parent r m (receiversMatch h.small hx u)

variable (V : ∀ A : Subtype q, Vase X (receivers p A.val))

def prolong : Subtype q ⥤ C where
  obj A := (V A).obj
  map {A B} f := (V A).res (V B) (below p f.le)
  map_id A := (V A).res_id
  map_comp _ _ := (Vase.res_comp ..).symm

def prolongIso (le : p ≤ q) : (restrict le).obj (prolong V) ≅ X :=
  NatIso.ofComponents (fun A => (V (widen le A)).iso (initialVase X A)) (by
    intro A B f
    let a : Vase X (receivers p A.val) := V (widen le A)
    let b : Vase X (receivers p B.val) := V (widen le B)
    let x := initialVase X A
    let y := initialVase X B
    have k := below p (A:=A.val) (B:=B.val) f.le
    exact (a.res_comp b y k le_rfl).trans ((a.res_comp x y le_rfl k).symm.trans
      (congrArg (fun g => a.res x le_rfl ≫ g) (initialVase_res f))))

include h in
lemma prolong_subdivision (hx : Subdivision X) : Subdivision (prolong V) := by
  refine h.of_uniform (hx.transport (prolongIso V h.incl).symm) ?_
  intro c k u
  exact Vase.pb (V ⟨_,k.left⟩) (V ⟨_,k.right⟩) (V ⟨_,k.meet⟩) (V ⟨_,k.parent⟩)
    (receiversMatch h.small hx u)

lemma span_extension [HasPullbacks C] (hx : Subdivision X) :
    Nonempty (Extension X h.incl) := by
  let W A := Classical.choice (vase_exists h hx A)
  exact ⟨prolong W,prolong_subdivision h W hx,prolongIso W h.incl⟩

lemma exists_extension [HasPullbacks C] (hp : Domain b p) (hx : Subdivision X) :
    Nonempty (Extension X hp.valid) := by
  obtain ⟨_,s⟩ := hp
  exact span_extension s.span hx

end Proof

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
