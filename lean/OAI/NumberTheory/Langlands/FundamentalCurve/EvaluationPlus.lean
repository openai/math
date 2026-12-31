module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.ActualSlice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Evaluation

/-!
Slice-model compatibilities for evaluation, explicit ambient colimit via maps out,
and spelling out the immediate pullback convention on QC structures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory
open Sites

variable {k : Type} [CommRing k] {Z : Type} [Group Z]
variable {c d : Context Z}

namespace Frame
variable (F : Frame k Z) [F.Vertical]

abbrev slice (sep : Bool) (c : Context Z) := (F.space sep c).slice

/-- The restriction on substitution sites realizes pullback along the actual
arrow in the ambient category. -/
def sliceSub (sep : Bool) (s : c ⟶ d) :
    Over.pullback (F.objectSub sep s) ⋙ F.slice sep c ≅
      F.slice sep d ⋙ (F.sub sep s).restrictSh :=
  (F.subHom sep s).slicePullback

/-- Y_c is literally the restriction up to iso, identity on labels. -/
def objectAllow (c : Context Z) :
    F.object false c ≅ F.allow.restrictSh.obj (F.unrestricted.object false c) :=
  (F.unrestricted.space false c).recodeIso F.allow

lemma objectAllow_label (X : F.site.Test) (s : F.idx X ⟶ c) :
    asec (F.objectAllow c).hom.hom X (F.objectPt false X s) =
      F.unrestricted.objectPt false (F.allow.obj X) s :=
  (F.unrestricted.space false c).recode_η F.allow (X := X) (.up s)

set_option backward.isDefEq.respectTransparency.types false in
/-- The restriction on stage sites realizes restriction on slices via `objectAllow`. -/
def sliceAllow (c : Context Z) :
    Over.post F.allow.restrictSh ⋙ Over.map (F.objectAllow c).inv ⋙ F.slice false c ≅
      F.unrestricted.slice false c ⋙ (F.allowStage false c).restrictSh :=
  (F.unrestricted.space false c).sliceRecode F.allow

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open CategoryTheory Sites

variable {k : Type} [Field k] {G : Ground} (g : Game G k) (res : Bool)
variable (c : Context G.Z)
local notation "F" => g.curve res

abbrev labelY : SAt ((F).object false c).obj (g.grid res c) :=
  (F).objectPt false _ (𝟙 c)

/-- Colimit in ambient category, via maps out, using that maps out of a test
are sections. -/
theorem objectGridColimit (A : (F).site.Sh) :
    let e := fun t : (F).object false c ⟶ A => asec t.hom _ (g.labelY res c)
    Function.Injective e ∧
      ∀ x, x ∈ Set.range e ↔ ∀ r, rsec A.obj (g.gridRow r) x = x := by
  let P := (F).space false c
  let R := P.proj.functor.op ⋙ A.obj
  let u := P.homEquiv A
  change Function.Injective (fun t => gsec (u t) (g.board res false c)) ∧ _
  refine ⟨(g.injective_board (P := R)).comp u.injective,fun x => ?_⟩
  refine Iff.trans ?_ (g.board_descends_iff (P := R))
  exact ⟨fun ⟨t,ht⟩ => ⟨u t,ht⟩,
    fun ⟨s,hs⟩ => by obtain ⟨t,rfl⟩ := u.surjective s; exact ⟨t,hs⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

structure TestModule (R : Type) [CommRing R] (X : Type 1) where
  add : AddCommGroup X
  mod : @Module R X _ add.toAddCommMonoid

namespace TestModule

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Type 1}

def Semi (u : TestModule R X) (v : TestModule S Y) (e : R →+* S) (f : X → Y) : Prop :=
  letI := u.add
  letI := v.add
  letI := u.mod
  letI := v.mod
  (∀ x y, f (x + y) = f x + f y) ∧ (∀ (r : R) x, f (r • x) = (e r) • f x)

/-- Universal property of scalar extension. -/
def Expands (u : TestModule R X) (v : TestModule S Y) (e : R →+* S) (f : X → Y) : Prop :=
  Semi u v e f ∧
  ∀ {Z} (w : TestModule S Z) (g : X → Z), Semi u w e g →
    ∃! t, Semi v w (.id _) t ∧ t ∘ f = g

end TestModule

variable {k : Type} [CommRing k] {D E : Display k}

/-- Test-wise QC structure on underlying sheaf A. -/
structure QCOnTests (A : D.Sh) where
  val (X) : TestModule X.base.unop (SAt A.obj X)
  expands {X Y} (f : X ⟶ Y) :
    (val Y).Expands (val X) (coeff (baseMap f)).toRingHom (rsec A.obj f)

/-- Consequently QC structures pull back by pointwise restriction:
everything is evaluated at F.obj. -/
abbrev QCOnTests.restrict [IsSite D] {A : E.Sh} (u : QCOnTests A)
    (F : DisplayMap D E) [IsSiteMap F] : QCOnTests (F.restrictSh.obj A) where
  val X := u.val (F.obj X)
  expands f := by
    have h := u.expands (F.map f)
    rw [F.base_map] at h
    exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open CategoryTheory Sites

section
variable {k : Type} [CommRing k] {κ : Cardinal} (X : Record.Chart κ (Aff k))
private lemma step_refl : X.step (Record.Placement.refl _) = 𝟙 X.universal := by
  rw [← X.toChart_universal]
  unfold Record.Chart.step Record.Chart.toChart
  congr 1
  exact X.act_refl

private lemma step_comp (r s : X.Move) : X.step (r.thenPlace s) = X.step r ≫ X.step s := by
  erw [Record.Chart.step,Record.Chart.step,Record.Chart.step,Record.Chart.gen_comp]
  congr 1
  exact X.act_thenPlace ..
end

namespace Game

variable {k : Type} [Field k] {G : Ground} (g : Game G k) (res : Bool)
variable (c : Context G.Z)

lemma gridRow_refl :
    g.gridRow (Record.Placement.refl (g.stage c).recordChart.toRows) = 𝟙 (g.grid res c) := by
  unfold gridRow
  rw [step_refl,Frame.fiberMap_id]

lemma gridRow_comp (r s : (g.stage c).recordChart.Move) :
    g.gridRow (res := res) (c := c) (r.thenPlace s) = g.gridRow r ≫ g.gridRow s := by
  unfold gridRow
  rw [step_comp]
  exact (g.curve res).fiberMap_comp ..

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve
