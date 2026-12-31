module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Unison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Collect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
Matching Y via the colimit presentation over the universal cover.
Given a matched quotient span and alignment of universal torsors there,
the slates presentation (`Sites.Alignment`) is a common index site upstairs.
The colimit is unchanged when using this presentation, by density.
This leads to the simple characterization Plays: respecting each matched label
at a test of the quotient span (a label is matched when the alignment
transmutes its torsor index g into a constant index h).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D U : Display k} {E V : Display l}
variable {G H : Type} [Group G] [Group H]
variable {Q : Deck U G} {R : Deck V H}

/-- Diagram of realizations on unary tests. -/
abbrev strings (S : Scene D C) (i : DisplayMap Q.quot D) :=
  i.functor ⋙ S.toFunctor

/-- Y as colimit of the unary tests upstairs. -/
structure Pearl (S : Scene D C) (i : DisplayMap Q.quot D) {Y : C}
    (a : G →* End Y) where
  bead (X) : S.obj (i.obj X) ⟶ Y
  natural {X Z} (f : X ⟶ Z) : S.map (i.map f) ≫ bead Z = bead X ≫ a (Q.tag f)
  collect : Collect (Q.incl.functor ⋙ strings S i) (fun X => bead (Q.incl.obj X))

variable {S : Scene D C} {T : Scene E C}
variable {i : DisplayMap Q.quot D} {j : DisplayMap R.quot E}
variable {Y Z : C} {a : G →* End Y} {b : H →* End Z}
variable {e : Retag k l} {σ : S.aff ≅ e.functor ⋙ T.aff}

namespace Pearl

section

variable (p : Pearl S i a)

/-- Torsor index g: the inverse translation of the distinguished bead. -/
def atIndex (X) (g : G) : S.obj (i.obj X) ⟶ Y :=
  p.bead X ≫ a g⁻¹

lemma turn (X) (g h : G) :
    p.atIndex X g ≫ a h = p.atIndex X (g * h⁻¹) := by
  rw [atIndex,atIndex,Category.assoc,mul_inv_rev,inv_inv,map_mul]; rfl

variable {d : Retag l k} {F : View d E Q.quot} {P : Presentation E}
variable (m : Legend P F)

abbrev chain (X : P.site.Test) :=
  p.atIndex (F.obj (P.proj.obj X)) (m.index X)

variable [IsSite U] [IsSite E] [IsSiteMap i] [IsDenseView F]

lemma collectLegend :
    Collect (P.proj.functor ⋙ F.functor ⋙ strings S i) (p.chain m) := by
  refine (p.collect.along ?_ m.route).transport
    (b := P.proj.functor ⋙ F.functor ⋙ strings S i)
    (fun X => (strings S i).mapIso (m.adjIso X)) ?_ _ ?_
  · intro W
    exact Q.incl.isSheaf (i.isSheaf (S.sheaf W))
  · intro X Z f
    simpa only [Functor.map_comp] using! congrArg (strings S i).map (m.comm f)
  · intro X
    change S.map (i.map (m.adj X)) ≫ p.bead _ ≫ a (m.index X)⁻¹ = p.bead _
    rw [← Category.assoc,p.natural,m.adj_tag,Category.assoc]
    change p.bead _ ≫ (a (m.index X)⁻¹ * a (m.index X)) = _
    rw [← map_mul,inv_mul_cancel,map_one,End.one_def,Category.comp_id]

end

variable (p : Pearl S i a) (q : Pearl T j b) {u : Unison σ i j}
variable (A : Deck.Alignment u.L u.R)

/-- A Y-match realizes A if it respects all matched labels. -/
def Plays (v : Y ≅ Z) : Prop :=
  ∀ X g h, (∀ x, A.dial X x * A.motion g = h) →
    p.atIndex (u.L.obj X) g ≫ v.hom =
      (u.twin X).hom ≫ q.atIndex (u.R.obj X) h

variable [IsSite U] [IsSiteMap i]

lemma plays_ext {W : C} {f g : Y ⟶ W}
    (h : ∀ X m n, (∀ x, A.dial X x * A.motion m = n) →
      p.atIndex (u.L.obj X) m ≫ f = p.atIndex (u.L.obj X) m ≫ g) :
    f = g :=
  (p.collectLegend A.source).ext (fun X => h _ _ _ (A.slates.label X).agree)

lemma plays_unique {v w} (hv : Plays p q A v) (hw : Plays p q A w) : v = w :=
  Iso.ext (plays_ext p A (fun X m n h => (hv X m n h).trans (hw X m n h).symm))

lemma plays_eqv {v} (hv : Plays p q A v) (g : G) :
    a g ≫ v.hom = v.hom ≫ b (A.motion g) := by
  apply plays_ext p A
  intro X m n h
  rw [← Category.assoc,turn,
      ← Category.assoc _ v.hom (b _),hv X m n h,Category.assoc,turn]
  exact hv X _ _ (fun x => by rw [map_mul,map_inv, ← mul_assoc,h])

variable [IsSite V] [IsSiteMap j]

/-- Every alignment gives a unique Y-match realizing it; necessarily equivariant. -/
theorem plays_iso : ∃! v, Plays p q A v := by
  obtain ⟨v,hv⟩ := (p.collectLegend A.source).iso (q.collectLegend A.target)
    (fun X => u.twin (A.slates.proj.obj X))
    (fun f => u.natural (A.slates.proj.map f))
  have h : Plays p q A v := fun X m n h => hv (A.slates.test X ⟨m,n,h⟩)
  exact ⟨v,h,fun _ hw => plays_unique p q A hw h⟩

end Pearl
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
