module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.PPSystem.Sandwich
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
## Support under splitting by observables

If a rectangle operation is obtained from a supported one by projecting values
onto one observable subgroup along a disjoint observable subgroup, then it too
is supported. We use this, for instance, at marker jets.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

@[expose] public section

noncomputable section

namespace BSD.P3.Support.PPSystem

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [SharedCat.SubobjectComplete C]
  {X E Z : C} {I J : Type} [Finite I] [Finite J]

variable {P : PPSystem X}
open Subobject Preadditive

/-- Support for the equality relation between two rows: tested on
tuples after substituting any admitted matrices of variables. -/
def PairGood (P : PPSystem X) (f : Power X J ⟶ E) (b : Power X I ⟶ E) : Prop :=
  ∀ {L : Type} [Finite L] (x : Power X L ⟶ Power X J) (y : Power X L ⟶ Power X I),
    P.Entries x → P.Entries y → P.Good (kernelSubobject (x ≫ f - y ≫ b))

theorem PairGood.entry {f : Power X J ⟶ E} {b : Power X I ⟶ E}
    (h : P.PairGood f b) {s : E ⟶ Power X I} (e : s ≫ b = 𝟙 _)
    (j : J)
    (a : E ⟶ X) (ha : ∀ i : I, P.Admits (biproduct.ι (fun _ => X) i ≫ b ≫ a)) :
    P.Admits (biproduct.ι (fun _ => X) j ≫ f ≫ a) := by
  rw [← Category.assoc]
  let z := biproduct.ι (fun _ => X) j ≫ f
  change P.Admits (z ≫ a)
  classical
  let Y := Power X (Option I)
  let x : Y ⟶ X := biproduct.π _ none
  let y : Y ⟶ Power X I := biproduct.lift (fun i => biproduct.π _ (some i))
  let read : Y ⟶ Power X Bool :=
    biproduct.lift (fun i => if i then y ≫ b ≫ a else x)
  have yn : biproduct.ι (fun _ => X) none ≫ y = 0 := by
    ext; simp [y]
  have ys (i : I) : biproduct.ι (fun _ => X) (some i) ≫ y = biproduct.ι (fun _ => X) i := by
    ext; simp [y,biproduct.ι_π]
  let H := kernelSubobject (x ≫ z - y ≫ b)
  have HH : P.Good H := by
    unfold H z; rw [← Category.assoc]
    apply h
    · rintro (_|i) k <;> simp [biproduct.components,x]
      rw [biproduct.ι_π]; split <;> simp
    · rintro (_|i) k <;> simp [biproduct.components,y]
      rw [biproduct.ι_π]; split <;> simp
  unfold Admits
  suffices graphRel (z ≫ a) = H.push read by
    rw [this]
    refine HH.push read ?_
    rintro i (_|_) <;> simp [biproduct.components, read]
    · cases i <;> simp [x]
    · rw [← Category.assoc]
      cases i
      · simp [yn]
      · rw [ys]; apply ha
  apply le_antisymm
  · let l : X ⟶ Y := biproduct.lift (Option.elim · (𝟙 _) (fun i => z ≫ s ≫ biproduct.π _ i))
    have lx : l ≫ x = 𝟙 X := biproduct.lift_π _ _
    have lb : l ≫ y ≫ b = z := by
      rw [← Category.assoc, show l ≫ y = z ≫ s by ext; simp [y,l], Category.assoc, e, Category.comp_id]
    unfold graphRel
    rw [← Subobject.push_top, show graphMap (z ≫ a) = l ≫ read from ?_, Subobject.push_comp, Subobject.push_top]
    · apply push_mono
      rw [image_le_kernel_iff,comp_sub,lb,← Category.assoc,lx,Category.id_comp,sub_self]
    · ext (_|_) <;> simp [read,lx]
      rw [← lb]
      simp
  · have he : H.arrow ≫ x ≫ z = H.arrow ≫ y ≫ b := by
      rw [← sub_eq_zero,← comp_sub]; exact kernelSubobject_arrow_comp _
    rw [← Subobject.push_arrow_top H, ← Subobject.push_comp, Subobject.push_top,
      image_le_graphRel]
    simpa [read] using congrArg (· ≫ a) he

omit [SharedCat.SubobjectComplete C] in
private theorem pull_proj_congr {A : Subobject Z} {f g : E ⟶ Z}
    (h : f ≫ A.proj = g ≫ A.proj) : A.pull f = A.pull g := by
  rw [← pull_proj_bot A,← pull_comp,← pull_comp,h]

omit [SharedCat.SubobjectComplete C] in
private theorem test_graph {Y : C} {f t : E ⟶ Z} (x : Y ⟶ E) (y : Y ⟶ Z)
    {U V : Subobject Z} (hd : U ⊓ V = ⊥)
    (hu : imageSubobject f ≤ U) (hv : imageSubobject (f - t) ≤ V) :
    kernelSubobject (x ≫ f - y) = U.pull y ⊓ V.pull (y - x ≫ t) := by
  rw [← pull_proj_bot U, pull_bot,image_le_kernel_iff] at hu
  rw [← pull_proj_bot V, pull_bot,image_le_kernel_iff,sub_comp,sub_eq_zero] at hv
  rw [← pull_bot,← hd, ← pull_neg, neg_sub,pull_inf]
  congr 1
  · exact pull_proj_congr (by rw [sub_comp,Category.assoc,hu,comp_zero,sub_zero])
  · exact pull_proj_congr (by rw [sub_comp,Category.assoc,hv,sub_comp,Category.assoc])

private theorem Entries.sub {f g : Power X I ⟶ Power X J}
    (hf : P.Entries f) (hg : P.Entries g) : P.Entries (f-g) := by
  intro i j
  rw [biproduct.components,sub_comp,comp_sub]
  exact (hf i j).sub (hg i j)

variable {K : Type} [Finite K]

private theorem split {f : Power X K ⟶ E} (b : Power X I ⟶ E)
    (k : E ⟶ Z) [Mono k]
    (d : Power X J ⟶ Z) (g : Power X K ⟶ Power X J) (hg : P.Entries g)
    (U V : Subobject Z) (hd : U ⊓ V = ⊥)
    (hU : P.Good (U.pull (b ≫ k)))
    (hV : P.Good (V.pull (biproduct.desc (Sum.elim
      (fun i => biproduct.ι (fun _ => X) i ≫ b ≫ k) (fun j => biproduct.ι (fun _ => X) j ≫ d)))))
    (hu : imageSubobject (f ≫ k) ≤ U) (hv : imageSubobject (f ≫ k - g ≫ d) ≤ V) :
    P.PairGood f b := by
  classical
  intro _ _ x y hx hy
  rw [← kernelSubobject_comp_mono _ k, ← pull_bot,sub_comp,Category.assoc,Category.assoc,
    pull_bot,test_graph _ _ hd hu hv]
  refine PPSystem.Good.inf ?_ ?_
  · rw [pull_comp]
    exact hU.pull _ hy
  · let L : Power X I ⟶ Power X (I ⊕ J) :=
      biproduct.desc (fun i => biproduct.ι (fun _ => X) (.inl i))
    let R : Power X J ⟶ Power X (I ⊕ J) :=
      biproduct.desc (fun j => biproduct.ι (fun _ => X) (.inr j))
    let M : Power X (I ⊕ J) ⟶ Z := biproduct.desc (Sum.elim
      (fun i => biproduct.ι (fun _ => X) i ≫ b ≫ k) (fun j => biproduct.ι (fun _ => X) j ≫ d))
    have lM : L ≫ M = b ≫ k := by ext; simp [L,M]
    have rM : R ≫ M = d := by ext; simp [R,M]
    have hL : P.Entries L := by
      intro i j
      rw [biproduct.components,biproduct.ι_desc_assoc,biproduct.ι_π]; split <;> simp
    have hR : P.Entries R := by
      intro i j
      rw [biproduct.components,biproduct.ι_desc_assoc,biproduct.ι_π]; split <;> simp
    rw [show _ - _ = (y ≫ L - x ≫ g ≫ R) ≫ M by simp [lM,rM],pull_comp]
    exact hV.pull _ ((hy.comp hL).sub (hx.comp (hg.comp hR)))

end BSD.P3.Support.PPSystem

namespace BSD.P2.Realization

open Box P3.CoeffMod P3.Support

variable (R : Realization) (m : ℕ) {D E F : R.Rect} {S : Set ℝ}

/-- Column presentation at finite coefficients. -/
def modColumn (D : R.Rect) : (R.labelDiagram (cyc m)).obj D ⟶ Power (R.Wmod m) D.Index :=
  biproduct.lift (c _ D)

/-- Row presentation at finite coefficients. -/
def modRow (D : R.Rect) : Power (R.Wmod m) D.Index ⟶ (R.labelDiagram (cyc m)).obj D :=
  biproduct.desc (d (R.labelDiagram (cyc m)) D)

@[reassoc]
theorem modColumn_π (i : D.Index) :
    R.modColumn m D ≫ biproduct.π _ i = c (R.labelDiagram (cyc m)) D i :=
  biproduct.lift_π _ _

@[reassoc]
theorem ι_modRow (i : D.Index) :
    biproduct.ι (fun _ => R.Wmod m) i ≫ R.modRow m D = d (R.labelDiagram (cyc m)) D i :=
  biproduct.ι_desc _ _

@[reassoc]
theorem modColumn_modRow (D : R.Rect) : R.modColumn m D ≫ R.modRow m D = 𝟙 _ := by
  rw [modColumn, modRow, biproduct.lift_desc]
  exact recovery _ _

theorem readLabel_cyc (f : R.rectW.obj D ⟶ R.rectW.obj E) (j : E.Index) (i : D.Index) :
    d (R.labelDiagram (cyc m)) D i ≫ (R.readLabel f).app (cyc m) ≫ c (R.labelDiagram (cyc m)) E j =
      (R.reduce m (f.matrix j i)).coeHom :=
  (R.labelAction (cyc m)).read_entry f i j

def modReading (hD : D.live ⊆ S) (i : D.Index) : R.Reading S :=
  ⟨D, _, valid_d D i, hD, (dpath_live D i).trans hD⟩

variable [NeZero m]

variable {R m} in
theorem Observable.row {H : Subobject (R.q.up.W (cyc m))}
    (h : R.Observable m S H) (hD : D.live ⊆ S) :
    (R.relations m S).Good (H.pull (R.modRow m D ≫ R.embed D _)) := by
  have e : R.modRow m D ≫ R.embed D _ =
      biproduct.desc (fun i => R.readAmbient m (R.modReading hD i)) := by
    apply biproduct.hom_ext'; intro i; rw [ι_modRow_assoc,biproduct.ι_desc]; rfl
  rw [e]
  exact h _

variable [R.World]

theorem admits_dc (hD : D.live ⊆ S) (i j : D.Index) :
    (R.relations m S).Admits (d (R.labelDiagram (cyc m)) D i ≫ c _ D j) := by
  rw [d,c,Valid.eval_eval]
  refine R.admit_loop_of_observable_bot (R.observable_bot m S) _ ?_
  rw [live_append]
  exact (Set.union_subset (dpath_live ..) (cpath_live ..)).trans hD

variable {R m} in
theorem Observable.column {H : Subobject (R.q.up.W (cyc m))}
    (h : R.Observable m S H) (hD : D.live ⊆ S) :
    (R.relations m S).Good ((H.pull (R.embed D _)).push (R.modColumn m D)) := by
  have epi : Epi (R.modRow m D) := by
    constructor
    intro X f g e
    rw [← Category.id_comp f, ← Category.id_comp g, ← R.modColumn_modRow m D,
      Category.assoc,Category.assoc,e]
  rw [← Subobject.push_pull_of_epi (R.modRow m D) (H.pull _), ← Subobject.push_comp,
    ← Subobject.pull_comp]
  refine (h.row hD).push _ (fun i j => ?_)
  rw [biproduct.components, Category.assoc, modColumn_π, ι_modRow_assoc]
  exact R.admits_dc m hD i j

def MatrixTest (S : Set ℝ) (f : (R.label D).obj (cyc m) ⟶ (R.label E).obj (cyc m)) : Prop :=
  (R.relations m S).PairGood (R.modRow m D ≫ f) (R.modRow m E)

theorem reduce_of_test (hE : E.live ⊆ S)
    (f : R.rectW.obj D ⟶ R.rectW.obj E)
    (h : R.MatrixTest m S ((R.readLabel f).app (cyc m)))
    (j i) :
    R.reduce m (f.matrix j i) ∈ R.finiteSupport m S := by
  change (R.relations m S).Admits (R.reduce m _).coeHom
  rw [← R.readLabel_cyc, ← ι_modRow_assoc, ← Category.assoc _ ((R.readLabel f).app _)]
  refine PPSystem.PairGood.entry h (R.modColumn_modRow m E) i _ ?_
  intro k
  rw [ι_modRow_assoc]
  exact R.admits_dc m hE k j

theorem over_of_test (hE : E.live ⊆ S)
    (f : R.rectW.obj D ⟶ R.rectW.obj E)
    (h : ∀ (m : ℕ) [NeZero m], R.MatrixTest m S ((R.readLabel f).app (cyc m))) :
    f.over (R.palette S) := by
  intro j i
  exact R.Asupport_of_all (fun _ _ => R.reduce_of_test _ hE f (h _) j i)

omit [R.World] in
/-- Support after splitting with observables (finite coefficient version). -/
theorem split_finite (hE : E.live ⊆ S) (hF : F.live ⊆ S)
    (f : R.rectW.obj D ⟶ R.rectW.obj E) (g : R.rectW.obj D ⟶ R.rectW.obj F)
    (hg : ∀ j i, R.reduce m (g.matrix j i) ∈ R.finiteSupport m S)
    {U V : Subobject (R.q.up.W (cyc m))}
    (hU : R.Observable m S U) (hV : R.Observable m S V) (hd : U ⊓ V = ⊥)
    (hu : imageSubobject ((R.readLabel f).app (cyc m) ≫ R.embed E _) ≤ U)
    (hv : imageSubobject ((R.readLabel f).app (cyc m) ≫ R.embed E _ -
       (R.readLabel g).app (cyc m) ≫ R.embed F _) ≤ V) :
    R.MatrixTest m S ((R.readLabel f).app (cyc m)) := by
  refine PPSystem.split _ (R.embed E _) (R.modRow m F ≫ R.embed F _)
    (R.modRow m D ≫ (R.readLabel g).app (cyc m) ≫ R.modColumn m F)
    ?_ U V hd (hU.row hE) ?_ ?_ ?_
  · intro i j
    rw [biproduct.components,Category.assoc, Category.assoc, modColumn_π, ι_modRow_assoc,readLabel_cyc]
    exact hg ..
  · convert hV (Sum.elim (R.modReading hE) (R.modReading hF)) using 3
    funext i
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, ι_modRow_assoc] <;> rfl
  · rw [Category.assoc,Subobject.image_comp]
    exact (Subobject.push_le_image ..).trans hu
  · simp only [Category.assoc, modColumn_modRow_assoc, ← Preadditive.comp_sub]
    rw [Subobject.image_comp]
    exact (Subobject.push_le_image ..).trans hv

/-- A rectangular operation is supported if it projects a supported
one along observable subgroups at finite coefficients. -/
theorem split_over (hE : E.live ⊆ S) (hF : F.live ⊆ S)
    (f : R.rectW.obj D ⟶ R.rectW.obj E) (g : R.rectW.obj D ⟶ R.rectW.obj F)
    (hg : g.over (R.palette S))
    (h : ∀ (m : ℕ) [NeZero m], ∃ U V,
      R.Observable m S U ∧ R.Observable m S V ∧ U ⊓ V = ⊥ ∧
      imageSubobject ((R.readLabel f).app (cyc m) ≫ R.embed E _) ≤ U ∧
      imageSubobject ((R.readLabel f).app (cyc m) ≫ R.embed E _ -
        (R.readLabel g).app (cyc m) ≫ R.embed F _) ≤ V) :
    f.over (R.palette S) := by
  apply R.over_of_test hE
  intro m _
  obtain ⟨U,V,hU,hV,hd,hu,hv⟩ := h m
  exact R.split_finite _ hE hF f g (fun _ _ => R.reduce_Asupport _ (hg ..)) hU hV hd hu hv

end BSD.P2.Realization

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
