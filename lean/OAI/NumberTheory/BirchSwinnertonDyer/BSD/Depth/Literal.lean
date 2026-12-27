module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CompareWeights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-! # Literal arrows acting in PropCat -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.P3.Vol BSD.Bound

namespace BSD.Depth
open DSeq

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- A literal arrow that gives a propagator. Use `h.arrow` to lift. -/
def PActs {X Y : DSeq C} (f : X ⟶ Y) : Prop :=
  IsPropagator (weightSys.{0} C) f.mat

namespace PActs
variable {X Y Z : DSeq C} {f f' : X ⟶ Y} {g : Y ⟶ Z}

abbrev arrow (h : PActs f) : X.prop ⟶ Y.prop := ⟨f.mat,h⟩

lemma comp (hf : PActs f) (hg : PActs g) : PActs (f ≫ g) :=
  (hf.arrow ≫ hg.arrow).good

lemma congr (hf : PActs f) (hf' : PActs f') (e : f = f') : hf.arrow = hf'.arrow := by
  cases e; rfl
end PActs

/-- When source and target expressions are both built from literal arrows,
use `exact ofLiteralEq my_eq` to lift. -/
lemma ofLiteralEq {X Y : DSeq C} {f f' : X ⟶ Y}
    (e : f = f') {hf : PActs f} {hf' : PActs f'} :
    hf.arrow = hf'.arrow := hf.congr hf' e

section
variable {I : Type} {u : I → ℝ} {l : I → Label}
    {X Y : I → DSeq C} {f : ∀ i, X i ⟶ Y i}

lemma DWt.pacts {w} (h : PWt u l w fun i => (f i).mat) (i : I) : PActs (f i) :=
  (h.pbound i).isPropagator

namespace DSeq.Tame

lemma pwt (h : Tame (tameSys C) u f) (hl : Regular u l) {p} (hp : Poly u p)
    (e : ∀ i y x, f i y x ≠ 0 →
      ↑((X i).d x) - (l i).s ((Y i).d y) ≤ (l i).K * p i) :
    PWt u l 0 (fun i => (f i).mat) where
  source := h.source.format
  target := h.target.format
  regular := hl
  entries := by
    let r := Subtype.val (p := fun e : MEntry X Y => f e.i e.y e.x ≠ 0)
    apply WSys.Good.of_support r (fun i hi => ⟨⟨i,hi⟩,rfl⟩)
    refine of_weight ((h.entries.weight.reindex r).of_le_add
      (((hp.abs.comp Entry.i).mono (Entry.poly u)).comp r) ?_)
    intro i
    rw [Label.phi,Pi.zero_apply,Pi.zero_apply,zero_add,← neg_le_iff_add_nonneg,neg_le_neg_iff,
        div_le_iff₀ (l _).pos,mul_comm]
    exact max_le ((e _ _ _ i.property).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (l _).pos.le))
      (mul_nonneg (l _).pos.le (abs_nonneg _))

lemma pwt_drop (h : Tame (tameSys C) u f)
    {p} (hp : Poly u p) (d : ∀ i, (f i).Drop (p i)) :
    PWt u (fun _ => Label.basic) 0 (fun i => (f i).mat) :=
  h.pwt (.const ..) hp fun i _ _ e => by simpa using d i e

lemma pwt_drop_K (h : Tame (tameSys C) u f)
    {p} (hp : Poly u p) {K : I → ℝ} (hk : ∀ i, 0 < K i)
    (r : Regular u (fun i => Label.single 0 (K i) (hk i)))
    (d : ∀ i, (f i).Drop (K i * p i)) :
    PWt u (fun i => Label.single 0 (K i) (hk i)) 0 (fun i => (f i).mat) :=
  h.pwt r hp fun i _ _ e => by simpa using d i e

lemma pacts (h : Tame (tameSys C) u f) (i : I) {d} (hd : (f i).Drop d) :
    PActs (f i) := by
  have hi := h.test (w:=fun _ : Unit => 0) (fun _ => i) (.const _ _)
  exact (hi.pwt_drop (.const _ d) (fun _ => hd)).pacts ()

end DSeq.Tame
end

namespace PActs

lemma coreMap {X Y : C} {f : X ⟶ Y} (h : P3.Vol.Tame f) :
    PActs (coreMap f) := by
  have t : DSeq.Tame (tameSys C) 0 (fun _ : Unit => DSeq.coreMap f) :=
    .coreMap trivial trivial h
  exact t.pacts () (coreMap_drop _)

private lemma obj (X : DSeq C) : RSeq (tameSys C) X := ⟨.const ..,trivial⟩

lemma level {X Y : DSeq C} {f : X ⟶ Y} (h : f.LevelId) : PActs f :=
  (DSeq.Tame.level (obj X) (obj Y) (fun _ => h)).pacts () h.drop

variable (X : DSeq C) (p : X.ι → Prop)
lemma incl : PActs (X.incl p) := level (X.incl_level p)
lemma proj : PActs (X.proj p) := level (X.proj_level p)
lemma mask : PActs (X.mask p) := level (X.mask_level p)
lemma ιCore (i) : PActs (X.ιCore i) :=
  (DSeq.Tame.ιCore (obj X) (fun _ => i) (.const ..)).pacts () (X.ιCore_drop i)
lemma πCore (i) : PActs (X.πCore i) :=
  (DSeq.Tame.πCore (obj X) (fun _ => i) (.const ..)).pacts () (X.πCore_drop i)

variable {I : Type} [Finite I] (A : I → DSeq C)
lemma σι (i) : PActs (σι A i) := level (σι_level A i)
lemma σπ (i) : PActs (σπ A i) := level (σπ_level A i)

end PActs

namespace PropCat

variable {X Y : DSeq C} {A : C}

theorem comp_core_apply (f : X.prop ⟶ (core A).prop)
    (g : (core A).prop ⟶ Y.prop) (y x) :
    (f ≫ g) y x = f () x ≫ g y () :=
  (f.hasSum g y x).unique (hasSum_single () (by rintro ⟨⟩ h; exact (h rfl).elim))

lemma ιCore_comp (i) (f : X.prop ⟶ Y.prop) (y u) :
    ((PActs.ιCore X i).arrow ≫ f) y u = f y i := by
  apply ((PActs.ιCore X i).arrow.hasSum f y u).unique
  change HasSum (fun x => Mat.id X x i ≫ f y x) _
  convert hasSum_single i _
  · simp
  · intro x h; simp [h]

lemma ιCore_ext {f g : X.prop ⟶ Y.prop}
    (h : ∀ i, (PActs.ιCore X i).arrow ≫ f = (PActs.ιCore X i).arrow ≫ g) :
    f = g := by
  ext i j
  rw [← ιCore_comp j f i (), ← ιCore_comp j g i (), h]

end PropCat

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
