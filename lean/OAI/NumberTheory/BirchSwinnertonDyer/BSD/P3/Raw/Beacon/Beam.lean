module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Stock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds

/-!
# Beacon: the common range for actual and formal panels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Raw.Beacon
open SharedCat
variable {J : Finset ℝ}

open Opposite Common P4 Wide
variable {C : Context} {X : Subsets J ⥤ Wide (Place ℚ) (Curr C)}
variable (h : Static X)

/-- Marker depth sees even top cohomology. -/
structure Light : Prop where
  band v k l : Signal (h.B v k l)
  sec a (ha : HighAt X a) : Signal (h.E a ha)
  see v {a} (ha : HighAt X a) : ∃ l, Detect (h.read v l ha le_rfl)

/-- Common pole bounds on the cube. -/
abbrev Range (X : Subsets J ⥤ Wide (Place ℚ) (Curr C)) (S : Finset Nat.Primes) :=
  {a // HighAt X a ∧ Supported (Splaces ℚ S) a}

namespace Range
variable {S : Finset Nat.Primes}

abbrev openAt (s : Subsets J) :
    Range X S ⥤ (X.obj s).OpenPole (Splaces ℚ S) where
  obj a := ⟨a.val,a.property.1 s,a.property.2⟩
  map u := homOfLE (leOfHom u)

abbrev depth (v : SPlace ℚ S) : Range X S ⥤ ℝᵒᵖ where
  obj a := op (-a.val v.val)
  map u := (homOfLE (neg_le_neg (leOfHom u v.val))).op

instance : Nonempty (Range X S) := by
  let P := {a // Supported (Splaces ℚ S) a}
  have : IsDirectedOrder P := ⟨fun a b =>
    ⟨⟨_,a.property.sup b.property⟩,Subtype.coe_le_coe.mp le_sup_left,Subtype.coe_le_coe.mp le_sup_right⟩⟩
  have : Nonempty P := ⟨⟨0,fun _ _ => rfl⟩⟩
  choose a _ using fun s => (X.obj s).exists_open_pole (S := Splaces ℚ S) 0
  obtain ⟨b,w⟩ := Set.finite_range (fun s => (⟨(a s).val,(a s).property.2⟩ : P)) |>.bddAbove
  exact ⟨⟨_,fun s => (a s).property.1.mono (w (Set.mem_range_self s)),b.property⟩⟩

lemma enough {b} (hb : Supported (Splaces ℚ S) b) : ∃ a : Range X S, b ≤ a.val := by
  let a : Range X S := Classical.ofNonempty
  exact ⟨⟨_,a.property.1.mono le_sup_left,a.property.2.sup hb⟩,le_sup_right⟩

instance : IsDirectedOrder (Range X S) := ⟨fun a b =>
  ⟨⟨_,a.property.1.mono le_sup_left,a.property.2.sup b.property.2⟩,
   Subtype.coe_le_coe.mp le_sup_left,Subtype.coe_le_coe.mp le_sup_right⟩⟩

instance (s) : (openAt (X := X) (S := S) s).Final :=
  (Functor.final_iff_of_isFiltered _).mpr ⟨fun b => by
    obtain ⟨a,w⟩ := enough (X := X) b.property.2
    exact ⟨a,⟨homOfLE w⟩⟩,fun _ _ => ⟨_,𝟙 _,Subsingleton.elim ..⟩⟩

instance (v : SPlace ℚ S) : (depth (X := X) v).Final :=
  (Functor.final_iff_of_isFiltered _).mpr ⟨fun d => by
    obtain ⟨b,hb,e⟩ := exists_supported_depth (fun _ : SPlace ℚ S => d.unop)
    obtain ⟨a,w⟩ := enough (X := X) hb
    exact ⟨a,⟨(homOfLE ((neg_le_neg (w v.val)).trans_eq (congrFun e v))).op⟩⟩,
    fun _ _ => ⟨_,𝟙 _,Subsingleton.elim ..⟩⟩

end Range

variable {A : Type*} [Category* A] [Abelian A]

/-- Presentation of Laurent, meromorphic and principal cubes.
Actual and formal differ at the finite stages just by the exact embedding F. -/
structure Course (F : Curr C ⥤ A) (Y : Panel → (Subsets J ⥤ A)) where
  loc S (v : SPlace ℚ S) : Y (.mero S) ⟶ Y (.laur v.val)
  quo S (v : SPlace ℚ S) : Y (.laur v.val) ⟶ Y (.prin S)
  ses S : RowSES (loc S) (quo S)
  inlet v (d : ℝᵒᵖ) : Y (.jet v d.unop) ⟶ Y (.laur v)
  post S (a : Range X S) : h.E a.val a.property.1 ⋙ F ⟶ Y (.mero S)
  laur v : Reach (inlet v)
  mero S : Reach (post S)
  proj v d l : Y (.jet v d) ⟶ h.B v d l ⋙ F
  view S (a : Range X S) (v : SPlace ℚ S) (s : Subsets J) :
    (h.E a.val a.property.1 ⋙ F).obj s ⟶ (Y (.jet v.val (-a.val v.val))).obj s
  commute S a v s : ((post S a) ≫ loc S v).app s =
    view S a v s ≫ (inlet v.val (op _)).app s
  reading S a v l s :
    view S a v s ≫ (proj v.val _ l).app s =
    F.map ((h.read v.val l a.property.1 le_rfl).app s)

namespace Course
variable {h} {F : Curr C ⥤ A} {Y : Panel → (Subsets J ⥤ A)}
  (c : Course h F Y)
  (p : Light h)
  (S : Finset Nat.Primes) (v : SPlace ℚ S)

def beam (a : Range X S) : h.E a.val a.property.1 ⋙ F ⟶ Y (.jet v.val (-a.val v.val)) where
  app := c.view S a v
  naturality s t f := by
    let i := c.inlet v.val (op (-a.val v.val))
    have : Mono (i.app t) := (NatTrans.mono_iff_mono_app i).mp ((c.laur _).mono _) t
    rw [← cancel_mono (i.app t), Category.assoc, Category.assoc, i.naturality,
      ← c.commute, ← Category.assoc, ← c.commute]
    exact (c.post S a ≫ c.loc S v).naturality f

lemma beam_proj (a : Range X S) (l) :
    c.beam S v a ≫ c.proj v.val _ l =
    Functor.whiskerRight (h.read v.val l a.property.1 le_rfl) F := by
  ext; exact c.reading ..

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [HasFilteredColimitsOfSize.{0,0} A] [AB5OfSize.{0,0} A]
include c p

lemma sees : Detect (c.loc S v) := by
  refine (c.mero S).detect ((c.laur v.val).final (Range.depth v))
    (c.beam S v) (fun a => ?_) _ (fun a => NatTrans.ext (funext (c.commute S a v)))
  obtain ⟨l,w⟩ := p.see v.val a.property.1
  refine Detect.of_comp _ (c.proj v.val _ l) ?_
  rw [beam_proj]
  exact w.map F

lemma signal (j : ∀ v d, Signal (Y (.jet v d))) (q : Panel) : Signal (Y q) := by
  have m S := (c.mero S).signal (fun a => (p.sec a.val a.property.1).map F)
  have l v := (c.laur v).signal (fun _ => j v _)
  cases q with
  | jet => exact j _ _
  | mero => exact m _
  | laur => exact l _
  | prin S => exact row (c.ses S) (m S) (fun _ => l _) (fun v => c.sees p S v)

end Course
end BSD.P3.Raw.Beacon

end OAI.NumberTheory.BirchSwinnertonDyer
