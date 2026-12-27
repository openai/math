module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.EnvScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Envelope.Graphs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.H.Bundles

namespace Envelope

open SharedCat

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive]
    {s : Scheme D F}

/-- Span representing an interval in the lattice of cuts on a label. -/
structure Band (s : Scheme D F) where
  /-- label -/
  r : R
  /-- mark -/
  a : D.Mark r
  /-- carrier -/
  g : G
  /-- upper endpoint -/
  m : G
  i : m ⟶ F.obj r
  q : m ⟶ g
  [mono_i : Mono i]
  [epi_q : Epi q]

attribute [instance] Band.mono_i Band.epi_q

namespace Band

variable (A : Band s)

/-- Lift a cut in the interval. -/
def lift (x : Subobject A.g) : Subobject (F.obj A.r) :=
  (x.pull A.q).push A.i

lemma lift_inf (x y) : A.lift (x ⊓ y) = A.lift x ⊓ A.lift y := by
  simp [lift, Subobject.pull_inf, Subobject.push_inf]

lemma lift_sup (x y) : A.lift (x ⊔ y) = A.lift x ⊔ A.lift y := by
  simp [lift, Subobject.pull_sup, Subobject.push_sup]

lemma lift_mono : Monotone A.lift :=
  fun _ _ h => Subobject.push_mono _ (Subobject.pull_mono _ h)

lemma lift_dist (x y) : dist (A.lift x) (A.lift y) = dist x y := by
  simp [lift, dist_push_of_mono, dist_pull_of_epi]

lemma lift_cont : Continuous A.lift :=
  (continuous_push _).comp (continuous_pull _)

lemma lift_top : A.lift ⊤ = imageSubobject A.i := by
  simp [lift, Subobject.push_top]

lemma lift_injective : Function.Injective A.lift := by
  intro x y h; simpa [h] using (A.lift_dist x y).symm

lemma lift_le_lift (x y) : A.lift x ≤ A.lift y ↔ x ≤ y := by
  rw [← inf_eq_left, ← A.lift_inf, A.lift_injective.eq_iff, inf_eq_left]

lemma range_lift (u) :
    u ∈ Set.range A.lift ↔ A.lift ⊥ ≤ u ∧ u ≤ A.lift ⊤ := by
  refine ⟨?_, fun ⟨lo, hi⟩ => ⟨(u.pull A.i).push A.q, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨A.lift_mono bot_le, A.lift_mono le_top⟩
  · rw [lift_top] at hi
    rw [lift, Subobject.pull_push, Subobject.push_sup, Subobject.push_pull,
      inf_eq_right.mpr hi, ← Subobject.pull_bot]
    exact sup_eq_right.mpr lo

/-- Full interval on a symbol. -/
@[instance_reducible]
def of (s : Scheme D F) {X} (x : D.Mark X) : Band s where
  r := X
  a := x
  g := F.obj X
  m := F.obj X
  i := 𝟙 _
  q := 𝟙 _

lemma lift_of {X} (x : D.Mark X) (u) : (of s x).lift u = u := by simp [lift, of]

end Band

/-- A bundle: an interval with rational endpoints. -/
structure Interval (s : Scheme D F) extends Band s where
  bot : (s.degree a).Rat (toBand.lift ⊥)
  top : (s.degree a).Rat (toBand.lift ⊤)

namespace Interval

variable (A B : Interval s)

/-- Degree of cuts on the interval. -/
def dg : Degree (Subobject A.g) :=
  (s.degree A.a).pull A.lift A.lift_cont A.lift_inf A.lift_sup A.bot A.top

/-- Total degree. -/
def d : ℝ := A.dg.val ⊤

lemma coe_d : (A.d : WithBot ℝ) = A.dg ⊤ := A.dg.rat_top.coe

lemma dg_apply (u) :
    A.dg u = s.degree A.a (A.lift u) + ↑(-(s.degree A.a).val (A.lift ⊥)) := rfl

lemma dg_rat (u) :
    A.dg.Rat u ↔ (s.degree A.a).Rat (A.lift u) := Degree.pull_rat ..

lemma dg_add (u) :
    A.dg u + s.degree A.a (A.lift ⊥) = s.degree A.a (A.lift u) := by
  rw [A.dg_apply, ← A.bot.coe, add_assoc, ← WithBot.coe_add, neg_add_cancel]
  simp

lemma dg_eq_of_push (f : A.g ⟶ B.g)
    (h : ∀ v : Subobject A.g, s.degree B.a (B.lift (v.push f)) = s.degree A.a (A.lift v))
    (u) : B.dg (u.push f) = A.dg u := by
  have b := h ⊥
  rw [Subobject.push_bot] at b
  apply WithBot.add_right_cancel B.bot
  rw [B.dg_add, h, b, A.dg_add]

@[instance_reducible]
def of (s : Scheme D F) {X} (x : D.Mark X) : Interval s where
  toBand := Band.of s x
  bot := by rw [Band.lift_of]; exact Degree.rat_bot _
  top := by rw [Band.lift_of]; exact Degree.rat_top _

lemma lift_of {X} (x : D.Mark X) (u) : (of s x).lift u = u := Band.lift_of ..

lemma dg_of {X} (x : D.Mark X) : (of s x).dg = s.degree x := by
  ext u
  rw [dg_apply, lift_of, lift_of, Degree.val_bot]
  simp; rfl

/-- A strong isomorphism is induced by a structural isomorphism on
labels. These preserve interval degrees. -/
def Strong (e : A.g ≅ B.g) : Prop :=
  ∃ (r : A.r ≅ B.r) (m : A.m ≅ B.m), D.Structural A.a B.a r ∧
    A.i ≫ F.map r.hom = m.hom ≫ B.i ∧ A.q ≫ e.hom = m.hom ≫ B.q

variable {A B} {e : A.g ≅ B.g}

lemma Strong.push (he : Strong A B e) (u : Subobject A.g) :
    B.dg (u.push e.hom) = A.dg u := by
  obtain ⟨r, m, hr, hi, hq⟩ := he
  have step (v : Subobject A.g) :
      B.lift (v.push e.hom) = (A.lift v).push (F.map r.hom) := by
    have hm : (v.push e.hom).pull B.q = (v.pull A.q).push m.hom := by
      rw [← Subobject.push_pull_of_epi m.hom ((v.push e.hom).pull B.q),
        ← Subobject.pull_comp, ← hq, Subobject.pull_comp, Subobject.pull_push_of_mono]
    rw [Band.lift, hm, Band.lift, ← Subobject.push_comp, ← hi, Subobject.push_comp]
  apply A.dg_eq_of_push
  intro v; rw [step, s.invariant hr]

lemma Strong.push_inv (he : Strong A B e) (u : Subobject B.g) :
    A.dg (u.push e.inv) = B.dg u := by
  rw [← he.push, ← Subobject.push_comp, Iso.inv_hom_id, Subobject.push_id]

lemma Strong.top (he : Strong A B e) :
    A.dg ⊤ = B.dg ⊤ := by rw [← he.push, Subobject.push_iso, Subobject.pull_top]

lemma strong_of {X Y} {x : D.Mark X} {y : D.Mark Y} {r : X ≅ Y} (hr : D.Structural x y r) :
    Strong (of s x) (of s y) (F.mapIso r) :=
  ⟨r, F.mapIso r, hr, by simp [of, Band.of], by simp [of, Band.of]⟩

variable (A)

/-- Comparison to full symbol interval when the span is an isomorphism. -/
lemma strong_to_of [IsIso A.i] (e : A.g ≅ F.obj A.r)
    (h : A.q ≫ e.hom = A.i) :
    Strong A (of s A.a) e :=
  ⟨Iso.refl _, asIso A.i, D.refl _, by simp [of, Band.of], by simpa [of, Band.of]⟩

open scoped ZeroObject

@[instance_reducible]
def zeroBand (s : Scheme D F) : Band s where
  r := 𝟙_ R
  a := D.one
  g := 0
  m := 0
  i := 0
  q := 𝟙 _

lemma zero_lift (u) : (s.degree (zeroBand s).a).Rat ((zeroBand s).lift u) := by
  simp [Band.lift, zeroBand]

@[instance_reducible]
def zero (s : Scheme D F) : Interval s :=
  ⟨zeroBand s, zero_lift _, zero_lift _⟩

end Interval

/-! ## Direct sum of intervals -/

namespace Band

@[instance_reducible]
def add (A B : Band s) : Band s where
  r := A.r ⊞ B.r
  a := D.add A.a B.a
  g := A.g ⊞ B.g
  m := A.m ⊞ B.m
  i := pack F A.i B.i
  q := biprod.map A.q B.q

variable (A B : Band s)

lemma lift_pair (u v) :
    (A.add B).lift (pair u v) = sumCut F (A.lift u) (B.lift v) := by
  simp [lift, add, pull_pair, push_pair_pack, sumCut]

lemma d_pair (u v) :
    s.degree (A.add B).a ((A.add B).lift (pair u v)) =
    s.degree A.a (A.lift u) + s.degree B.a (B.lift v) := by
  rw [lift_pair]
  exact s.sum ..

lemma rat_pair {u v} (hu : (s.degree A.a).Rat (A.lift u))
    (hv : (s.degree B.a).Rat (B.lift v)) :
    (s.degree (A.add B).a).Rat ((A.add B).lift (pair u v)) := by
  rw [Degree.Rat, d_pair]
  exact WithBot.add_ne_bot.mpr ⟨hu, hv⟩

end Band

namespace Interval

variable (A B C : Interval s)

@[instance_reducible]
def add : Interval s where
  toBand := A.toBand.add B.toBand
  bot := by simpa only [pair_bot] using (A.toBand.rat_pair B.toBand A.bot B.bot)
  top := by simpa only [pair_top] using (A.toBand.rat_pair B.toBand A.top B.top)

lemma dg_pair (u v) :
    (A.add B).dg (pair u v) = A.dg u + B.dg v := by
  apply WithBot.add_right_cancel (A.add B).bot
  rw [dg_add]; dsimp only [add]
  rw [Band.d_pair, ← pair_bot]
  rw [Band.d_pair, add_add_add_comm, dg_add, dg_add]

lemma dg_add_top :
    (A.add B).dg ⊤ = A.dg ⊤ + B.dg ⊤ := by
  simpa only [pair_top] using (A.dg_pair B ⊤ ⊤)

lemma d_add : (A.add B).d = A.d + B.d := by
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, A.coe_d, B.coe_d, coe_d, dg_add_top]

lemma strong_swap :
    Strong (A.add B) (B.add A) (biprod.braiding _ _) := by
  refine ⟨biprod.braiding _ _, biprod.braiding _ _, D.comm _ _, pack_swap .., ?_⟩
  dsimp only [add, Band.add]
  ext <;> simp

lemma strong_assoc :
    Strong ((A.add B).add C) (A.add (B.add C)) (biprod.associator _ _ _) := by
  refine ⟨biprod.associator _ _ _, biprod.associator _ _ _, D.assoc _ _ _, pack_assoc .., ?_⟩
  dsimp only [add, Band.add]
  ext <;> simp

lemma strong_shear :
    Strong (A.add A) (A.add A) (Biprod.unipotentUpper (𝟙 _)) := by
  refine ⟨Biprod.unipotentUpper _, Biprod.unipotentUpper (𝟙 _), D.shear _, pack_shear .., ?_⟩
  dsimp only [add, Band.add]
  ext <;> simp
  all_goals rw [← Category.assoc]; simp

lemma Strong.add_left {B C : Interval s} {e : B.g ≅ C.g} (he : Strong B C e) :
    Strong (A.add B) (A.add C) (biprod.mapIso (Iso.refl _) e) := by
  obtain ⟨r, m, hr, hi, hq⟩ := he
  refine ⟨_, biprod.mapIso (Iso.refl _) m, D.lift A.a hr, ?_, ?_⟩
  · apply pack_map
    · simp
    · exact hi
  · dsimp only [add, Band.add, biprod.mapIso]
    ext <;> simp [hq]

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

lemma strong_add_of {X Y} (x : D.Mark X) (y : D.Mark Y) :
    Strong ((of s x).add (of s y)) (of s (D.add x y)) (F.mapBiprod X Y).symm := by
  refine ⟨Iso.refl _, (F.mapBiprod X Y).symm, D.refl _, ?_, ?_⟩
  all_goals simp [add, Band.add, of, Band.of, pack_eq]; ext <;> simp

lemma dg_add_of {X Y} (x : D.Mark X) (y : D.Mark Y) (f : F.obj X ⟶ F.obj Y) :
    ((of s x).add (of s y)).dg (graphSub f) = s.degree (D.add x y) (graphCut F f) := by
  rw [← (strong_add_of ..).push, dg_of]
  congr 1
  rw [graphSub_eq_image, ← Subobject.image_comp]
  unfold graphCut
  congr 1
  rw [Iso.symm_hom, F.mapBiprod_inv]
  simp [graphIncl]

end Interval
end Envelope
end BSD.H.Bundles

end OAI.NumberTheory.BirchSwinnertonDyer
