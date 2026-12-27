module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandMapTame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Tame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq
namespace BSD.P4.Wide.Band

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]


variable {T : TameSys C} [T.Law] {I J : Type} {u u' : I → ℝ} {w : J → ℝ}
  {k l : I → ℤ}
  {X Y : I → Band C} {c : ∀ i, (X i).Coords} {d : ∀ i, (Y i).Coords}
  {f : ∀ i, X i ⟶ Y i} {t : I → Toll}


namespace Coords

structure Test (T : TameSys C) (u : I → ℝ) {X : I → Band C}
    (c : ∀ i, (X i).Coords) : Prop where
  obj : Band.Test T u X
  incl {k l : I → ℤ} (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    DSeq.Tame T u (fun i => (c i).incl (k i) (l i))
  proj {k l : I → ℤ} (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    DSeq.Tame T u (fun i => (c i).proj (k i) (l i))

def Tame (T : TameSys C) (u : I → ℝ) {X : I → Band C}
    (c : ∀ i, (X i).Coords) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Test T w (fun j => c (r j))

end Coords

lemma Tame.LA {C : Type u₀} [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
    {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {X : I → Band C}
    (h : Tame T u X) : RTame T u (fun i => (X i).LA) where
  format := .const u intShape
  obj := by
    let w (p : Σ _ : I, ℤ) := |u p.1| + ell p.2
    have hu : Poly w fun p => u p.1 := (Poly.refl _).of_le' fun _ =>
      le_add_of_nonneg_right (ell_nonneg _)
    have m : Moderate w fun p => p.2 := (Poly.refl _).of_le' fun _ => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _)
    exact (h Sigma.fst hu).B m (m.int_add (.const _ _))

namespace Coords.Tame

lemma here {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
    {X : I → Band C} {c : ∀ i, (X i).Coords}
    (h : Tame T u c) : Test T u c :=
  h id (.refl _)

lemma test {T : TameSys C} [T.Law] {I J : Type} {u : I → ℝ} {w : J → ℝ}
    {X : I → Band C} {c : ∀ i, (X i).Coords}
    (h : Tame T u c) (r : J → I) (e : Poly w fun j => u (r j)) :
    Tame T w (fun j => c (r j)) :=
  fun _ _ s e' => h (fun _ => r (s _)) (e'.trans (e.comp s))

lemma reindex (h : Tame T u c) (r : J → I) :
    Tame T (fun j => u (r j)) (fun j => c (r j)) :=
  h.test r (.refl _)

lemma mono (h : Tame T u c) (e : Poly u' u) : Tame T u' c :=
  h.test id e

lemma obj {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ}
    {X : I → Band C} {c : ∀ i, (X i).Coords}
    (h : Tame T u c) : Band.Tame T u X :=
  fun _ _ r e => (h r e).obj

lemma LA (h : Tame T u c) : RTame T u (fun i => (X i).LA) :=
  h.obj.LA

lemma incl (h : Tame T u c) (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    DSeq.Tame T u (fun i => (c i).incl (k i) (l i)) :=
  h.here.incl mk ml

lemma proj (h : Tame T u c) (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    DSeq.Tame T u (fun i => (c i).proj (k i) (l i)) :=
  h.here.proj mk ml

lemma iso_hom (h : Tame T u c) (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    DSeq.Tame T u (fun i => ((c i).iso (k i) (l i)).hom) :=
  (h.incl mk ml).comp (.proj h.LA _)

lemma iso_inv (h : Tame T u c) (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i) :
    DSeq.Tame T u (fun i => ((c i).iso (k i) (l i)).inv) :=
  DSeq.Tame.comp (.incl h.LA _) (h.proj mk ml)

end Coords.Tame

lemma proper_laurent (c : ∀ i, (X i).Coords) (d : ∀ i, (Y i).Coords)
    (ht : Toll.Tame u t) (fits : ∀ i, (f i).Fits (t i)) :
    Proper u (fun i => (f i).laurent (c i) (d i)) := by
  intro J w r e k mk
  apply Proper.combine
  · exact ⟨_,((ht r e).edge mk).floor,fun j => ((fits _).allows (Int.floor_le _)).laurent ..⟩
  · exact ⟨_,((ht r e).far mk).ceil,fun j =>
      (((fits _).allows (Toll.le_far ..)).mono (Int.le_ceil _) le_rfl).laurent ..⟩

lemma MapTest.laurent_entry (hf : MapTest T u f)
    (hc : Coords.Test T u c) (hd : Coords.Test T u d)
    (hp : Proper u fun i => (f i).laurent (c i) (d i))
    (y x : I → ℤ) (my : Moderate u fun i => y i) (mx : Moderate u fun i => x i) :
    T.GoodMap u (fun i => (f i).laurent (c i) (d i) (y i) (x i)) := by
  obtain ⟨_,mm,em⟩ := hp.fwd mx
  have n := my.int_add (.const _ (1:ℤ))
  obtain ⟨_,ml,el⟩ := hp.bwd n
  have h := hf.app mx ml mm n
    (fun i => ((f i).laurent_allows ..).mp (em i))
    (fun i => ((f i).laurent_allows ..).mp (el i))
  refine (((hc.proj mx ml).get (fun _ => ()) x (.const _ (0:ℤ)) mx).comp
    (h.comp ((hd.incl mm n).get y (fun _ => ()) my (.const _ (0:ℤ))))).congr fun i => ?_
  exact ((f i).laurent_apply _ _ _ _ le_rfl (lt_add_one _)).symm

lemma MapTame.laurent_of_proper (hf : MapTame T u f)
    (hc : Coords.Tame T u c) (hd : Coords.Tame T u d)
    (hp : Proper u fun i => (f i).laurent (c i) (d i)) :
    DSeq.Tame T u (fun i => (f i).laurent (c i) (d i)) :=
  .of_test hc.LA hd.LA hp fun _ _ r e =>
    (hf r e).laurent_entry (hc r e) (hd r e) (hp.test r e)

lemma MapTame.laurent (hf : MapTame T u f)
    (hc : Coords.Tame T u c) (hd : Coords.Tame T u d)
    (ht : Toll.Tame u t) (fits : ∀ i, (f i).Fits (t i)) :
    DSeq.Tame T u (fun i => (f i).laurent (c i) (d i)) :=
  hf.laurent_of_proper hc hd (proper_laurent c d ht fits)

variable {F : ∀ i, (X i).Frame} {G : ∀ i, (Y i).Frame}

lemma app_of_laurent (hf : DSeq.Tame T u (fun i => (f i).laurent (c i) (d i)))
    (hc : Coords.Test T u c) (hd : Coords.Test T u d)
    {m n : I → ℤ}
    (mk : Moderate u fun i => k i) (ml : Moderate u fun i => l i)
    (mm : Moderate u fun i => m i) (mn : Moderate u fun i => n i)
    (a : ∀ i, (f i).Allows (k i) (m i)) (b : ∀ i, (f i).Allows (l i) (n i)) :
    T.GoodMap u (fun i => (f i).app (a i) (b i)) :=
  DSeq.Tame.of_coreMap (((hc.incl mk ml).comp (hf.comp (hd.proj mm mn))).congr fun i =>
    (f i).laurent_app ..)

lemma MapTest.of_laurent (hf : DSeq.Tame T u (fun i => (f i).laurent (c i) (d i)))
    (hc : Coords.Test T u c) (hd : Coords.Test T u d)
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G) : MapTest T u f := by
  refine of_tests hF hG ?_
  intro k n mk mn
  obtain ⟨m,mm,a⟩ := hf.proper.fwd mk.floor
  obtain ⟨l,ml,b⟩ := hf.proper.bwd mn.ceil
  replace a := fun i => ((f i).laurent_allows ..).mp (a i)
  replace b := fun i => ((f i).laurent_allows ..).mp (b i)
  refine ⟨_,_,mm,ml,fun i => (a i).mono (Int.floor_le _) le_rfl,
    fun i => (b i).mono le_rfl (Int.le_ceil _),?_⟩
  have h := app_of_laurent hf hc hd mk.floor ml mm mn.ceil a b
  exact ((hc.obj.tr mk ml mk.floor ml (fun _ => Int.floor_le _) (fun _ => le_rfl)).comp
    (h.comp (hd.obj.tr mm mn.ceil mm mn (fun _ => le_rfl) (fun _ => Int.le_ceil _)))).congr
    fun i => by rw [Hom.app_tr, Hom.tr_app]

lemma MapTame.of_laurent (hf : DSeq.Tame T u (fun i => (f i).laurent (c i) (d i)))
    (hc : Coords.Tame T u c) (hd : Coords.Tame T u d)
    (hF : Frame.Tame T u F) (hG : Frame.Tame T u G) : MapTame T u f :=
  fun _ _ r e => MapTest.of_laurent (hf.test r e) (hc r e) (hd r e)
    ((hF.reindex r).mono e) ((hG.reindex r).mono e)

lemma Coords.Tame.changeIso {c' : ∀ i, (X i).Coords}
    (hc : Coords.Tame T u c) (hc' : Coords.Tame T u c')
    (hF : Frame.Tame T u F) :
    DSeq.Tame T u (fun i => ((c i).changeIso (c' i)).hom) :=
  (MapTame.id hF).laurent hc hc' (.one ..) fun _ => .id _

/-- Uniform conclusion of the dyadic coordinatization construction. -/
structure Coords.Builder (C : Type u₀) [Category.{v} C] [Preadditive C]
    [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] where
  build {X : Band C} : X.Frame → X.Coords
  tame {T : TameSys C} [T.Law] {I : Type} {u : I → ℝ} {X : I → Band C} {F : ∀ i, (X i).Frame} :
    Frame.Tame T u F → Coords.Tame T u (fun i => build (F i))

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
