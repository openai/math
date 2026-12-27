module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ovate.OvBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.EchoBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rig.Down
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Carpet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.SensorDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Log SharedCat _root_.CategoryTheory CategoryTheory Limits Idempotents

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {A : Type*} [Ring A]
    (F : SensorSystem A C) (L : Plot A) {r : Rank A}
    {α : Type} (b : Budget α) (S : α → Subring A)

abbrev tracer : VP L b.bump (fun i => S i.1) ⥤ F.Expanded b :=
  F.QSense b.error

abbrev Liminal := Ovate (tracer F L b S)

namespace Liminal

abbrev hear : Liminal F L b S ⥤ F.Expanded b := Ovate.sense _

abbrev echo : VP L b S ⥤ Liminal F L b S := VP.expand b ⋙ Ovate.stem _

def square : echo F L b S ⋙ hear F L b S ≅ F.sense ⋙ F.echo b :=
  Functor.isoWhiskerLeft (VP.expand b) (Ovate.stemSense (tracer F L b S))

section rank

variable {F} (h : F.Measures r)

@[instance_reducible]
def mouth : r.Near b.error L b.bump (fun i => S i.1) ⥤ Liminal F L b S :=
  r.lift b.error (Ovate.stem _) (fun _ _ f hf => by
    apply (hear F L b S).map_injective
    rw [Functor.map_zero]
    exact (Ovate.read_stem _).trans ((h.QSense_zero_iff _ f).mpr hf))

lemma reads {X Y} (f : X ⟶ Y) :
    (hear F L b S).map ((mouth L b S h).map f) =
      (h.realize b.error).map f := by
  obtain ⟨f⟩ := f
  exact Ovate.read_stem _

instance : (mouth L b S h).Faithful where
  map_injective e := (h.realize b.error).map_injective (by rw [← reads, ← reads, e])

instance : (mouth L b S h).Full where
  map_surjective := by
    rintro ⟨x⟩ ⟨y⟩ f
    obtain ⟨g,hg⟩ := (Ovate.stem (tracer F L b S)).map_surjective (X := x) (Y := y) f
    exact ⟨(r.Q b.error).map g, hg⟩

lemma retract (X : Liminal F L b S) :
    ∃ x, Nonempty (Retract X ((mouth L b S h).obj x)) :=
  ⟨⟨X.bulb⟩, ⟨Ovate.retract X⟩⟩

instance : (Kar.extend (mouth L b S h)).IsEquivalence :=
  Ovate.equivalence _ (retract L b S h)

include h

lemma biproducts : HasFiniteBiproducts (Liminal F L b S) :=
  Ovate.biproducts _ (retract L b S h)

lemma faithful : (echo F L b S).Faithful :=
  inferInstanceAs ((r.echo b) ⋙ mouth L b S h).Faithful

lemma reflects (hc : Complete L r) (hs : ∀ i, r.Closed (S i)) :
    ReflectsGInv (echo F L b S) :=
  fun _ _ f k => hc.reflectsGInv hs b f
    (reflectsGInv_of_fully_faithful (mouth L b S h) _ k)

lemma existsNear {x y} (g : (echo F L b S).obj x ⟶ (echo F L b S).obj y) :
    ∃ f : (r.echo b).obj x ⟶ (r.echo b).obj y,
      (h.realize b.error).map f = Rig.Down.applyNear (square F L b S) g := by
  obtain ⟨f,hf⟩ := (mouth L b S h).map_surjective
    (X := (r.echo b).obj x) (Y := (r.echo b).obj y) g
  refine ⟨f, ?_⟩
  rw [← reads, hf]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

lemma down (hf : F.Faithful) (hc : Complete L r) (hs : ∀ i, r.Closed (S i)) :
    Rig.Down (square F L b S) :=
  .of_apply _
    (fun f g hg => let ⟨_,e⟩ := existsNear L b S h g
                   h.descend hf hc hs f _ (e.trans hg))
    (fun i k ek g hg => let ⟨_,e⟩ := existsNear L b S h g
                        h.descend_mono hf hc hs i k ek _ (e.trans hg))
    (fun i k ek g hg => let ⟨_,e⟩ := existsNear L b S h g
                        h.descend_epi hf hc hs i k ek _ (e.trans hg))

end rank

variable {β : Type} (q : β → α)

abbrev expandPull :
    VP L b.bump (fun i => S i.1) ⥤ VP L (b.comp q).bump (fun i => S (q i.1)) :=
  VP.reparam (Prod.map q id) .rfl

abbrev under : F.Expanded b ⥤ F.Expanded (b.comp q) :=
  F.pull (Prod.map q id) (b.error_pull_comp q).le

def tracerPull :
    expandPull L b S q ⋙ tracer F L (b.comp q) (S ∘ q) ≅
    tracer F L b S ⋙ under F b q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f =>
    (Category.comp_id _).trans
      ((F.pull_map (Prod.map q id) (b.error_pull_comp q).le (F.sense.map f)).symm.trans
        (Category.id_comp _).symm))

abbrev pull :
    Liminal F L b S ⥤ Liminal F L (b.comp q) (S ∘ q) :=
  Ovate.map (tracerPull F L b S q)

abbrev mate :
    pull F L b S q ⋙ hear F L (b.comp q) (S ∘ q) ≅
    hear F L b S ⋙ under F b q :=
  Ovate.square _

variable {γ : α → Type} [∀ i, Fintype (γ i)] [∀ i, DecidableEq (γ i)] (he : b.ExpBatch γ)

abbrev total :
    Liminal F L (b.comp (Sigma.fst (β := γ))) (S ∘ Sigma.fst) ⥤ Liminal F L b S :=
  Ovate.map (F.QSenseAdj (L := L) (S := fun i => S i.1) he).totalIso

def adj :
    BatchAdj (pull F L b S Sigma.fst) (total F L b S he) :=
  Ovate.batch (F.QSenseAdj (L := L) (S := fun i => S i.1) he)

def hearsAdj :
    (adj F L b S he).Hom (F.adj he)
      (hear F L b S) (hear F L (b.comp Sigma.fst) (S ∘ Sigma.fst)) :=
  Ovate.batchSquare (F.QSenseAdj (L := L) (S := fun i => S i.1) he)

variable {F L b S}

lemma resums {x y} (u : Rig (hear F L b S) x) (v : Rig (hear F L b S) y) :
    Rig.Resums (F.adj he) u v
      (u.push (mate F L b S Sigma.fst)) (v.push (mate F L b S Sigma.fst)) :=
  Rig.resums (hearsAdj F L b S he) u v

lemma goodLike {X Y : VP L b S} {g} (f : X ⟶ Y) (h : ∀ i, f.raw i = g i) :
    VP.Good X Y g := funext h ▸ f.good

def lamp (X : VP L b S) (p : α → Prop) [DecidablePred p] : X ⟶ X where
  raw i := if p i then 𝟙 _ else 0
  over i := by
    split
    · exact VP.Hom.over (𝟙 X) i
    · exact (0 : X ⟶ X).over i
  good := by
    apply VP.Good.cover (fun b => {i | decide (p i) = b}) (fun i => ⟨_,rfl⟩)
    rintro (_|_)
    · refine goodLike 0 (fun i => ?_)
      exact (_root_.ite_eq_right (of_decide_eq_false i.property)).symm
    · refine goodLike (𝟙 _) (fun i => ?_)
      exact (_root_.ite_eq_left (of_decide_eq_true i.property)).symm

lemma weight (s : ∀ i, γ i) (X : VP L b.bump (fun i => S i.1)) :
    ∃ f, (VP.panAdj he.batch.bump).sum f = 𝟙 X := by
  refine ⟨lamp _ (fun z : (Σ i, γ i) × ℕ => s z.1.1 = z.1.2), ?_⟩
  apply VP.Hom.ext
  rintro ⟨i,k⟩
  rw [VP.panAdj_sum_raw]
  change ∑ j, (if s i = j then 𝟙 (X.raw (i,k)) else 0) = 𝟙 _
  simp

private lemma weight_image
    {P Q R T : Type*} [Category* P] [Category* Q] [Category* R] [Category* T]
    {p : P ⥤ Q} {t : Q ⥤ P} {l : R ⥤ T} {r : T ⥤ R}
    {f : P ⥤ R} {g : Q ⥤ T}
    {j : BatchAdj p t} {k : BatchAdj l r} (H : j.Hom k f g)
    (one : ∀ X, ∃ a, j.sum a = 𝟙 X)
    {x} (u : Rig (Ovate.sense f) x) :
    let v := u.push (Ovate.square H.pullIso)
    Rig.Cover k v v (𝟙 _) := by
  let w := Rig.taut f u.rep.bulb
  obtain ⟨a,e⟩ := one w.rep
  let s := Ovate.square H.pullIso
  let U := Ovate.into w
  let V := w.push H.pullIso
  have h : (U.push s).Lift (U.push s) (V.ap V a) :=
    (Ovate.lift_into.mpr (V.lift_ap V a)).replace
      (Ovate.push_into _ w).symm (Ovate.push_into _ w).symm
  let q : Retract u.rep U.rep := Ovate.retract u.rep
  refine ⟨(u.push s).lift_id, _, ((u.lift_ap U q.i).push s).comp
    (h.comp ((U.lift_ap u q.r).push s)), ?_⟩
  rw [Category.comp_id, ← k.sum_pre, ← k.sum_post, ← Rig.ap_sum H, e,
    Rig.ap_id, Category.id_comp, ← Rig.ap_comp, q.retract, Rig.ap_id]

lemma cover_id (s : ∀ i, γ i) {x} (u : Rig (hear F L b S) x) :
    Rig.Cover (F.adj he)
      (u.push (mate F L b S Sigma.fst))
      (u.push (mate F L b S Sigma.fst))
      (𝟙 _) :=
  weight_image (F.QSenseAdj (L := L) (S := fun i => S i.1) he) (weight he s) u

section push

variable (F L b S)

def reindex :
    VP.reindex (L := L) (b := b) (S := S) q ⋙ F.sense ≅ F.sense ⋙ SensorPi.pull q :=
  Iso.refl _

variable {F L b S}

abbrev expose {x} (u : Rig (F.sense (L := L) (b := b) (S := S)) x) :
    Rig (tracer F L b S) ((F.echo b).obj x) :=
  ⟨(VP.expand b).obj u.rep, (F.echo b).mapIso u.iso⟩

lemma into_expose {x} (u : Rig (F.sense (L := L) (b := b) (S := S)) x) :
    Ovate.into (expose u) = u.push (square F L b S) :=
  congrArg (fun e => Rig.mk ((echo F L b S).obj u.rep) e)
    (Iso.refl_trans ((F.echo b).mapIso u.iso)).symm

lemma under_echo {x y} (f : x ⟶ y) :
    (under F b q).map ((F.echo b).map f) =
      (F.echo (b.comp q)).map ((SensorPi.pull q).map f) :=
  F.pull_map _ _ ((SensorPi.pull Prod.fst).map f)

lemma expose_reindex {x} (u : Rig (F.sense (L := L) (b := b) (S := S)) x) :
    (expose u).push (tracerPull F L b S q) = expose (u.push (reindex F L b S q)) := by
  unfold expose Rig.push
  refine congrArg (fun e => Rig.mk _ e) ?_
  change Iso.refl _ ≪≫ (under F b q).mapIso ((F.echo b).mapIso u.iso) =
    (F.echo (b.comp q)).mapIso (Iso.refl _ ≪≫ (SensorPi.pull q).mapIso u.iso)
  rw [Iso.refl_trans, Iso.refl_trans]
  exact Iso.ext (under_echo q u.iso.hom)

lemma mate_square {x} (u : Rig (F.sense (L := L) (b := b) (S := S)) x) :
    ((u.push (square F L b S)).push (mate F L b S q)).LIso
      ((u.push (reindex F L b S q)).push (square F L (b.comp q) (S ∘ q))) (.refl _) := by
  rw [← into_expose, ← into_expose]
  erw [← expose_reindex]
  exact Ovate.push_into _ _

end push
end Liminal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
