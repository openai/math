module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Chassis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Activation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.StepTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost

/-!
# Activation for the section gauges

Critical ribbons. Activation of the spokes gives the inclusion of
rectangle sections, and costless isomorphisms on bands.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open P4 OpenPort Invariant Wide _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol Log Panel Counter

variable {I J : Type} {C : Context} {u : I → ℝ}
    {d : I → Port} {r : Lin u (reach d)}
    {X : I → Braid C} {K : ℝ} {H : Cut u}
    {v : (sea d r).Channel} {x : Caps (sea d r)}
    {k j k' j' : Cut u}

@[reducible] def bolt (X : I → Ribbon) (i : I) := (X i).keep ∅

structure Wick (d : I → Port) (X : I → Braid C) : Prop where
  whole : Firm d X
  critical (i) : (fibers X i).Critical

namespace Wick
variable (p : Wick d X)

include p in
lemma plain : Wick d (plainX X) := ⟨p.whole.bare,p.critical⟩

include p in
lemma prim (P : Primary) : Wick d (weave X P) := ⟨p.whole.prim P,p.critical⟩

include p in
lemma source : Ribbon.Ctrl C (reach d) (bolt (fibers X)) :=
  p.whole.keep_of _ (fun i j h _ => (p.critical i).passive (p.whole.valid i) j
    (((fibers X i).mem_leaves).mp h).2)

@[reducible] def sheet (i : I) : Braid C :=
  ⟨_,p.source.valid i⟩

lemma firm : Firm d p.sheet := p.source

@[reducible] def res (X : I → Braid C) (i : I) :=
  Ribbon.res C (bolt (fibers X) i) (fibers X i)

include p in
lemma strict (i v) : ((res X i).localMap v).StrictEq :=
  (p.whole.valid i).activation_eq _ (fun j h _ => p.critical i j h) v

include p in
lemma fits (i) : (res X i).Fits 1 :=
  fun v => (p.strict i v).fits

include p in
lemma tame : MapTame C.tame Place.sizeR (reach d) (res X) :=
  Ribbon.restrict_tame p.firm p.whole (fun _ => .keep ..)

include p in
lemma over (i) : (res X i).Over (block C) :=
  let a := p.firm.valid i
  let b := p.whole.valid i
  ((Ribbon.Restrict.keep ..).over a b).mono
    (C.inBlock_mono (Set.union_subset a.subset b.subset))

variable (r)

lemma high (h : (p.whole.sonar r).High x) : (p.firm.sonar r).High x :=
  fun i => ((fibers X i).ceil_keep_le ..).trans (h i)

/-- Section activation. -/
def act (h : (p.whole.sonar r).High x) : (p.firm.sonar r).E x ⟶ (p.whole.sonar r).E x :=
  tinted _ (fun i => allows_skyA ((p.over i).onE _ _ _))
    ((preserve_stellar C.R.W).map_all ((p.tame.mono r.poly).here.onE
      x.small x.small (p.high r h) h (fun i => (p.fits i).refl _)))

lemma act_spark (h : (p.whole.sonar r).High x) (i) : spark (p.act r h) i =
    (skyA C).map ((res X i).onE (p.high r h i) (h i) ((p.fits i).refl _)) := rfl

section
variable {A B : I → InkCat C} {T : Profile I}

lemma eq_ink {A B : InkCat C} (e : A.raw = B.raw) : A = B := by
  cases A; cases B; cases e; rfl

-- Opaque package to keep kernel replay from attempting to
-- identify the two endpoints of an activation definitionally.
structure Match (T : Profile I) (A B : I → InkCat C) where
  iso : dot T A ≅ dot T B
  fore : Good iso.hom
  back : Good iso.inv
  spark_eq (i) (g : (A i).raw = (B i).raw) :
    spark iso.hom i = (skyA C).map (eqToHom g)

opaque lightMatch (e : A = B) : Match T A B := by
  cases e
  exact ⟨Iso.refl _,Good.id,Good.id,fun _ _ => by simpa using spark_id _⟩
end

variable (v)

lemma level (k j) :
    (p.firm.sonar r).bandObj v k j = (p.whole.sonar r).bandObj v k j :=
  funext fun i => eq_ink ((p.strict i (v i)).B (k i) (j i))

def flame (k j) :
    (p.firm.sonar r).B v k j ≅ (p.whole.sonar r).B v k j :=
  (lightMatch (p.level r v k j)).iso

lemma spark_flame (k j) (i) :
    spark (p.flame r v k j).hom i = (skyA C).map
      (((res X i).localMap (v i)).app ((p.strict i _).fits.refl (k i))
        ((p.strict i _).fits.refl (j i))) := by
  rw [(p.strict i _).app]
  exact (lightMatch (p.level r v k j)).spark_eq i _

lemma spark_tr (f : Firm d X) (e : k' ≤ k) (g : j' ≤ j) (i) :
    spark ((f.sonar r).tr v e g) i = (skyA C).map
      ((((fibers X i).wide C).band (v i)).tr (Cut.reals_le e i) (Cut.reals_le g i)) := rfl

lemma act_tr (e : k' ≤ k) (g : j' ≤ j) :
    (p.flame r v k j).hom ≫ (p.whole.sonar r).tr v e g =
      (p.firm.sonar r).tr v e g ≫ (p.flame r v k' j').hom := by
  refine spark_ext fun i => ?_
  rw [spark_comp,spark_comp,spark_tr,spark_tr,spark_flame,spark_flame,
    ← Functor.map_comp,← Functor.map_comp]
  simp

variable (j)
    (hk : ∀ i, (k i : ℝ) ≤ - x.pole i (v i))

lemma spark_read (f : Firm d X) (h : (f.sonar r).High x) (i) :
    spark ((f.sonar r).read v j h hk) i =
    (skyA C).map (((fibers X i).wide C).read (v i) (j i) (h i) (hk i)) := rfl

lemma act_read (h : (p.whole.sonar r).High x) :
    p.act r h ≫ (p.whole.sonar r).read v j h hk =
    (p.firm.sonar r).read v j (p.high r h) hk ≫ (p.flame r v k j).hom := by
  refine spark_ext fun i => ?_
  rw [spark_comp,spark_comp,act_spark,spark_read,spark_read,spark_flame,
    ← Functor.map_comp,← Functor.map_comp]
  exact congrArg (skyA C).map ((res X i).read_app' ..).symm

/-! Intertwining the row signals. -/

open Ribbon
variable (P : Primary)

include p in
lemma tag_link (i w) :
    Link C ((bolt (fibers X) i).tag w) ((fibers X i).tag w) :=
  (Restrict.keep ..).link ((p.firm.valid i).tag w) ((p.whole.valid i).tag w)

include p in
lemma beta_comm (i m) :
    ((Wick.res (weave X P) i).localMap arch) ≫ betaRow C (fibers X i) P 0 m =
    betaRow C (bolt (fibers X) i) P 0 m ≫ ((Wick.res (plainX X) i).localMap arch) := by
  have k : Link C ((bolt (fibers X) i).betti P.obj) ((fibers X i).betti P.obj) := p.tag_link i _
  have t := bettiOut_naturality (c:=0) (d:=0) (p.tag_link i _) k
  change
    (Ribbon.res C ((bolt (fibers X) i).prim P 0) ((fibers X i).prim P 0)).localMap (.infinite ratInf) ≫
      betaRow C (fibers X i) P 0 m =
    betaRow C (bolt (fibers X) i) P 0 m ≫
      (Ribbon.res C ((bolt (fibers X) i).tag 1) ((fibers X i).tag 1)).localMap (.infinite ratInf)
  rw [betaRow,betaRow,← Category.assoc,t,Category.assoc,Category.assoc,
    ← Wide.Hom.localMap_comp,← Wide.Hom.localMap_comp,bettiRow_res k (p.tag_link i _) rfl]

lemma spark_color (w : Firm d X) (m k l i) :
    let t := Ribbon.betaRow_fits (w.valid i) P 0 m
    spark ((w.glass r P).color m k l) i =
      (skyA C).map ((betaRow C (fibers X i) P 0 m).app
        (t.refl (k i)) (t.refl (l i))) :=
  w.color r P m k l i

lemma iris {A B D E : Band (Log.Raw C.R.A)}
    {f : A ⟶ B} {g : B ⟶ E} {h : A ⟶ D} {m : D ⟶ E}
    (c : f ≫ g = h ≫ m)
    {k l : ℝ}
    (fk : f.Allows k k) (fl : f.Allows l l)
    (gk : g.Allows k k) (gl : g.Allows l l)
    (hk : h.Allows k k) (hl : h.Allows l l)
    (mk : m.Allows k k) (ml : m.Allows l l) :
    (skyA C).map (f.app fk fl) ≫ (skyA C).map (g.app gk gl) =
    (skyA C).map (h.app hk hl) ≫ (skyA C).map (m.app mk ml) := by
  rw [← Functor.map_comp,← Functor.map_comp,Band.Hom.app_app,Band.Hom.app_app,Band.Hom.congr_app c]

lemma color_comm (k l : Cut u) (m) :
    ((p.prim P).flame r (sea d r).arch k l).hom ≫ (p.whole.glass r P).color m k l =
    (p.firm.glass r P).color m k l ≫ (p.plain.flame r (sea d r).arch k l).hom := by
  refine spark_ext fun i => ?_
  rw [spark_comp,spark_comp,spark_flame,spark_flame,spark_color,spark_color]
  exact iris (p.beta_comm P i m) _ _ _ _ _ _ _ _

end Wick

/-! Missing summand price. -/

lemma rankDef {P : Probe} [P.Saturated] {X Y : Ban ℂ P} (hx : X.Finite) (hy : Y.Finite)
    (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 _) :
    Ban.arrowRank (𝟙 _ - r ≫ i) = Y.dim - X.dim := by
  -- as in the [rank comparison](../../P2/Realization/RankCompare.lean)
  let p := r ≫ i
  have hp : p ≫ p = p := by
    simp [p, reassoc_of% hir]
  have rank : Ban.arrowRank p = X.dim := by
    rw [Ban.arrowRank_pre_retract hy hx i r hir i, ← Ban.arrowRank_id hx]
    exact (Category.id_comp i) ▸ Ban.arrowRank_post_retract hx (𝟙 _) i r hir
  have hsum := Ban.arrowRank_add_orthogonal hy p (𝟙 _ - p) hp
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, hp])
    (by simp [Preadditive.sub_comp, hp])
  rw [add_sub_cancel, Ban.arrowRank_id hy, rank] at hsum
  rw [hsum]; abel

lemma finite_ink (A : InkCat C) : A.obj.Finite :=
  (Ban.finite_evalRaw _ C.R.W.finite A.raw).complex

section
variable {T : Profile I} {A B : I → InkCat C}

lemma spark_sub (f g : dot T A ⟶ dot T B) (i) : spark (f - g) i = spark f i - spark g i := by
  rw [eq_sub_iff_add_eq,← spark_add,sub_add_cancel]

lemma shrink_ink {g : dot T A ⟶ dot T B} {i b} (h : CostShrink (spark g i) b) :
    CostShrink (g.cell i) b := ⟨h.nonneg,h.shrink⟩

def Fluff (T : Profile I) (a : I → ℝ) : Prop :=
  ∀ {J : Type} (e : J → I), (T.reindex e).Trim →
    ∃ b, a ∘ e ≤ b ∧ Flat (T.t ∘ e) b

lemma soot_defect (f : dot T A ⟶ dot T B) (g : dot T B ⟶ dot T A)
    (fg : f ≫ g = 𝟙 _)
    (h : Fluff T (fun i => (B i).obj.dim - (A i).obj.dim)) :
    Soot (𝟙 _ - g ≫ f) := by
  refine soot_of_shrink (fun e k => ?_)
  obtain ⟨_,l,b⟩ := h e k
  refine ⟨_,fun i => shrink_ink ?_,b⟩
  rw [spark_sub,spark_id,spark_comp]
  apply (Ban.costRank (finite_ink _) _).toCostShrink.mono
  rw [rankDef (finite_ink _) (finite_ink _) _ _ (by rw [← spark_comp,fg,spark_id])]
  exact l i

end

namespace Wick
variable (p : Wick d X) (r)

/-- Small possible increase in dimension. -/
def Mild (H : Cut u) :=
  ∀ {x : Caps (sea d r)}, Tall H x → Fluff (tide d r) (fun i =>
    ((p.whole.sonar r).secObj x i).obj.dim - ((p.firm.sonar r).secObj x i).obj.dim)

def fuze (w : Roomy K X H) (m : p.Mild r H) :
    Fuze (p.firm.sonar r) (p.whole.sonar r) H where
  link := p.flame r
  cheap v k j := (lightMatch (p.level r v k j)).fore
  back v k j := (lightMatch (p.level r v k j)).back
  tr v _ _ _ _ e g := p.act_tr r v e g
  high t := (w.tall t).high
  act t := p.act r (w.tall t).high
  read t _ v _ hk j := p.act_read r v j hk (w.tall t).high
  soot t g e := soot_defect _ g e (m t)

end Wick
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
