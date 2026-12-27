module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Cancel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZeroCart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.SeamBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Patch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Extend

@[expose] public section
noncomputable section

/-!
# Assay: Building assay certificates at ports
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

open Log in
theorem range_pullback {C : Type*} [Category* C] {A B X Y Z : C}
    {f : A ⟶ X} {g : A ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z} (h : IsPullback f g u v)
    (t : B ⟶ Z) :
    RangeLE t (f ≫ u) ↔ RangeLE t u ∧ RangeLE t v := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨⟨_,assoc ..⟩,⟨_,by rw [h.w]; exact assoc ..⟩⟩
  · rintro ⟨⟨a,rfl⟩,b,e⟩
    obtain ⟨l,rfl,_⟩ := h.exists_lift a b e.symm
    exact ⟨l,(assoc ..).symm⟩

namespace CartSq

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] {F : T ⥤ C} {p q : Cut T}

lemma at_cap (h : CartSq F p q) (mono : ∀ {d e} (f : d ⟶ e), Mono (F.map f))
    {d z} (f : d + p.val ⟶ z) (g : d + q.val ⟶ z) :
    IsPullback (F.map (stepR d p)) (F.map (stepR d q)) (F.map f) (F.map g) := by
  refine .mk' (by rw [← F.map_comp, ← F.map_comp]; rfl) (fun _ _ _ => (h d).hom_ext) ?_
  intro _ a b e
  let i : d + p.val + q.val ⟶ z + q.val := homOfLE (add_le_add_left f.le _)
  apply (h d).exists_lift
  have := mono i
  rw [← cancel_mono (F.map i),assoc,assoc, ← F.map_comp, ← F.map_comp,
    show stepR _ q ≫ i = f ≫ stepR z q from rfl,
    show stepL d p q ≫ i = g ≫ stepR z q from rfl,
    F.map_comp,F.map_comp,← assoc,e,assoc]

end CartSq
namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

variable {D E H U V Z : w.twists}

namespace Prolong
variable {F : w.Cat ⥤ AddCommGrpCat.{u}} (x : Prolong w F)

abbrev inc (i : D ≤ E) : x.sec D ⟶ x.sec E :=
  (H0 x.X).go i

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
@[reassoc (attr := simp)]
lemma inc_comp [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D E H : w.twists} {F : w.Cat ⥤ AddCommGrpCat.{u}} (x : Prolong w F)
    (i : D ≤ E) (j : E ≤ H) : x.inc i ≫ x.inc j = x.inc (i.trans j) :=
  (H0 x.X).go_go ..

instance (i : D ≤ E) : Mono (x.inc i) := x.frame.mono_H0 _

def embed (u : U.Green) (i : D ≤ U) : x.sec D ⟶ F.obj (w.green.sec u) :=
  x.inc i ≫ (x.green u).inv

instance (u : U.Green) (i : D ≤ U) : Mono (x.embed u i) := by
  unfold embed; infer_instance

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
@[reassoc]
lemma embed_in [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D E U : w.twists} {F : w.Cat ⥤ AddCommGrpCat.{u}} (x : Prolong w F)
    (u : U.Green) (k : D ≤ E) (i : E ≤ U) :
    x.inc k ≫ x.embed u i = x.embed u (k.trans i) := by simp [embed]

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma embed_green [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D U : w.twists} {F : w.Cat ⥤ AddCommGrpCat.{u}} (x : Prolong w F)
    (d : D.Green) (u : U.Green) (i : D ≤ U) :
    x.embed u i = (x.green d).inv ≫ F.map (w.green.inc d u i) :=
  x.id.inv.naturality (homOfLE (show (⟨D,d⟩ : GreenTwist ..) ≤ ⟨U,u⟩ from i))

@[reassoc]
lemma embed_out (u : U.Green) (z : Z.Green) (i : D ≤ U) (j : U ≤ Z) :
    x.embed u i ≫ F.map (w.green.inc u z j) = x.embed z (i.trans j) := by
  rw [embed, assoc, ← x.embed_green, embed_in]

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma pull [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P]
    [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P}
    {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C} {w : Port S I ι}
    {D E H U : w.twists} {F : w.Cat ⥤ AddCommGrpCat.{u}} (x : Prolong w F)
    (t : Twig D E H) (i : E ≤ U) (j : H ≤ U) :
    IsPullback (x.inc t.le₁) (x.inc t.le₂) (x.inc i) (x.inc j) := by
  cases t with
  | refl =>
    have e : x.inc (le_refl D) = 𝟙 _ := (H0 x.X).go_refl _
    rw [e]
    exact .mk' rfl (by simp) (fun _ a b h => ⟨a, comp_id _, (comp_id _).trans ((cancel_mono _).mp h)⟩)
  | pair h a b s =>
    exact (x.frame.cartSq_H0 (.separated (s := a) (t := b) h s)).at_cap
      (fun f => x.frame.mono_H0 f) _ _

lemma pull_embed (t : Twig D E H) (u : U.Green) (i : E ≤ U) (j : H ≤ U) :
    IsPullback (x.inc t.le₁) (x.inc t.le₂) (x.embed u i) (x.embed u j) :=
  (x.pull t i j).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (x.green u).symm
    (by simp) (by simp) (by simp [embed]) (by simp [embed])

variable {u : U.Green} {p q s : w.green.sec u ⟶ w.green.sec u}

lemma sweep (t : Twig D E H) (i : E ≤ U) (j : H ≤ U)
    (e : SameRange (x.embed u i) (F.map q))
    (h : SameRange (x.embed u j) (F.map s))
    {B} (z : B ⟶ _) :
    RangeLE z (x.embed u (t.le₁.trans i)) ↔ RangeLE z (F.map q) ∧ RangeLE z (F.map s) := by
  rw [← x.embed_in u t.le₁ i, range_pullback (x.pull_embed t u i j)]
  exact and_congr ⟨fun h => h.trans e.1,fun h => h.trans e.2⟩
    ⟨fun a => a.trans h.1,fun a => a.trans h.2⟩

variable [F.Additive]

lemma represents (c : w.Assay u D p) :
    SameRange (x.embed u c.le) (F.map p) := by
  induction c with
  | leaf _ _ i h =>
    obtain ⟨d,e⟩ := h
    rw [x.embed_green d]
    exact (SameRange.pre_iso ..).trans (e.map F)
  | join _ t m a b ha hb =>
    have f {B} (z : B ⟶ _) := (x.sweep t a.le b.le ha hb z).trans
      ((m.map F).range (by rw [← F.map_comp,a.idem]) (by rw [← F.map_comp,b.idem])).symm
    exact ⟨(f _).mp (.refl _),(f _).mpr (.refl _)⟩

lemma fix (c : w.Assay u D p) (b : F.obj (w.green.sec u)) :
    F.map p b = b ↔ ∃ a, x.embed u c.le a = b := by
  have h := x.represents c
  constructor
  · obtain ⟨l,h⟩ := h.2
    exact fun hb => ⟨l b,(ConcreteCategory.congr_hom h b).trans hb⟩
  · rintro ⟨a,rfl⟩
    exact ConcreteCategory.congr_hom (h.1.idem (by rw [← F.map_comp,c.idem])) a

lemma fix₂ (t : Twig D E H) (a : w.Assay u E q) (c : w.Assay u H s)
    (b : F.obj (w.green.sec u)) :
    F.map q b = b ∧ F.map s b = b ↔ ∃ z, x.embed u (t.le₁.trans a.le) z = b := by
  rw [x.fix a,x.fix c]
  constructor
  · rintro ⟨⟨i,rfl⟩,j,h⟩
    obtain ⟨z,hz,-⟩ := Types.exists_of_isPullback
      ((x.pull_embed t u a.le c.le).map (forget _)) i j h.symm
    change x.inc t.le₁ z = i at hz
    exact ⟨z,by rw [← hz, ← AddCommGrpCat.comp_apply, embed_in]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨⟨_,ConcreteCategory.congr_hom (x.embed_in u t.le₁ a.le) z⟩,
      ⟨_,ConcreteCategory.congr_hom (x.embed_in u t.le₂ c.le) z⟩⟩

namespace Over
variable {G : w.Cat ⥤ AddCommGrpCat.{u}} {f : F ⟶ G} (o : Over f)

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma natural [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    {w : Port S I ι} {D U : w.twists} {F : w.Cat ⥤ AddCommGrpCat.{u}} [F.Additive]
    {G : w.Cat ⥤ AddCommGrpCat.{u}} {f : F ⟶ G} (o : Over f) (u : U.Green) (i : D ≤ U) :
    o.left.embed u i ≫ f.app _ = o.map.app D ≫ o.right.embed u i := by
  unfold embed
  rw [← cancel_mono (o.right.green u).hom, assoc, assoc, assoc, assoc,
    Iso.inv_hom_id, comp_id, ← o.comm, Iso.inv_hom_id_assoc]
  exact o.map.naturality _

include o in
lemma lifts [G.Additive] (d : D.Wide) (t : Twig D E H)
    (a : w.Assay u E q) (c : w.Assay u H s) (b : G.obj (w.green.sec u))
    (l : G.map q b = b) (m : G.map s b = b) :
    ∃ z, F.map q z = z ∧ F.map s z = z ∧ f.app _ z = b := by
  obtain ⟨y,rfl⟩ := (o.right.fix₂ t a c b).mp ⟨l,m⟩
  obtain ⟨y,rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (o.epi d) y
  obtain ⟨l,m⟩ := (o.left.fix₂ t a c _).mpr ⟨y,rfl⟩
  exact ⟨_,l,m,ConcreteCategory.congr_hom (o.natural _ _) y⟩

end Over
end Prolong

namespace Port

variable (w)
variable {u : U.Green} {p q : w.green.sec u ⟶ w.green.sec u}

lemma merge (d : D.Wide) (t : Twig D E H)
    (a : w.Assay u E p) (b : w.Assay u H q) : ∃ k, Tight k p q := by
  apply exists_of_ginv a.idem
  apply w.echo_reflect
  rw [Functor.map_comp, Functor.map_sub, w.echo.map_id]
  apply ginv_of_epi_lifts _ _ (by rw [← w.echo.map_comp,a.idem])
  intro F G _ _ f epi
  obtain ⟨o⟩ := w.prolongsEcho f epi
  exact o.lifts d t a b

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma assay_leaf [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I ι) {D U : w.twists} (d : D.Green) (u : U.Green) (i : D ≤ U) :
    ∃ p, w.Assay u D p ∧ SameRange (w.green.inc d u i) p := by
  let f := w.green.inc d u i
  have h := SameRange.of_retract (IsSplitMono.id f)
  exact ⟨_, .leaf d.wide (by simp) i ⟨d,h⟩, h⟩

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma cap [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P]
    [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P}
    {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C} (w : Port S I ι)
    (D E : w.twists) : ∃ U, D ≤ U ∧ E ≤ U ∧ U.Green := by
  obtain ⟨Z,i,j⟩ := exists_ge_ge D E
  obtain ⟨U,k,n,a⟩ := Z.exists_null_ge_wideWith 0
  exact ⟨U,i.trans k,j.trans k,n,n.wide_iff.mp a⟩

lemma assays (d : D.Wide) :
    ∃ U, U.Green ∧ ∀ (V : w.twists) (v : V.Green), U ≤ V → ∃ p, w.Assay v D p := by
  induction D, d using Wide.cancel_induction with
  | null D d n =>
    have g : D.Green := ⟨n,n.wide_iff.mp d⟩
    exact ⟨D,g,fun _ v i => (w.assay_leaf g v i).imp (fun _ h => h.1)⟩
  | step D d i j h _ a b t _ _ _ _ _ ih jh =>
    obtain ⟨E,_,hi⟩ := ih
    obtain ⟨F,_,hj⟩ := jh
    obtain ⟨U,k,l,u⟩ := w.cap E F
    refine ⟨U,u,fun V v m => ?_⟩
    obtain ⟨_,c⟩ := hi V v (k.trans m)
    obtain ⟨_,e⟩ := hj V v (l.trans m)
    obtain ⟨_,s⟩ := w.merge d (.pair h a b t) c e
    exact ⟨_,.join d (.pair h a b t) s c e⟩

lemma assay (d : D.Wide) :
    ∃ (U : w.twists) (u : U.Green), ∃ p, w.Assay u D p := by
  obtain ⟨_,u,h⟩ := w.assays d
  exact ⟨_,u,h _ u le_rfl⟩

variable {v : V.Green} {s : w.green.sec v ⟶ w.green.sec v}

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
private lemma range_echo [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I ι : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I ι) {X Y Z : w.Cat} {f : X ⟶ Z} {g : Y ⟶ Z} (hg : HasGInv g)
    (h : let F := preadditiveCoyoneda.obj (.op (w.echo.obj X))
         RangeLE ((w.echo ⋙ F).map f) ((w.echo ⋙ F).map g)) :
    RangeLE f g := by
  apply hg.factor_left w.echo f
  obtain ⟨l,h⟩ := h
  refine ⟨l (𝟙 _), ?_⟩
  have t := ConcreteCategory.congr_hom h
  exact (t (𝟙 _)).trans (id_comp (w.echo.map f))

lemma nest (a : w.Assay u D p) (b : w.Assay v E s)
    (h : D ≤ E) (z : Z.Green) (i : U ≤ Z) (j : V ≤ Z) :
    RangeLE (p ≫ w.green.inc u z i) (s ≫ w.green.inc v z j) := by
  refine w.range_echo ⟨retraction (w.green.inc v z j), ?_⟩ ?_
  · rw [assoc, IsSplitMono.id_assoc, ← assoc, b.idem]
  intro F
  obtain ⟨x⟩ := w.echo_exists F
  rw [Functor.map_comp,Functor.map_comp]
  refine ((x.represents a).2.comp _).trans (.trans ?_ ((x.represents b).1.comp _))
  rw [Prolong.embed_out, Prolong.embed_out]
  exact ⟨_, x.embed_in z h _⟩

end Port
end Widen
end BSD.P2

/-!
# Replay: Replaying certificates
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

lemma Tight.same {K : Type*} [Category* K] [Preadditive K]
    {X : K} {p q t P Q T : X ⟶ X} (h : Tight p q t) (k : Tight P Q T)
    (q₁ : q ≫ q = q) (t₁ : t ≫ t = t) (Q₁ : Q ≫ Q = Q) (T₁ : T ≫ T = T)
    (eq : SameRange q Q) (et : SameRange t T) :
    SameRange p P :=
  ⟨(k.range Q₁ T₁).mpr
      ⟨(.of_idem h.left : RangeLE p q).trans eq.1,(.of_idem h.right : RangeLE p t).trans et.1⟩,
    (h.range q₁ t₁).mpr
      ⟨(.of_idem k.left : RangeLE P Q).trans eq.2,(.of_idem k.right : RangeLE P T).trans et.2⟩⟩

namespace Port

variable (w : Port S I Unit)
variable {D E : Twist A P Seam} {U V Z : w.twists}

abbrev Seen (D : Twist A P Seam) := D.live r ⊆ w.names ()

abbrev look (D : Twist A P Seam) : w.twists :=
  (D.restrict (w.k ())).const w.u

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma out_look [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I Unit) {D : Twist A P Seam} (ds : w.Seen D) : w.out (w.look D) () = D :=
  inflate_restrict _ _ ds

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma also [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P] [HasOrdinary P]
    [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R} {r : P}
    {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)] [∀ j, Abelian (C j)]
    [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C} (w : Port S I Unit)
    {D E : Twist A P Seam} {U : w.twists}
    (ds : w.Seen D) (i : D ≤ E) (j : E ≤ w.out U ()) : w.Seen E :=
  (live_subset_of_interval r i j).trans (Set.union_subset ds (live_inflate_subset ..))

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma look_mono [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I Unit) : Monotone w.look :=
  fun _ _ h => le_iff_eval.mpr (fun _ => restrict_mono _ h)

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma look_le [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I Unit) {D : Twist A P Seam} {U : w.twists}
    (i : D ≤ w.out U ()) : w.look D ≤ U :=
  le_iff_eval.mpr (fun _ => (restrict_mono _ i).trans (restrict_inflate ..).le)

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma of_out_le [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I Unit) {U V : w.twists} (i : w.out U () ≤ w.out V ()) : U ≤ V :=
  le_iff_eval.mpr (fun _ =>
    ((restrict_inflate r (w.k ()) _).ge.trans (restrict_mono _ i)).trans
      (restrict_inflate ..).le)

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
lemma look_wide [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {I : Type} [Finite I] {S : Seed L M hr C}
    (w : Port S I Unit) {D : Twist A P Seam}
    (d : D.Wide) (ds : w.Seen D) : (w.look D).Wide :=
  ((d.paid.restrict _ ds).wide).const _

lemma look_green (d : (WideNullLayout A Seam hr).Good D) (ds : w.Seen D) :
    (w.look D).Green := by
  have n : (w.look D).Null := fun _ _ _ => d.2.1 _ _
  exact ⟨n,n.wide_iff.mp (w.look_wide ((wideNull_le_wide hr).good d).2 ds)⟩

lemma cap_looks (d : (WideNullLayout A Seam hr).Good D) (ds : w.Seen D) :
    ∃ U : w.twists, U.Green ∧ w.out U () = D :=
  ⟨_,w.look_green d ds,w.out_look ds⟩

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
private lemma range_congr [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {S : Seed L M hr C} {D E : Twist A P Seam}
    {U} (u : (WideNullLayout A Seam hr).Good U)
    (d : (WideNullLayout A Seam hr).Good D) (e : (WideNullLayout A Seam hr).Good E)
    (i : D ≤ U) (j : E ≤ U) (h : D = E) :
    SameRange (S.W.rawMap d u i) (S.W.rawMap e u j) := by
  subst h; exact .refl _

lemma replay (u : U.Green) {p}
    (c : S.RawCert ((w.greenFits u).good ()) D p)
    (ds : w.Seen D) :
    ∃ q, w.Assay u (w.look D) q ∧ SameRange p (q.raw ()) := by
  induction c with
  | leaf _ _ i l =>
    obtain ⟨d,h⟩ := l
    obtain ⟨q,c,k⟩ := w.assay_leaf (w.look_green d ds) u (w.look_le i)
    refine ⟨q,c,h.symm.trans (.trans ((range_congr (S := S) _ _
      ((w.greenFits (w.look_green d ds)).good ())
      _ (w.out_mono (w.look_le i) ()) (w.out_look ds).symm)) ?_)⟩
    exact k.map (VP.eval ())
  | join d t m a b i j =>
    obtain ⟨_,c,h⟩ := i (w.also ds t.le₁ a.le)
    obtain ⟨_,e,k⟩ := j (w.also ds t.le₂ b.le)
    have x := w.look_wide d.2 ds
    have tw := (t.restrict (w.k ())).const w.u
    obtain ⟨_,n⟩ := w.merge x tw c e
    exact ⟨_,.join x tw n c e,m.same (n.map (VP.eval ())) a.idem b.idem
      (w.cert_raw c ()).idem (w.cert_raw e ()).idem h k⟩

variable {U' V' Z' : Twist A P Seam}
variable {u : (WideNullLayout A Seam hr).Good U'} {v : (WideNullLayout A Seam hr).Good V'}

lemma nest_raw {p q} (a : S.RawCert u D p) (b : S.RawCert v E q)
    (h : D ≤ E) (z : (WideNullLayout A Seam hr).Good Z') (i : U' ≤ Z') (j : V' ≤ Z')
    (ds : w.Seen D) (zs : w.Seen Z') :
    RangeLE (p ≫ S.W.rawMap u z i) (q ≫ S.W.rawMap v z j) := by
  obtain ⟨Z,zz,rfl⟩ := w.cap_looks z zs
  have es := w.also ds h (b.le.trans j)
  obtain ⟨_,uu,rfl⟩ := w.cap_looks u (w.also ds a.le i)
  obtain ⟨_,vv,rfl⟩ := w.cap_looks v (w.also es b.le j)
  obtain ⟨_,c,cp⟩ := w.replay uu a ds
  obtain ⟨_,e,eq⟩ := w.replay vv b es
  refine (cp.1.comp _).trans (.trans ?_ (eq.2.comp _))
  exact (w.nest c e (w.look_mono h) zz (w.of_out_le i) (w.of_out_le j)).map (VP.eval ())

variable {s : Set A} {u' : (WideNullLayout A Seam hr).On s U'}

lemma replay_here {p : S.W.here u' ⟶ S.W.here u'} (a : S.RawCert u'.good D p.raw)
    (k : w.names () ⊆ s) (ds : w.Seen D) (us : w.Seen U') :
    S.HereCert u' D p := by
  obtain ⟨_,uu,rfl⟩ := w.cap_looks u'.good us
  obtain ⟨q,c,h⟩ := w.replay uu a ds
  let f : S.W.here u' ⟶ S.W.here u' := (w.examine () k).map q
  have t : S.HereCert u' D f := by
    rw [← w.out_look ds]
    exact w.cert_here c () k
  have pi : p ≫ p = p := Proj.Hom.raw_ext a.idem
  have e : SameRange f p :=
    ⟨.of_map_idem (RawOver.forget _) pi h.2,
      .of_map_idem (RawOver.forget _) t.idem h.1⟩
  exact t.switch pi e (fun ⟨_,h⟩ => ⟨_,h.trans e⟩)

end Port

namespace Seed

variable {D E U V Z : Twist A P Seam}

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
private lemma via_port [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {D E : Twist A P Seam}
    (S : Seed L M hr C) (d : (D.live r).Finite) (e : (E.live r).Finite)
    {Q : Prop} (k : ∀ {I : Type} [Finite I] (w : Port S I Unit),
      w.Seen D → w.Seen E → w.names () ⊆ D.live r ∪ E.live r → Q) : Q := by
  have := (d.union e).fintype
  let w := single S (Function.Embedding.subtype (· ∈ D.live r ∪ E.live r))
  have eq : w.names () = D.live r ∪ E.live r := Subtype.range_val
  exact k w (Set.subset_union_left.trans eq.ge) (Set.subset_union_right.trans eq.ge) eq.le

lemma nest_raw {u : (WideNullLayout A Seam hr).Good U}
    {v : (WideNullLayout A Seam hr).Good V} {p q}
    (a : S.RawCert u D p) (b : S.RawCert v E q)
    (h : D ≤ E) (z : (WideNullLayout A Seam hr).Good Z) (i : U ≤ Z) (j : V ≤ Z) :
    RangeLE (p ≫ S.W.rawMap u z i) (q ≫ S.W.rawMap v z j) :=
  via_port S a.good.1 z.1 (fun w ds zs _ => w.nest_raw a b h z i j ds zs)

lemma replay_here {s : Set A} {u : (WideNullLayout A Seam hr).On s U}
    {p : S.W.here u ⟶ S.W.here u} (d : (WideLayout A Seam hr).On s D)
    (a : S.RawCert u.good D p.raw) : S.HereCert u D p :=
  via_port S a.good.1 u.good.1 (fun w ds us k =>
    w.replay_here a (k.trans (Set.union_subset d.span u.span)) ds us)

variable {s t z : Set A} (x : Forked s t z)
variable {u : (WideNullLayout A Seam hr).On s U}
variable {v : (WideNullLayout A Seam hr).On t V}
variable {p : S.W.here u ⟶ S.W.here u} {q : S.W.here v ⟶ S.W.here v}

open Scalar

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
private lemma box_comp [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {S : Seed L M hr C} {U V : Twist A P Seam}
    {s t z : Set A} (x : Forked s t z) {u : (WideNullLayout A Seam hr).On s U}
    {v : (WideNullLayout A Seam hr).On t V} {p : S.W.here u ⟶ S.W.here u}
    {q : S.W.here v ⟶ S.W.here v} {p' q'} :
    S.W.boxEnd x u v p q ≫ S.W.boxEnd x u v p' q' =
      S.W.boxEnd x u v (p ≫ p') (q ≫ q') := by
  rw [boxEnd, assoc, assoc, hereMul_boxEnd, boxEnd, Kronecker.map_comp, assoc]

private lemma box_tight₁ {p' p''} (m : Tight p p' p'') (e : q ≫ q = q) :
    Tight (S.W.boxEnd x u v p q) (S.W.boxEnd x u v p' q) (S.W.boxEnd x u v p'' q) := by
  refine m.push (S.W.boxEnd x u v · q) ?_ ?_
  · intro g h
    unfold boxEnd
    rw [Kronecker.map_add₁, add_comp, comp_add]
  · intro _ _; rw [box_comp, e]

private lemma box_tight₂ {q' q''} (e : p ≫ p = p) (m : Tight q q' q'') :
    Tight (S.W.boxEnd x u v p q) (S.W.boxEnd x u v p q') (S.W.boxEnd x u v p q'') := by
  refine m.push (S.W.boxEnd x u v p) ?_ ?_
  · intro g h
    unfold boxEnd
    rw [Kronecker.map_add₂, add_comp, comp_add]
  · intro _ _; rw [box_comp, e]

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
private lemma box_leaf [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)] {S : Seed L M hr C} {D E U V : Twist A P Seam}
    {s t z : Set A} (x : Forked s t z) {u : (WideNullLayout A Seam hr).On s U}
    {v : (WideNullLayout A Seam hr).On t V} {p : S.W.here u ⟶ S.W.here u}
    {q : S.W.here v ⟶ S.W.here v} {i : D ≤ U} {j : E ≤ V}
    (a : S.HereLeaf u D i p) (b : S.HereLeaf v E j q) :
    S.HereLeaf (u.boxplus v x) (D.boxplus r E) (boxplus_le_boxplus r i j)
      (S.W.boxEnd x u v p q) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,k⟩ := b
  refine ⟨d.boxplus e x, (SameRange.pre_iso (S.W.hereMul x d e _ le_rfl) _).symm.trans
    (.trans ?_ (.pre_iso (S.W.hereMul x u v _ le_rfl) _))⟩
  rw [← S.W.laws.mul_nat x d e _ u v _ le_rfl le_rfl i j, hereMul_boxEnd]
  exact (h.kron _ k).comp _

lemma box_cert (a : S.HereCert u D p) (b : S.HereCert v E q) :
    S.HereCert (u.boxplus v x) (D.boxplus r E) (S.W.boxEnd x u v p q) := by
  induction a with
  | leaf d ep i h =>
    induction b with
    | leaf e eq j k =>
      exact .leaf (d.boxplus e x) (S.W.boxEnd_idem _ _ _ _ _ ep eq) _
        (box_leaf x h k)
    | join e t m _ _ ie je =>
      exact .join (d.boxplus e x) (t.boxplus_left _ _) (box_tight₂ x ep m) ie je
  | join d t m _ _ id jd =>
    exact .join (d.boxplus b.good x) (t.boxplus_right _ _)
      (box_tight₁ x m b.idem) id jd

end Seed
end Widen
end BSD.P2

/-!
# Growth: Extending the scalar via certificates
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

section
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι κ : Type} {u : ι → ℝ}
variable {A P : Type*} [AddCommGroup P] [Controls P]

private lemma Palette.thicken {s : ι → Set P} (p : ι → Prop)
    (h : Palette (u ∘ Subtype.val (p := p)) (s ∘ Subtype.val)) :
    ∃ t : Set (Ctrl u P), t.Finite ∧ ∀ i, p i → s i ⊆ (fun x => x i) '' t := by
  classical
  by_cases n : ∃ i, p i
  · obtain ⟨i₀,h₀⟩ := n
    let f i := if h : p i then (⟨i,h⟩ : Subtype p) else ⟨i₀,h₀⟩
    have l : Lin u ((u ∘ Subtype.val) ∘ f) := by
      refine (Lin.ite p (Lin.refl u) (Lin.const u (u i₀))).congr ?_
      intro i
      by_cases e : p i <;> simp [f,e]
    obtain ⟨t,ht,g⟩ := h.reindex f l
    exact ⟨_,ht,fun i e => by simpa [f,e] using g i⟩
  · exact ⟨∅,Set.finite_empty,fun i e => (n ⟨i,e⟩).elim⟩

variable [Finite κ] (f : ι → κ)

lemma Palette.partition {s : ι → Set P}
    (h : ∀ k, Palette (u ∘ Subtype.val (p := fun i => f i = k)) (s ∘ Subtype.val)) :
    Palette u s := by
  choose t ht g using fun k => Palette.thicken _ (h k)
  refine ⟨_, Set.finite_iUnion ht, fun i => (g _ i rfl).trans ?_⟩
  exact Set.image_mono (Set.subset_iUnion _ _)

lemma LocalFam.partition {S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Controls S]
    {r : P} {D : ι → Twist A P S}
    (h : ∀ k, LocalFam r (u ∘ Subtype.val (p := fun i => f i = k)) (D ∘ Subtype.val)) :
    LocalFam r u D := by
  refine ⟨?_,Palette.partition f (fun k => (h k).pole),Palette.partition f (fun k => (h k).seam)⟩
  choose m hm using fun k => (h k).bound
  obtain ⟨n,hn⟩ := (Set.finite_range m).bddAbove
  exact ⟨n,fun i => (hm _ ⟨i,rfl⟩).trans (Nat.cast_le.mpr (hn (Set.mem_range_self _)))⟩

end

namespace Widen
open Log

-- uniform hypotheses on widening fields

universe u
open Twist Port Filter
open scoped List
attribute [local instance] Abelian.hasFiniteBiproducts

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

variable {w : Port S I ι}

namespace Seed
variable (S)
variable {b : Budget ι} {Ω : ι → Set A}

def Certified {U} (D : ι → Twist A P Seam) (u : (WideNullLayout A Seam hr).Fits b Ω U) : Prop :=
  ∃ p : S.W.obj u ⟶ S.W.obj u, ∀ i, S.RawCert (u.good i) (D i) (p.raw i)

variable (b Ω) in
def HardSuccess (D : ι → Twist A P Seam) : Prop :=
  ∃ U, ∃ u : (WideNullLayout A Seam hr).Fits b Ω U, LocalFam r b.u U ∧ S.Certified D u

variable {D : ι → Twist A P Seam}

lemma hard_window (d : WideFam r b.u D) (k : ι → I ↪ A)
    (s : ∀ i, (D i).live r ⊆ Set.range (k i)) (t : ∀ i, Set.range (k i) ⊆ Ω i) :
    S.HardSuccess b Ω D := by
  let w := basic S b k
  obtain ⟨U,u,p,a⟩ := w.assay (d.wide_cut k s)
  exact ⟨_,(w.greenFits u).enlarge t,(U.local_eval r).inflate k,
    (VP.enlarge (fun i => M.mono (t i))).map p, fun i => by
      rw [← d.inflate_cut k s i]
      exact w.cert_raw a i⟩

variable {κ : Type} [Finite κ]

private abbrev sub (f : ι → κ) (k : κ) := Subtype.val (p := fun i => f i = k)

omit [LatticeApart P] [Controls P] [ControlsMass P] [ControlsLattice P]
    [HasOrdinary P] [RefinesPole P] in
private lemma certified_partition [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P] {R : Type*} [Ring R] {L : Plot R}
    {M : Support A R} {r : P} {hr : 0 ≤ mass r} {J : Type*} {C : J → Type*}
    [∀ j, Category* (C j)] [∀ j, Abelian (C j)] [∀ j, Length (C j)] {ι : Type}
    (S : Seed L M hr C) {b : Budget ι} {Ω : ι → Set A} {D : ι → Twist A P Seam} {κ : Type}
    [Finite κ] (f : ι → κ) {U} (u : (WideNullLayout A Seam hr).Fits b Ω U)
    (h : ∀ k, S.Certified (D ∘ sub f k) (u.reindex _ (Budget.Le.refl (b.comp (sub f k))))) :
    S.Certified D u :=
  VP.exists_hom_partition (X := S.W.obj u) (Y := S.W.obj u)
    (fun i => S.RawCert (u.good i) (D i)) f h

private lemma hard_partition (f : ι → κ)
    (h : ∀ k, S.HardSuccess (b.comp (sub f k)) (Ω ∘ sub f k) (D ∘ sub f k)) :
    S.HardSuccess b Ω D := by
  choose V v hv using h
  let U i := V (f i) ⟨i,rfl⟩
  have e k : U ∘ sub f k = V k := by
    funext i; rcases i with ⟨i,rfl⟩; rfl
  have l := LocalFam.partition (r := r) (D := U) (u := b.u) f (fun k => by
    rw [e]; exact (hv k).1)
  have u : (WideNullLayout A Seam hr).Fits b Ω U :=
    ⟨⟨l.soft,fun i => ((v _).good ⟨i,rfl⟩).2⟩,fun i => (v _).span ⟨i,rfl⟩⟩
  refine ⟨_,u,l,S.certified_partition f _ (fun k => ?_)⟩
  have w : ∀ vv : (WideNullLayout A Seam hr).Fits (b.comp (sub f k)) (Ω ∘ sub f k)
      (U ∘ sub f k), S.Certified (D ∘ sub f k) vv := by
    rw [e]
    exact fun _ => (hv k).2
  exact w _

lemma hard_success (d : WideFam r b.u D) (ds : ∀ i, (D i).live r ⊆ Ω i) :
    S.HardSuccess b Ω D := by
  obtain ⟨_,f,h⟩ := BoundedCard.partition d.bound
  refine S.hard_partition f (fun k => ?_)
  obtain ⟨_,e⟩ := h k
  exact S.hard_window (d.reindex _ (.refl _)) _
    (fun i => (e i).ge) (fun i => (e i).le.trans (ds i.val))

lemma success (d : (WideLayout A Seam hr).Fits b Ω D) :
    ∃ U, ∃ u : (WideNullLayout A Seam hr).Fits b Ω U, S.Certified D u := by
  obtain ⟨_,hc,g⟩ := (b.relax_le.and d.fam).exists
  obtain ⟨_,u,_,p,h⟩ := S.hard_success g d.span
  exact ⟨_,u.reindex id hc,(VP.relax hc).map p,h⟩

def plan : S.W.Plan (wideNull_le_wide hr) where
  Valid _ u _ := S.RawCert u _
  idem a := Cert.idem a
  id u := .leaf ((wideNull_le_wide hr).good u) (id_comp _) le_rfl ⟨u,by rw [S.W.rawMap_id]; exact .refl _⟩
  nest a b i := S.nest_raw a b i
  exists_valid d := by
    obtain ⟨_,u,p,h⟩ := S.success d
    exact ⟨_,u,(fun i => (h i).le),p,h⟩

lemma boxes : S.W.Boxes S.plan :=
  fun x _ _ _ _ d e _ _ _ _ _ _ a b =>
    S.raw_cert (S.box_cert x (S.replay_here d a) (S.replay_here e b))

end Seed

variable (S) in
structure Sprout where
  X : Scalar (WideLayout A Seam hr) L M
  e : (X.restrict (wideNull_le_wide hr)).Eqv S.W

namespace Port
variable (w)

abbrev white := WideTwist w.poles w.seams (0 : I → Ctrl w.u ℝ)

abbrev block (x : ι) : AxBlock A I := ⟨w.k x, w.names x, fun _ => ⟨_,rfl⟩⟩

end Port

namespace Sprout
variable (s : Sprout S)

abbrev Faith : Prop := S.plan.Realizes (V := s.X.toScalarCore) s.e.toEqv

variable (w) in
abbrev full : w.white ⥤ w.Cat := s.X.fwide w.b w.block

def Alive : Prop :=
  ∀ {I ι : Type} [Finite I] (w : Port S I ι),
    IsProjectiveFrame 0 0 w.compact (s.full w)

variable {U V : w.twists} {d d' : w.white}

def embed (d : w.white) (u : U.Green) (i : d.1 ≤ U) :
    (s.full w).obj d ⟶ w.green.sec u :=
  s.e.inc (w.wideFits d.2) (w.greenFits u) (w.out_mono i)

instance (d : w.white) (u : U.Green) (i : d.1 ≤ U) :
    IsSplitMono (s.embed d u i) := by
  exact inferInstanceAs (IsSplitMono (s.e.inc (w.wideFits d.2) (w.greenFits u) (w.out_mono i)))

@[reassoc]
lemma embed_in (f : d ⟶ d') (u : U.Green) (i : d'.1 ≤ U) :
    (s.full w).map f ≫ s.embed d' u i = s.embed d u (le_trans (show d.1 ≤ d'.1 from f.le) i) :=
  s.e.inc_in _ _ _ (w.out_mono f.le) _

@[reassoc]
lemma embed_out (u : U.Green) (v : V.Green) (i : d.1 ≤ U) (j : U ≤ V) :
    s.embed d u i ≫ w.green.inc u v j = s.embed d v (i.trans j) :=
  s.e.inc_out _ _ _ _ (w.out_mono j)

variable {s}

lemma represents (g : s.Faith) {u : U.Green} {p}
    (c : w.Assay u d.1 p) :
    SameRange (s.embed d u c.le) p := by
  let a := s.embed d u c.le
  have h (x) : SameRange (a.raw x) (p.raw x) :=
    g (hD := (w.wideFits d.2).good x) (w.cert_raw c x)
  constructor
  · exact .of_idem (VP.Hom.ext (fun x => (h x).1.idem (w.cert_raw c x).idem))
  · refine ⟨p ≫ retraction a, ?_⟩
    change _ ≫ a = p
    rw [assoc]
    apply VP.Hom.ext
    intro x
    exact (h x).2.via (r := (retraction a).raw x)
      (congrArg (fun m => m.raw x) (IsSplitMono.id a))

private theorem agree (g : s.Faith) {F : w.Cat ⥤ AddCommGrpCat.{u}}
    [F.Additive] (x : Prolong w F) (d : w.white) :
    ∃ e : F.obj ((s.full w).obj d) ≅ x.sec d.1,
      ∀ {U : w.twists} (u : U.Green) (i : d.1 ≤ U),
        e.hom ≫ x.embed u i = F.map (s.embed d u i) := by
  obtain ⟨V,v,_,c⟩ := w.assay d.2
  have h := ((s.represents (d := d) g c).map F).trans (x.represents c).symm
  obtain ⟨a,ha⟩ := h.1
  have := h.isIso ha
  refine ⟨asIso a,fun {U} u i => ?_⟩
  obtain ⟨_,j,k,z⟩ := w.cap U V
  rw [asIso_hom, ← cancel_mono (F.map (w.green.inc u z j)),
    assoc, x.embed_out, ← F.map_comp, embed_out,
    ← x.embed_out v z c.le k, ← assoc, ha, ← F.map_comp, embed_out]

lemma agree_nat (g : s.Faith) {F : w.Cat ⥤ AddCommGrpCat.{u}}
    [F.Additive] (x : Prolong w F) :
    Nonempty (s.full w ⋙ F ≅ H0wide 0 x.X) := by
  choose e h using agree g x
  refine ⟨NatIso.ofComponents e (fun {d d'} f => ?_)⟩
  change F.map _ ≫ _ = _ ≫ x.inc (show d.1 ≤ d'.1 from f.le)
  obtain ⟨_,i,_,u⟩ := w.cap d'.1 d'.1
  rw [← cancel_mono (x.embed u i), assoc, assoc, x.embed_in, h, h,
    ← F.map_comp, embed_in]

lemma alive (g : s.Faith) : s.Alive := by
  intro I ι _ w
  refine IsProjectiveFrame.of_map w.echo (.of_gInv w.echo_reflect) (.of_tests ?_)
  intro F _
  obtain ⟨x⟩ := w.echo_exists F
  refine ⟨_,x.frame,?_⟩
  exact x.frame.calculates.of_iso (agree_nat g x).some.symm

end Sprout

variable (S) in
lemma Seed.sprout : ∃ s : Sprout S, s.Alive := by
  obtain ⟨X,e,g⟩ := S.W.extend (Seam.ceiling.wideNull_hasBounds hr) S.plan S.boxes
  exact ⟨⟨X,e⟩,Sprout.alive g⟩

end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
