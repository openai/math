module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatricesCanvas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Beam


/-!
## Outlines suffice

In a family of ink diagrams in a mirror scene, Laurent vertices and arrows
are not new demands: they lift from the `high` part. Use expansions as
presentations and cost horizontal arrows via the same fee at suitable
caps.

These reductions are consequences of the finite laws on a frame. In
particular the arithmetic work need not separately check mobility on
band gauges.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section

noncomputable section

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Motion

open Rect SharedCat

open scoped Entries ZeroObject

variable {p : Cfg} {r : Rate p}
variable {J : Type} {C : Type*} [Category* C] [Preadditive C]
  {L : Type*} [Category* L] [Preadditive L] [HasFiniteBiproducts L]
  {F : L ⥤ Samples J C}

structure Cutout (F : L ⥤ Samples J C) (X : Raw p (Samples J C)) (r : Rate p) where
  mirror : Mirror F
  law : FrameLaw X r
  rep (i) : Rep (X.obj i)
  outside {s t} (st : s ≤ t) {v k l k' l'} (h : ¬r.Cost s t v k l k' l') :
    X.scroll st v k l k' l' = 0
  high (s c a) : Seal F (X.high s c a)
  eye (i) : Seal F (X.sight.obj i)
  carry {s t} (h : s ≤ t) (c a d b) :
    (high s c a).OK (high t d b) (X.carry h c a d b)
  see (s c a I) : (high s c a).OK (eye _) (X.see s c a I)
  move {i j} (f : i ⟶ j) : (eye i).OK (eye j) (X.sight.map f)

namespace Cutout

variable {X : Raw p (Samples J C)} (o : Cutout F X r)
variable {s t : p.Plays} {v : p.V} {k l k' l' : ℝ}

include o
omit [HasFiniteBiproducts L] in
private lemma ses (c) (kl : k ≤ l) (a₀ : PVec p) (h₀ : k ≤ -a₀ v) :
    ∃ a b : PVec p, r.High s c a ∧ a₀ ≤ a ∧ ∃ h : k = -a v,
      IsSES (X.carry (le_refl s) c b c a) (X.expand s c a v k l h.le) := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨b, hb, h⟩ := (o.law.wide s c).raise (a₀.update v (-l)) w
  change r.High s c b at hb
  let a := b.update v (-k)
  have el : l = -b v := by rw [← h.away (Ne.symm hw)]; simp [Wide.update_self_apply]
  have ek : k = -a v := by simp [a, Wide.update_self_apply]
  have d : Wide.Bump v b a := .update (by linarith)
  refine ⟨a, b, hb.mono d.le, fun i => ?_, ek, ?_⟩
  · by_cases e : i = v
    · rw [e]; linarith
    calc
      _ = a₀.update v (-l) i := (Wide.update_of_ne _ _ e).symm
      _ ≤ _ := (h.le.trans d.le) i
  · convert o.law.expand_ses hb d

omit [HasFiniteBiproducts L] in
private lemma comp_expand {c a d b} (h : r.Trip s s c a d b)
    (ka : k ≤ -a v) (kb : k ≤ -b v) (l : ℝ) :
    X.carry h.le c a d b ≫ X.expand s d b v k l kb =
      X.expand s c a v k l ka := by
  rw [← o.law.expand_scroll h (.self le_rfl le_rfl) ka kb, o.law.scroll_id, Category.comp_id]

omit [HasFiniteBiproducts L] in
private lemma quotient (c) (kl : k ≤ l) (a₀ : PVec p) (h₀ : k ≤ -a₀ v) :
    ∃ a : PVec p, r.High s c a ∧ a₀ ≤ a ∧ ∃ h : k ≤ -a v,
      Epi (X.expand s c a v k l h) ∧
      ∃ b, (o.high s c a).OK b (X.expand s c a v k l h) := by
  obtain ⟨a, b, ha, u, e, g⟩ := o.ses (s := s) c kl a₀ h₀
  have := g.epi
  exact ⟨a, ha, u, e.le, g.epi, (o.carry le_rfl c b c a).exists_cokernel o.mirror
    (o.rep _) (Entries.epi_at _) (fun i => (g.map (Pi.eval _ i)).toExactPair)⟩

lemma build (s v k l) :
    ∃ b, ∀ c a (ka : k ≤ -a v), (o.high s c a).OK b (X.expand s c a v k l ka) := by
  have := o.mirror.add
  obtain kl | kl := le_total l k
  · let b : Seal F (X.band s v k l) :=
      ⟨0, (F.map_isZero (isZero_zero _)).iso (o.law.band_empty s v kl)⟩
    exact ⟨b, fun c a _ => (Seal.zero ..).of_eq ((o.law.band_empty s v kl).eq_of_tgt _ _)⟩
  obtain ⟨a₀, ha₀, _, ka₀, g, b, hb⟩ :=
    o.quotient (s := s) (v := v) 0 kl (Finsupp.single v (-k)) (by simp)
  refine ⟨b, ?_⟩
  intro c a ka

  by_cases ha : r.High s c a
  swap
  · exact (Seal.zero ..).of_eq ((o.law.high_out ha).eq_of_src _ _)
  obtain ⟨d, hd, ad, kd, _, b', hb'⟩ := o.quotient (s := s) (v := v) (max 0 c) kl (a₀ ⊔ a) (by
    change k ≤ -(a₀ v ⊔ a v)
    rw [neg_sup]
    exact le_inf ka₀ ka)
  have eb : b'.OK b (𝟙 _) := by
    apply (((o.carry ..).comp hb').of_eq (o.comp_expand
      (ha₀.trip hd (le_max_left _ _) (le_sup_left.trans ad)) ka₀ kd l)).epi o.mirror
        (Entries.epi_at _)
    simpa
  have hb'' := (hb'.comp eb).of_eq (Category.comp_id _)
  exact ((o.carry ..).comp hb'').of_eq (o.comp_expand
    (ha.trip hd (le_max_right _ _) (le_sup_right.trans ad)) ka kd l)

def band (s v k l) : Seal F (X.band s v k l) :=
  (o.build s v k l).choose

lemma expand (s c a v k l) (ka : k ≤ -a v) :
    (o.high s c a).OK (o.band s v k l) (X.expand s c a v k l ka) :=
  (o.build s v k l).choose_spec c a ka

lemma scroll (st : s ≤ t) (v k l k' l') :
    (o.band s v k l).OK (o.band t v k' l') (X.scroll st v k l k' l') := by
  have := o.mirror.add
  obtain kl | kl := le_total l k
  · exact (Seal.zero ..).of_eq ((o.law.band_empty s v kl).eq_of_src _ _)
  by_cases g : r.Cost s t v k l k' l'
  swap
  · exact (Seal.zero ..).of_eq (o.outside st g).symm
  obtain ⟨a, _, ha, _, ka, e⟩ := o.ses (s := s) (v := v) 0 kl (Finsupp.single v (-k)) (by simp)
  have := e.epi
  obtain ⟨d, cut⟩ := (eventually_switch s t 0).exists
  have p : k' ≤ -((r.fee s t).pay a v) := by
    convert g.left using 1
    rw [ka, Wide.Fee.pay_apply, Wide.Toll.edge_neg]
  obtain ⟨b, _, hb, ab, kb, _⟩ := o.ses (s := t) d le_rfl _ p
  apply (o.expand s 0 a v k l ka.le).epi o.mirror (Entries.epi_at _)
  rw [o.law.expand_scroll ⟨st, cut, ha, hb, ab⟩ g ka.le kb.le]
  exact (o.carry ..).comp (o.expand ..)

def vertex : (i : Frame p) → Seal F (X.obj i)
| .eye i => o.eye i
| .high s c a => o.high s c a
| .band s v k l => o.band s v k l

lemma allowed {i j} (f : i ⟶ j) : (o.vertex i).OK (o.vertex j) (X.map f) := by
  cases f with
  | eyeEdge f => exact o.move f
  | carry => exact o.carry ..
  | see => exact o.see ..
  | expand => exact o.expand ..
  | scroll => exact o.scroll ..

/-- For computing a column or testing a gauge: an epi expansion controls
the seal on the band. -/
lemma controls {c a} (ka : k ≤ -a v) [Epi (X.expand s c a v k l ka)]
    {Y} {y : Seal F Y} {f : X.band s v k l ⟶ Y}
    (h : (o.high s c a).OK y (X.expand s c a v k l ka ≫ f)) :
    (o.band s v k l).OK y f :=
  (o.expand ..).epi o.mirror (Entries.epi_at _) h

variable {Y : Raw p (Samples J C)} (p' : Cutout F Y r) (u : X ⟶ Y)

structure Paints : Prop where
  high (s c a) : (o.high s c a).OK (p'.high s c a) (u.app (.high s c a))
  eye (i) : (o.eye i).OK (p'.eye i) (u.app (.eye i))

variable {o p' u}
lemma Paints.all (h : o.Paints p' u) (i) :
    (o.vertex i).OK (p'.vertex i) (u.app i) := by
  cases i with
  | eye => exact h.eye _
  | high => exact h.high ..
  | band s v k l =>
    obtain kl | kl := le_total l k
    · have := o.mirror.add
      exact (Seal.zero ..).of_eq ((o.law.band_empty s v kl).eq_of_src _ _)
    obtain ⟨a, b, _, _, ka, e⟩ := o.ses (s := s) (v := v) 0 kl (Finsupp.single v (-k)) (by simp)
    have := e.epi
    exact o.controls (c := 0) ka.le (((h.high ..).comp (p'.expand ..)).of_eq (u.nat_expand ..).symm)

end Cutout

variable {M : Type}

structure Outline (F : L ⥤ Samples J C) (X : Inks p M (Samples J C)) (r : Rate p) where
  rule : InkRule X r
  pigment (c) : Cutout F (X.pigment c) r
  paper : Seal F X.paper
  inMark (m) : (pigment .main).Paints (pigment (.extension m)) (rule.inject m)
  outMark (m) : (pigment (.extension m)).Paints (pigment .unit) (rule.project m)
  up (x d a) : paper.OK ((pigment .unit).high ..) (X.up x d a)
  stroke (m x v l) : paper.OK ((pigment (.extension m)).band ..) (X.stroke m x v l)

namespace Outline

variable {X : Inks p M (Samples J C)} (o : Outline F X r)

def vertex : (i : Ink p M) → Seal F (X.obj i)
| .base => o.paper
| .hue c i => (o.pigment c).vertex i

lemma allowed {i j} (f : i ⟶ j) : (o.vertex i).OK (o.vertex j) (X.map f) := by
  cases f with
  | pigment c f => exact (o.pigment c).allowed f
  | inMark m i => exact (o.inMark m).all i
  | outMark m i => exact (o.outMark m).all i
  | up => exact o.up ..
  | stroke => exact o.stroke ..

end Outline

/-! ### Using outlines -/

variable {Q : Type} [Quiver.{0} Q]

/-- See diagrams in C through representatives. -/
abbrev report (X : J → View Q C) : View Q (Samples J C) where
  obj i j := (P2.reps C).obj ((X j).obj i)
  map f j := (P2.reps C).map ((X j).map f)

lemma report_rep (X : J → View Q C) (i) : Rep ((report X).obj i) :=
  fun _ => ⟨_, ⟨Iso.refl _⟩⟩

variable {G : L ⥤ (J → C)}

omit [Preadditive L] [HasFiniteBiproducts L] in
theorem lifts_report (X : J → View Q C)
    (v : ∀ i, Seal (G ⋙ reflect J C) ((report X).obj i))
    (h : ∀ ⦃i j⦄ (f : i ⟶ j), (v i).OK (v j) ((report X).map f)) :
    ∃ Z : View Q L, ∀ j, Nonempty (Z.post (G ⋙ Pi.eval _ j) ≅ X j) := by
  let Z : View Q L := ⟨fun i => (v i).over, fun f => (h f).map⟩
  refine ⟨Z, fun j => ?_⟩
  let e (i) : (G.obj (Z.obj i) j) ≅ (X j).obj i :=
    (P2.reps C).preimageIso ((Pi.eval _ j).mapIso (v i).iso)
  let u : Z.post (G ⋙ Pi.eval _ j) ⟶ X j :=
    ⟨fun i => (e i).hom, by
      intro a b f
      apply (P2.reps C).map_injective
      simp only [Functor.map_comp, e, Functor.preimageIso_hom]
      erw [Functor.map_preimage, Functor.map_preimage]
      exact congr_fun (h f).comm j⟩
  have : IsIso u := View.isIso _ fun i => inferInstanceAs (IsIso (e i).hom)
  exact ⟨asIso u⟩

theorem Outline.lifts {X : J → Inks p M C} (o : Outline (G ⋙ reflect J C) (report X) r) :
    ∃ Z : Inks p M L, ∀ j, Nonempty (Z.post (G ⋙ Pi.eval _ j) ≅ X j) :=
  lifts_report _ o.vertex (fun _ _ f => o.allowed f)

private lemma tests_eval (J : Type) (A : Type*) [Category* A] [Abelian A] :
    SharedCat.Tests (fun _ => True) (Pi.eval (fun _ : J => A)) where
  zero := trivial
  biprod _ _ := trivial
  iso _ _ := trivial
  map_zero_reflect _ _ _ h := funext h
  lift_reflect S _ _ _ h := by
    refine ⟨?_, trivial⟩
    rw [S.exact_iff_kernel_ι_comp_cokernel_π_zero]
    funext i
    exact (h i).comp_eq_zero (a := kernel.ι S.g i)
      (congr_fun (kernel.condition S.g) i) (b := cokernel.π S.f i)
      (congr_fun (cokernel.condition S.f) i)
  kernel_epi _ _ _ := trivial
  cokernel_mono _ _ _ := trivial

variable [HasFiniteBiproducts C]

lemma ready_report {s : Set ℝ} {X : J → Inks p M C}
    (h : ∀ j, Canvas.Ready ((X j).post (Env.free C)) r s) :
    Canvas.Ready (report X) r s :=
  .reflect (tests_eval ..) (fun _ => trivial) fun j =>
    (h j).wash (.free (P2.reps C))

end BSD.P4.Motion

end
end

/-!
## High roofs

Upgrade a roof skeleton to a mobile frame. The only lower inputs sought
are:
* the Step reading from high at arbitrarily high cutoff and pole, **with
  seal allowed to depend on presentation**;
* the Cell reading from a single presentation (per small plate and thick
  star over it), likewise.

The rest is automatic. Descend from roofs using epicity.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits Filter
open Rect SharedCat
open scoped Entries ZeroObject

variable {p : Cfg} {r : Rate p}
variable {J : Type} {C : Type*} [Category* C] [Preadditive C]
  {L : Type*} [Category* L] [Preadditive L] [HasFiniteBiproducts L]
  {F : L ⥤ Samples J C}

structure Roof (F : L ⥤ Samples J C) (X : Raw p (Samples J C)) (r : Rate p) where
  mirror : Mirror F
  law : FrameLaw X r
  rep (i) : Rep (X.obj i)
  outside {s t} (st : s ≤ t) {v k l k' l'} (h : ¬r.Cost s t v k l k' l') :
    X.scroll st v k l k' l' = 0
  high (s c a) : Seal F (X.high s c a)
  carry {s t} (h : s ≤ t) (c a d b) :
    (high s c a).OK (high t d b) (X.carry h c a d b)
  seedStep (s) (I : Slab) (h : I.lo < I.hi) : ∀ᶠ c in atTop, ∀ᶠ a in atTop,
    ∃ y, (high s c a).OK y (X.see s c a I)
  seedCell {A : Plate} (live : A.Live) (small : A.Small 1)
    {s : p.Plays} (z : Rect.Thick p.height s A) :
    ∃ a, r.High s (A.slab s.val.root).hi a ∧
      ∃ y, (high s (A.slab s.val.root).hi a).OK y
        (X.see s _ a (A.slab s.val.root) ≫ X.sight.showCell z)

namespace Seal

variable {S T : Samples J C}

def blank (g : Mirror F) (h : IsZero S) : Seal F S := by
  letI := g.add
  exact ⟨0, (F.map_isZero (isZero_zero _)).iso h⟩

omit [HasFiniteBiproducts L] in
lemma haze (g : Mirror F) {x : Seal F S} {y : Seal F T}
    (hz : IsZero S ∨ IsZero T) (f : S ⟶ T) : x.OK y f := by
  let := g.add
  exact (zero x y).of_eq (hz.elim (fun h => h.eq_of_src ..) (fun h => h.eq_of_tgt ..))

lemma bisect {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {F : L ⥤ D} (g : Motion.Scene F) {S A B : D} {f : S ⟶ A} {h : S ⟶ B}
    (d : Bisect f h)
    (x : Seal F A) (y : Seal F B) :
    (∃ z, OK z x f ∧ OK z y h) ∧
      (∀ (z : Seal F S), z.OK x f → z.OK y h →
       ∀ {T} (t : Seal F T) (k : T ⟶ S), t.OK x (k ≫ f) → t.OK y (k ≫ h) → t.OK z k) := by
  have := g.add
  let w : WalkingPair → D := WalkingPair.rec (motive := fun _ => D) A B
  let p : ∀ i, S ⟶ w i := WalkingPair.rec (motive := fun i => S ⟶ w i) f h
  let a : ∀ i, Seal F (w i) := WalkingPair.rec (motive := fun i => Seal F (w i)) x y
  obtain ⟨l, hf, hh⟩ := d.pair (biproduct.π w .left) (biproduct.π w .right)
  have E (i) : l ≫ p i = biproduct.π w i := by cases i; exact hf; exact hh
  have : IsIso (biproduct.lift p) := by
    refine ⟨l, d.joint ?_ ?_, biproduct.hom_ext _ _ (fun i => ?_)⟩
    · rw [Category.assoc, hf, biproduct.lift_π, Category.id_comp]
    · rw [Category.assoc, hh, biproduct.lift_π, Category.id_comp]
    · rw [Category.assoc, biproduct.lift_π, E, Category.id_comp]
  constructor
  · let q := via_inv (bouquet a) (asIso (biproduct.lift p)).symm
    exact ⟨_, (q.comp (bouquet_proj a .left)).of_eq (biproduct.lift_π p .left),
      (q.comp (bouquet_proj a .right)).of_eq (biproduct.lift_π p .right)⟩
  · intro z zf zh T t k kf kh
    have hz : z.OK (bouquet a) (biproduct.lift p) := by
      apply bouquet_lift; intro i; rw [biproduct.lift_π]
      cases i; exact zf; exact zh
    apply hz.cancel_post g (by infer_instance)
    apply bouquet_lift; intro i; rw [Category.assoc, biproduct.lift_π]
    cases i; exact kf; exact kh

omit [HasFiniteBiproducts L] in
lemma OK.share (g : Mirror F) {f : S ⟶ T} {x : Seal F S} {y z : Seal F T}
    (h : x.OK y f) (hf : Epi f) (k : x.OK z f) : y.OK z (𝟙 _) :=
  h.epi g (Entries.epi_at _) (k.of_eq (Category.comp_id _).symm)

omit [Preadditive L] [HasFiniteBiproducts L] in
lemma OK.change {f : S ⟶ T} {x : Seal F S} {y z : Seal F T}
    (h : x.OK y f) (k : y.OK z (𝟙 _)) : x.OK z f :=
  (h.comp k).of_eq (Category.comp_id _)

omit [HasFiniteBiproducts L] in
lemma OK.flip (g : Mirror F) {y z : Seal F T}
    (h : y.OK z (𝟙 _)) : z.OK y (𝟙 _) :=
  OK.inv g.toScene (e := Iso.refl _) h

end Seal

namespace Roof

variable {X : Raw p (Samples J C)} (g : Roof F X r) {s t : p.Plays}

include g
omit [HasFiniteBiproducts L] in
lemma epi_see (I : Slab) {a} (ha : r.High s I.hi a) :
    Epi (X.see s I.hi a I) := by
  rcases le_total I.hi I.lo with h | h
  · exact (g.law.step_empty _ _ h).epi _
  exact (g.law.see_ses h ha).epi

lemma build (s : p.Plays) (I : Slab) :
    ∃ x, ∀ c a, (g.high s c a).OK x (X.see s c a I) := by
  rcases le_or_gt I.hi I.lo with hi | hi
  · have z := g.law.step_empty s I hi
    exact ⟨.blank g.mirror z, fun _ _ => Seal.haze g.mirror (.inr z) _⟩
  obtain ⟨b, hb⟩ := (r.eventually_high s I.hi).exists
  have both (c a) (ha : r.High s c a) :
      ∃ x, (g.high s I.hi b).OK x (X.see s _ _ I) ∧
        (g.high s c a).OK x (X.see s c a I) := by
    obtain ⟨d, hd, e, w⟩ := ((g.seedStep s I hi).and ((r.eventually_trip le_rfl hb).and
      (r.eventually_trip le_rfl ha))).exists
    obtain ⟨p, ⟨x, hx⟩, l, m⟩ := (hd.and (e.and w)).exists
    exact ⟨x, ((g.carry ..).comp hx).of_eq (g.law.carry_see l I),
      ((g.carry ..).comp hx).of_eq (g.law.carry_see m I)⟩
  obtain ⟨x, hx, _⟩ := both _ _ hb
  refine ⟨x, fun c a => ?_⟩
  by_cases ha : r.High s c a
  · obtain ⟨y, hy, h⟩ := both c a ha
    exact h.change (hy.share g.mirror (g.epi_see _ hb) hx)
  exact Seal.haze g.mirror (.inl (g.law.high_out ha)) _

def step (s I) : Seal F (X.sight.step s I) := (g.build s I).choose

lemma see (s c a I) : (g.high s c a).OK (g.step s I) (X.see s c a I) :=
  (g.build s I).choose_spec c a

lemma from_step {I : Slab} {Z} {x : Seal F Z} {f : X.sight.step s I ⟶ Z}
    {a} (ha : r.High s I.hi a)
    (h : (g.high s I.hi a).OK x (X.see _ _ _ _ ≫ f)) :
    (g.step s I).OK x f := by
  have := g.epi_see _ ha
  exact (g.see ..).epi g.mirror (Entries.epi_at _) h

lemma turn {I K} (p : Pass s t I K) :
    (g.step s I).OK (g.step t K) (X.sight.turn p) := by
  obtain ⟨a, ha⟩ := (r.eventually_high s I.hi).exists
  obtain ⟨d, hd⟩ := (r.eventually_trip p.le ha).exists
  obtain ⟨b, q⟩ := hd.exists
  apply g.from_step ha
  rw [g.law.see_turn q p]
  exact (g.carry ..).comp (g.see ..)

variable {A B : Plate}

abbrev Lit (u : Rect.Thick p.height s A) (x : Seal F (X.sight.cell A)) :=
  (g.step s _).OK x (X.sight.showCell u)

lemma lit_exists (hA : A.Small 1) (u : Rect.Thick p.height s A) : ∃ x, g.Lit u x := by
  by_cases hz : A.Live
  · obtain ⟨_, ha, _, h⟩ := g.seedCell hz hA u
    exact ⟨_, g.from_step ha h⟩
  exact ⟨.blank g.mirror (g.law.cell_empty _ hz),
    Seal.haze g.mirror (.inr (g.law.cell_empty _ hz)) _⟩

lemma forward {v : Rect.Thick p.height t B} {y} (hy : g.Lit v y)
    (u : Rect.Thick p.height s A) (st : s ≤ t) (ab : A ≤ B) :
    (g.step s _).OK y (X.sight.showCell u ≫ X.sight.act ab) := by
  obtain ⟨a, ha⟩ := (r.eventually_high s (A.slab s.val.root).hi).exists
  obtain ⟨d, hd⟩ := (r.eventually_trip st ha).exists
  obtain ⟨b, q⟩ := hd.exists
  apply g.from_step ha
  rw [g.law.thick_act q ab u v]
  exact (g.carry ..).comp ((g.see ..).comp hy)

lemma pair {u : Rect.Thick p.height s A} {x} (hx : g.Lit u x)
    {v : Rect.Thick p.height t B} {y} (hy : g.Lit v y)
    (st : s ≤ t) (ab : A ≤ B) :
    x.OK y (X.sight.act ab) := by
  have := g.law.epi_showCell u
  exact Seal.OK.epi g.mirror hx (Entries.epi_at _) (g.forward hy u st ab)

lemma same {u : Rect.Thick p.height s A} {x} (hx : g.Lit u x)
    {v : Rect.Thick p.height t A} {y} (hy : g.Lit v y)
    (st : s ≤ t) :
    x.OK y (𝟙 _) :=
  (g.pair hx hy st le_rfl).of_eq (g.law.act_id _)

def Gem (x : Seal F (X.sight.cell A)) : Prop :=
  A.Small 1 ∧ ∃ s : p.Plays, ∃ u : Rect.Thick p.height s A, g.Lit u x

lemma gem (hA : A.Small 1) : ∃ x : Seal F (X.sight.cell A), g.Gem x := by
  obtain ⟨s, u⟩ := hA.exists_thick p
  exact ⟨_, hA, s, u, (g.lit_exists hA u).choose_spec⟩

lemma small_pair (ab : A ≤ B) {x : Seal F (X.sight.cell A)}
    {y : Seal F (X.sight.cell B)} (hx : g.Gem x) (hy : g.Gem y) :
    x.OK y (X.sight.act ab) := by
  by_cases live : B.Live
  swap
  · exact Seal.haze g.mirror (.inr (g.law.cell_empty B live)) _
  obtain ⟨i, s, a, hx⟩ := hx
  obtain ⟨j, t, b, hy⟩ := hy
  obtain ⟨_, _, _, u, v, w, su, tv, wu, wv⟩ := Rect.Thick.bridge a b ab live i j
  obtain ⟨_, hu⟩ := g.lit_exists i u
  obtain ⟨_, hv⟩ := g.lit_exists j v
  obtain ⟨_, hw⟩ := g.lit_exists i w
  have xw := (g.same hx hu su).change ((g.same hw hu wu).flip g.mirror)
  have wy := (g.pair hw hv wv ab).change ((g.same hy hv tv).flip g.mirror)
  exact (xw.comp wy).of_eq (Category.id_comp _)

lemma small_lit {x} (hx : g.Gem x) (u : Rect.Thick p.height s A) :
    g.Lit u x := by
  obtain ⟨_, hy⟩ := g.lit_exists hx.1 u
  exact Seal.OK.change hy
    ((g.small_pair le_rfl ⟨hx.1, s, u, hy⟩ hx).of_eq (g.law.act_id _))

attribute [local instance] Abelian.hasFiniteBiproducts

structure Jewel (x : Seal F (X.sight.cell A)) : Prop where
  fan {B : Plate} (ab : A ≤ B) {y : Seal F (X.sight.cell B)} (hy : g.Gem y) :
    x.OK y (X.sight.act ab)
  detect {Z : Samples J C} {z : Seal F Z} {f : Z ⟶ X.sight.cell A}
    (h : ∀ {B} (ab : A ≤ B), A.face = B.face → ∀ {y}, g.Gem y →
      z.OK y (f ≫ X.sight.act ab)) :
    z.OK x f

lemma jewels (A) : ∃ x : Seal F (X.sight.cell A), g.Jewel x := by
  induction Plate.Tiled.small A one_pos with
  | dead hz =>
    have z := g.law.cell_empty _ hz
    exact ⟨.blank g.mirror z,
      fun _ _ _ => Seal.haze g.mirror (.inl z) _,
      fun _ => Seal.haze g.mirror (.inr z) _⟩
  | leaf i =>
    obtain ⟨x, hx⟩ := g.gem i
    exact ⟨x, fun ab => g.small_pair ab hx,
      fun h => (h le_rfl rfl hx).of_eq (by rw [g.law.act_id, Category.comp_id])⟩
  | @cut A i hi c _ _ l r =>
    obtain ⟨l, hl⟩ := l
    obtain ⟨r, hr⟩ := r
    obtain ⟨⟨x, xl, xr⟩, k⟩ := Seal.bisect g.mirror.toScene (g.law.cell_split A i hi c) l r
    refine ⟨x, ?_, ?_⟩
    · intro B ab y hy
      obtain ⟨_, hyL⟩ := g.gem (hy.1.mono (B.le_left i c) rfl)
      obtain ⟨_, hyR⟩ := g.gem (hy.1.mono (B.le_right i c) rfl)
      apply (Seal.bisect g.mirror.toScene (g.law.cell_split B i (ab.1 hi) c) _ _).2 _
        (g.small_pair _ hy hyL) (g.small_pair _ hy hyR)
      · exact (xl.comp (hl.fan (Plate.left_le_left ab hi c) hyL)).of_eq
          ((g.law.act_act ..).trans (g.law.act_act ..).symm)
      · exact (xr.comp (hr.fan (Plate.right_le_right ab hi c) hyR)).of_eq
          ((g.law.act_act ..).trans (g.law.act_act ..).symm)
    · intro Z z f h
      apply k _ xl xr
      · apply hl.detect; intro B ab e y hy
        rw [Category.assoc, g.law.act_act]
        exact h _ e hy
      · apply hr.detect; intro B ab e y hy
        rw [Category.assoc, g.law.act_act]
        exact h _ e hy

def cell (A) := (g.jewels A).choose

lemma jewel (A) : g.Jewel (g.cell A) := (g.jewels A).choose_spec

lemma act (ab : A ≤ B) :
    (g.cell A).OK (g.cell B) (X.sight.act ab) := by
  apply (g.jewel B).detect
  intro D bd _ y hy
  rw [g.law.act_act]
  exact (g.jewel A).fan _ hy

lemma detect {Z} {z : Seal F Z} {f : Z ⟶ X.sight.cell A}
    (h : ∀ {B} (ab : A ≤ B), B.Small 1 →
      z.OK (g.cell B) (f ≫ X.sight.act ab)) :
    z.OK (g.cell A) f :=
  (g.jewel A).detect fun ab _ _ hy =>
    (h ab hy.1).change (((g.jewel _).fan le_rfl hy).of_eq (g.law.act_id _))

lemma showCell (u : Rect.Thick p.height s A) :
    (g.step s _).OK (g.cell A) (X.sight.showCell u) := by
  apply (g.jewel A).detect
  intro B ab e y hy
  exact g.forward (g.small_lit hy (u.mono ab e)) u le_rfl ab

lemma step_small {s : p.Plays} {I : Slab} {d : ℝ} (pos : 0 < d)
    {Z} {z : Seal F Z} {f : Z ⟶ X.sight.step s I}
    (h : ∀ K (k : I ≤ K), K.hi - K.lo ≤ d →
      z.OK (g.step s K) (f ≫ X.sight.proj s k)) :
    z.OK (g.step s I) f := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((I.hi - I.lo) / d)
  rw [div_lt_iff₀ pos] at hn
  -- Cf. SightLaw.step_joint_small
  induction n generalizing I with
  | zero =>
    exact Seal.haze g.mirror (.inr (g.law.step_empty s I (by push_cast at hn; linarith))) _
  | succ n ih =>
    let c := I.lo + d
    apply (Seal.bisect g.mirror.toScene (g.law.step_split s I c) _ _).2 _
      (g.turn _) (g.turn _)
    · exact h _ _ (sub_le_iff_le_add'.mpr (min_le_right ..))
    apply ih
    · intro K k; rw [Category.assoc, g.law.proj_proj]; apply h
    · rw [Slab.right_lo, Slab.right_hi]
      push_cast at hn
      dsimp [c]; linarith [le_max_right I.lo (I.lo + d)]

lemma from_cell (u : Rect.Thick p.height s A)
    {Z} {z : Seal F Z} {f : X.sight.cell A ⟶ Z}
    (h : (g.step s _).OK z (X.sight.showCell u ≫ f)) :
    (g.cell A).OK z f := by
  have := g.law.epi_showCell u
  exact (g.showCell u).epi g.mirror (Entries.epi_at _) h

lemma skim (u : Gen s A) :
    (g.cell A).OK (g.step s _) (X.sight.skim u) := by
  obtain ⟨δ, pos, cov⟩ := gentle s
  apply g.step_small pos
  intro I k small
  obtain ⟨B, t, v, rfl, f, e⟩ := cov I small (u.thin.mono k.1)
  have seed : (g.cell B).OK (g.step s _) (X.sight.skim v) := by
    apply g.from_cell f
    rw [g.law.showCell_skim e]
    exact g.turn _
  obtain ⟨D, w, a, b, _⟩ := u.common v k
  apply (g.act a).cancel_pre g.mirror.toScene
    ⟨⟨_, g.law.inset_act a (w.face.symm.trans u.face)⟩⟩
  rw [← Category.assoc, ← g.law.skim_turn le_rfl a w u, Category.assoc]
  erw [g.law.turn_turn _ _ (w.pass v le_rfl b), g.law.skim_turn le_rfl b w v]
  exact (g.act b).comp seed

def cutout : Cutout F X r where
  mirror := g.mirror
  law := g.law
  rep := g.rep
  outside := g.outside
  high := g.high
  eye
    | .step s i => g.step s i
    | .cell A => g.cell A
  carry := g.carry
  see := g.see
  move
    | .turn a => g.turn a
    | .act a => g.act a
    | .skim a => g.skim a
    | .showCell a => g.showCell a

lemma paints {Y} (k : Roof F Y r)
    (u : X ⟶ Y)
    (high : ∀ s c a, (g.high s c a).OK (k.high s c a) (u.app (.high s c a))) :
    g.cutout.Paints k.cutout u := by
  have step (s I) : (g.step s I).OK (k.step s I) (u.app (.eye (.step s I))) := by
    obtain ⟨_, ha⟩ := (r.eventually_high s I.hi).exists
    exact g.from_step ha (((high ..).comp (k.see ..)).of_eq
      (u.naturality (.see s I.hi _ I)).symm)
  refine ⟨high, ?_⟩
  intro i
  cases i; swap
  · exact step _ _
  rename_i A
  change (g.cell A).OK (k.cell A) _
  apply k.detect
  intro B ab sm
  obtain ⟨s, z⟩ := sm.exists_thick p
  have b := g.from_cell z (((step s _).comp (k.showCell z)).of_eq
    (u.naturality (.eyeEdge (.showCell z))).symm)
  exact ((g.act ab).comp b).of_eq (u.naturality (.eyeEdge (.act ab)))

end Roof
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
