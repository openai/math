module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Syntax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP

/-!
Geometric interpretation of completed contexts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Ar
open Common AlgebraicGeometry Hat

variable {k : Type} [Field k] {X B B' : QP k}
  {a : QP.trivial k ⟶ X} {z : B ⟶ X} {z' : B' ⟶ X}

/-- A reader with fixed first point, varying endpoint, and an object
representing their equality locus. -/
structure Env (a : QP.trivial k ⟶ X) (z : B ⟶ X) where
  reader : Reader B X
  start : reader.a = B.toTrivial ≫ a
  stop : reader.z = z
  foot : QP k
  i : foot ⟶ B
  pb : QP.PB i foot.toTrivial z a

namespace Env

variable (F : Env a z)

def tap (n : Ar) : F.foot ⟶ F.reader.read.obj n :=
  F.reader.fill n F.i (fun _ => F.foot.toTrivial ≫ a)

def value (n : Ar) : Addr n → (F.reader.read.obj n ⟶ X) :=
  val F.reader.a F.reader.z (F.reader.p n) (F.reader.q n)

lemma tap_p (n) : F.tap n ≫ F.reader.p n = F.i :=
  F.reader.fill_p ..

lemma tap_value (n) (j) : F.tap n ≫ F.value n j = F.foot.toTrivial ≫ a := by
  rcases j with (_|j) | _
  · unfold value val
    rw [← Category.assoc, tap_p, F.start]; rfl
  · exact F.reader.fill_q ..
  · unfold value val
    rw [← Category.assoc, tap_p, F.stop]
    exact QP.PB.comm F.pb

/-- Completed reading, interpreting the initial context too. -/
@[instance_reducible] def read : Hat ⥤ QP k :=
  extend F.reader.read F.foot F.tap (fun {n m} f => by
    apply F.reader.ext
    · rw [Category.assoc, F.reader.map_p, tap_p, tap_p]
    · intro j; rw [Category.assoc, F.reader.map_q]
      exact (F.tap_value _ _).trans (F.tap_value _ (.old (some j))).symm)

def param : ∀ p, F.read.obj p ⟶ B := Hat.rec F.i F.reader.p

def slot : ∀ p, A p → (F.read.obj p ⟶ X) :=
  Hat.rec (fun _ => F.foot.toTrivial ≫ a) F.value

lemma slot_first (p) :
    F.slot p (first p) = (F.read.obj p).toTrivial ≫ a := by
  cases p with
  | root => rfl
  | inc n =>
    change F.reader.p n ≫ F.reader.a = _
    rw [F.start]; rfl

lemma slot_tip (p) :
    F.slot p (tip p) = F.param p ≫ z := by
  cases p with
  | root => exact (QP.PB.comm F.pb).symm
  | inc n => exact congrArg (F.reader.p n ≫ ·) F.stop

lemma map_param {p q} (f : p ⟶ q) : F.read.map f ≫ F.param q = F.param p := by
  cases p <;> cases q
  · rfl
  · exact F.tap_p _
  · exact Empty.elim f
  · exact F.reader.map_p f

lemma map_slot {p q} (f : p ⟶ q) (j) :
    F.read.map f ≫ F.slot q j = F.slot p (Hat.sub f j) := by
  cases p <;> cases q
  · rfl
  · exact F.tap_value _ j
  · exact Empty.elim f
  · rcases j with (_|j) | _
    · exact F.reader.map_p_assoc f _
    · exact F.reader.map_q f j
    · exact F.reader.map_p_assoc f _

def product (n : Ar) :
    F.reader.read.obj n ⟶ B.prod (QP.pi (fun _ : Fin n.n => X)) :=
  QP.prodLift (F.reader.p n) (QP.piLift (F.reader.q n))

instance (n : Ar) : IsIso (F.product n) := by
  refine ⟨F.reader.fill n (QP.prodFst _ _) (fun i => QP.prodSnd _ _ ≫ QP.piπ _ i),
    F.reader.ext n ?_ ?_, QP.prod_ext ?_ (QP.pi_ext ?_)⟩
  · rw [Category.assoc, F.reader.fill_p]; rfl
  · intro i; rw [Category.assoc, F.reader.fill_q]; rfl
  · exact F.reader.fill_p ..
  · intro i; exact F.reader.fill_q ..

lemma smooth_param (n : Ar) : Smooth (F.param (inc n)).hom.scheme.left := by
  change Smooth (F.product n ≫ QP.prodFst _ _).hom.scheme.left
  simp
  infer_instance

variable {R : Type} [CommRing R] {f : k →+* R}

lemma ext (p) {x y : (F.read.obj p).space.pt f}
    (e : (F.param p).hom.app f x = (F.param p).hom.app f y)
    (h : ∀ j, (F.slot p j).hom.app f x = (F.slot p j).hom.app f y) :
    x = y := by
  cases p with
  | root => exact F.pb.ext e rfl
  | inc n =>
    exact ((Sch.isIso_iff_app (F.product n).hom).mp inferInstance f).injective
      (Prod.ext e (funext fun i => h (.old (some i))))

lemma hom_ext (p) {T : QP k} {x y : T ⟶ F.read.obj p}
    (e : x ≫ F.param p = y ≫ F.param p)
    (h : ∀ j, x ≫ F.slot p j = y ≫ F.slot p j) :
    x = y := by
  ext R _ f v
  exact F.ext _ congr(($(e)).hom.app f v) (fun j => congr(($(h j)).hom.app f v))

lemma fill (p) (b : B.space.pt f) (x : A p → X.space.pt f)
    (ha : x (first p) = a.hom.app f ())
    (hz : x (tip p) = z.hom.app f b) :
    ∃ y, (F.param p).hom.app f y = b ∧
      ∀ j, (F.slot p j).hom.app f y = x j := by
  cases p with
  | root =>
    obtain ⟨y,hy,-⟩ := F.pb.lift b () (hz.symm.trans ha)
    exact ⟨y, hy, fun _ => ha.symm⟩
  | inc n =>
    obtain ⟨y,hy⟩ := ((Sch.isIso_iff_app (F.product n).hom).mp inferInstance f).surjective
      (b, fun i => x (.old (some i)))
    have e : (F.param (inc n)).hom.app f y = b := congrArg Prod.fst hy
    refine ⟨y,e,?_⟩
    rintro ((_|j) | _)
    · exact congr(($(F.slot_first (inc n))).hom.app f y).trans ha.symm
    · exact congrFun (congrArg Prod.snd hy) j
    · change (F.slot _ (tip _)).hom.app _ _ = x (tip _)
      rw [slot_tip, QP.comp_hom, Sch.comp_app, e, hz]

/-! ### Extending in the last point -/

/-- Over the product with X by the former tip. -/
def border (p : Hat) : F.read.obj (freshen.obj p) ⟶ B.prod X :=
  QP.prodLift (F.param _) (F.slot _ (carry (tip p)))

lemma hom_fill (n : Ar) {T : QP k}
    (b : T ⟶ B) (x : A (inc n) → (T ⟶ X))
    (ha : x (first _) = T.toTrivial ≫ a)
    (hz : x (tip _) = b ≫ z) :
    ∃ y, y ≫ F.param (inc n) = b ∧ ∀ j, y ≫ F.slot (inc n) j = x j := by
  let y := F.reader.fill n b (fun i => x (.old (some i)))
  have e : y ≫ F.param (inc n) = b := F.reader.fill_p ..
  refine ⟨y, e, ?_⟩
  rintro ((_|j) | _)
  · exact (y ≫= F.slot_first (inc n)).trans ha.symm
  · exact F.reader.fill_q ..
  · change y ≫ F.slot (inc n) (tip _) = x (tip _)
    rw [slot_tip, ← Category.assoc, e, hz]

variable (G : Env a z') (c : B' ⟶ B)

lemma advance_exists (p : Hat) :
    ∃ y, y ≫ F.param (freshen.obj p) = G.param p ≫ c ∧
      ∀ j, y ≫ F.slot _ (carry j) = G.slot p j := by
  let b := G.param p ≫ c
  obtain ⟨y,e,h⟩ := F.hom_fill (raised.obj p) b
    (stitch (G.slot p) (b ≫ z))
    ((stitch_first ..).trans (G.slot_first p))
    (stitch_tip ..)
  exact ⟨y, e, fun j => (h (carry j)).trans (stitch_carry ..)⟩

def adv (p : Hat) := (F.advance_exists G c p).choose

lemma adv_param (p : Hat) : F.adv G c p ≫ F.param _ = G.param p ≫ c :=
  (F.advance_exists G c p).choose_spec.1

lemma adv_slot (p : Hat) (j) :
    F.adv G c p ≫ F.slot _ (carry j) = G.slot p j :=
  (F.advance_exists G c p).choose_spec.2 j

lemma ext_fresh (p : Hat) {T : QP k} {x y : T ⟶ F.read.obj (freshen.obj p)}
    (e : x ≫ F.param _ = y ≫ F.param _)
    (h : ∀ j, x ≫ F.slot _ (carry j) = y ≫ F.slot _ (carry j)) :
    x = y := by
  refine F.hom_ext _ e (fun i => ?_)
  rcases carry_cases i with rfl | ⟨j,rfl⟩
  · simp [slot_tip, ← Category.assoc, e]
  · exact h j

/-- Replacing the parameter space, thus feeding z' as the fresh-slot value. -/
def advance : G.read ⟶ freshen ⋙ F.read where
  app := F.adv G c
  naturality p q f := by
    change G.read.map _ ≫ F.adv G c q =
      F.adv G c p ≫ F.read.map (freshen.map f)
    apply F.ext_fresh
    · rw [Category.assoc, Category.assoc, adv_param, map_param,
        ← Category.assoc, map_param, adv_param]
    · intro j
      rw [Category.assoc, Category.assoc, adv_slot, map_slot, map_slot, sub_carry, adv_slot]

lemma advance_id (p) : F.adv F (𝟙 B) p = F.read.map (show p ⟶ _ from feed.app p) := by
  apply F.ext_fresh
  · rw [adv_param, map_param]; rfl
  · intro j; erw [adv_slot, map_slot, sub_feed]

lemma adv_border (p) :
    F.adv G c p ≫ F.border p = G.param p ≫ QP.prodLift c z' :=
  QP.prod_ext (F.adv_param ..) ((F.adv_slot ..).trans (G.slot_tip p))

lemma adv_slot_app (p) (j) (x : (G.read.obj p).space.pt f) :
    (F.slot _ (carry j)).hom.app f ((F.adv G c p).hom.app f x) =
      (G.slot p j).hom.app f x :=
  congr(($(F.adv_slot G c p j)).hom.app f x)

/-- `advance` is cartesian componentwise over the replaced fresh base. -/
lemma adv_pb (p : Hat) :
    QP.PB (F.adv G c p) (G.param p) (F.border p) (QP.prodLift c z') where
  w := congrArg QP.Hom.hom (F.adv_border G c p)
  ext h e := G.ext _ e (fun j => by rw [← F.adv_slot_app G c, ← F.adv_slot_app G c, h])
  lift {R} _ {f} y b e := by
    obtain ⟨x,hb,hx⟩ := G.fill p b
      (fun j => (F.slot _ (carry j)).hom.app f y)
      (by rw [carry_first, slot_first]; rfl)
      (congrArg Prod.snd e)
    have h₁ : (F.param _).hom.app f ((F.adv G c p).hom.app f x) =
        (F.param _).hom.app f y :=
      congr(($(F.adv_param G c p)).hom.app f x).trans
        ((congrArg (c.hom.app f) hb).trans (congrArg Prod.fst e.symm))
    refine ⟨x, F.ext _ h₁ (fun j => ?_), hb⟩
    rcases carry_cases j with rfl | ⟨t, rfl⟩
    · rw [slot_tip]; exact congrArg (z.hom.app f) h₁
    · exact (F.adv_slot_app ..).trans (hx t)

lemma advance_pb (p : Hat) :
    QP.PB ((F.advance G c).app p) (G.param p) (F.border p) (QP.prodLift c z') :=
  F.adv_pb ..

lemma feed_pb (p : Hat) :
    QP.PB (F.read.map (show p ⟶ _ from feed.app p)) (F.param p) (F.border p)
      (QP.prodLift (𝟙 B) z) := by
  rw [← advance_id]
  exact F.adv_pb ..

end Env

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
