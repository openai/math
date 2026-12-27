module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Canopy


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

variable {M N O : Primary} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}

namespace Shed

local notation "π" => (Place.two : Place ℚ)

section
variable (D : Shed C)

/-- Movement square. -/
lemma shift (D D' : Shed C) (f : M.obj ⟶ N.obj)
    (p : ∀ A, Link C (D.x A) (D'.x A)) :
    res C (D.x M) (D'.x M) ≫ D'.op f = D.op f ≫ res C (D.x N) (D'.x N) :=
  (p M).naturality (p N) (primary_has D.valid f D.c)
    (primary_has D'.valid f D'.c) (HEq.refl _)

abbrev mirror : Shed C := ⟨_, D.valid.mirror π, D.c⟩

lemma mirror_link (M) : Link C (D.mirror.x M) (D.x M) :=
  (D.v M).mirror_link π

lemma mirror_eq (M) :
    ((res C (D.mirror.x M) (D.x M)).localMap π).StrictEq :=
  (D.v M).mirror_eq π

lemma mirror_same (f : M.obj ⟶ N.obj) :
    Band.Hom.Same ((D.op f).localMap π) ((D.mirror.op f).localMap π) := by
  apply Band.Hom.Same.symm
  apply (D.mirror_eq M).square (D.mirror_eq N)
  rw [← Hom.localMap_comp, ← Hom.localMap_comp, shift _ _ _ D.mirror_link]

abbrev chartB (M) k l := ((D.w M).band π).B k l

lemma band_eq (M k l) : D.chartB M k l = D.mirror.chartB M k l :=
  ((D.mirror_eq M).B k l).symm

def mirrorRetraction (D : Shed C) (h : Coeff.Designated f g) (k l) :
    SplitMono (D.band f π k l) where
  retraction := eqToHom (D.band_eq N k l) ≫ (bandSplit (D.mirror.flat h) π k l).r ≫
    eqToHom (D.band_eq M k l).symm
  id := by
    have e : D.band f π k l ≫ eqToHom (D.band_eq N k l) =
        eqToHom (D.band_eq M k l) ≫ D.mirror.band f π k l :=
      (D.mirror_same f).app_comm _ _ _ _
    rw [reassoc_of% e, (bandSplit (D.mirror.flat h) π k l).i_r_assoc]
    simp

def retract (D : Shed C) (h : Coeff.Designated f g) {a} (m : (D.w M).High a)
    (n : (D.w N).High a) : SplitMono (D.E f m n) :=
  let b := lowerTo (D.w M).floor a π
  let e := (D.frame M).detect (lowerTo_deg ..) m (lowerTo_bump _ _ π)
  let r := D.mirrorRetraction h (-a π) (-b π)
  ⟨(D.w N).read π _ n le_rfl ≫ r.retraction ≫ e.retraction, by
    have z : (D.w M).read π _ m le_rfl ≫ D.band f π (-a π) (-b π) =
        D.E f m n ≫ (D.w N).read π _ n le_rfl :=
      (D.op f).read_app m n ((D.fits f).refl _) π (((D.fits f) π).refl (-b π))
    rw [← Category.assoc, ← z, Category.assoc, r.id_assoc, e.id]⟩

end

section
variable {D : I → Shed C} (h : Coeff.Designated f g)

private lemma transport
    {x y x' y' : I → Log.Raw C.R.A} {r : ∀ i, x' i ⟶ y' i} {s}
    (ex : ∀ i, x i = x' i) (ey : ∀ i, y i = y' i)
    (hr : Cheap C u s r) :
    Cheap C u s (fun i => eqToHom (ex i) ≫ r i ≫ eqToHom (ey i).symm) := by
  obtain rfl := funext ex
  obtain rfl := funext ey
  simpa

namespace Easy
variable (hd : Easy u D)
include hd

lemma mirror : Easy u (fun i => (D i).mirror) :=
  ⟨hd.ctrl.mirror _,hd.c⟩

lemma mirrorRetraction {k l} (mk : Moderate u k) (ml : Moderate u l) :
    Cheap C u (fun i => (D i).axes)
      (fun i => ((D i).mirrorRetraction h (k i) (l i)).retraction) := by
  have j := hd.mirror.flat h (fun _ => leaves_mirror ..)
  refine transport (fun i => (D i).band_eq N _ _) (fun i => (D i).band_eq M _ _) (Cheap.widen
    ⟨fun i => ((flat_localized h).band π (k i) (l i)).r,
      (hd.mirror.band j (v := fun _ => π) (.const ..) mk ml).r⟩
      (fun i => live_mirror (D i).X π _))

lemma retract {a} (ha : SmallPole Place.sizeR u a)
    (m : ∀ i, ((D i).w M).High (a i))
    (n : ∀ i, ((D i).w N).High (a i)) :
    Cheap C u (fun i => (D i).axes)
      (fun i => ((D i).retract h (m i) (n i)).retraction) := by
  let v : I → Place ℚ := fun _ => π
  have mv : Moderate u (fun i => (v i).sizeR) := .const u (π).sizeR
  have b := ha.lowerTo (hd.frame M).obj.here.floor mv
  have k := (ha.eval v).neg
  have l := (b.eval v).neg
  refine Cheap.comp ?_ ((hd.mirrorRetraction h k l).comp ?_)
  · exact ⟨fun i => ((D i).frame_over N).obj.read _ _ _ _,
      (hd.frame N).obj.here.read mv ha k l _ _⟩
  exact ⟨fun i => ((D i).frame_over M).detect _ _ _,
    (hd.frame M).here.detect mv b ha _ _ _⟩
end Easy
end

section
variable (D : Shed C) (v : Place ℚ)

/-- Display uniformity in the coefficient definitionally. -/
abbrev leg (M : Primary) : Leg C (D.x M) :=
  { Leg.raiseAt (D.v M) v with v := v, b := D.X.raised, q := D.X.raiseFee v }

abbrev rect : Shed C :=
  ⟨(D.X.raise v).rectangle, (Leg.raiseAt D.valid v).hr,D.c⟩

variable {a : Pole (Place ℚ)}

abbrev Paid (M : Primary) (a : Pole (Place ℚ)) :=
  (D.leg v M).cost ≤ deg ((D.leg v M).lower a)

variable (n : D.Paid v N a) (o : D.Paid v O a)

abbrev here (n : D.Paid v N a) : ((D.rect v).w N).High ((D.leg v N).lower a) :=
  (D.leg v N).rect_le.trans n

abbrev top (n : D.Paid v N a) : (D.w N).High a :=
  (D.leg v N).high n

attribute [local instance_reducible] Ribbon.width

lemma commute (g : N.obj ⟶ O.obj) :
    (D.leg v N).drop n ≫ D.E g (D.top v n) (D.top v o) =
      (D.rect v).E g (D.here v n) (D.here v o) ≫ (D.leg v O).drop o := by
  rw [Leg.drop, Leg.drop, E, E, Hom.onE_onE, Hom.onE_onE]
  exact Hom.congr_onE (shift (D.rect v) D g (fun A => (D.leg v A).link)) _ _ _

variable (h : Coeff.Designated f g)

abbrev triple (m : D.Paid v M a) (n : D.Paid v N a) (o : D.Paid v O a) :
    (D.rect v).Admits M N O ((D.leg v O).lower a) :=
  ⟨D.here v m, D.here v n, D.here v o⟩

/-- Lift through the coefficient surjection on a rectangle. -/
def ramp (D : Shed C) (v : Place ℚ) (h : Coeff.Designated f g) {a}
    (m : D.Paid v M a) (n : D.Paid v N a) (o : D.Paid v O a) :
    ((D.leg v O).R.wide C).E ((D.leg v O).lower a) ⟶ (D.w N).E a :=
  ((D.rect v).patio h (D.triple v m n o)).s ≫ (D.leg v N).drop n

lemma ramp_op (m : D.Paid v M a) :
    D.ramp v h m n o ≫ D.E g (D.top v n) (D.top v o) = (D.leg v O).drop o := by
  rw [ramp, Category.assoc, commute,
    ((D.rect v).patio h (D.triple v m n o)).s_p_assoc]

abbrev twin (M : Primary) : Twin C (D.x M) :=
  ⟨D.leg π M,D.leg (.infinite ()) M,(Twin.standard (D.v M)).apart⟩

structure Above (M N O : Primary) (a : Pole (Place ℚ)) : Prop where
  m : (D.twin M).roof ≤ deg a
  n : (D.twin N).roof ≤ deg a
  o : (D.twin O).roof ≤ deg a

abbrev high (k : D.Above M N O a) : D.Admits M N O a :=
  ⟨(D.twin M).full k.m,(D.twin N).full k.n,(D.twin O).full k.o⟩

def section_ (D : Shed C) (h : Coeff.Designated f g) {a} (k : D.Above M N O a) :
    SplitEpi (D.E g (D.high k).n (D.high k).o) where
  section_ :=
    (D.twin O).leftLift k.o ≫ D.ramp π h
      ((D.twin M).left k.m) ((D.twin N).left k.n) ((D.twin O).left k.o) +
    (D.twin O).rightLift k.o ≫ D.ramp (.infinite ()) h
      ((D.twin M).right k.m) ((D.twin N).right k.n) ((D.twin O).right k.o)
  id := by
    rw [Preadditive.add_comp, Category.assoc, ramp_op, Category.assoc, ramp_op]
    exact (D.twin O).total k.o
end

namespace Easy
variable {D : I → Shed C} (hd : Easy u D) (v : Place ℚ)
include hd

lemma twin (M : Primary) : Twin.Basic u (fun i => (D i).twin M) :=
  (hd.x M).twin

lemma leg (M : Primary) : Leg.Basic u (fun i => (D i).leg v M) :=
  (hd.x M).toGeo.raiseAt (hd.x M).leaves_card.expLin (hd.x M).valid (.const ..)

lemma rect : Easy u (fun i => (D i).rect v) :=
  ⟨(hd.ctrl.toGeo.raiseAt hd.ctrl.leaves_card.expLin hd.ctrl.valid
    (v := fun _ => v) (.const ..)).R hd.ctrl,hd.c⟩

variable (h : Coeff.Designated f g) {a : I → Pole (Place ℚ)}
    (ha : SmallPole Place.sizeR u a)
include ha

lemma ramp (m : ∀ i, (D i).Paid v M (a i)) (n : ∀ i, (D i).Paid v N (a i))
    (o : ∀ i, (D i).Paid v O (a i)) :
    Cheap C u (fun i => (D i).axes) (fun i => (D i).ramp v h (m i) (n i) (o i)) := by
  have t := (hd.rect v).patio h (fun _ => by ext; simp) ((hd.leg v O).lower ha)
    (fun i => (D i).triple v (m i) (n i) (o i))
  refine Cheap.comp (Cheap.widen ⟨fun i => (patio_over h ((D i).triple v (m i) (n i) (o i))).s, t.s⟩
    (fun i => ((D i).leg v N).ar))
    ((hd.leg v N).drop (hd.x N) ha n)

lemma section_ (k : ∀ i, (D i).Above M N O (a i)) :
    Cheap C u (fun i => (D i).axes) (fun i => ((D i).section_ h (k i)).section_) :=
  (((hd.twin O).leftLift (hd.x O) ha (fun i => (k i).o)).comp (hd.ramp π h ha _ _ _)).add
    (((hd.twin O).rightLift (hd.x O) ha (fun i => (k i).o)).comp
      (hd.ramp (.infinite ()) h ha _ _ _))

end Easy
end Shed
end BSD.P4.Ribbon


namespace BSD.P4.Ribbon

open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I : Type} {u : I → ℝ}

variable {M N O : Primary} {f : M.obj ⟶ N.obj} {g : N.obj ⟶ O.obj}

namespace Shed

section
variable (D : Shed C) (h : Coeff.Designated f g)

def adjustment (D : Shed C) (h : Coeff.Designated f g) {a} (k : D.Above M N O a) :
    D.Split f g (D.high k) :=
  let s := D.rough h (D.high k)
  Splitting.adjust _ _ (D.retract h _ _).id (D.section_ h k).id s.zero fun t z =>
    ⟨t ≫ s.r,(Category.assoc ..).trans (s.factor_i t z)⟩

def tall (D : Shed C) (h : Coeff.Designated f g) : D.Seq f g where
  first := D.fits f
  second := D.fits g
  ceil := max (D.twin M).roof (max (D.twin N).roof (D.twin O).roof)
  x := (D.twin M).le_roof.trans (le_max_left ..)
  y := le_max_of_le_right ((D.twin N).le_roof.trans (le_max_left ..))
  z := le_max_of_le_right ((D.twin O).le_roof.trans (le_max_right ..))
  split k := D.adjustment h ⟨le_of_max_le_left k, le_of_max_le_left (le_of_max_le_right k),
    le_of_max_le_right (le_of_max_le_right k)⟩

end

namespace Easy

variable {D : I → Shed C} (hd : Easy u D) (h : Coeff.Designated f g)
include hd

lemma roof (M : Primary) : ExpLin u (fun i => ((D i).twin M).roof) :=
  (hd.twin M).roof (hd.x M).toGeo (hd.x M).leaves_card.expLin

lemma adjustment {a} (ha : SmallPole Place.sizeR u a) (k : ∀ i, (D i).Above M N O (a i)) :
    Cheap C u (fun i => (D i).axes) (fun i => ((D i).adjustment h (k i)).r) ∧
    Cheap C u (fun i => (D i).axes) (fun i => ((D i).adjustment h (k i)).s) := by
  have m i := ((D i).high (k i)).m
  have n i := ((D i).high (k i)).n
  have o i := ((D i).high (k i)).o
  have p : Cheap C u (fun i => (D i).axes) (fun i => (D i).E g (n i) (o i)) :=
    ⟨fun i => ((D i).op_over g).onE _ _ _, (hd.op g).here.onE ha ha _ _ _⟩
  have id := Cheap.id (fun i => ((D i).frame_over N).obj.E (n i))
    ((hd.frame N).obj.here.E ha n)
  have s := hd.section_ h ha k
  exact ⟨(id.sub (p.comp s)).comp (hd.retract h ha m n), s⟩

lemma tall :
    ESES.Tame C.tame Place.sizeR u (fun i => (D i).tall h) := by
  refine hd.tame fun r e => ⟨((e.roof M).max ((e.roof N).max (e.roof O))).moderate,
    fun ha k => ?_⟩
  have j := e.adjustment h ha fun i =>
    ⟨le_of_max_le_left (k i), le_of_max_le_left (le_of_max_le_right (k i)),
      le_of_max_le_right (le_of_max_le_right (k i))⟩
  exact ⟨j.1.tame,j.2.tame⟩

end Easy

variable (h : Coeff.Designated f g)

lemma tall_localized (D : Shed C) : Localized (D.tall h) := by
  intro a k
  have j := (Easy.const D (fun _ : Unit => 0)).adjustment h (.const _ _ a) fun _ =>
    ⟨le_of_max_le_left k, le_of_max_le_left (le_of_max_le_right k),
      le_of_max_le_right (le_of_max_le_right k)⟩
  exact ⟨j.1.over (),j.2.over ()⟩

def split {D : Shed C} (h : Coeff.Designated f g) {a} (k : D.Admits M N O a) :
    D.Split f g k :=
  full (D.tall h) k

lemma split_over {D : Shed C} {a} (k : D.Admits M N O a) : (split h k).Over D.block :=
  (tall_localized h D).full_over k

lemma split_tame {D : I → Shed C} (hd : Easy u D)
    {a} (ha : SmallPole Place.sizeR u a) (k : ∀ i, (D i).Admits M N O (a i)) :
    Splitting.Tame C.tame u (fun i => split h (k i)) :=
  hd.full_tame (hd.tall h) ha k

end Shed
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
