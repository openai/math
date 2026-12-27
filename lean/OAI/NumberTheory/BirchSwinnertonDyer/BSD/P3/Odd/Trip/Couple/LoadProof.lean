module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Load
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.PlainArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.ScalarOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps

/-!
# Family comparison

Using unary recovery in the plain scan and stack coherence of the
plain scalar test, we construct an isomorphism of represented web
with rectangular wide sections compatible with `tube`. This solves
the load task.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Log

variable {R : Realization} [R.World]

namespace Sight
variable {q : Couple} {p : Nat.Primes} (t : q.Sight R p)
    {X : RawOver (q.left R)} {Y : RawOver (q.right R)}

private abbrev tx (x : Vec X) : Vec (t.SX.breezeOver.obj X) :=
  (Vec.push t.SX.breezeOver) x
private abbrev ty (y : Vec Y) : Vec (t.SY.breezeOver.obj Y) :=
  (Vec.push t.SY.breezeOver) y
private abbrev tt {Z : RawOver (q.pair R)} (z : Vec Z) : Vec (t.test.obj Z) :=
  (Vec.push ((R.refine p).point t.S.B t.n)) z

private lemma compare_vec (x : Vec X) (y : Vec Y) :
    (Vec.prod t.tensor (t.tx x) (t.ty y)).ap (t.compare.app X Y).hom =
      t.tt (Vec.prod (q.K R).biAdd x y) :=
  RawOver.compareKron_vec _ _ _ _ _ _ x y

private lemma cleave_vec (x : Vec X) (y : Vec Y) :
    (Vec.push (reps _) (t.tt (Vec.prod (q.K R).biAdd x y))).ap (t.cleave X Y).hom =
      Vec.prod t.tensor.day (Vec.push (reps _) (t.tx x)) (Vec.push (reps _) (t.ty y)) := by
  rw [Obj.vec_day_reps, ← t.compare_vec]
  have eq : (reps _).map (t.compare.app X Y).hom = (t.cleave X Y).inv :=
    (Category.id_comp _).symm
  erw [← Vec.push_ap, eq, ← Vec.ap_comp, Iso.inv_hom_id, Vec.ap_id]

variable {a b : Pole} {d : STw p Bool}

private lemma tube_vec (h : d = shape p a b)
    (x : Vec ((q.wx R).obj a)) (y : Vec ((q.wy R).obj b)) :
    (⟨d, (Vec.push (reps _) (t.tt (Vec.prod (q.K R).biAdd x y))).ap
      (t.tube h).hom⟩ : Pt (t.S.X 1)) =
    t.square.pt (t.SX.breeze.pt a x) (t.SY.breeze.pt b y) := by
  cases t.join_eq h
  simp only [tube_join, touch, Iso.trans_hom, BiAdd.iso_hom,
    Through.pt, Stack.pt, Stack.vec, Obj.push_toReps]


  apply Pt.mk_eq_mk.mpr
  rewrite (transparency := .default) [Vec.ap_comp, Vec.ap_comp, cleave_vec t x y]
  refine congrArg (Vec.ap _) ?_
  exact Vec.prod_ap t.tensor.day _ _ _ _

end Sight

namespace Freight

variable {α : Type} (R : Realization) [R.World] (r : Budget α) (q : α → Couple)
variable {D E : OTb r Bool} {a b a' b' : Ctrl r.u Pole}

abbrev bx := fun i => (q i).xB
abbrev by' := fun i => (q i).yB

abbrev tensor : BiAdd (House R r (bx q)) (House R r (by' q)) (House R r (blocks q)) :=
  House.tensor fun i => ⟨(q i).xSub.subset, (q i).ySub.subset, (q i).sep⟩

abbrev web (a b : Ctrl r.u Pole) : House R r (blocks q) :=
  (tensor R r q).obj (R.wireVP r (bx q) a) (R.wireVP r (by' q) b)

lemma concrete (a b) : (web R r q a b).IsConcrete :=
  (R.concrete_wireVP ..).tensor _ (R.concrete_wireVP ..)

abbrev join := Twist.joinMap (S := Ctrl r.u Seam) (Ctrl.const r.u R.ref) xE yE

abbrev square :
    Stack (tensor R r q).day (join R r)
      (Plain R r (bx q)) (Plain R r (by' q)) (Floor R r q) :=
  Plain.stack R r xE yE (fun i => (q i).xSub) (fun i => (q i).ySub) (fun i => (q i).sep)

abbrev sail (B : α → AxBlock ℝ Unit) (a) (h : 0 ≤ mass a) :
    (reps _).obj (R.wireVP r B a) ≅ (Γ (Plain R r B)).obj (.unary () a) :=
  ((Plain.hasArch R r B).wire a h).choose

omit [R.World] in
lemma join_eq (w : Wide D a b) :
    join R r (.unary () a) (.unary () b) = D :=
  (join_unary ..).trans w.eq.symm

def ferry (w : Wide D a b) :
    (reps _).obj (web R r q a b) ≅ (Γ (Floor R r q)).obj D :=
  (tensor R r q).day.iso (sail R r (bx q) a w.mx) (sail R r (by' q) b w.my) ≪≫
    (square R r q).app _ _ ≪≫
      (Γ (Floor R r q)).mapIso (eqToIso (join_eq R r w))

variable {R r q}

abbrev gust {B : α → AxBlock ℝ Unit} (h : 0 ≤ mass a) (x : Vec (R.smallWireVP r B a)) :=
  Scan.fromSmall (sail R r B a h).hom x

lemma gust_test {B : α → AxBlock ℝ Unit} (h : 0 ≤ mass a)
    (x : Vec (R.smallWireVP r B a)) (s : Sonde R r B) :
    s.scalarTest.pt (gust h x) = s.sense.breeze.pt (a s.i) (s.sampleWire x) :=
  ((Plain.hasArch R r B).wire a h).choose_spec s x

variable (w : Wide D a b)
    (x : Vec (R.smallWireVP r (bx q) a)) (y : Vec (R.smallWireVP r (by' q) b))

abbrev bag : Vec (web R r q a b) :=
  Vec.prod (tensor R r q) (x.push (R.enlargeHouse ..)) (y.push (R.enlargeHouse ..))


lemma ferry_vec :
    (⟨D, (Vec.push (reps _) (bag x y)).ap (ferry R r q w).hom⟩ :
      Pt (Floor R r q)) =
      (square R r q).pt (gust w.mx x) (gust w.my y) := by
  cases join_eq R r w
  simp only [ferry, eqToIso_refl, Functor.mapIso_refl, Iso.trans_refl, Iso.trans_hom,
    BiAdd.iso_hom, Stack.pt, Stack.vec, gust, Scan.fromSmall]
  apply Pt.mk_eq_mk.mpr
  rewrite (transparency := .default) [Vec.ap_comp, bag, ← Obj.vec_day_reps]
  refine congrArg (Vec.ap _) ?_
  exact Vec.prod_ap _ _ _ _ _


variable (s : Probe R r q)

abbrev sx : Sonde R r (bx q) := s.atIndex s.i
abbrev sy : Sonde R r (by' q) := s.atIndex s.i

lemma ferry_test :
    s.scalarTest.pt ⟨D, (Vec.push (reps _) (bag x y)).ap (ferry R r q w).hom⟩ =
      (atSight s).square.pt
        ((sx s).sense.breeze.pt (a s.i) ((sx s).sampleWire x))
        ((sy s).sense.breeze.pt (b s.i) ((sy s).sampleWire y)) := by
  rewrite [ferry_vec, ← gust_test w.mx x (sx s), ← gust_test w.my y (sy s)]
  exact Plain.stack_test R _ _ (fun i => (q i).xSub) (fun i => (q i).ySub)
    (fun i => (q i).sep) s _ _

lemma sample_bag :
    Vec.push s.change (bag x y) =
    (atSight s).tt (Vec.prod ((q s.i).K R).biAdd ((sx s).sampleWire x) ((sy s).sampleWire y)) :=
  rfl

abbrev liftPass :
    (Obj.change s.change).obj ((reps _).obj (web R r q a b)) ≅
      (Γ (s.sense.X 1)).obj (up s D) :=
  (Obj.change s.change).mapIso (ferry R r q w) ≪≫ s.scalarTest.app D

lemma via_vec :
    s.scalarTest.pt ⟨D, (Vec.push (reps _) (bag x y)).ap (ferry R r q w).hom⟩ =
      ⟨up s D, (Vec.push (reps _) (Vec.push s.change (bag x y))).ap (liftPass w s).hom⟩ := by
  simp only [Txn.pt, Txn.vec, liftPass, Iso.trans_hom, Functor.mapIso_hom]
  refine Pt.mk_eq_mk.mpr ?_
  rewrite [← Vec.push_ap, Obj.vec_change_reps]
  exact (Vec.ap_comp ..).symm

lemma via_agree :
    (Vec.push (reps _) (Vec.push s.change (bag x y))).ap (liftPass w s).hom =
    (Vec.push (reps _) (Vec.push s.change (bag x y))).ap (probeTube s w).hom := by
  have h := (via_vec w x y s).symm.trans (ferry_test w x y s)
  apply Pt.mk_eq_mk.mp
  refine h.trans ?_
  rewrite [sample_bag]
  exact ((atSight s).tube_vec (w.axis s) ((sx s).sampleWire x) ((sy s).sampleWire y)).symm


lemma agreement : (liftPass w s).hom = (probeTube s w).hom := by
  have hx := (Vec.span_univ (R.smallWireVP r (bx q) a)).push (R.enlargeHouse ..)
  have hy := (Vec.span_univ (R.smallWireVP r (by' q) b)).push (R.enlargeHouse ..)
  have h := ((hx.prod hy (tensor R r q)).push s.change).push (reps _)
  refine h.ext (h.iso (liftPass w s)).spanned ?_
  rintro _ ⟨_, ⟨_, ⟨_, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  exact via_agree w x y s

lemma move (w' : Wide E a' b') (g : web R r q a b ⟶ web R r q a' b')
    (f : (Γ (Floor R r q)).obj D ⟶ (Γ (Floor R r q)).obj E)
    (eq : (reps _).map g = (ferry R r q w).hom ≫ f ≫ (ferry R r q w').inv) :
    (Obj.change s.change).map ((reps _).map g) ≫ (probeTube s w').hom =
      (probeTube s w).hom ≫ shoot s f := by
  have eq' : (reps _).map g ≫ (ferry R r q w').hom = (ferry R r q w).hom ≫ f := by simp [eq]
  rw [← agreement, ← agreement]
  simp only [liftPass, Iso.trans_hom, Functor.mapIso_hom, shoot]
  rewrite [← Category.assoc, ← Functor.map_comp, eq', Functor.map_comp,
    Category.assoc]
  rewrite (transparency := .default) [Category.assoc, Iso.hom_inv_id_assoc]
  rfl

public theorem packed (R : Realization) [R.World] (r : Budget α) (q : α → Couple) :
    Load R r q where
  proj w := Projective.of_iso (ferry R r q w) inferInstance
  pull {D E a b a' b'} w w' f := by
    obtain ⟨g, hg⟩ := (reps _).map_surjective
      ((ferry R r q w).hom ≫ f ≫ (ferry R r q w').inv)
    exact ⟨fun i => (VP.evalOver i).map g,
      (VP.good_iff_concrete (concrete R r q a b) (concrete R r q a' b') _).mp g.good,
      fun s => move w s w' g f hg⟩

end Freight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple
