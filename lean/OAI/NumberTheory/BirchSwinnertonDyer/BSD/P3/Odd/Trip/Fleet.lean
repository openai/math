module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Ship
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Loads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Travelling as a fleet

Scalar journeys constructed in controlled families and probed
at arbitrary sensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open P2 P4 SharedCat QSlot _root_.CategoryTheory CategoryTheory Log Couple
open scoped SharedCat.Cut

/-! ## Transport of positions -/

section
variable {T U : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
variable {X : Sh Bool T C} {Y : Sh Bool U D}
variable {F : C ⥤ D} {τ : TMap T U}
variable (t : Txn F τ X Y)
variable {A : C} {a b j : T} {a' b' j' : U}

def spy (x : Sect A X a) : Sect (F.obj A) Y (τ a) :=
  F.map x ≫ (t.app a).hom

def see (x : Sect A X a) (e : τ a = a') : Sect (F.obj A) Y a' :=
  climb (spy t x) e.le

lemma spy_climb (x : Sect A X a) (h : a ≤ b) :
    spy t (climb x h) = climb (spy t x) (τ.monotone h) := by
  rw [spy,climb,F.map_comp,Category.assoc,t.naturality,climb,spy,Category.assoc]

lemma see_scout (x : Sect A X a) (e : τ a = a') {ps qs}
    (desc : t.Descends ps qs) :
    see (t.qslot desc) (scout x ps) e = scout (see t x e) qs := by
  rw [see,see,scout_climb]
  congr 1
  rw [spy,scout,castRay, F.map_comp,Category.assoc,t.qslot_π,scout,castRay,spy,Category.assoc]

variable {x : Sect A X a} {y : Sect A X b}

lemma Both.seen (h : Both j x y) (l : τ a = a') (r : τ b = b') (e : τ j = j') :
    Both j' (see t x l) (see t y r) := by
  subst a' b' j'
  rw [see,see,climb_self,climb_self]
  exact ⟨τ.monotone h.left,τ.monotone h.right,
    by rw [← spy_climb _ _ h.left,← spy_climb _ _ h.right,h.climbs]⟩

lemma Hops.seen {ps qs} (h : Hops ps j x y) (desc : t.Descends ps qs)
    (l : τ a = a') (r : τ b = b') (e : τ j = j') :
    Hops qs j' (see t x l) (see t y r) := by
  have g := h.both.seen (t.qslot desc) l r e
  rwa [see_scout,see_scout] at g

end

/-! ## At the family floor -/

variable {α : Type} {b : Budget α} {Q : α → Couple}
variable {R : Realization} [R.World]
variable {i j k : Bool}

namespace Fleet
local notation "X" => Floor R b Q

lemma high {d : FamilyGrade b.u} (h : ∀ n, Silent i (d.eval n)) :
    ((RΓ X).obj d).Acyclic := by
  have k : Silent i d := by
    refine ⟨Ctrl.ext (funext fun n => (Twist.width_eval d n i).symm.trans
      (h n).width), ?_⟩
    exact fun n => (h n).null
  exact k.acyclic (Plain.frame ..) rfl rfl

lemma reg (p) : Reg X p :=
  (Plain.frame ..).reg (Plain.isPMat R b _).toIsSheaf p

lemma free (i : Bool) {p q : Cut (Ctrl b.u Pole)} (ha : apart p.val q.val) :
    Division (QSlot X [unaryCut i p]) (unaryCut i q).val 0 :=
  Division.of_unit ((regular_singleton.mpr (reg _)).iso_of_mem
    (Plain.isPMat R b _).toIsSheaf List.mem_cons_self
    ((Plain.frame R b _).cr i ha))

lemma hinged_rev (ne : i ≠ j) {s : Cut (Ctrl b.u Seam)}
    {p q : Cut (Ctrl b.u Pole)} (h : costPin (rev s.val) p.val q.val) :
    Hinged X (seamCut i j s) (unaryCut j p) (unaryCut i q) := by
  rw [← seamCut_rev]
  constructor
  · exact (Plain.frame ..).regular_contact (Plain.isPMat R b _).toIsSheaf (.seam ne.symm ..)
  · exact (Plain.frame ..).killed_pair (Plain.isPMat R b _).toIsSheaf (.costPin ne.symm h)

variable (s : Couple.Probe R b Q)

omit [R.World] in
lemma up_eq {d : α → Grade} (h : Calm b.u d) :
    up s h.packed = xyRay s.p (d s.i) :=
  congrArg (xyRay s.p) (h.eval s.i)

lemma desc {p : Cut (FamilyGrade b.u)} {p'}
    (e : (up s).cut p = p') :
    (Sonde.scalarTest s).Descends [p] [p'] :=
  Txn.descends _ (Sonde.rays_tw s _) (Plain.isPMat R b _).toIsWeak
    ((Sonde.sense s).isPMat _).toIsWeak (Plain.isPMat R b _).conc_high
    (regular_singleton.mpr (reg _))
    (regular_singleton.mpr ((Sonde.sense s).reg _ _))
    (by subst p'; intro; rfl)

variable {C : Obj (P4.House R b (blocks Q))}

abbrev stage {p : α → Halt i} (cp : Halt.Cheap b.u p) :=
  (Γ X).obj cp.padded.packed

def point {p : α → Halt i} (cp : Halt.Cheap b.u p)
    (x : C ⟶ stage cp) :
    (Obj.change (Sonde.change s)).obj C ⟶ Deck (Sonde.sense s) (p s.i) :=
  see (Sonde.scalarTest s) x (up_eq s cp.padded)

/-! ## One paid step -/

variable {T : Primary}

variable (b T) in
structure Note (f : α → Bill i j) (p : α → Halt i) (q : α → Halt j) : Prop where
  cp : Halt.Cheap b.u p
  cq : Halt.Cheap b.u q
  cf : Bill.Cheap b.u f
  hp (n) : (p n).Good
  hq (n) : (q n).Good
  ok (n) : (f n).Good T (p n) (q n)

namespace Note

variable {f : α → Bill i j} {p : α → Halt i} {q : α → Halt j}

def stamp (h : Note b T f p q) : Cut (FamilyGrade b.u) :=
  ⟨h.cf.stamp.packed,Twist.le_iff_eval.mpr fun n => by
    rw [Twist.eval_zero, Calm.eval]; exact (h.ok n).stamp⟩

abbrev den (h : Note b T f p q) := (h.cf.paddedDen h.cp).packed
abbrev charge (h : Note b T f p q) := (h.cf.paddedCharge h.cq).packed
abbrev tally (h : Note b T f p q) := (h.cf.tally h.cp h.cq).packed

def seam (h : Note b T f p q) : Cut (Ctrl b.u Seam) :=
  ⟨⟨_,h.cf.seam⟩,fun n => (h.ok n).seam_nn⟩

def pin (h : Note b T f p q) : Cut (Ctrl b.u Pole) :=
  ⟨⟨_,h.cf.pin⟩,fun n => (h.ok n).pin_nn⟩

variable (h : Note b T f p q)

lemma eval_stamp (n : α) : h.stamp.val.eval n = (f n).stamp := Calm.eval ..

lemma reaches : h.cq.padded.packed + h.den = h.tally := by
  apply Twist.ext_eval
  intro n
  rw [Twist.eval_add,den,tally,Calm.eval,Calm.eval,Calm.eval]; rfl

lemma paid : h.cp.padded.packed + h.charge ≤ h.tally := by
  apply Twist.le_iff_eval.mpr
  intro n
  rw [Twist.eval_add,charge,tally,Calm.eval,Calm.eval,Calm.eval]
  exact (h.ok n).paid₀

lemma float : Berth X [h.stamp] h.cq.padded.packed := by
  apply berth (reg _)
  apply high (i := !j)
  intro n
  rw [Twist.eval_sub,h.eval_stamp,Calm.eval]
  exact (h.ok n).silent_padded

lemma switch (e : i ≠ j) : Division (QSlot X [h.stamp]) h.den h.charge := by
  let l : Cut (Ctrl b.u Pole) :=
    ⟨⟨_,h.cf.pin.add h.cp.pad⟩,fun n => add_nonneg (h.ok n).pin_nn (h.hp n).pad_nn⟩
  let r : Cut (Ctrl b.u Pole) :=
    ⟨⟨_,h.cf.feePole.add h.cq.pad⟩,fun n => add_nonneg (h.ok n).feePole (h.hq n).pad_nn⟩
  have ed : h.den = Twist.unary (!j) l.val := by
    apply Twist.ext_eval
    intro n
    rw [den,Calm.eval,Twist.eval_unary,(f n).paddedDen_switch _ e]
  have ec : h.charge = Twist.unary j r.val := by
    apply Twist.ext_eval
    intro n
    rw [charge,Calm.eval,Twist.eval_unary,(f n).paddedCharge_eq]; rfl
  have es : h.stamp = seamCut j (!j) h.seam := by
    refine Subtype.ext (Twist.ext_eval fun n => ?_)
    rw [h.eval_stamp,Bill.stamp,ite_eq_right e]
    exact (Twist.eval_pair n j (!j) h.seam.val).symm
  rw [ed,ec,es]
  exact (hinged_rev (p := l) (q := r) (flip_ne j)
    (fun n => ((h.ok n).switch e).paddedGuard)).symm.division

lemma straight (e : i = j) : Division (QSlot X [h.stamp]) h.den h.charge := by
  let l : Cut (Ctrl b.u Pole) := ⟨⟨_,h.cf.free⟩, fun n => ((h.ok n).straight e).free_nn⟩
  let r : Cut (Ctrl b.u Pole) := ⟨⟨_,h.cf.feePole⟩, fun n => (h.ok n).feePole⟩
  have pad : 0 ≤ h.cq.extra.packed := Twist.le_iff_eval.mpr fun n => by
    rw [Twist.eval_zero, Calm.eval]; exact (h.hq n).extra
  have ed : h.den = Twist.pair j (!j) h.seam.val + Twist.unary (!j) l.val +
      h.cq.extra.packed := by
    apply Twist.ext_eval
    intro n
    rw [den,Calm.eval,Twist.eval_add,Twist.eval_add,Twist.eval_pair,Twist.eval_unary,
      Calm.eval,Bill.paddedDen,Bill.den,ite_eq_left e,(h.ok n).same_extra e]
    rfl
  have ec : h.charge = Twist.unary j r.val + 0 + h.cq.extra.packed := by
    rw [add_zero]
    apply Twist.ext_eval
    intro n
    rw [charge,Calm.eval,Twist.eval_add,Twist.eval_unary,Calm.eval]
    rfl
  have es : h.stamp = unaryCut (!j) h.pin := by
    refine Subtype.ext (Twist.ext_eval fun n => ?_)
    rw [h.eval_stamp,Bill.stamp,ite_eq_left e]
    exact (Twist.eval_unary n (!j) h.pin.val).symm
  rw [ed,ec,es]
  exact ((hinged_rev (p := h.pin) (q := r) (s := h.seam) (flip_ne j)
    (fun n => (h.ok n).guard)).division.add
      (free (!j) (q := l) (fun n => ((h.ok n).straight e).free_apart))).add (.self pad)

lemma family_step (x : C ⟶ stage h.cp) :
    ∃ y : C ⟶ stage h.cq, ∀ t : Couple.Probe R b Q,
      TripStep t.sense (h.ok t.i) (point t h.cp x) (point t h.cq y) := by
  have div : Division (QSlot X [h.stamp]) h.den h.charge :=
    if e : i = j then h.straight e else h.switch e
  obtain ⟨y,hy⟩ := can_hop (p := ⟨_,div.nonneg⟩) x h.reaches h.paid div.slides h.float
  refine ⟨y,fun t => ?_⟩
  have es : (up t).cut h.stamp = (h.ok t.i).stampK t.p :=
    Subtype.ext (up_eq t h.cf.stamp)
  exact hy.seen _ (desc t es) _ _ (up_eq t _)

end Note

variable {r : α → Passage i j k}

lemma family_journey (g : Passage.Cheap b.u r) (h : ∀ n, (r n).Good T)
    (x : C ⟶ stage g.start.halt) :
    ∃ z : C ⟶ stage g.finish.halt, ∀ t : Couple.Probe R b Q,
      Journey t.sense (h t.i)
        (point t (p := fun n => (r n).start.halt) g.start.halt x)
        (point t (p := fun n => (r n).finish.halt) g.finish.halt z) := by
  have g₁ : Note b T (fun n => (r n).first) (fun n => (r n).start.halt) (fun n => (r n).mid) :=
    ⟨g.start.halt,g.mid,g.first,fun n => (h n).start.halt,
      fun n => (h n).mid,fun n => (h n).first⟩
  obtain ⟨y,hy⟩ := g₁.family_step x
  have g₂ : Note b T (fun n => (r n).second) (fun n => (r n).mid) (fun n => (r n).pen) :=
    ⟨g.mid,g.pen,g.second,fun n => (h n).mid,
      fun n => (h n).pen,fun n => (h n).second⟩
  obtain ⟨z,hz⟩ := g₂.family_step y
  have e : g.pen.padded.packed ≤ g.finish.halt.padded.packed :=
    Twist.le_iff_eval.mpr fun n => by
      rw [Calm.eval, Calm.eval]; exact (h n).tail_padded
  refine ⟨climb z e, fun t => ⟨_,_,hy t,hz t,?_⟩⟩
  exact (Both.reaches z e).seen _ _ _ (up_eq t _)

end Fleet

/-! ## From web to web -/

variable {q : Couple} {ℓ : Nat.Primes} {T : Primary}

lemma xy_boost (p : Pole) (q : Pole) :
    xyRay ℓ (Twist.unary false p + .unary true q) = shape ℓ p q := by
  unfold xyRay shape
  rw [OrderAddMonoidHom.comp_apply,map_add LegTwist.plain]
  rfl

namespace Port

lemma entry (p : Port i) :
    xyRay ℓ p.halt.padded = shape ℓ (p.boosted false) (p.boosted true) := by
  rw [padded_eq,Scenic.rectangle]
  exact xy_boost ..

variable (R q) in
abbrev board (p : Port i) := q.web R (p.boosted false) (p.boosted true)

abbrev launch (p : Port i) (t : q.Sight R ℓ) :
    t.δ.obj (p.board R q) ≅ Deck t.S p.halt :=
  t.tube p.entry

end Port

/-- Journey certificate on all sensors. -/
def Sailable {r : Passage i j k} (h : r.Good T)
    (g : r.start.board R q ⟶ r.finish.board R q) : Prop :=
  ∀ (p : Nat.Primes) (t : q.Sight R p),
    Journey t.S h (r.start.launch t).hom (t.δ.map g ≫ (r.finish.launch t).hom)

lemma Sight_launch_cast (t : q.Sight R ℓ) {d d'} {a b}
    (h : d = shape ℓ a b) (e : d = d') :
    (t.tube h).hom ≫ (Γ (t.S.X 1)).map (homOfLE e.le) = (t.tube (e.symm.trans h)).hom := by
  subst d'
  simp

namespace Fleet

variable {p : α → Port i}

abbrev boosted (c : Port.Cheap b.u p) (x : Bool) : Ctrl b.u Pole :=
  ⟨_, c.boosted x⟩

lemma wide (c : Port.Cheap b.u p) (h : ∀ n, (p n).Good) :
    Wide c.halt.padded.packed (boosted c false) (boosted c true) where
  eq := by
    apply Twist.ext_eval
    intro n
    rw [Calm.eval,Port.padded_eq, Scenic.rectangle,Twist.eval_add,
      Twist.eval_unary,Twist.eval_unary]
  mx n := (h n).wide _
  my n := (h n).wide _

variable (s : Couple.Probe R b Q)

lemma launch_id (c : Port.Cheap b.u p) (h : ∀ n, (p n).Good) :
    (probeTube s (wide c h)).hom ≫ ((s.scalarTest.app _).inv) ≫ point s c.halt (𝟙 _) =
      ((p s.i).launch (atSight s)).hom := by
  rw [point, see, climb, spy, CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id_assoc]
  exact Sight_launch_cast _ _ (up_eq s c.halt.padded)

lemma launch_map {p' : α → Port j}
    (c : Port.Cheap b.u p) (h : ∀ n, (p n).Good)
    (c' : Port.Cheap b.u p') (h' : ∀ n, (p' n).Good)
    (f : stage (R := R) (Q := Q) c.halt ⟶ stage c'.halt)
    (g : (p s.i).board R (Q s.i) ⟶ (p' s.i).board R (Q s.i))
    (comm : (atSight s).δ.map g ≫ (probeTube s (wide c' h')).hom =
      (probeTube s (wide c h)).hom ≫ shoot s f) :
    (probeTube s (wide c h)).hom ≫ (s.scalarTest.app _).inv ≫ point s c'.halt f =
      (atSight s).δ.map g ≫ ((p' s.i).launch (atSight s)).hom := by
  have e : (probeTube s (wide c' h')).hom ≫
      (Γ (s.sense.X 1)).map (homOfLE (up_eq s c'.halt.padded).le) =
      ((p' s.i).launch (atSight s)).hom :=
    Sight_launch_cast _ _ (up_eq s c'.halt.padded)
  rw [← e, ← Category.assoc ((atSight s).δ.map g), comm]
  simp only [point,see,spy,climb,shoot,Category.assoc]

end Fleet

open Fleet

variable (R Q) in
theorem embark {r : α → Passage i j k}
    (g : Passage.Cheap b.u r) (h : ∀ n, (r n).Good T) :
    ∃ f : ∀ n, (r n).start.board R (Q n) ⟶ (r n).finish.board R (Q n),
      R.plot.Good b (fun n => (f n).raw.matrix) ∧ ∀ n, Sailable (h n) (f n) := by
  obtain ⟨u,hu⟩ := family_journey (R := R) (Q := Q) g h (𝟙 _)
  have ws := fun n => (h n).start
  have wf := fun n => (h n).finish
  have w := wide g.start ws
  have w' := wide g.finish wf
  obtain ⟨f,cost,comm⟩ := (Couple.loads R b Q).pull w w' u
  have aux (s : Couple.Probe R b Q) :
      Journey (atSight s).S (h s.i) ((r s.i).start.launch (atSight s)).hom
        ((atSight s).δ.map (f s.i) ≫ ((r s.i).finish.launch (atSight s)).hom) := by
    have pass := ((hu s).pre (s.scalarTest.app _).inv).pre (probeTube s w).hom
    rw [launch_id s _ ws, launch_map s g.start ws g.finish wf u (f s.i) (comm s)] at pass
    exact pass
  exact ⟨f,cost,fun n p t => aux ⟨n,p,t.n⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
