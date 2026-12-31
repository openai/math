module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Ops
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Switch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection

/-!
# Free switching in a scene
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)

structure Env (s : Scale) (F N : Type) [CommRing F] (R : Ac.{0}) [Tensor R] (g : R → Prop) where
  q : Scene R (RayStar N) g
  p : Budget s F
  I : Incarnation s R F
  compat : Compatible q.toPrice g p I
  book : q.toPrice.BookLaw g

namespace Env

open Analysis.Langlands

variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable (e : Env s F N R g)
variable {X Y Z W : Slots s}

abbrev port (X : Slots s) : Ports R := X.ports e.I.atom

abbrev send (X Y : Slots s) :
    Block F (ofSlots X) (ofSlots Y) → Mor (e.port X).obj (e.port Y).obj :=
  e.I.map X.wire Y.wire


lemma good (X) : (e.port X).Good g := fun i => by
  change g (X.wire.objects _ i)
  rw [Wire.objects_apply]
  exact e.compat.good _

lemma color (X) (i) : (e.port X).color i = 0 := by
  induction X using slots_induction with
  | one => cases i
  | leaf => rfl
  | pair _ _ ih jh => cases i with
    | inl i => exact ih i
    | inr i => exact jh i

lemma here {t} (h : (ofSlots X).At t) : (e.port X).At t 0 :=
  fun i => ⟨h i, e.color _ i⟩

variable {f : Block F (ofSlots X) (ofSlots Y)}

lemma matrix (h : Allowed e.p (ofSlots X) (ofSlots Y) f) :
    e.p.Matrix (X := X.wire.space) (Y := Y.wire.space) f :=
  ⟨by simpa only [Bundle.grade_ofSlots] using h.grade, h.adm⟩

lemma send_tensor (h : Allowed e.p (ofSlots X) (ofSlots Y) f)
    {b} (k : Allowed e.p (ofSlots Z) (ofSlots W) b) :
    e.send (X ⋈ Z) (Y ⋈ W) (fun n y x => f n y.1 x.1 * b n y.2 x.2) =
    e.send X Y f ⊗ₐ e.send Z W b :=
  e.compat.incarnation.tensor (e.matrix h) (e.matrix k)


lemma send_seq (h : Allowed e.p (ofSlots X) (ofSlots Y) f)
    {b} (k : Allowed e.p (ofSlots Y) (ofSlots Z) b) :
    e.send X Z (fun n z x => ∑ᶠ y, b n z y * f n y x) =
    e.send X Y f ≫ₐ e.send Y Z b := by
  refine Eq.trans ?_ (e.compat.incarnation.seq (e.matrix h) (e.matrix k))
  refine congrArg (e.send X Z) ?_
  funext n z x
  change (∑ᶠ y : Y.wire.space.basis n, _) = (∑ y, _)
  exact finsum_eq_sum_of_fintype _

abbrev Passes (X Y) (f) :=
  Directed.Runs (e.port X) (e.port Y) (e.send X Y f)

structure Free (X Y) (f) : Prop where
  allow : Allowed e.p (ofSlots X) (ofSlots Y) f
  run : e.Passes X Y f
  cheap : e.q.arrow (e.port X) (e.port Y) (fun _ : Unit => e.send X Y f) ≤ 1

variable {e}

lemma Free.runnable (h : e.Free X Y f) :
    Runnable g (e.port X) (e.port Y) (fun _ : L => e.send X Y f) :=
  ⟨e.good _, e.good _, fun _ => h.run⟩

lemma Free.price [Finite L] (h : e.Free X Y f) :
    e.q.arrow (e.port X) (e.port Y) (fun _ : L => e.send X Y f) ≤ 1 := by
  have t := Probe.pull_mono (fun _ : L => ()) h.cheap
  rwa [e.q.pull_arrow h.runnable, Probe.pull_one] at t


lemma Free.tensor (h : e.Free X Y f) {b} (k : e.Free Z W b) :
    e.Free (X ⋈ Z) (Y ⋈ W) (fun n y x => f n y.1 x.1 * b n y.2 x.2) := by
  refine ⟨h.allow.tensor k.allow, ?_, ?_⟩
  · rw [Passes, e.send_tensor h.allow k.allow]
    exact h.run.tensor k.run
  · rw [e.send_tensor h.allow k.allow]
    exact (e.q.arrow_tensor h.runnable k.runnable).trans_le
      ((mul_le_mul' h.cheap k.cheap).trans_eq (one_mul _))

lemma Free.seq (h : e.Free X Y f) {b} (k : e.Free Y Z b) :
    e.Free X Z (fun n z x => ∑ᶠ y, b n z y * f n y x) := by
  refine ⟨h.allow.seq k.allow, ?_, ?_⟩
  · rw [Passes, e.send_seq h.allow k.allow]
    exact h.run.seq k.run
  · rw [e.send_seq h.allow k.allow]
    exact (e.q.arrow_seq h.runnable k.runnable).trans
      ((mul_le_mul' h.cheap k.cheap).trans_eq (one_mul _))


variable (e)

lemma free_instant (grade : (ofSlots X).grade = (ofSlots Y).grade)
    {t} (a : (ofSlots X).At t) (b : (ofSlots Y).At t)
    (h : ∀ n y x, f n y x = 0 ∨ f n y x = 1) : e.Free X Y f := by
  have run : e.Passes X Y f := .forward (fun i j => le_of_eq ((a i).trans (b j).symm))
  have adm : Allowed e.p (ofSlots X) (ofSlots Y) f := .of_bool grade h
  refine ⟨adm, run, Probe.le_iff_unit.mpr ?_⟩
  have eq : (Tensor.Format.triv : Tensor.Format (Book N) Unit) = .single (0,t) :=
    Tensor.Format.ext fun x _ _ => by simp
  rw [Probe.price_unit_one,
    e.q.price_arrow ⟨e.good _, e.good _, fun _ => run⟩, ← wExtend_zero, wExtend_le,
    finsum_unique, Directed.Price.cost, eq,
    e.q.law.instant _ _ (e.good _) (e.good _) (e.here a) (e.here b)]
  refine ciSup_le fun i => ?_
  rw [Pi.zero_apply, WithBot.coe_zero, add_zero, ← WithBot.coe_zero]
  refine e.compat.size _ _ _ (e.matrix adm) 0 (fun d hd => .of_forall fun n y x => ?_)
  rcases h n y x with h | h <;> rw [h]
  · exact e.p.le_zero _ _
  · exact e.p.le_mono (e.p.le_one _) hd.le


abbrev fwd (F : Type) [CommRing F] (r : RowFun X Y) : Block F (ofSlots X) (ofSlots Y) :=
  fun n y x => if r n x = y then 1 else 0

abbrev bwd (F : Type) [CommRing F] (r : RowFun X Y) : Block F (ofSlots Y) (ofSlots X) :=
  fun n x y => fwd F r n y x

lemma fwd_bool (r : RowFun X Y) (n y x) : fwd F r n y x = 0 ∨ fwd F r n y x = 1 := by
  unfold fwd
  split <;> simp

def Go (X Y : Slots s) (r : RowFun X Y) : Prop := e.Free X Y (fwd F r)

variable {e} {r : RowFun X Y}

lemma Go.trans {q : RowFun Y Z} (h : e.Go X Y r) (k : e.Go Y Z q) :
    e.Go X Z (fun n x => q n (r n x)) := by
  unfold Go
  convert Free.seq h k using 1
  funext n z x
  simp [fwd, finsum_eq_sum_of_fintype]

lemma Go.pair {q : RowFun Z W} (h : e.Go X Y r) (k : e.Go Z W q) :
    e.Go (X ⋈ Z) (Y ⋈ W) (fun n x => (r n x.1, q n x.2)) := by
  unfold Go
  convert Free.tensor h k using 1
  funext n y x
  obtain ⟨y,w⟩ := y
  rw [mul_comm]
  simp [fwd, ite_and]

variable (e)

lemma go_id (X) : e.Go X X (fun _ => id) := by
  induction X using slots_induction with
  | one =>
    exact e.free_instant rfl (t := 0) (fun i => nomatch i) (fun i => nomatch i) (fwd_bool _)
  | leaf => exact e.free_instant rfl (fun _ => rfl) (fun _ => rfl) (fwd_bool _)
  | pair _ _ ih jh => exact ih.pair jh


lemma go_rewire (g : (ofSlots X).grade = (ofSlots Y).grade)
    {i} (h : Directed.Rewire (e.port X) (e.port Y) i)
    (t : e.send X Y (fwd F r) = i.hom) : e.Go X Y r := by
  have k := e.go_id X
  refine ⟨.of_bool g (fwd_bool _), ?_, ?_⟩
  · rw [Passes,t]
    exact .rewire h
  · rw [t]
    have w := (e.q.arrow_rewire (Free.runnable (L := Unit) k) (.refl _) h).trans_le
      (Free.cheap k)
    have a : e.send X X (fwd F (fun _ => id)) = aid _ := e.compat.incarnation.id _
    simpa [a, IsoA.refl] using w

lemma go_comm (X Y) : e.Go (X ⋈ Y) (Y ⋈ X) (fun _ x => (x.2,x.1)) :=
  e.go_rewire (Iso.comm (ofSlots X) (ofSlots Y)).grades
    (Directed.Rewire.braid (e.port X) (e.port Y)) (e.compat.incarnation.braid _ _)

lemma go_assoc (X Y Z) :
    e.Go ((X ⋈ Y) ⋈ Z) (X ⋈ (Y ⋈ Z)) (fun _ x => (x.1.1,x.1.2,x.2)) :=
  e.go_rewire (Iso.assoc (ofSlots X) (ofSlots Y) (ofSlots Z)).grades
    (Directed.Rewire.assoc (e.port X) (e.port Y) (e.port Z)) (e.compat.incarnation.assoc ..)


lemma go_left (X Y Z) :
    e.Go (X ⋈ (Y ⋈ Z)) ((X ⋈ Y) ⋈ Z) (fun _ x => ((x.1,x.2.1),x.2.2)) := by
  have h := (e.go_comm X (Y ⋈ Z)).trans (e.go_assoc Y Z X)
  have k := (e.go_comm Y (Z ⋈ X)).trans (e.go_assoc Z X Y)
  have t := (h.trans k).trans (e.go_comm Z (X ⋈ Y))
  exact t

lemma go_exch (X Y Z W) :
    e.Go ((X ⋈ Y) ⋈ (Z ⋈ W)) ((X ⋈ Z) ⋈ (Y ⋈ W))
      (fun _ x => ((x.1.1,x.2.1),(x.1.2,x.2.2))) := by
  have h := (e.go_left Y Z W).trans ((e.go_comm Y Z).pair (e.go_id W))
  have k := (e.go_id X).pair (h.trans (e.go_assoc Z Y W))
  have a := ((e.go_assoc X Y (Z ⋈ W)).trans k).trans (e.go_left X Z (Y ⋈ W))
  exact a

lemma go_switch (h : Switch X Y r) : e.Go X Y r := by
  induction h with
  | instant g t a b => exact e.free_instant g a b (fwd_bool _)
  | tensor _ _ ih jh => exact ih.pair jh
  | trans _ _ ih jh => exact ih.trans jh
  | exch => exact e.go_exch ..


lemma back_switch (h : Switch X Y r) : e.Free Y X (bwd F r) := by
  induction h with
  | instant g t a b => exact e.free_instant g.symm b a (fun n x y => fwd_bool _ n y x)
  | tensor _ _ ih jh =>
    convert ih.tensor jh using 1
    funext n x y
    obtain ⟨_,_⟩ := y
    rw [mul_comm]
    simp [bwd, fwd, ite_and]
  | @trans _ _ _ u _ _ _ ih jh =>
    convert jh.seq ih using 1
    funext n x z
    rw [finsum_eq_single _ (u n x)]
    · simp [bwd, fwd]
    · exact fun y h => mul_eq_zero_of_left (ite_eq_right (Ne.symm h)) _
  | exch X Y Z W =>
    have k := e.go_exch X Z Y W
    unfold Go at k
    convert k using 1
    funext n x y
    obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := x
    obtain ⟨⟨_,_⟩,⟨_,_⟩⟩ := y
    simp only [bwd, fwd, Prod.mk.injEq]
    exact if_congr ⟨fun h => ⟨⟨h.1.1.symm,h.2.1.symm⟩, h.1.2.symm,h.2.2.symm⟩,
      fun h => ⟨⟨h.1.1.symm,h.2.1.symm⟩, h.1.2.symm,h.2.2.symm⟩⟩ rfl rfl

theorem free_fwd (i : Route (ofSlots X) (ofSlots Y)) :
    e.Free X Y (fwd F i.row) := e.go_switch (switch i)

theorem free_bwd (i : Route (ofSlots X) (ofSlots Y)) :
    e.Free Y X (bwd F i.row) := e.back_switch (switch i)

end Env

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
