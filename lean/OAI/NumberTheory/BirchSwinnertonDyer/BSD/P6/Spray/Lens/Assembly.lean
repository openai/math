module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Reader
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
Relative comparison and Galois equivariance. We work with the full
algebraic nerves; the ET Galois comparison zigzag acts on their
totals by QIs, inducing actual bijections of the ground rows.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens

open Plate Slices CategoryTheory Common
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k} {X Y : QP k}
  {P : Canopy B X} {Q : Canopy B Y} {f : Dia.of X ⟶ᵈ Dia.of Y}
  (u : Panel P Q f)
  (A : Type) [CommRing A]
  (T : Theory (QP k)) {U : Theory (QP k)}

abbrev Hub := (op u T).Fiber

def rail : (f.cone.eval T).Hom (Hub u T) :=
  ((f.eval T).fiberMap (op u T) ((flag Q).aug T) ((flag P).aug T)
    (op_aug u T)).comp (f.toFiber T)

def flash : (u.fiber A).Hom (Hub u (bp B A)) :=
  (u.pull A).fiberMap (op u (bp B A)) (beam Q A) (beam P A) (op_beam u A)

theorem rail_apply (x) :
    rail u T x =
      ((flag Q).aug T (f.toFiber T x).1, (flag P).aug T (f.toFiber T x).2) :=
  rfl

theorem flash_apply (x) :
    flash u A x = (beam Q A x.1, beam P A x.2) := rfl

theorem rail_qi : (rail u (bp B A)).QI :=
  DG.Hom.QI.comp
    (DG.Hom.fiberMap_qi _ _ _ _ _ (resolves_flag Q A) (resolves_flag P A))
    (DG.Hom.qi_of_bijective (f.toFiber _) (f.view.toFiber_bijective _))

theorem rail_linear (R : Type) [CommRing R] [∀ x, Module R (T.obj x)] [T.Linear R] :
    (rail u T).Linear R := by
  let h := DG.Hom.fiberMap_semilinear (f.eval T) (op u T)
    ((flag Q).aug_linear T R) ((flag P).aug_linear T R) (op_aug u T)
  exact (h.comp (f.view.toFiber_linear T R) : _)

theorem flash_linear : (flash u A).Linear A :=
  DG.Hom.fiberMap_semilinear _ _ (beam_linear Q A) (beam_linear P A) _

/-- Relative Čech-to-Betti comparison. -/
def relative : (u.fiber A).H.Hom (f.cone.eval (bp B A)).H :=
  read (flash u A) (rail_qi u A)

theorem relative_linear : (relative u A).Linear A := by
  have : (Hub u (bp B A)).Linear A := (op_linear u (bp B A) A).fiber
  exact read_linear _ (flash_linear u A) (rail_linear u _ A)

theorem ι_relative (x) :
    (f.ι.eval (bp B A)).H (relative u A x) =
    absolute Q.full A ((u.pull A).fiberFst.H x) := by
  rw [← absolute_beam]
  symm
  unfold relative
  refine read_natural _ _ (op u (bp B A)).fiberFst ?_ ?_ x <;> intro <;> rfl

theorem relative_in (x) :
    relative u A ((u.pull A).fiberIn.H x) =
    (f.π.eval (bp B A)).H (absolute P.full A x) := by
  rw [← absolute_beam]
  unfold relative
  refine read_natural _ _ (op u (bp B A)).fiberIn ?_ ?_ x
  · intro; rw [flash_apply]; simp [DG.Hom.fiberIn_apply]
  · intro y; rw [rail_apply, f.view.toFiber_π _ y]
    simp [DG.Hom.fiberIn_apply]
    rfl

variable {T}

/-- Theory comparison on the fiber total complex. -/
def wheel (e : T.Hom U) : (Hub u T).Hom (Hub u U) :=
  (op u T).fiberMap (op u U)
    ((flag Q).switch e).total
    ((flag P).switch e).total (op_switch u e)

theorem wheel_apply (e : T.Hom U) (x) :
    wheel u e x =
      (((flag Q).switch e).total x.1, ((flag P).switch e).total x.2) := rfl

theorem wheel_rail (e : T.Hom U) (x) :
    wheel u e (rail u T x) = rail u U (e.eval f.cone x) := by
  rw [wheel_apply,rail_apply,rail_apply,f.view.toFiber_theory_apply]
  exact Prod.ext ((flag Q).switch_aug ..) ((flag P).switch_aug ..)

theorem switch_qi (P : Canopy B X) (e : T.Hom U)
    (ht : ∀ x, (T.obj x).GE 0) (hu : ∀ x, (U.obj x).GE 0) (iso : e.pass.Iso) :
    ((flag P).switch e).total.QI :=
  Slices.Hom.total_qi _ ((flag P).positive T ht) ((flag P).positive U hu)
    (fun _ => iso.vertex e _)

theorem wheel_qi (e : T.Hom U)
    (ht : ∀ x, (T.obj x).GE 0) (hu : ∀ x, (U.obj x).GE 0) (iso : e.pass.Iso) :
    (wheel u e).QI :=
  DG.Hom.fiberMap_qi _ _ _ _ _ (switch_qi Q e ht hu iso) (switch_qi P e ht hu iso)

structure Floor (x : Hub u T) : Prop where
  left : ((flag Q).slices T).Ground x.1
  right : ((flag P).slices T).Ground x.2

theorem floor_flash (x) : Floor u (flash u A x) :=
  ⟨beam_ground ..,beam_ground ..⟩

/-- Witnessing compatibility with a given cone class. -/
def Writes (x : Hub u T) (z : (f.cone.eval T).H) : Prop :=
  ∃ h : (Hub u T).Cycle x, (rail u T).H z = (Hub u T).cl x h

namespace Floor
variable {u}

theorem d {x : Hub u T} (hx : Floor u x) : Floor u ((Hub u T).d x) :=
  ⟨hx.left.d,(hx.left.total (weave u T)).sub hx.right.d⟩

theorem of_wheel_zero {x : Hub u T} (hx : Floor u x) (e : T.Hom U)
    (ht : ∀ x, (T.obj x).GE 0) (iso : e.pass.Iso)
    (h : wheel u e x = 0) : x = 0 :=
  Prod.ext
    (hx.left.of_map_zero ((flag Q).switch e) ((flag Q).positive T ht)
      (fun _ => iso.vertex e _) (congrArg Prod.fst h))
    (hx.right.of_map_zero ((flag P).switch e) ((flag P).positive T ht)
      (fun _ => iso.vertex e _) (congrArg Prod.snd h))

theorem writes_direct {x : Hub u T} (hx : Floor u x) (e : T.Hom U)
    (ht : ∀ x, (T.obj x).GE 0) (hu : ∀ x, (U.obj x).GE 0) (iso : e.pass.Iso) (z) :
    Writes u x z ↔ Writes u (wheel u e x) (e.pass f.cone z) := by
  have comm : (wheel u e).H ((rail u T).H z) =
      (rail u U).H (e.pass f.cone z) :=
    DG.Hom.H_comm (wheel_rail u e) z
  constructor
  · rintro ⟨c,h⟩
    exact ⟨(wheel u e).cycle c,by rw [←comm,h,DG.Hom.H_cl]⟩
  · rintro ⟨c,h⟩
    refine ⟨hx.d.of_wheel_zero e ht iso ((DG.Hom.d_apply₀ _ _).symm.trans c.eq),
      (wheel_qi u e ht hu iso).injective ?_⟩
    rw [comm,h,DG.Hom.H_cl]

/-- Levelwise correspondence on vertical degree-zero classes. -/
def Lines {x : Hub u T} {y : Hub u U} (hx : Floor u x) (hy : Floor u y)
    (r : T.Pass U) : Prop :=
  (∀ n, r (.of ((flag Q).atN n)) (hx.left.part n) = hy.left.part n) ∧
  (∀ n, r (.of ((flag P).atN n)) (hx.right.part n) = hy.right.part n)

theorem lift {x : Hub u T} (hx : Floor u x) (r : T.Pass U) :
    ∃ y : Hub u U, ∃ hy : Floor u y, hx.Lines hy r := by
  obtain ⟨l,gl,el⟩ := hx.left.lift (T := (flag Q).slices U)
    (fun n => r (.of ((flag Q).atN n)))
  obtain ⟨m,gm,em⟩ := hx.right.lift (T := (flag P).slices U)
    (fun n => r (.of ((flag P).atN n)))
  exact ⟨(l,m),⟨gl,gm⟩,el,em⟩

theorem writes_connect {r : T.Pass U} (c : T.Connect U r) :
    ∀ {x : Hub u T} {y : Hub u U} (hx : Floor u x) (hy : Floor u y),
      hx.Lines hy r → ∀ z, Writes u x z ↔ Writes u y (r f.cone z) := by
  induction c with
  | @direct T U e ht hu iso =>
    intro x y hx hy rel z
    have et : wheel u e x = y := Prod.ext
      ((hx.left.total ((flag Q).switch e)).ext hy.left ((flag Q).positive U hu)
        (fun n => (hx.left.map_part _ _).symm.trans (rel.1 n)))
      ((hx.right.total ((flag P).switch e)).ext hy.right ((flag P).positive U hu)
        (fun n => (hx.right.map_part _ _).symm.trans (rel.2 n)))
    rw [← et]
    exact hx.writes_direct e ht hu iso z
  | @comp T U V s r _ _ hs hr =>
    intro x y hx hy rel z
    obtain ⟨m,hm,er⟩ := hx.lift r
    have es : hm.Lines hy s := by
      constructor
      · intro n
        rw [← er.1 n]
        exact rel.1 n
      · intro n
        rw [← er.2 n]
        exact rel.2 n
    exact (hr hx hm er z).trans (hs hm hy es _)
  | @inv T U r _ iso hr =>
    intro x y hx hy rel z
    have er : hy.Lines hx r :=
      ⟨fun n => (Theory.Pass.eq_inv_iff ..).mp (rel.1 n).symm,
        fun n => (Theory.Pass.eq_inv_iff ..).mp (rel.2 n).symm⟩
    rw [hr hy hx er, Theory.Pass.apply_inv]

end Floor

theorem relative_iff (x) (c : (u.fiber A).Cycle x) (z) :
    relative u A ((u.fiber A).cl x c) = z ↔ Writes u (flash u A x) z := by
  rw [relative,read_eq,DG.Hom.H_cl]
  exact ⟨fun h => ⟨_,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩

variable [Finite A]

theorem relative_act (g x) :
    relative u A ((u.fiberAct A g).H x) = B.ga f.cone A g (relative u A x) := by
  obtain ⟨x,c,rfl⟩ := (u.fiber A).exists_cl x
  rw [DG.Hom.H_cl,relative_iff]
  refine (Floor.writes_connect (B.connect_ga A g)
    (floor_flash u A x) (floor_flash u A (u.fiberAct A g x)) ?_ _).mp
      ((relative_iff u A x c _).mp rfl)
  exact ⟨fun n => beam_act Q A n x.1 g, fun n => beam_act P A n x.2 g⟩

theorem absolute_act_of_zero (g x) (h : (u.pull A).H x = 0) :
    absolute Q.full A ((Q.act A g).H x) = B.act Y A g (absolute Q.full A x) := by
  obtain ⟨y,rfl⟩ := ((u.pull A).fiber_les.middle x).mp h
  have comm : (Q.act A g).H ((u.pull A).fiberFst.H y) =
      (u.pull A).fiberFst.H ((u.fiberAct A g).H y) := by
    apply DG.Hom.H_comm
    intro; rfl
  rw [comm,←ι_relative,←ι_relative,relative_act]
  exact ((B.connect_ga A g).natural f.ι _).symm

theorem absolute_act (P : Canopy B X) (A : Type) [CommRing A] [Finite A] (g x) :
    absolute P.full A ((P.act A g).H x) = B.act X A g (absolute P.full A x) := by
  let u : Panel P P 0 := {
    I := Empty
    weight := Empty.elim
    bot := Empty.elim
    top := Empty.elim
    w := fun i => i.elim
    total := by simp
  }
  have z : u.pull A = 0 := by
    ext a
    rw [Panel.pull_apply]
    simp [u]
  apply absolute_act_of_zero u
  rw [z]
  simp

public theorem assembly : Nonempty Readout :=
  ⟨{
    read := absolute
    linear := absolute_linear
    coeff := absolute_coeff
    cup := absolute_cup
    pull := absolute_pull
    traceNet := absolute_trace
    at_zero := at_zero
    at_loop := at_loop
    inj_one := inj_one
    image_one := image_one
    kill_two := kill_two
    action := absolute_act
    rel u A _ _ :=
      ⟨relative u A,relative_linear u A,ι_relative u A,relative_in u A,relative_act u A⟩
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Lens
