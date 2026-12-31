module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Car.Trip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Moving shifted backgrounds
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Arith Clips Folio
open scoped PrimeCentral

variable {B : Base} {N L I S : Type} {α β : Shape}
variable [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

variable [Finite I] [Finite L] [Nontrivial N]

namespace Car
variable (x : Car B L I α β)

theorem blend_localTag {ι : Type} [Finite ι] (w : Weight ι)
    {F : Format S I} (g : S → Apt N)
    (z : ι → x.Layout S) (u : x.Layout S) (he : u = w.bary z)
    (p : Nat.Primes) (i : X.world p)
    (hz : ∀ j, x.Visits F (z j) p) (hu : x.Visits F u p) :
    (X.localD p i).Blend w (x.localTag X p i (x.seat F g u))
      (fun j => x.localTag X p i (x.seat F g (z j))) := by
  obtain ⟨a, b, n⟩ := exists_pair_ne N
  let v : Apt N := ⟨a, b, n⟩
  let M : Moving (B.prime p).L N L :=
    ⟨x.fromPorts, x.toPorts, _, _, x.hall F, Flex.home _ _ v g,
      fun l i => atPlace (post B p) (x.print l i)⟩
  have k t : x.localTag X p i (x.seat F g t) =
      M.eval (X.localD p i) (x.expand t) := by
    erw [Moving.eval]
    erw [t.format F v g]
    rfl
  simp_rw [k]
  refine (X.localD p i).blend_moving w M _
    (fun j => (hz j).legal) ?_ hu.legal
  rw [he]
  exact w.bary_map z Flex.expand

def up (d : x.Seat N) (t : ℝ) : x.Seat N :=
  { d with
    src := fun j => d.src j + t, tgt := fun j => d.tgt j + t,
    format := d.format.map (higher t) }

def scale (d : x.Seat N) (t : ℝ) : x.Seat N :=
  ⟨t • d.src, t • d.tgt, d.format.map (Book.dilate t),
    t • d.score, t • d.inp, t • d.out⟩

omit [Nontrivial N]

private lemma pins_map (A : Bank) (r : A.pos → ℝ) (m : Book N → Book N)
    (u : A.pos → ℝ) (h : ∀ i, m (0, r i) = (0, u i)) :
    (A.pinsAt (RayStar N) r).map m = A.pinsAt (RayStar N) u := by
  simp only [Bank.pinsAt, Bank.sites, pins, Format.map_pi, Format.map_single, h]

variable {x} {d : x.Seat N}

theorem vert_localTag (t : ℝ) (p : Nat.Primes) (i : X.world p) (h : x.ValidAt p d) :
    (X.localD p i).vert t (x.localTag X p i d) = x.localTag X p i (x.up d t) := by
  have legal : Legal (C := (B.prime p).L) Bundle.BoundedSlopes
      ((x.Pg p).ports d.src) ((x.Qg p).ports d.tgt) d.framed d.charge
      (fun l j => atPlace (post B p) (x.print l j)) := by
    erw [show (fun l j => atPlace (post B p) (x.print l j)) =
        fun l => stamp (x.Pg p).base (x.Qg p).base (x.spec p l)
      from funext fun _ => funext fun _ => x.P.show_print ..]
    exact ⟨x.P.bounded, x.Q.bounded, (Flex.sites_score _ _).prod
      (h.scores.prod (Flex.sites_score _ _).neg),
      fun l => (charge_ok d (C := (B.prime p).L) (good := Bundle.BoundedSlopes)
        (x.Pg p).base (x.Qg p).base (f := x.spec p l)
        ⟨x.P.bounded, x.Q.bounded, h.scores, h.runs l⟩).runs⟩
  have fmt : d.framed.map (higher t) = (x.up d t).framed := by
    rw [Ticket.framed, Format.map_prod, Format.map_prod,
      pins_map x.a d.src (higher t) (fun j => d.src j + t) (by intros; rfl),
      pins_map x.b d.tgt (higher t) (fun j => d.tgt j + t) (by intros; rfl)]
    rfl
  rw [localTag, (X.localD p i).vert_token legal, fmt]
  simp only [Ports.mapTime]
  rw [Ports.vectors_eq, Ports.vectors_eq]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem scale_localTag (T : Station X) (t : ℝ) (h : x.Valid d)
    (p : Nat.Primes) (i : X.world p) :
    T.play h.play t p i = x.localTag X p i (x.scale d t) := by
  have fmt : d.framed.map (Book.dilate t) = (x.scale d t).framed := by
    rw [Ticket.framed, Format.map_prod, Format.map_prod,
      pins_map x.a d.src (Book.dilate t) (t • d.src) (by intros; rfl),
      pins_map x.b d.tgt (Book.dilate t) (t • d.tgt) (by intros; rfl)]
    rfl
  have cost : (fun j => t * d.charge j) = (x.scale d t).charge := by
    ext
    simp [Ticket.charge, Bank.charge, Bank.score, scale, Finset.mul_sum, mul_add]
  rw [Station.play]
  simp only [Valid.play, Ports.mapTime, fmt, cost]
  rw [Ports.vectors_eq, Ports.vectors_eq]
  rfl

omit [Finite I] [Finite L]

private lemma retime {C : Ac.{0}} [Tensor C] {A D : Ports C} {f}
    (h : Directed.Runs A D f) (g : ℝ → ℝ) (hg : Monotone g) :
    Directed.Runs (A.retime (g ∘ A.time)) (D.retime (g ∘ D.time)) f := by
  have s := h.mapTime hg
  simp only [Ports.mapTime] at s
  rw [Ports.vectors_eq, Ports.vectors_eq] at s
  exact s

theorem ValidAt.up {p} (h : x.ValidAt p d) (t : ℝ) :
    x.ValidAt p (x.up d t) :=
  ⟨fun l i => retime (h.runs l i) (· + t) (fun _ _ e => add_le_add_left e _), h.scores.map _⟩

omit [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

theorem Valid.up (h : x.Valid d) (t : ℝ) :
    x.Valid (x.up d t) :=
  ⟨fun l i => retime (h.runs l i) (· + t) (fun _ _ e => add_le_add_left e _), h.scores.map _⟩

theorem Valid.scale (h : x.Valid d) {t : ℝ} (ht : 0 ≤ t) :
    x.Valid (x.scale d t) :=
  ⟨fun l i => retime (h.runs l i) (t * ·) (fun _ _ e => mul_le_mul_of_nonneg_left e ht),
    (h.scores.mul t).map _⟩

end Car
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
