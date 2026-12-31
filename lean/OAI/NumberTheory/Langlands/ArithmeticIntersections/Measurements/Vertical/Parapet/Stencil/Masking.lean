module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Funds

/-!
Realizing stencils over a world.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Stencil

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {a : Apt N} {w v : World D} {τ : ℝ}

/-- Residual signal given a choice of fresh variables. -/
def tail {s : Stencil} (X : Raw p Ls) (C : Cloth w s.rack.loom) :=
  X - ∑ j, C.x j

/-- The head requests, to be bought together with the arms. -/
def body {s : Stencil} (X : Raw p Ls) (T : Rig w a s.rack) (τ : ℝ) : D.Basket :=
  s.head.lot D a T.m (tail X T.c) τ

/-- Good choice of pace over a good input. -/
structure Ready (s : Stencil) (X : Raw p Ls) (T : Rig w a s.rack) : Prop where
  input : Rides w X s.r s.d
  rig : T.Ready
  late : s.head.Late (T.c.over 0) a T.m (tail X T.c)

variable {s : Stencil} {X : Raw p Ls} {T : Rig w a s.rack}

private lemma mild (C : Cloth w s.rack.loom) (h : w.Open X) :
    C.Mild (tail X C) := by
  unfold tail
  generalize (Finset.univ : Finset (Fin s.n)) = S
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty, sub_zero]; exact C.mild_of_open h
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,add_comm,sub_add_eq_sub_sub]
    exact ih.sub (C.mild_x i)

variable [Engine] [Nontrivial N]

lemma tail_rides (hx : Rides w X s.r s.d) (C : Cloth w s.rack.loom) (ht : τ ≤ 0) :
    Rides (C.over τ) (tail X C) s.r (s.d + τ) :=
  ((hx.up (C.le_over τ)).mono le_rfl le_rfl (add_le_of_nonpos_right ht)).sub
    (Rides.sum (r := s.r) fun j _ => C.rails τ j)

lemma tail_zero (hx : Rides w X s.r s.d) (C : Cloth w s.rack.loom) :
    Rides (C.over 0) (tail X C) s.r s.d := by simpa using tail_rides hx C le_rfl

lemma Ready.ok (h : s.Ready X T) : T.AddOn (body X T) where
  legal ht := s.head.legal (tail_rides h.input T.c ht)
  taxes ht := s.head.taxes (mild T.c (h.input.live 0).isOpen) ht _

lemma ready_along (hx : Rides w X s.r s.d) (a : Apt N) (C : Cloth w s.rack.loom) :
    ∀ᶠ m in D.diagonal, s.Ready (a := a) X ⟨C,m⟩ :=
  ((Rig.ready_along a C).and (s.head.late (tail_zero hx C) a)).mono fun _ h => ⟨hx,h.1,h.2⟩

theorem exists_ready (hx : Rides w X s.r s.d) (a : Apt N) :
    ∃ T : Rig w a s.rack, s.Ready X T :=
  let ⟨C⟩ := Cloth.nonempty w s.rack.loom_good
  let ⟨_,h⟩ := (ready_along hx a C).exists
  ⟨_,h⟩

/-- World with the literal mask purchased. -/
def Ready.run (h : s.Ready X T) : World D :=
  h.ok.run le_rfl

lemma Ready.le_run (h : s.Ready X T) : w ≤ h.run :=
  (h.ok.done le_rfl).le

variable (M) [Good M]

lemma Ready.yields (h : s.Ready X T) (ht : τ ≤ 0) (p : T.Done (body X T) τ v) :
    Posted M a v (tail X T.c) (fun q => s.head.ask s.d q + τ) :=
  s.head.yields M ((tail_rides h.input T.c ht).up p.over) h.rig.fast p.head

lemma sum_target (h : T.Ready) (p : T.Active 0 v) :
    (∑ j, T.c.x j) ∈ funds M a v s.target :=
  (funds M a v s.target).sum_mem (fun j _ =>
    ⟨(p.rides j).live 0,(p.post h M j).mono (s.low_arm 0 j (Nat.zero_le _))⟩)

theorem Ready.attain (h : s.Ready X T) : Posted M a h.run X s.target := by
  have p := h.ok.done le_rfl
  suffices Posted M a h.run (tail X T.c + ∑ j, T.c.x j) s.target by simpa [tail]
  exact ((funds M a h.run s.target).add_mem
    ⟨((tail_zero h.input T.c).up p.over).live 0,(h.yields M le_rfl p).mono
      (by simp only [add_zero]; exact s.low_head 0)⟩
    (sum_target M h.rig p.toActive)).2

end Stencil

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
