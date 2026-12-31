module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Broad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Wear
public import OAI.NumberTheory.Langlands.SGBinPost

/-!
# Tracking proto labels in panel coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open scoped SG
open _root_.Filter Lab Stack Selection

variable {rawFog : UFrame ℕ} [RawFree rawFog]

variable {U : UFrame ℕ} {o : OrdFrame}

namespace Crown

/-- Read the belt tape on an oversized proto label. -/
def tape (c : Crown U o) (A : Lab o.wide) (n s : ℕ) :=
  ((c.belt n).plot (A.seq n)).see s

variable (c : Crown U o) (A B C : Lab o.wide)

def Turns (g : GA (c.broad A) (c.broad B))
    (f : ∀ n, A.seq n → B.seq n) : Prop :=
  ∀ᶠ n in U.f, ∃ h, Shows n g h ∧ ∀ᶠ s in haze.f, ∀ x d i,
    c.tape B n s (h.rep s x) d i = f n (c.tape A n s x d i)

def Zips (g : GA (c.broad A ⋄₉ c.broad B) (c.broad C))
    (f : ∀ n, A.seq n × B.seq n → C.seq n) : Prop :=
  ∀ᶠ n in U.f, ∃ h, Shows n g h ∧ ∀ᶠ s in haze.f, ∀ x d i,
    c.tape C n s (h.rep s x) d i =
      f n (c.tape A n s x.1 d i,c.tape B n s x.2 d i)

variable {A B C}

theorem turns (g : Gate A B) {f} (hf : A.Reps B g f) :
    c.Turns A B (c.broad.map g) f := by
  have t := c.home
  subst U
  filter_upwards [Cabinet.show_for _ (fun n => (c.belt n).functor) g hf,
    hf.bijective_iff.mp g.toEquiv.bijective] with n he hn
  let e : Gate (A.seq n) (B.seq n) := ⟨Equiv.ofBijective _ hn, trivial⟩
  refine ⟨(c.belt n).gate e, he _ (fun _ => rfl), ?_⟩
  filter_upwards [((c.belt n).mark_gate e).ae] with s k x d i
  erw [k]
  exact (c.belt n).see_wire ..

theorem zips (g : Gate (A.prod B) C) {f} (hf : (A.prod B).Reps C g f) :
    c.Zips A B C (c.broad.mul A B ≫₉ c.broad.map g) f := by
  have t := c.home
  subst U
  filter_upwards [c.turns g hf,
    Cabinet.display_mul _ (fun n => (c.belt n).functor) A B,
    showseq (c.broad.mul A B) (c.broad.map g)] with n ⟨h,e,v⟩ y z
  refine ⟨(c.belt n).mul _ _ ≫₉ h, z _ _ y e, ?_⟩
  filter_upwards [v,(((c.belt n).mark_mul (A.seq n) (B.seq n)).seq h.mark).ae]
    with s k u x d i
  erw [u,k]
  exact congrArg (f n) ((c.belt n).see_zip ..)

end Crown

namespace Crown

variable (c : Crown U o.proto)

/-- The ribbon of ordinary registers in stock, even for oversized labels. -/
def ribbon (t : PosReal) := (o.widePart t).sg.seq c.broad

def ribbonBin (s : Slice) :
    SGBin (c.ribbon s.lhs) (c.ribbon s.rhs) (c.ribbon s.total) :=
  (o.wideBin s).post c.broad

variable (t : PosReal)

theorem ribbon_turn {A B : Lab o.wide} (g : Gate A B) {f} (hf : A.Reps B g f) :
    c.Turns (o.widePart t A) (o.widePart t B) ((c.ribbon t).map g)
      (fun n x i => f n (x i)) :=
  c.turns _ (o.reps_widePart_gate t g hf)

theorem ribbon_zip (A B : Lab o.wide) :
    c.Zips (o.widePart t A) (o.widePart t B) (o.widePart t (A.prod B))
      ((c.ribbon t).mul A B) (fun _ x i => (x.1 i,x.2 i)) :=
  c.zips _ (o.reps_widePart_mul t A B)

theorem ribbon_join (s : Slice) (A : Lab o.wide) :
    c.Zips (o.widePart s.lhs A) (o.widePart s.rhs A) (o.widePart s.total A)
      ((c.ribbonBin s).app A) (fun _ x => Slot.join s x.1 x.2) :=
  c.zips _ (o.reps_wideJoin s A)

theorem ribbon_map_finite {A B : Lab o.kit} (g : Gate A B) :
    (c.ribbon t).map (o.enlarge.gate g) = Rack.turn o.loom c t g := rfl

theorem ribbon_mul_finite (A B : Lab o.kit) :
    (c.ribbon t).mul (o.enlarge A) (o.enlarge B) = Rack.mix o.loom c t A B := rfl

theorem ribbon_join_finite (s : Slice) (A : Lab o.kit) :
    (c.ribbonBin s).app (o.enlarge A) = Rack.tie o.loom c s A := rfl

theorem duet {A B C : Lab o.wide} (g : Gate (A.prod B) C) {f}
    (hf : (A.prod B).Reps C g f) :
    c.Zips (o.widePart t A) (o.widePart t B) (o.widePart t C)
      ((c.ribbon t).mul A B ≫₉ (c.ribbon t).map g)
      (fun n x i => f n (x.1 i,x.2 i)) := by
  change c.Zips _ _ _ ((_ ≫₉ _) ≫₉ c.broad.map _) _
  erw [GA.seq_assoc, ← c.broad.map_seq]
  exact c.zips _ ((o.reps_widePart_gate t g hf).comp (o.reps_widePart_mul t A B))

end Crown

open Arith _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack

private lemma reassoc {R : Arith} {G : SG} (r : Regs G R) {X Y Z P : G}
    (f : GA (X ⋄₉ Y) Z) (g : GA Z P) :
    ((r.mulIso _ _).trans (r.iso f)).trans (r.iso g) =
      (r.mulIso _ _).trans (r.iso (f ≫₉ g)) := by
  rw [SGFun.iso_seq]
  apply Row.Iso.ext
  exact Mor.seq_assoc ..

variable {B : Base} [HaveSun] [Full B.R]

/-- In particular the shell mulIso, by setting g the Atlas product. -/
theorem Console.pair_installed (d : Console U B) (E : Finset Nat.Primes)
    {K : LabelKit} (l : Loom K) (c : Crown U l.proto) (t : PosReal)
    {A X Y : Lab K} (g : Gate (A.prod X) Y) :
    (((d.mount E l c).regs t).mulIso A X).trans
      (((d.mount E l c).regs t).iso g) =
      (d.rig.mulIso _ _).trans (d.rig.iso (mix l c t A X ≫₉ turn l c t g)) := by
  erw [mount_mix,mount_turn]
  exact reassoc d.rig (mix ..) (turn ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
