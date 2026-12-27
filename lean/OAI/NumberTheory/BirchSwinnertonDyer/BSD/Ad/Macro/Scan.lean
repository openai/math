module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Station
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Flags

/-!
Representatives for digits. Sky restriction models macroscopic digits.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I α : Type} {e : Macro I}
variable {A B C : Strip I α}

lemma Low.exists_split (h : e.Low B A) : ∃ C, e.Split A B C := by
  use fun i t => (A i t).upper (B i t).hi
  filter_upwards [h] with i hi
  intro t
  refine ⟨(hi.2 t).symm, ?_, rfl⟩
  beta_reduce
  rw [Band.upper_lo, min_eq_left (hi.1 t).2]
  exact (max_eq_right ((hi.2 t).ge.trans (B i t).le)).symm

lemma High.exists_split (h : e.High C A) : ∃ B, e.Split A B C := by
  use fun i t => (A i t).lower (C i t).lo
  filter_upwards [h] with i hi
  intro t
  refine ⟨rfl, ?_, (hi.2 t).symm⟩
  beta_reduce
  rw [Band.lower_hi, min_eq_left ((C i t).le.trans (hi.1 t).2)]
  exact max_eq_right (hi.1 t).1

variable [Finite α]

lemma Obj.Rep.digits {x : e.Obj A.L} {p : e.Flock A.L}
    (hx : x.Rep p) (hb : e.Fits B A) :
    (x.digits B).Rep (fun i => (p i).restrict (B i)) := by
  let E : Strip I α := fun i t => (A i t).lower (B i t).lo
  have g (i) : Labels.Split (A i) (E i) ((A.via B) i) := fun _ => Band.split ..
  have t : (x.ins _).Rep (fun i => (p i).tail (g i).equiv) :=
    hx.tail E.L (hb.via_high.toWire.mono fun i hi =>
      ⟨(g i).flag, AddMonoidHom.ext (fun a => (hi a).symm), rfl⟩)
  obtain ⟨C,k⟩ := hb.via_low.exists_split
  refine t.head C.L ?_
  filter_upwards [k, hb.via_low.toWire] with i h hi
  exact ⟨h.flag, AddMonoidHom.ext (fun a => (hi a).symm), ((p i).restrict_eq (g i) h).symm⟩


section
variable {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable {x y : e.Obj X} {p q : e.Flock X}

lemma Obj.Rep.low (hx : x.Rep p) (hy : y.Rep q) :
    (x ⊓ y).Rep (fun i => (p i).low (q i)) := by
  rw [Obj.inf_def]
  exact (hx.tensor hy).head X (Eventually.of_forall fun i => ⟨Flag.diff _,rfl,rfl⟩)

lemma Obj.Rep.high (hx : x.Rep p) (hy : y.Rep q) :
    (x ⊔ y).Rep (fun i => (p i).high (q i)) := by
  rw [Obj.sup_def]
  exact (hx.tensor hy).tail X (Eventually.of_forall fun i => ⟨Flag.diff _,rfl,rfl⟩)

lemma Obj.Rep.clip (hx : x.Rep p) (J : Span) :
    (x.clip J.lo J.hi).Rep (fun i => (p i).clip J) :=
  (hx.high (Obj.rep_anchor e X _)).low (Obj.rep_anchor e X _)

end

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
