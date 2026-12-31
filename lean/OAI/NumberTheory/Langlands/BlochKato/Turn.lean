module

public import OAI.NumberTheory.Langlands.BlochKato.Plan

/-!
# Turning ordinary scripts

Exchange orientations for a surface and its plans (swap the axes and
invert the relative coordinate).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A A' : Lab finiteKit}

namespace Surface

variable (B)

/-- Twisting for exchange of axes. -/
def turn : LHom B.D B.D where
  toFun d := B.make (B.age d).check (fun i => B.side (!i) d)
  map_add' _ _ := by apply B.extDiv <;> simp
  map_smul' _ _ := by apply B.extDiv <;> simp
  map_sup' _ _ := by apply B.extDiv <;> simp
  map_inf' _ _ := by apply B.extDiv <;> simp

@[simp] theorem age_turn (d) : B.age (B.turn d) = (B.age d).check := B.age_make ..
@[simp] theorem side_turn (i d) : B.side i (B.turn d) = B.side (!i) d := B.side_make ..

@[simp] theorem turn_turn (d) : B.turn (B.turn d) = d := by
  apply B.extDiv <;> simp

@[simp] theorem turn_rel (f) : B.turn (B.rel f) = B.rel f.check := by
  apply B.extDiv <;> simp

@[simp] theorem turn_axis (i a) : B.turn (B.axis i a) = B.axis (!i) a := by
  refine B.extDiv (by simp) (fun j => ?_)
  cases i <;> cases j <;> simp

@[simp] theorem deg_turn (d i) : B.D.deg (B.turn d) i = B.D.deg d (!i) := by
  cases i <;> simp [deg_eq]

theorem Short.check {f : Age G} (h : Short f) : Short f.check := by
  obtain ⟨a,b,hab,hf⟩ := h
  refine ⟨-b,-a,by linarith,hf.check.mono ?_⟩
  rintro t ⟨(h : a ≤ -t),(h' : -t ≤ b)⟩
  constructor <;> linarith

variable {B}

theorem Slot.turn {d} (h : B.Slot d) : B.Slot (B.turn d) := by
  cases h with
  | rel hf hw =>
    rw [turn_rel]
    exact .rel (by simpa using Age.check_mono hf) hw.check
  | axis i hp hx =>
    rw [turn_axis]
    exact .axis _ hp hx

end Surface

namespace Script

def flip (s : Script B.D A) : Script B.D A := fun a b => B.turn (s a b)

variable (s : Script B.D A)

@[simp] theorem flip_flip : s.flip.flip = s := by funext a b; exact B.turn_turn _

@[simp] theorem flip_zero : (0 : Script B.D A).flip = 0 := by
  funext a b; exact map_zero B.turn

@[simp] theorem flip_add (t) : (s + t).flip = s.flip + t.flip := by
  funext a b; exact map_add _ _ _

@[simp] theorem flip_rel (z) :
    s.flip.rel z = Age.u z⁻¹ • s.rel z⁻¹ := by
  funext a b
  simp [rel, flip, Age.check_apply]

@[simp] theorem flip_axis (i p z) : s.flip.axis i p z = s.axis (!i) p z := by
  funext a b
  simp [axis, flip]

@[simp] theorem flip_relOnly : s.flip.relOnly = s.relOnly.flip := by
  funext a b; simp [relOnly, flip]

@[simp] theorem flip_axisOnly (i) : s.flip.axisOnly i = (s.axisOnly (!i)).flip := by
  funext a b; simp [axisOnly, flip]

@[simp] theorem flip_single (d : B.D) (t : Tone A) :
    (single d t).flip = single (B.turn d) t := by
  funext a b; simp [single, flip]

@[simp] theorem flip_chart {ι : Type} [Fintype ι] (d : ι → B.D) (t : ι → Tone A) :
    (chart d t).flip = chart (fun i => B.turn (d i)) t := by
  funext a b; simp [chart, single, flip, Finset.sum_apply]

variable {s}

theorem Good.turn {ι : Type} {d : ι → B.D} {t : ι → Tone A} (h : Good d t) :
    Good (fun i => B.turn (d i)) t where
  slot i := (h.slot i).turn
  sep _ _ hij := by dsimp only; rw [← map_inf, h.sep hij, map_zero]
  tone := h.tone

theorem Valid.flip (h : s.Valid) : s.flip.Valid := by
  obtain ⟨ι, inst, d, t, h, rfl⟩ := h
  rw [flip_chart]
  exact h.turn.valid

end Script

namespace Remote

variable (R : Remote B X)

def unflipRefs (z : R.flip.Refs A) : R.Refs A
  | false => z true
  | true => z false

@[simp] theorem flipRefs_unflipRefs (z : R.flip.Refs A) :
    R.flipRefs (R.unflipRefs z) = z := by funext i; cases i <;> rfl

@[simp] theorem unflipRefs_flipRefs (z : R.Refs A) :
    R.unflipRefs (R.flipRefs z) = z := by funext i; cases i <;> rfl

@[simp] theorem value_unflip (i) (z : R.flip.Refs A) (x) :
    R.value i (R.unflipRefs z) x = R.flip.value (!i) z x := by cases i <;> rfl

end Remote

variable {R : Remote B X}

namespace Act

def flip (m : Act R A) : Act R.flip A :=
  ⟨m.s.flip, R.flipRefs m.rig⟩

def unflip (m : Act R.flip A) : Act R A :=
  ⟨m.s.flip, R.unflipRefs m.rig⟩

@[simp] theorem flip_unflip (m : Act R.flip A) : m.unflip.flip = m := by
  simp [unflip, flip]

@[simp] theorem unflip_flip (m : Act R A) : m.flip.unflip = m := by
  simp [unflip, flip]

theorem Valid.flip {m : Act R A} (h : m.Valid) : m.flip.Valid := Script.Valid.flip h

theorem Valid.unflip {m : Act R.flip A} (h : m.Valid) : m.unflip.Valid := Script.Valid.flip h

end Act

namespace Plan

@[instance_reducible] def flip (P : Plan R A) : Plan R.flip A where
  L i := P.L (!i)
  rel := P.rel.flip
  axis i k := (P.axis (!i) k).flip
  rig := R.flipRefs P.rig

@[simp] theorem flip_cell (P : Plan R A) (k : P.flip.both) :
    P.flip.cell k = (P.cell (k.2,k.1)).flip := by
  refine Act.ext ?_ rfl
  simp [cell, flip, Act.flip]
  exact add_right_comm ..

theorem Valid.flip {P : Plan R A} (h : P.Valid) : P.flip.Valid where
  rel := h.rel.flip
  axis i k := (h.axis (!i) k).flip
  relOnly := by simpa [Plan.flip] using congrArg Script.flip h.relOnly
  axisOnly i k := by simpa [Plan.flip] using congrArg Script.flip (h.axisOnly (!i) k)

@[instance_reducible] def unflip (P : Plan R.flip A) : Plan R A where
  L i := P.L (!i)
  rel := P.rel.flip
  axis i k := (P.axis (!i) k).flip
  rig := R.unflipRefs P.rig

@[simp] theorem unflip_cell (P : Plan R.flip A) (k : P.unflip.both) :
    P.unflip.cell k = (P.cell (k.2,k.1)).unflip := by
  refine Act.ext ?_ rfl
  simp [cell, unflip, Act.unflip]
  exact add_right_comm ..

theorem Valid.unflip {P : Plan R.flip A} (h : P.Valid) : P.unflip.Valid where
  rel := h.rel.flip
  axis i k := (h.axis (!i) k).flip
  relOnly := by simpa [Plan.unflip] using congrArg Script.flip h.relOnly
  axisOnly i k := by simpa [Plan.unflip] using congrArg Script.flip (h.axisOnly (!i) k)

end Plan

end OAI.NumberTheory.Langlands.BlochKato
