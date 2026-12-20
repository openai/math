module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Adds
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Iso

/-!
# Installation pairs: existence

Both directions preserve literal anchors.

* `t.install`, `t.pair_install`: forward, when colors fresh.
* `t.remove`, `t.pair_remove`: backward, when colors match.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J : Type}

namespace Pins

/-- Keep the indicated pins. -/
@[instance_reducible]
def selectPins (P : Pins I) [Fintype J] (f : J ↪ P.J) : Pins I :=
  ⟨J, P.mat * (QMat.select f).adj⟩

def selectPinsEmb (P : Pins I) [Finite I] [Fintype J] (f : J ↪ P.J) :
    PinEmb (P.selectPins f) P :=
  ⟨.refl _, f, by
    rw [select_emb_refl, QMat.adj_one, QMat.one_mul]; rfl⟩

end Pins

namespace Desk

@[instance_reducible]
def selectPins (d : Desk) [Fintype J] (f : J ↪ d.P.J) : Desk :=
  { d with P := d.P.selectPins f, paint := f.trans d.paint }

def selectPinsEmb (d : Desk) [Fintype J] (f : J ↪ d.P.J) :
    (d.selectPins f).Emb d :=
  ⟨d.P.selectPinsEmb f, fun _ => rfl, fun _ => rfl⟩

/-- Remove a pin list. -/
@[instance_reducible]
def erasePins (d : Desk) (f : J ↪ d.P.J) : Desk :=
  let := Fintype.ofFinite {j // j ∉ Set.range f}
  d.selectPins (offEmb f)

def erasePinsEmb (d : Desk) (f : J ↪ d.P.J) :
    (d.erasePins f).Emb d :=
  let := Fintype.ofFinite {j // j ∉ Set.range f}
  d.selectPinsEmb (offEmb f)

variable [Finite I]

def adds_erase (d : Desk) {R : Pins I} (e : PinEmb R d.P) :
    (d.erasePins e.pin).Adds d e.anc R (e.pin.trans d.paint) :=
  ⟨d.erasePinsEmb e.pin, Function.surjective_id, e, rfl, fun _ => rfl,
    (split_offEmb e.pin).symm⟩

/-- Add pins (retaining colors if fresh). -/
@[instance_reducible]
def addPins (d : Desk) (f : I ↪ d.I) (R : Pins I) (α : R.J ↪ ℕ) : Desk :=
  { d with P := d.P.cat (R.map f), paint := stitch' d.paint α }

def addPinsEmb (d : Desk) (f : I ↪ d.I) (R : Pins I) (α : R.J ↪ ℕ) :
    d.Emb (d.addPins f R α) :=
  ⟨d.P.inl _, fun _ => rfl, stitch'_inl _ _⟩

def addedPins (d : Desk) (f : I ↪ d.I) (R : Pins I) (α : R.J ↪ ℕ) :
    PinEmb R (d.addPins f R α).P :=
  (R.mapEmb f).trans (d.P.inr _)

def adds_add (d : Desk) (f : I ↪ d.I) (R : Pins I) {α : R.J ↪ ℕ}
    (hs : Sep d.paint α) :
    d.Adds (d.addPins f R α) f R α :=
  ⟨d.addPinsEmb _ _ _, Function.surjective_id, d.addedPins .., rfl, stitch'_inr hs,
    Split.inl_inr _ _⟩

end Desk

variable [Finite I] {P R Q : Pins I}

namespace PinSplit

variable (t : PinSplit P R Q)

/-- Add the right pins. Gives an installation pair if their colors are fresh. -/
@[instance_reducible]
def install (α : R.J ↪ ℕ) (c : Ctx P) : Ctx Q where
  toDesk := c.toDesk.addPins c.incl.anc R α
  incl := t.glue
    (c.incl.trans (c.toDesk.addPinsEmb _ _ _).toPinEmb)
    (c.toDesk.addedPins ..) rfl (fun _ _ => Sum.inl_ne_inr)

@[simp] theorem install_incl_anc (α : R.J ↪ ℕ) (c : Ctx P) :
    (t.install α c).incl.anc = c.incl.anc := rfl

@[simp] theorem install_incl_left (α : R.J ↪ ℕ) (c : Ctx P) (i) :
    (t.install α c).incl.pin (t.left.pin i) = .inl (c.incl.pin i) :=
  t.pin.glue_left _ _ _ i

@[simp] theorem install_incl_right (α : R.J ↪ ℕ) (c : Ctx P) (i) :
    (t.install α c).incl.pin (t.right.pin i) = .inr i :=
  t.pin.glue_right _ _ _ i

def pair_install {α : R.J ↪ ℕ} {c : Ctx P} (hs : c.Fresh α) :
    t.Pair α c (t.install α c) where
  toEmb := c.toDesk.addPinsEmb ..
  anc_surj := Function.surjective_id
  comm := by unfold install; simp only [left_glue]
  split := by
    rw [show t.right.pin.trans (t.install α c).incl.pin = .inr from
      Function.Embedding.ext (t.install_incl_right α c)]
    exact Split.inl_inr _ _
  colors := by
    ext i
    change _ = (t.install α c).paint ((t.install α c).incl.pin (t.right.pin i))
    rw [install_incl_right]
    exact (stitch'_inr hs i).symm

/-- Forward existence of installation pair. -/
theorem exists_pair_right {α : R.J ↪ ℕ} {c : Ctx P} (hs : c.Fresh α) :
    ∃ d : Ctx Q, Nonempty (t.Pair α c d) :=
  ⟨_, ⟨t.pair_install hs⟩⟩

section

variable (d : Ctx Q)

/-- Remove the right pins. -/
@[instance_reducible]
def remove : Ctx P where
  toDesk := d.erasePins (t.right.pin.trans d.incl.pin)
  incl := {
    anc := d.incl.anc
    pin := {
      toFun := fun i => ⟨d.incl.pin (t.left.pin i), by
        rintro ⟨j,h⟩; exact t.pin.disj i j (d.incl.pin.injective h.symm)⟩
      inj' := fun _ _ h =>
        t.left.pin.injective (d.incl.pin.injective (congrArg Subtype.val h))
    }
    compat := by
      change (_ * (QMat.select _).adj) * (QMat.select _).adj = _
      rw [QMat.mul_assoc, ← QMat.adj_mul, QMat.select_mul]
      have h := (t.left.trans d.incl).compat
      rw [PinEmb.trans_anc, t.left_anc] at h
      exact h
  }

@[simp] theorem remove_incl_anc : (t.remove d).incl.anc = d.incl.anc := rfl

@[simp] theorem remove_incl_pin (i) :
    ((t.remove d).incl.pin i).val = d.incl.pin (t.left.pin i) := rfl

end

def pair_remove {α : R.J ↪ ℕ} {d : Ctx Q} (h : t.right.pin.trans d.colors = α) :
    t.Pair α (t.remove d) d where
  toEmb := d.erasePinsEmb _
  anc_surj := Function.surjective_id
  comm := by
    apply PinEmb.ext
    · rw [PinEmb.trans_anc, PinEmb.trans_anc, t.left_anc]; rfl
    · rfl
  split := (split_offEmb _).symm
  colors := h.symm

/-- Backward existence of installation pair. -/
theorem exists_pair_left {α : R.J ↪ ℕ} {d : Ctx Q} (h : t.right.pin.trans d.colors = α) :
    ∃ c : Ctx P, Nonempty (t.Pair α c d) :=
  ⟨_, ⟨t.pair_remove h⟩⟩

/-- Up to recoloring any context can be the left side of a pair. -/
theorem exists_pair_iso_left (α : R.J ↪ ℕ) (c : Ctx P) :
    ∃ c' d, Nonempty (t.Pair α c' d) ∧ Nonempty (c.Iso c') := by
  obtain ⟨c',e,h⟩ := c.exists_iso_fresh α
  exact ⟨c',_, ⟨t.pair_install h⟩, e⟩

/-- Up to recoloring any context can be the right side of a pair. -/
theorem exists_pair_iso_right (α : R.J ↪ ℕ) (d : Ctx Q) :
    ∃ c d', Nonempty (t.Pair α c d') ∧ Nonempty (d.Iso d') := by
  obtain ⟨v,hv,_⟩ := extend_fresh t.right.pin α Set.finite_empty
  obtain ⟨d',e,rfl⟩ := d.exists_iso_colors v
  exact ⟨_, d', ⟨t.pair_remove hv⟩, e⟩

end PinSplit
end OAI.NumberTheory.BSD.RADCOM.C10
