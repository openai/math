module

public import OAI.NumberTheory.BSD.C07.Spin.Motion
public import OAI.NumberTheory.BSD.C07.Spin.Axes
public import OAI.NumberTheory.BSD.C07.Pair.Plus.VoiceValid
public import OAI.NumberTheory.BSD.Cat.Pairing

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.Spin
open C07

variable {C D : Stage} {F : AddFun C D}

namespace GVoice

variable {X Y : ℚ → C.Obj}

/-- Valid gated voice. The gates are a commuting family of intertwining
idempotents (need not be Boolean in the gate index). -/
structure Valid (v : GVoice X) (E : Geo) (K : C.Scalars Kalg) (i : Axis) (p : Set ℚ) : Prop where
  voice : v.toVoice.Valid E K i p
  idem (A) {d} (hd : d ∈ p) :
    v.gate A d ∘ₒ v.gate A d = v.gate A d
  comm (A B) {d} (hd : d ∈ p) :
    v.gate A d ∘ₒ v.gate B d = v.gate B d ∘ₒ v.gate A d
  gate (A) : v.toVoice.Intertwines v.toVoice E i p (v.gate A)

/-- Intertwines the action and gates. -/
structure Intertwines (v : GVoice X) (w : GVoice Y) (E : Geo) (i : Axis) (p : Set ℚ)
    (f : ∀ d, X d ⟶ₒ Y d) : Prop where
  voice : v.toVoice.Intertwines w.toVoice E i p f
  gate (A) {d} (hd : d ∈ p) : Sq (f d) (f d) (v.gate A d) (w.gate A d)

end GVoice

namespace GDuet

variable {X Y : ℚ → ℚ → C.Obj}

/-- Valid gated duet. -/
structure Valid (u : GDuet X) (E : Geo) (K : C.Scalars Kalg) (i j : Axis)
    (p r : Set ℚ) : Prop where
  duet : u.toDuet.Valid E K i j p r
  idem (A) {d} (hd : d ∈ p) {e} (he : e ∈ r) :
    u.gate A d e ∘ₒ u.gate A d e = u.gate A d e
  comm (A B) {d} (hd : d ∈ p) {e} (he : e ∈ r) :
    u.gate A d e ∘ₒ u.gate B d e = u.gate B d e ∘ₒ u.gate A d e
  gate (A) : u.toDuet.Intertwines u.toDuet E i j p r (u.gate A)

/-- Intertwines both actions and the gates. -/
structure Intertwines (u : GDuet X) (v : GDuet Y) (E : Geo) (i j : Axis) (p r : Set ℚ)
    (f : ∀ d e, X d e ⟶ₒ Y d e) : Prop where
  duet : u.toDuet.Intertwines v.toDuet E i j p r f
  gate (A) {d} (hd : d ∈ p) {e} (he : e ∈ r) :
    Sq (f d e) (f d e) (u.gate A d e) (v.gate A d e)

end GDuet

/-- A mosaic: a gated duet per gate, compatible with binary splitting. -/
structure Mosaic.Valid (M : Mosaic C) (E : Geo) (K : C.Scalars Kalg) : Prop where
  act (A) : (M.act A).Valid E K x z M.p M.r
  one (A B : Gate) (h : A.val ⊆ B.val) {d} (hd : d ∈ M.p) {e} (he : e ∈ M.r) :
    (M.act A).gate B d e = (M.obj A d e).id
  zero (A B : Gate) (h : Disjoint A.val B.val) {d} (hd : d ∈ M.p) {e} (he : e ∈ M.r) :
    (M.act A).gate B d e = 0
  split (A B : Gate) :
    ∃ f g,
      (M.act (A.cap B)).Intertwines (M.act A) E x z M.p M.r f ∧
      (M.act (A.minus B)).Intertwines (M.act A) E x z M.p M.r g ∧
      ∀ d ∈ M.p, ∀ e ∈ M.r,
        Injective (f d e) ∧ Injective (g d e) ∧
        Disjoint (f d e).range (g d e).range ∧
        (f d e).range ⊔ (g d e).range = ⊤

/-- Reindex. Mainly to interpolate between `v` and `v.shift` when
`φ` varies between `id` and a translation. -/
def GVoice.reparam {X : ℚ → C.Obj} (v : GVoice X) (φ : ℚ → ℚ) :
    GVoice (fun d => X (φ d)) where
  op d e := v.op (φ d) (φ e)
  gate A d := v.gate A (φ d)

namespace Motion

/-- Preservation of validity of gated Voices on the vertical axis;
preservation of intertwining (also with translations of the widths). -/
structure Valid (m : Motion F) (E : Geo) (K : C.Scalars Kalg) (L : D.Scalars Kalg) : Prop where
  maps {p} {X : ℚ → C.Obj} {v : GVoice X}
    (hv : v.Valid E K x p) : (m.play p v).Valid E L x p
  natural_shift {p q} {X Y : ℚ → C.Obj} {v : GVoice X} {w : GVoice Y} {s}
    (hv : v.Valid E K x p) (hw : w.Valid E K x q)
    (h : ∀ d ∈ p, d+s ∈ q)
    {f} (hf : v.Intertwines (w.shift s) E x p f) :
    (m.play p v).Intertwines ((m.play q w).shift s) E x p (fun d => F.map (f d))

/-- Motions which may both be applied, on the first and second axes,
respectively (both vertical). -/
def Concurrent (m n : Motion F) (E : Geo) (K : C.Scalars Kalg) (L : D.Scalars Kalg) : Prop :=
  ∀ {p r} {X : ℚ → ℚ → C.Obj} {u : GDuet X},
    u.Valid E K x x p r → (m.both n p r u).Valid E L x x p r

/-- Playing with an extra tensor factor. -/
def Passenger [C.Tensor] [D.Tensor] (m : Motion F)
    (E : Geo) (K : C.Scalars Kalg) {H : AddFun C D} (pair : F.Pairing F H) : Prop :=
  ∀ {p} {X : ℚ → C.Obj} {v : GVoice X}, v.Valid E K x p →
    ∀ Y : C.Obj, (m.play p (v.push Y.tensRight)).Intertwines
      ((m.play p v).push (H.obj Y).tensRight) E x p
      (fun d => (pair.iso (X d) Y).hom)

variable {m : Motion F} {E : Geo} {K : C.Scalars Kalg} {L : D.Scalars Kalg}
variable {p q : Set ℚ} {X Y : ℚ → C.Obj} {v : GVoice X} {w : GVoice Y}

theorem Valid.natural_reparam (hm : m.Valid E K L)
    (hv : v.Valid E K x p) (hw : w.Valid E K x q)
    {φ : ℚ → ℚ} {s} (hφ : ∀ d, φ d = d+s)
    (h : ∀ d ∈ p, φ d ∈ q)
    {f} (hf : v.Intertwines (w.reparam φ) E x p f) :
    (m.play p v).Intertwines ((m.play q w).reparam φ) E x p (fun d => F.map (f d)) := by
  have : φ = fun d => d+s := funext hφ
  subst φ
  exact hm.natural_shift hv hw h hf

theorem Valid.natural (hm : m.Valid E K L)
    (hv : v.Valid E K x p) (hw : w.Valid E K x q)
    (h : p ⊆ q)
    {f} (hf : v.Intertwines w E x p f) :
    (m.play p v).Intertwines (m.play q w) E x p (fun d => F.map (f d)) :=
  hm.natural_reparam (φ := id) hv hw (fun d => (add_zero d).symm) (fun _ hd => h hd) hf

end Motion
end OAI.NumberTheory.BSD.Spin
