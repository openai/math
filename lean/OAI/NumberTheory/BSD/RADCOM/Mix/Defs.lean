module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Frame
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Base
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Defs
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Mix Sheet

/-- A family of pencils with literal multiplier action (only used
for increments supported on marker axes). -/
structure Mix (T : Tower) (W : Coh) (a : ℕ) where
  pen : Frame a → Pen T W.C
  act : Frame a → HMat ℕ → HMat ℕ → LitMult T.E → W.G.Arr
  act_typed (b Q R m) :
    act b Q R m :ₒ W.η.ob ((pen b).obj Q) ⟶ W.η.ob ((pen b).obj R)

namespace Mix

variable {a : ℕ} {T : Tower} {W : Coh}

namespace Frame

variable {b c : Frame a} {Q : HMat ℕ}

/-- The domain of the mixed horizontal system. -/
structure OK (b : Frame a) (Q : HMat ℕ) : Prop where
  valid : b.Valid
  width : Q.Width b.axes
  pd : Q.PosDefOn b.mark

def dom (b : Frame a) := mixedDom b.mark b.aux 0

lemma mem_dom : Q ∈ b.dom ↔ Q.Width b.axes ∧ Q.PosDefOn b.mark := by
  simp only [dom, mem_mixedDom, sub_zero, axes]

lemma ok_iff : b.OK Q ↔ b.Valid ∧ Q ∈ b.dom := by
  rw [mem_dom]
  exact ⟨fun h => ⟨h.valid, h.width, h.pd⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

lemma OK.dom (h : b.OK Q) : Q ∈ b.dom := (ok_iff.mp h).2

lemma OK.on (h : b.OK Q) : Q.On b.axes := h.width.on

lemma OK.allowed (h : b.OK Q) : Q.Allowed := h.width.allowed

def colors (b : Frame a) : Set ℝ := Nat.cast '' b.axes

lemma Apart.colors (h : b.Apart c) : Disjoint b.colors c.colors := by
  rw [Set.disjoint_left]
  rintro x ⟨m,hm,rfl⟩ ⟨n,hn,he⟩
  obtain rfl : n = m := by exact_mod_cast he
  exact Finset.disjoint_left.mp h.disj hm hn

end Frame

variable (M : Mix T W a)

abbrev obj (b : Frame a) := (M.pen b).obj

lemma act_on (b Q R m) :
    M.act b Q R m :ₒ W.η.ob (M.obj b Q) ⟶ W.η.ob (M.obj b R) :=
  M.act_typed ..

@[simp] lemma src_act (b Q R m) : (M.act b Q R m).src = W.η.ob (M.obj b Q) :=
  (M.act_on ..).src

@[simp] lemma tgt_act (b Q R m) : (M.act b Q R m).tgt = W.η.ob (M.obj b R) :=
  (M.act_on ..).tgt

/-- Pencil module and strict tensor laws. -/
class Laws [W.Strict] : Prop where
  supp {b} : Frame.Valid b → (M.pen b).supp = b.axes
  dom {b} : Frame.Valid b → (M.pen b).dom = b.dom
  ex {b} : Frame.Valid b → (M.pen b).Ex
  bundle {b Q} : Frame.OK b Q → W.Bundle (M.obj b Q)
  colors {b Q} : Frame.OK b Q → (M.obj b Q).Colors b.colors
  unit : M.obj ⊥ 0 = 1
  obj_add {b c Q R} :
    Frame.Apart b c → b.OK Q → c.OK R →
    M.obj (b⊔c) (Q+R) = M.obj b Q * M.obj c R
  map_mul {b c Q Q' R R' s t} :
    Frame.Apart b c → b.OK Q → b.OK Q' → c.OK R → c.OK R' →
    s ∈ T.H (Q'-Q) → t ∈ T.H (R'-R) →
    (M.pen (b⊔c)).map (Q+R) (Q'+R') (s*t) =
      (M.pen b).map Q Q' s * (M.pen c).map R R' t

class Linear [W.C.Linear KB] : Prop where
  linear {b} : Frame.Valid b → (M.pen b).Linear

section
variable [W.C.Linear KB] [M.Linear]

lemma linear {b} : Frame.Valid b → (M.pen b).Linear :=
  Linear.linear (M := M)
end

variable [W.Strict] [M.Laws]

lemma supp {b} : Frame.Valid b → (M.pen b).supp = b.axes :=
  Laws.supp (M := M)

lemma dom {b} : Frame.Valid b → (M.pen b).dom = b.dom :=
  Laws.dom (M := M)

lemma ex {b} : Frame.Valid b → (M.pen b).Ex :=
  Laws.ex (M := M)

lemma bundle {b Q} : Frame.OK b Q → W.Bundle (M.obj b Q) :=
  Laws.bundle (M := M)

lemma colors {b Q} : Frame.OK b Q → (M.obj b Q).Colors b.colors :=
  Laws.colors (M := M)

lemma unit : M.obj ⊥ 0 = 1 :=
  Laws.unit (M := M)

lemma obj_add {b c Q R} :
    Frame.Apart b c → b.OK Q → c.OK R →
    M.obj (b⊔c) (Q+R) = M.obj b Q * M.obj c R :=
  Laws.obj_add (M := M)

lemma map_mul {b c Q Q' R R' s t} :
    Frame.Apart b c → b.OK Q → b.OK Q' → c.OK R → c.OK R' →
    s ∈ T.H (Q'-Q) → t ∈ T.H (R'-R) →
    (M.pen (b⊔c)).map (Q+R) (Q'+R') (s*t) =
      (M.pen b).map Q Q' s * (M.pen c).map R R' t :=
  Laws.map_mul (M := M)

variable {b c : Frame a} {Q R : HMat ℕ}

lemma mem_dom (hb : b.Valid) : Q ∈ (M.pen b).dom ↔ b.OK Q := by
  rw [M.dom hb, Frame.ok_iff]
  exact ⟨fun h => ⟨hb,h⟩, And.right⟩

lemma Frame.OK.mem (h : b.OK Q) : Q ∈ (M.pen b).dom :=
  (M.mem_dom h.valid).mpr h

lemma all_bundle (hb : b.Valid) : (M.pen b).All W.Bundle :=
  fun _ h => M.bundle ((M.mem_dom hb).mp h)

lemma apart (hd : b.Apart c) (h : b.OK Q) (k : c.OK R) :
    (M.obj b Q).Apart (M.obj c R) :=
  (M.colors h).apart (M.colors k) hd.colors

/-- Required lane inputs for constructing a mixed system. -/
structure Seed [W.C.Linear KB] (A : Lane a → Pen T W.C) : Prop where
  supp (l) : (A l).supp = μsupp {l}
  dom (l) : (A l).dom = Pen.all (μsupp {l})
  ex (l) : (A l).Ex
  linear (l) : (A l).Linear
  bundle (l) : (A l).All W.Bundle
  colors (l) : (A l).All (fun X => X.Colors (Nat.cast '' (μsupp {l} : Finset ℕ)))

end Mix
end OAI.NumberTheory.BSD.RADCOM
