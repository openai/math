module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular

/-!
# Shifting widths
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}
  {T : Tower} {P P' : HMat ℕ → Prop} {m m' m'' : MarkMap T C}

namespace WallDom

/-- `D'` includes `D` translated by `B`. -/
structure Shift (D D' : WallDom) (B : HMat ℕ) : Prop where
  valid {A : HMat ℕ} : D.Valid A → D'.Valid (B + A)
  ray {v} : D.Ray v → D'.Ray v
  scalar {t} : D.Scalar t → D'.Scalar t

theorem Shift.step (s : D.Shift D' B) (hp : D.Step p) : D'.Step p :=
  ⟨s.ray hp.ray, s.scalar hp.scalar, hp.nonneg⟩

theorem Subdom.shift (s : D.Subdom D') : D.Shift D' 0 :=
  ⟨fun h => by rw [zero_add]; exact s.valid h, s.ray, s.scalar⟩

theorem Shift.trans {D'' : WallDom} (s : D.Shift D' A) (t : D'.Shift D'' B) :
    D.Shift D'' (B + A) :=
  ⟨fun h => by rw [add_assoc]; exact t.valid (s.valid h),
    fun h => t.ray (s.ray h), fun h => t.scalar (s.scalar h)⟩

theorem Closed.shift (dc : D.Closed) (hp : D.Step p) : D.Shift D p.wt :=
  ⟨fun h => by rw [add_comm]; exact dc.step h hp, id, id⟩

theorem Closed.neg_shift (dc : D.Closed) (hp : D.Step p) : D.Shift D (-p.wt) :=
  ⟨fun h => by rw [add_comm, ← sub_eq_add_neg]; exact dc.back h hp, id, id⟩

theorem MarkClosed.shift (pc : D.MarkClosed P) (h : P B) : D.Shift D B :=
  ⟨fun a => by rw [add_comm]; exact pc.valid a h, id, id⟩

theorem Valid.shift {s : Finset ℕ} {rw : Bool} (h : (axes s rw).Valid B) :
    (axes s rw).Shift (axes s rw) B :=
  ⟨h.add, id, id⟩

theorem axes_shift {s : Finset ℕ} {rw : Bool} (d : D.Subdom (axes s rw))
    (h : (axes s rw).Valid B) :
    D.Shift (axes s rw) B :=
  ⟨fun a => h.add (d.valid a), d.ray, d.scalar⟩

end WallDom

namespace MarkMap

@[simp] theorem shift_apply (m : MarkMap T C) (B H A : HMat ℕ) :
    m.shift B H A = m H (B + A) := rfl

@[simp] theorem shift_zero (m : MarkMap T C) : m.shift 0 = m := by
  funext; simp

theorem shift_shift (m : MarkMap T C) (B A : HMat ℕ) : (m.shift B).shift A = m.shift (B + A) := by
  funext; simp [add_assoc]

theorem Lex.shift (h : m.Lex D' P) (s : D.Shift D' B) : (m.shift B).Lex D P := by
  intro A H x y hA hH hS hp
  simpa only [shift_apply, ← add_assoc] using h (s.valid hA) hH hS hp

theorem Intertwine.shift (h : m.Intertwine D' P m' f) (s : D.Shift D' B) :
    (m.shift B).Intertwine D P (m'.shift B) (fun A => f (B + A)) := by
  intro A H x hA hH hx
  simpa only [shift_apply, ← add_assoc] using h (s.valid hA) hH hx

end MarkMap

namespace WallRep

section
variable (W) (B : HMat ℕ) (p : Wall J) (A : HMat ℕ)

@[simp] theorem shift_X : (W.shift B).X A = W.X (B + A) := rfl
@[simp] theorem shift_d : (W.shift B).d p A = W.d p (B + A) := rfl

@[simp] theorem shift_into : (W.shift B).into p A = W.into p (B + A) := by
  rw [into, shift_d, ← add_sub_assoc, into]

@[simp] theorem shift_im : (W.shift B).im p A = W.im p (B + A) := by
  simp [im]

@[simp] theorem shift_zero : W.shift 0 = W := by
  cases W; simp [shift]

theorem shift_shift (B A : HMat ℕ) : (W.shift B).shift A = W.shift (B + A) := by
  simp [shift, add_assoc]

end

theorem Typed.shift (h : W.Typed D') (s : D.Shift D' B) : (W.shift B).Typed D where
  on hA hp := by
    simpa only [shift_X, shift_d, ← add_assoc] using h.on (s.valid hA) (s.step hp)

theorem Laws.shift (h : W.Laws D') (s : D.Shift D' B) : (W.shift B).Laws D where
  on := (h.typed.shift s).on
  zero hA hp e := h.zero (s.valid hA) (s.step hp) e
  add hA hp hq ha := by
    simpa only [shift_d, ← add_assoc] using h.add (s.valid hA) (s.step hp) (s.step hq) ha
  comm hA hp hq := by
    simpa only [shift_d, ← add_assoc] using h.comm (s.valid hA) (s.step hp) (s.step hq)

theorem Hom.shift (h : W.Hom D' W' f) (s : D.Shift D' B) :
    (W.shift B).Hom D (W'.shift B) (fun A => f (B + A)) where
  on hA := h.on (s.valid hA)
  comm hA hp := by simpa only [shift_d, ← add_assoc] using h.comm (s.valid hA) (s.step hp)

theorem Iso.shift (h : W.Iso D' W' f) (s : D.Shift D' B) :
    (W.shift B).Iso D (W'.shift B) (fun A => f (B + A)) where
  toHom := h.toHom.shift s
  iso hA := h.iso (s.valid hA)

theorem Agree.shift (h : W.Agree D' W') (s : D.Shift D' B) :
    (W.shift B).Agree D (W'.shift B) where
  X hA := h.X (s.valid hA)
  d hA hp := h.d (s.valid hA) (s.step hp)

theorem Cover.shift (h : W.Cover D') (s : D.Shift D' B) : (W.shift B).Cover D := by
  intro A p q hA hp hq ha nz
  simpa only [shift_d, shift_X, ← add_assoc] using h (s.valid hA) (s.step hp) (s.step hq) ha nz

theorem Lex.shift (h : W.Lex D') (s : D.Shift D' B) : (W.shift B).Lex D := by
  intro A p q hA hp hq ha
  simpa only [shift_d, ← add_assoc] using h (s.valid hA) (s.step hp) (s.step hq) ha

theorem MarkTyped.shift (h : W.MarkTyped D' P m) (s : D.Shift D' B) :
    (W.shift B).MarkTyped D P (m.shift B) where
  on hA hH hx := by
    simpa only [MarkMap.shift_apply, shift_X, ← add_assoc] using h.on (s.valid hA) hH hx

theorem MarkLaws.shift (h : W.MarkLaws D' P m) (s : D.Shift D' B) :
    (W.shift B).MarkLaws D P (m.shift B) where
  on := (h.typed.shift s).on
  one hA := h.one (s.valid hA)
  add hA hH hx hy := h.add (s.valid hA) hH hx hy
  mul hA hH hK hx hy := by
    simpa only [MarkMap.shift_apply, ← add_assoc] using h.mul (s.valid hA) hH hK hx hy
  comm hA hH hx hp := by
    simpa only [MarkMap.shift_apply, shift_d, ← add_assoc] using h.comm (s.valid hA) hH hx (s.step hp)

theorem MarkLinear.shift [C.Linear KB] (h : W.MarkLinear D' m) (s : D.Shift D' B) :
    (W.shift B).MarkLinear D (m.shift B) :=
  fun _ hA => h (s.valid hA)

theorem MarkCover.shift (h : W.MarkCover D' P m) (s : D.Shift D' B) :
    (W.shift B).MarkCover D P (m.shift B) := by
  intro A H x y hA hH hS hp nz
  simpa only [MarkMap.shift_apply, shift_X, ← add_assoc] using h (s.valid hA) hH hS hp nz

theorem Inverts.shift (h : W.Inverts D' p) (s : D.Shift D' B) : (W.shift B).Inverts D p :=
  fun _ hA => h (s.valid hA)

theorem Kills.shift (h : W.Kills D' p) (s : D.Shift D' B) : (W.shift B).Kills D p where
  zero hA := by simpa only [shift_d, shift_X, ← add_assoc] using h.zero (s.valid hA)
  alt hq ha := (h.alt (s.step hq) ha).shift s

theorem Freeze.shift (h : W.Freeze D' p W' f) (s : D.Shift D' B) :
    (W.shift B).Freeze D p (W'.shift B) (fun A => f (B + A)) where
  toHom := h.toHom.shift s
  kills := h.kills.shift s
  ker hA := by rw [shift_im]; exact h.ker (s.valid hA)
  epi hA := by simpa only [← add_assoc] using h.epi (s.valid hA)

theorem Stabilize.shift (h : W.Stabilize D' p W' f) (s : D.Shift D' B) :
    (W.shift B).Stabilize D p (W'.shift B) (fun A => f (B + A)) where
  toHom := h.toHom.shift s
  inverts := h.inverts.shift s
  iso hA := by simpa only [← add_assoc] using h.iso (s.valid hA)

theorem Regular.shift {ℓ : C.LocLen} (h : W.Regular D' ℓ) (s : D.Shift D' B) :
    (W.shift B).Regular D ℓ where
  isLocal := fun _ hA => h.isLocal (s.valid hA)
  shape hA hv := by
    rcases h.shape (s.valid hA) (s.ray hv) with ⟨a,c,hc,g⟩ | g
    · exact Or.inl ⟨a,c,hc,fun t ht => by rw [shift_X, ← add_assoc]; exact g t (s.scalar ht)⟩
    · exact Or.inr fun t ht => by rw [shift_X, shift_X, ← add_assoc]; exact g t (s.scalar ht)

theorem Laws.dHom (h : W.Laws D) (hp : D.Step p) :
    W.Hom D (W.shift p.wt) (W.d p) where
  on {A} hA := by rw [shift_X, add_comm]; exact h.on hA hp
  comm hA hq := by rw [shift_d, add_comm p.wt]; exact h.comm hA hq hp

theorem MarkLaws.dIntertwine (h : W.MarkLaws D P m) (hp : D.Step p) :
    m.Intertwine D P (m.shift p.wt) (W.d p) := by
  intro A H s hA hH hs
  rw [MarkMap.shift_apply, add_comm p.wt, h.comm hA hH hs hp]

theorem MarkLaws.markHom (h : W.MarkLaws D P m) {s : T.A} (hb : P B) (hs : s ∈ T.H B) :
    W.Hom D (W.shift B) (fun A => m B A s) where
  on hA := by rw [shift_X, add_comm]; exact h.on hA hb hs
  comm hA hp := by rw [shift_d, add_comm B]; exact h.comm hA hb hs hp

theorem MarkLaws.markIntertwine (h : W.MarkLaws D P m) {s : T.A}
    (hb : P B) (hs : s ∈ T.H B) :
    m.Intertwine D P (m.shift B) (fun A => m B A s) := by
  intro A H t hA hH ht
  rw [MarkMap.shift_apply, add_comm B, h.swap hA hH hb ht hs]

end WallRep
end OAI.NumberTheory.BSD.RADCOM
