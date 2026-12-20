module
public import OAI.NumberTheory.BSD.C02.Model.Tower
public import OAI.NumberTheory.BSD.C02.Model.Lift
public import OAI.NumberTheory.BSD.C02.Tape.Base

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tower

open Filter MeasureTheory

variable {s : Scale} {K : NF} {v : K.Pl}
  (T : Tower v) (X : Coord s) (k : ℕ)

abbrev ambient (n : ℕ+) := Submodule (T.R n) (X n → T.R n)

/-- The constant-duration rectangle boundary. -/
@[expose] def rect (h : ℝ) (n : ℕ+) (c : Cell n) : T.ambient X n :=
  (T.P n).liftSub (n.val * k) (T.d h n c) ⊤

lemma rect_zero (n c) : T.rect X k 0 n c = ⊤ := by
  rw [rect, d_zero, RingPrism.liftSub_zero _ le_top]

lemma rect_max_zero (h n c) : T.rect X k (max h 0) n c = T.rect X k h n c := by
  rw [rect, rect, d_max_zero]

lemma rect_anti {h g : ℝ} (e : h ≤ g) :
    ∀ᶠ n in divF, ∀ c, T.rect X k g n c ≤ T.rect X k h n c := by
  filter_upwards [T.d_mono e] with n hn c using (T.P n).liftSub_anti (hn c)

abbrev RawLat := (n : ℕ+) → Cell n → T.ambient X n

@[expose] def Bounded (a : T.RawLat X) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ n in divF, ∀ c, T.rect X k H n c ≤ a n c

private def agree : Setoid {a // T.Bounded X k a} where
  r a b := ∀ᶠ n in divF, ∀ c, a.val n c = b.val n c
  iseqv := ⟨fun _ => .of_forall fun _ _ => rfl,
    fun h => h.mono fun _ h c => (h c).symm,
    fun h g => (h.and g).mono fun _ e c => (e.1 c).trans (e.2 c)⟩

/-- The shared model on a digit register: all bounded lattice sequences,
modulo eventual equality. -/
def Lat := Quotient (T.agree X k)

namespace Lat

variable {T X k}

def of (a : T.RawLat X) (ha : T.Bounded X k a) : T.Lat X k :=
  Quotient.mk _ ⟨a, ha⟩

def app (U : T.Lat X k) : T.RawLat X :=
  (Quotient.out U).val

theorem eventually_of {a : T.RawLat X} {ha : T.Bounded X k a} :
    ∀ᶠ n in divF, ∀ c, (of a ha).app n c = a n c :=
  Quotient.exact (Quotient.out_eq (of a ha))

theorem bd (U : T.Lat X k) : T.Bounded X k U.app :=
  (Quotient.out U).property

theorem ext {U V : T.Lat X k}
    (h : ∀ᶠ n in divF, ∀ c, U.app n c = V.app n c) : U = V :=
  (Quotient.out_eq U).symm.trans ((Quotient.sound h).trans (Quotient.out_eq V))

instance : PartialOrder (T.Lat X k) where
  le U V := ∀ᶠ n in divF, ∀ c, U.app n c ≤ V.app n c
  le_refl _ := .of_forall fun _ _ => le_rfl
  le_trans _ _ _ h g := (h.and g).mono fun _ e c => (e.1 c).trans (e.2 c)
  le_antisymm _ _ h g := Lat.ext ((h.and g).mono fun _ e c => (e.1 c).antisymm (e.2 c))

lemma le_def {U V : T.Lat X k} : U ≤ V ↔ ∀ᶠ n in divF, ∀ c, U.app n c ≤ V.app n c := .rfl

end Lat

def anchor (h : ℝ) : T.Lat X k :=
  .of (T.rect X k h) ⟨max h 0, le_max_right ..,
    .of_forall fun n c => (T.rect_max_zero X k h n c).le⟩

lemma eventually_anchor (h) :
    ∀ᶠ n in divF, ∀ c, (T.anchor X k h).app n c = T.rect X k h n c := Lat.eventually_of

lemma anchor_le_iff {T : Tower v} {X : Coord s} {k : ℕ} {h : ℝ} {U : T.Lat X k} :
    T.anchor X k h ≤ U ↔ ∀ᶠ n in divF, ∀ c, T.rect X k h n c ≤ U.app n c := by
  refine Lat.le_def.trans (eventually_congr ?_)
  filter_upwards [T.eventually_anchor X k h] with n hn
  simp only [hn]

lemma anchor_anti : Antitone (T.anchor X k) := by
  intro h g e
  rw [anchor_le_iff]
  filter_upwards [T.rect_anti X k e, T.eventually_anchor X k h] with n hn en c
  rw [en c]
  exact hn c

namespace Lat

variable {T X k} (U V : T.Lat X k)

lemma exists_anchor : ∃ h : ℝ, 0 ≤ h ∧ T.anchor X k h ≤ U := by
  simp only [anchor_le_iff]
  exact U.bd

instance : Top (T.Lat X k) := ⟨.of (fun _ _ => ⊤)
  ⟨0, le_rfl, .of_forall fun _ _ => le_top⟩⟩

lemma eventually_top (T : Tower v) (X : Coord s) (k : ℕ) :
    ∀ᶠ n in divF, ∀ c, (⊤ : T.Lat X k).app n c = ⊤ := eventually_of

instance : OrderTop (T.Lat X k) where
  le_top U := le_def.mpr ((eventually_top T X k).mono fun _ h c => by rw [h c]; exact le_top)

end Lat

@[simp] lemma anchor_zero : T.anchor X k 0 = ⊤ := by
  apply Lat.ext
  filter_upwards [T.eventually_anchor X k 0, Lat.eventually_top T X k] with n hn en c
  rw [hn c, en c, rect_zero]

namespace Lat

variable {T X k} (U V : T.Lat X k)

instance : Max (T.Lat X k) where
  max U V := .of (fun n c => U.app n c ⊔ V.app n c) (by
    obtain ⟨h, h0, e⟩ := U.bd
    exact ⟨h, h0, e.mono fun _ en c => le_sup_of_le_left (en c)⟩)

instance : Min (T.Lat X k) where
  min U V := .of (fun n c => U.app n c ⊓ V.app n c) (by
    obtain ⟨h, h0, e⟩ := U.bd
    obtain ⟨g, _, f⟩ := V.bd
    refine ⟨max h g, le_max_of_le_left h0, ?_⟩
    filter_upwards [e, f, T.rect_anti X k (le_max_left h g), T.rect_anti X k (le_max_right h g)]
      with n en fn eh eg c using le_inf ((eh c).trans (en c)) ((eg c).trans (fn c)))

lemma eventually_sup : ∀ᶠ n in divF, ∀ c, (U ⊔ V).app n c = U.app n c ⊔ V.app n c :=
  eventually_of

lemma eventually_inf : ∀ᶠ n in divF, ∀ c, (U ⊓ V).app n c = U.app n c ⊓ V.app n c :=
  eventually_of

instance : Lattice (T.Lat X k) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left U V :=
    le_def.mpr ((U.eventually_sup V).mono fun _ h c => by rw [h c]; exact le_sup_left)
  le_sup_right U V :=
    le_def.mpr ((U.eventually_sup V).mono fun _ h c => by rw [h c]; exact le_sup_right)
  inf_le_left U V :=
    le_def.mpr ((U.eventually_inf V).mono fun _ h c => by rw [h c]; exact inf_le_left)
  inf_le_right U V :=
    le_def.mpr ((U.eventually_inf V).mono fun _ h c => by rw [h c]; exact inf_le_right)
  sup_le U V _ e f := by
    apply le_def.mpr
    filter_upwards [U.eventually_sup V, le_def.mp e, le_def.mp f] with n h e f c
    rw [h c]
    exact sup_le (e c) (f c)
  le_inf _ U V e f := by
    apply le_def.mpr
    filter_upwards [U.eventually_inf V, le_def.mp e, le_def.mp f] with n h e f c
    rw [h c]
    exact le_inf (e c) (f c)

/-- Shift by h units of duration. -/
def shift (h : ℝ) : T.Lat X k :=
  .of (fun n c => (T.P n).liftSub (n.val * k) (T.d h n c) (U.app n c)) (by
    obtain ⟨g, g0, e⟩ := U.bd
    refine ⟨max h 0 + g, add_nonneg (le_max_right ..) g0, ?_⟩
    filter_upwards [e, T.d_add (max h 0) g (le_max_right ..) g0] with n e d c
    rw [rect, d c, d_max_zero, RingPrism.liftSub_add]
    exact (T.P n).liftSub_mono (e c))

lemma eventually_shift (h) :
    ∀ᶠ n in divF, ∀ c, (U.shift h).app n c =
      (T.P n).liftSub (n.val * k) (T.d h n c) (U.app n c) :=
  eventually_of

@[expose] def dlenSeq (n : ℕ+) : ℝ :=
  (∑ c : Cell n, c.wt v.1 * (T.P n).dlen (U.app n c) (V.app n c)) /
    ((n : ℝ)^2 * s.M n)

/-- Directed length: the length of U modulo V. -/
@[expose] def dlen : ℝ := limUnder divF (U.dlenSeq V)

/-- Colength. -/
@[expose] def col : ℝ := dlen ⊤ U

@[expose] def dsq : ℝ :=
  2 * ∫ h in Set.Ioi (0 : ℝ), ((U.shift h).dlen V + (V.shift h).dlen U)

end Lat
end OAI.NumberTheory.BSD.C02.Tower
