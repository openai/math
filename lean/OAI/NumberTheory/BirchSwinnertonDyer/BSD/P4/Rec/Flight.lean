module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scan

/-! # Band matrices -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]


open Category Preadditive

variable {A B C' W : C}

namespace Trim

variable {S : Trim A} {T : Trim B} {U : Trim C'} {x y : W ⟶ A} {a b : ℝ}

section
omit [Preadditive C]

/-- Supported from frequency a on. -/
def From (S : Trim A) (a : ℝ) (x : W ⟶ A) : Prop :=
  x ≫ S.tail a = x

@[reassoc]
lemma From.tail (h : S.From a x) : x ≫ S.tail a = x := h

lemma From.mono (h : S.From a x) (le : b ≤ a) : S.From b x := by
  rw [From, ← h.tail, assoc, S.tail_tail' le]

lemma From.pre (h : S.From a x) (w : B ⟶ W) : S.From a (w ≫ x) := by
  rw [From, assoc, h.tail]

lemma tail_from (S : Trim A) (a) : S.From a (S.tail a) :=
  S.tail_tail le_rfl

end

/-- Supported below frequency a. -/
def Below (S : Trim A) (a : ℝ) (x : W ⟶ A) : Prop :=
  x ≫ S.tail a = 0

@[reassoc]
lemma Below.tail (h : S.Below a x) : x ≫ S.tail a = 0 := h

lemma Below.mono (h : S.Below a x) (le : a ≤ b) : S.Below b x :=
  S.tail_zero x h le

lemma Below.pre (h : S.Below a x) (w : B ⟶ W) : S.Below a (w ≫ x) := by
  rw [Below, assoc, h.tail, comp_zero]

lemma From.add (h : S.From a x) (k : S.From a y) : S.From a (x+y) := by
  simp [From,h.tail,k.tail]

lemma From.sub (h : S.From a x) (k : S.From a y) : S.From a (x-y) := by
  simp [From,h.tail,k.tail]

lemma Below.add (h : S.Below a x) (k : S.Below a y) : S.Below a (x+y) := by
  simp [Below,h.tail,k.tail]

lemma Below.sub (h : S.Below a x) (k : S.Below a y) : S.Below a (x-y) := by
  simp [Below,h.tail,k.tail]

lemma band_from (S : Trim A) (h : a ≤ b) : S.From a (S.band a b) :=
  (S.tail_from _).sub ((S.tail_from _).mono h)

lemma band_below (S : Trim A) (h : a ≤ b) : S.Below b (S.band a b) := by
  rw [Below, band, sub_comp, S.tail_tail h, S.tail_tail le_rfl, sub_self]

@[reassoc]
lemma From.band (h : S.From b x) (le : a ≤ b) : x ≫ S.band a b = 0 := by
  simp [Trim.band, h.tail, (h.mono le).tail]

@[reassoc]
lemma Below.band (h : S.Below a x) (le : a ≤ b) : x ≫ S.band a b = 0 := by
  simp [Trim.band, h.tail, (h.mono le).tail]

/-- Propagation bound on a matrix of steps. -/
structure Flight (S : Trim A) (T : Trim B) (f : A ⟶ B) (d D : ℝ) : Prop where
  high {a : ℝ} {W : C} {x : W ⟶ A} : S.From a x → T.From (a+d) (x ≫ f)
  low {a : ℝ} {W : C} {x : W ⟶ A} : S.Below a x → T.Below (a+D) (x ≫ f)

namespace Flight

variable {f g : A ⟶ B} {d D : ℝ} (h : S.Flight T f d D)
include h

lemma relax {d' D'} (hle : d' ≤ d) (hge : D ≤ D') : S.Flight T f d' D' :=
  ⟨fun hx ↦ (h.high hx).mono (by gcongr),
    fun hx ↦ (h.low hx).mono (by gcongr)⟩

lemma comp {k : B ⟶ C'} {d' D'} (g : T.Flight U k d' D') :
    S.Flight U (f ≫ k) (d+d') (D+D') where
  high hx := by simpa only [add_assoc, assoc] using g.high (h.high hx)
  low hx := by simpa only [add_assoc, assoc] using g.low (h.low hx)

@[reassoc]
lemma tail (le : a+D ≤ b) :
    S.tail a ≫ f ≫ T.tail b = f ≫ T.tail b := by
  have hb : S.Below a (S.tail a - 𝟙 _) := by simp [Below,S.meet]
  simpa only [assoc, sub_comp, id_comp, sub_eq_zero] using ((h.low hb).mono le).tail

@[reassoc]
lemma band {l u} (le : a+D ≤ l) (hl : l ≤ u) (hu : u ≤ b+d) :
    S.band a b ≫ f ≫ T.band l u = f ≫ T.band l u := by
  rw [Trim.band, sub_comp, ← assoc (S.tail b),
      ((h.high (S.tail_from b)).mono hu).band hl, sub_zero,
      Trim.band, comp_sub, comp_sub, h.tail le, h.tail (le.trans hl)]

end Flight
end Trim

variable {X Y K L : C}

namespace Scan

def matrix (S : Scan X K) (T : Scan Y L) (f : X ⟶ Y) (o : ℝ) : S.A ⟶ T.A :=
  S.lift ≫ f ≫ T.p ≫ T.tail o

lemma matrix_sub (S : Scan X K) (T : Scan Y L) (f g : X ⟶ Y) (o : ℝ) :
    S.matrix T (f-g) o = S.matrix T f o - S.matrix T g o := by simp [matrix]

omit [Preadditive C] in
lemma matrix_from (S : Scan X K) (T : Scan Y L) (f : X ⟶ Y) (o : ℝ) :
    T.From o (S.matrix T f o) := by simp [Trim.From,matrix,T.meet]

namespace Gain
variable {S : Scan X K} {T : Scan Y L} {f : X ⟶ Y} {o d D : ℝ}
variable (h : S.Gain T f o d D)
include h

@[reassoc]
lemma matrix : S.p ≫ S.matrix T f o = f ≫ T.p ≫ T.tail o := by
  have e := h.tail le_rfl (S.p ≫ S.lift - 𝟙 _) (by simp)
  simpa only [sub_comp, id_comp, sub_eq_zero, assoc] using! e

@[reassoc]
lemma matrix_germ {k} (hl : S.Link T f k) :
    S.germ.j ≫ S.matrix T f o = k ≫ T.germ.j := by
  simpa using! h.sync_tail hl le_rfl (x := S.germ.j ≫ S.lift) (y := 𝟙 _) (by simp)

lemma flight : S.Flight T.toTrim (S.matrix T f o) d D where
  high := by
    intro a W x hx
    have hh := (S.matrix_from T f o).pre x
    rcases le_total (a+d) o with le | le
    · exact hh.mono le
    have gap : (x ≫ S.matrix T f o) ≫ T.band o (a+d) = 0 := by
      simp only [Scan.matrix, assoc, T.tail_band le_rfl le]
      rw [← assoc]
      apply h.band le_rfl le
      simp only [assoc, lift_p_assoc, add_sub_cancel_right]
      exact hx.band (sub_le_iff_le_add.mpr (le.trans (add_le_add le_rfl h.le)))
    rw [Trim.band, comp_sub, hh.tail, sub_eq_zero] at gap
    exact gap.symm
  low := by
    intro a W x hx
    have hb := hx.mono (le_sub_iff_add_le.mpr (le_max_right o (a+D)))
    have e := h.tail (le_max_left o (a+D)) (x ≫ S.lift) (by simpa using hb.tail)
    simpa only [Trim.Below, Scan.matrix, assoc, T.meet] using e

end Gain
end Scan
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
