module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SiteBasic
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.LField.Basic

/-!
# Coordinates over a located field

A site is `Over` F if both its primitive coordinates belong to F (suffices to
check the numerator). We write `num'`, `den'` and `det'` for the corresponding
integral coordinates and determinant over F. Coordinates have fallback
values to simplify formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open _root_.NumberField

variable {P Q : Site} {F E : LField}

namespace DyadRoot

def Over (ζ : DyadRoot) (F : LField) : Prop := eval ζ ∈ F.subfield

lemma Over.integer {ζ : DyadRoot} (h : Over ζ F) : ∃ x : 𝓞 F, F.emb x = eval ζ := by
  obtain ⟨x, hx⟩ := LField.mem_subfield.mp h
  obtain ⟨n, hn⟩ := exists_mem_grid ζ
  have e : x ^ (2 ^ n : ℕ) = 1 := by
    apply F.emb.injective
    rw [map_pow, hx, map_one]
    exact mem_grid_iff.mp hn
  have : IsIntegral ℤ x := by
    refine IsIntegral.of_pow (n := 2^n) (by positivity) ?_
    rw [e]
    exact isIntegral_one
  exact ⟨⟨x, this⟩, hx⟩

open Classical in
def eval' (F : LField) (ζ : DyadRoot) : 𝓞 F :=
  if h : Over ζ F then h.integer.choose else 0

lemma Over.emb_eval' {ζ : DyadRoot} (h : Over ζ F) : F.emb (eval' F ζ) = eval ζ := by
  rw [DyadRoot.eval', dite_eq_left h]
  exact h.integer.choose_spec

end DyadRoot

namespace Site

def Over (P : Site) (F : LField) : Prop := P.num ∈ F.subfield

def num' (F : LField) : Site → 𝓞 F
  | origin => 0
  | infinity => 1
  | unit q ζ => q.val.num * DyadRoot.eval' F ζ

def den' (F : LField) : Site → 𝓞 F
  | origin => 1
  | infinity => 0
  | unit q _ => q.val.den

def det' (F : LField) (P Q : Site) : 𝓞 F :=
  P.num' F * Q.den' F - Q.num' F * P.den' F

/-- Chordal distance of sites over F. -/
def dist (v : FinPlace F) (P Q : Site) : ℝ :=
  v.toPlace.abv (det' F P Q)

/-- Contact, set to 0 at equal sites. -/
def contact (v : FinPlace F) (P Q : Site) : ℝ :=
  -Real.log (dist v P Q)

lemma Over.mono (h : P.Over F) (hle : F ≤ E) : P.Over E := hle h

@[simp] lemma over_origin : origin.Over F := F.subfield.zero_mem
@[simp] lemma over_infinity : infinity.Over F := F.subfield.one_mem

@[simp] lemma over_unit {q ζ} : (unit q ζ).Over F ↔ DyadRoot.Over ζ F := by
  unfold Over num DyadRoot.Over
  let K := F.subfield
  have h : (q.val.num : AlgClosure ℚ) ≠ 0 := by exact_mod_cast (Rat.num_pos.mpr q.property).ne'
  refine ⟨fun h' => ?_, fun hx => K.mul_mem (K.intCast_mem _) hx⟩
  simpa [h] using K.div_mem h' (K.intCast_mem q.val.num)

@[simp] lemma over_ofDyad {ζ} : (ofDyad ζ).Over F ↔ DyadRoot.Over ζ F := over_unit

@[simp] lemma over_ofRat (q) : (ofRat q).Over F := by
  rw [Over, num_ofRat]
  exact F.subfield.intCast_mem _

lemma Over.emb_num' (h : P.Over F) : F.emb (P.num' F) = P.num := by
  cases P with
  | unit _ _ => simp [Site.num', num, (over_unit.mp h).emb_eval']
  | _ => simp [Site.num', num]

@[simp] lemma emb_den' : F.emb (P.den' F) = P.den := by cases P <;> simp [den', den]

lemma Over.emb_det' (h : P.Over F) (h' : Q.Over F) : F.emb (det' F P Q) = P.det Q := by
  simp [Site.det', det, h.emb_num', h'.emb_num']

lemma Over.det'_eq_zero (h : P.Over F) (h' : Q.Over F) : P.det' F Q = 0 ↔ P = Q := by
  rw [← det_eq_zero P Q, ← h.emb_det' h']
  simp

@[simp] lemma det'_self (F : LField) (P : Site) : P.det' F P = 0 := sub_self _

lemma det'_swap (F : LField) (P Q : Site) : Q.det' F P = -P.det' F Q := by simp [det']

@[simp] lemma num'_ofRat (F : LField) (q) : (ofRat q).num' F = q.num := by
  apply RingOfIntegers.ext
  apply F.emb.injective
  simp [(over_ofRat q).emb_num']

@[simp] lemma den'_ofRat (F : LField) (q) : (ofRat q).den' F = q.den := by
  apply RingOfIntegers.ext
  apply F.emb.injective
  simp

@[simp] lemma num'_ofDyad (F : LField) (ζ) : (ofDyad ζ).num' F = DyadRoot.eval' F ζ := by
  simp [num', ofDyad]

@[simp] lemma den'_ofDyad (F : LField) (ζ) : (ofDyad ζ).den' F = 1 := by
  simp [den', ofDyad]

variable (v : FinPlace F)

@[simp] lemma dist_self (P : Site) : dist v P P = 0 := by simp [dist]

@[simp] lemma contact_self (P : Site) : contact v P P = 0 := by simp [contact]

lemma dist_comm (P Q : Site) : dist v P Q = dist v Q P := by
  unfold dist
  rw [det'_swap]
  simp

lemma contact_comm (P Q : Site) : contact v P Q = contact v Q P := by rw [contact, dist_comm]; rfl

lemma dist_nonneg (P Q : Site) : 0 ≤ dist v P Q := v.toPlace.abv.nonneg _

lemma dist_le_one (P Q : Site) : dist v P Q ≤ 1 := v.abv_int_le_one _

lemma Over.dist_pos (h : P.Over F) (h' : Q.Over F) (hne : P ≠ Q) : 0 < dist v P Q := by
  unfold dist
  rw [AbsoluteValue.pos_iff]
  simpa using mt (h.det'_eq_zero h').mp hne

lemma contact_nonneg (P Q : Site) : 0 ≤ contact v P Q :=
  neg_nonneg.mpr (Real.log_nonpos (dist_nonneg ..) (dist_le_one ..))

lemma Over.contact_pos (h : P.Over F) (h' : Q.Over F) (hne : P ≠ Q) :
    0 < contact v P Q ↔ dist v P Q < 1 := by
  rw [contact, neg_pos, Real.log_neg_iff (h.dist_pos v h' hne)]

end Site
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
