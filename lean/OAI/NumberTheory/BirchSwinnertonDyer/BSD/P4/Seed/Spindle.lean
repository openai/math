module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.FlatRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Power

/-!
# Vanishing modulo m

In sensor endomorphism rings, this yields the nilpotent filtration
for Teichmüller lifting.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
namespace BSD.P4.Seed

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive SharedCat.Adic

variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

/-- Vanishing modulo m. -/
def Van (m : ℕ) (f : X ⟶ Y) : Prop :=
  ∀ {W : C} (g : Y ⟶ W), m • g = 0 → f ≫ g = 0

namespace Van

variable {m n : ℕ} {f g : X ⟶ Y}

lemma iff_reduction {d : Y ⟶ Z} (hd : IsReduction m d) :
    Van m f ↔ f ≫ d = 0 := by
  constructor
  · exact fun h => h _ (by rw [← id_comp d, ← nsmul_comp]; exact hd.pair.zero)
  · intro e W g hg
    rw [← hd.fac g hg, ← assoc, e, zero_comp]

lemma zero : Van m (0 : X ⟶ Y) :=
  fun _ _ => zero_comp

lemma one : Van 1 f := by
  intro W k h
  rw [one_smul] at h
  rw [h, comp_zero]

lemma multiple (m : ℕ) (f : X ⟶ Y) : Van m (m • f) := by
  intro W k h
  rw [nsmul_comp, ← comp_nsmul, h, comp_zero]

lemma add (hf : Van m f) (hg : Van m g) : Van m (f+g) := by
  intro W k h
  rw [add_comp, hf k h, hg k h, add_zero]

lemma neg (hf : Van m f) : Van m (-f) := by
  intro W k h
  rw [neg_comp, hf k h, neg_zero]

lemma sub (hf : Van m f) (hg : Van m g) : Van m (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma of_dvd (hf : Van m f) (h : n ∣ m) : Van n f := by
  obtain ⟨a, rfl⟩ := h
  intro W k e
  exact hf k (by rw [mul_comm, mul_smul, e, smul_zero])

lemma eq_zero (hf : Van m f) (h : m • 𝟙 Y = 0) : f = 0 :=
  (comp_id f).symm.trans (hf _ h)

lemma comp {g : Y ⟶ Z} (hf : Van m f) (hg : Van n g) :
    Van (m*n) (f ≫ g) := by
  intro W k e
  rw [assoc]; apply hf
  rw [← comp_nsmul]; apply hg
  rw [← mul_smul, mul_comm]
  exact e

lemma pre (hf : Van m f) (i : Z ⟶ X) : Van m (i ≫ f) :=
  one_mul m ▸ Van.comp (Van.one (f := i)) hf

lemma post (hf : Van m f) (g : Y ⟶ Z) : Van m (f ≫ g) :=
  mul_one m ▸ hf.comp (Van.one (f := g))

lemma pow {x : End X} (hx : Van m x) (n : ℕ) : Van (m^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih =>
    rw [pow_succ, pow_succ']
    exact ih.comp hx

def ideal (X : C) (m : ℕ) : AddSubgroup (End X) where
  carrier := {x | Van m x}
  zero_mem' := zero
  add_mem' := add
  neg_mem' := neg

def fil (p n : ℕ) (kill : p^n • 𝟙 X = 0) : NilFil (End X) n where
  small j := ideal X (p^j)
  any x := by rw [pow_zero]; exact one
  mul {a b x y} hx hy := by rw [add_comm, pow_add]; exact comp hy hx
  nil le hx := eq_zero (of_dvd hx (pow_dvd_pow _ le)) kill

lemma cast_small (p n : ℕ) (kill : p^n • 𝟙 X = 0) :
    (p : End X) ∈ (fil p n kill).small 1 := by
  change Van (p^1) _
  rw [pow_one, ← nsmul_one]
  exact multiple p _

end Van
end BSD.P4.Seed
end


@[expose] public noncomputable section
namespace BSD.P4.Seed.Spindle

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive

-- Syntax convenient for categorical arrows.
section

variable {C D : Type*} [Category* C] [Category* D]
  {W X Y : C}

def pow (x : X ⟶ X) (n : ℕ) : X ⟶ X := (fun t : End X => t^n) x

lemma pow_zero (x : X ⟶ X) : pow x 0 = 𝟙 X := (fun t : End X => _root_.pow_zero t) x

lemma pow_succ (x : X ⟶ X) (n : ℕ) :
    pow x (n+1) = x ≫ pow x n := (fun t : End X => _root_.pow_succ t n) x

lemma pow_succ' (x : X ⟶ X) (n : ℕ) :
    pow x (n+1) = pow x n ≫ x := (fun t : End X => _root_.pow_succ' t n) x

lemma map_pow (F : C ⥤ D) (x : X ⟶ X) (n : ℕ) :
    F.map (pow x n) = pow (F.map x) n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, F.map_id]
  | succ n ih => rw [pow_succ, pow_succ, F.map_comp, ih]

lemma pow_comp {x : X ⟶ X} {y : Y ⟶ Y} {f : X ⟶ Y} (h : x ≫ f = f ≫ y) (n : ℕ) :
    pow x n ≫ f = f ≫ pow y n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, comp_id, id_comp]
  | succ n ih => rw [pow_succ, pow_succ, assoc, ih, ← assoc, h, assoc]

lemma pow_right {x : X ⟶ X} {f : Y ⟶ X} (h : f ≫ x = f) (n : ℕ) :
    f ≫ pow x n = f := by
  induction n with
  | zero => rw [pow_zero, comp_id]
  | succ n ih => rw [pow_succ, ← assoc, h, ih]

lemma pow_left {x : X ⟶ X} {f : X ⟶ Y} (h : x ≫ f = f) (n : ℕ) :
    pow x n ≫ f = f := by
  induction n with
  | zero => rw [pow_zero, id_comp]
  | succ n ih => rw [pow_succ', assoc, h, ih]

variable [Preadditive C] [Preadditive D]

lemma pow_left_zero {x : X ⟶ X} {f : X ⟶ Y} (h : x ≫ f = 0) {n : ℕ} (hn : 0 < n) :
    pow x n ≫ f = 0 := by
  cases n with
  | zero => omega
  | succ => rw [pow_succ', assoc, h, comp_zero]

variable (n : ℕ) (t : W ⟶ W) (r : W ⟶ X) (s : X ⟶ W)

/-- Move the projector from W (large twist) to X (archimedean band). -/
def roll : X ⟶ X :=
  𝟙 X - pow (𝟙 X - (s ≫ t ≫ r)) n

lemma map_roll (F : C ⥤ D) [F.Additive] :
    F.map (roll n t r s) = roll n (F.map t) (F.map r) (F.map s) := by
  rw [roll, roll, F.map_sub, F.map_id, map_pow, F.map_sub, F.map_id,
    F.map_comp, F.map_comp]

lemma tail {j : Y ⟶ X} (h : j ≫ s = 0) :
    j ≫ roll n t r s = 0 := by
  rw [roll, comp_sub, comp_id, pow_right, sub_self]
  rw [comp_sub, comp_id, ← assoc, h, zero_comp, sub_zero]

lemma prefix_eq (hn : 0 < n) {g : X ⟶ Y}
    (ht : t ≫ r ≫ g = r ≫ g) (hs : s ≫ r ≫ g = g) :
    roll n t r s ≫ g = g := by
  rw [roll, sub_comp, id_comp, pow_left_zero _ hn, sub_zero]
  rw [sub_comp, id_comp, assoc, assoc, ht, hs, sub_self]

end

open SharedCat.Adic

variable {C : Type*} [Category* C] [Abelian C] {W X Y : C}

structure Setup (p n : ℕ) (t : W ⟶ W) (r : W ⟶ X) (s : X ⟶ W) (i : Y ⟶ W) : Prop where
  kill : p^n • 𝟙 W = 0
  fixed : i ≫ t = i
  lands : ∃ f, t = f ≫ i
  short : Van p (t ≫ (𝟙 W - (r ≫ s)))

namespace Setup

variable {p n : ℕ} {t : W ⟶ W} {r : W ⟶ X} {s : X ⟶ W} {i : Y ⟶ W}
  (h : Setup p n t r s i)

include h

lemma landed {Z : C} {g : W ⟶ Z} (e : i ≫ g = 0) : t ≫ g = 0 :=
  let ⟨_,ef⟩ := h.lands; by rw [ef,assoc,e,comp_zero]

lemma idem : t ≫ t = t := by
  suffices t ≫ (t - 𝟙 W) = 0 by rwa [comp_sub, comp_id, sub_eq_zero] at this
  apply h.landed
  rw [comp_sub, comp_id, h.fixed, sub_self]

lemma nil : pow (t ≫ (𝟙 W - (r ≫ s))) n = 0 := by
  exact Van.eq_zero (Van.pow (x := t ≫ (𝟙 W - (r ≫ s))) h.short n) h.kill

lemma roll_fixes : (i ≫ r) ≫ roll n t r s = i ≫ r := by
  have e : (t ≫ (𝟙 W - (r ≫ s))) ≫ t ≫ r =
      (t ≫ r) ≫ (𝟙 X - (s ≫ t ≫ r)) := by
    rw [assoc, sub_comp, comp_sub, comp_sub, id_comp, comp_id,
      ← assoc t t, h.idem, assoc, assoc]
  have e' := pow_comp e n
  rw [h.nil, zero_comp] at e'
  rw [roll, comp_sub, comp_id]
  suffices (i ≫ r) ≫ pow (𝟙 X - (s ≫ t ≫ r)) n = 0 by rw [this, sub_zero]
  rw [← h.fixed, assoc i, assoc, ← e', comp_zero]

lemma roll_lands {Z : C} (g : X ⟶ Z) (e : (i ≫ r) ≫ g = 0) :
    roll n t r s ≫ g = 0 := by
  rw [roll, sub_comp, id_comp, pow_left, sub_self]
  rw [assoc] at e
  rw [sub_comp, id_comp, assoc, assoc, h.landed e, comp_zero, sub_zero]

end Setup

end BSD.P4.Seed.Spindle

end
end OAI.NumberTheory.BirchSwinnertonDyer
