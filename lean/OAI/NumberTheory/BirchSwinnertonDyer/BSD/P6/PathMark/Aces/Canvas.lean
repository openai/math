module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Tube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Cure

/-!
# Total complex of rational exact cubes

The total differential combines the vertical boundary with the alternating sum
of middle faces. Horizontal degree determines the sign of the vertical
boundary.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Aces

open Paint

variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {A : Aces C} {B : Aces D} {S : Aces E}
variable {k : ℕ} {d : ℤ}

/-- Outer faces vanish strictly. -/
def Sided : {k : ℕ} → Row (A.Tube k) → Prop
  | 0, _ => True
  | _+1, x => ∀ i a, a ≠ M → push (A.face i a) x = 0

/-- Normalized bicomplex chains in a bidegree. -/
structure Nice (d : ℤ) (x : Row (A.Tube k)) : Prop where
  grade : At d x
  cured : Cured x
  side : Sided x

def normed (A : Aces C) (k) (d : ℤ) : Submodule ℚ (Row (A.Tube k)) where
  carrier := { x | Nice d x }
  zero_mem' := ⟨At.zero, Cured.zero, by cases k <;> simp [Sided]⟩
  add_mem' := by
    rintro x y ⟨hx,s,h⟩ ⟨hy,t,g⟩
    refine ⟨hx.add hy, s.add t, ?_⟩
    cases k
    · trivial
    · intro i a ha; rw [map_add, h i a ha, g i a ha, add_zero]
  smul_mem' := by
    rintro c x ⟨hx,s,h⟩
    refine ⟨hx.smul c, s.smul c, ?_⟩
    cases k
    · trivial
    · intro i a ha; rw [map_smul, h i a ha, smul_zero]


namespace Nice

variable {x y : Row (A.Tube k)}

@[simp] theorem zero : Nice d (0 : Row (A.Tube k)) := (normed A k d).zero_mem
theorem add (h : Nice d x) (g : Nice d y) : Nice d (x+y) := (normed _ _ _).add_mem h g
theorem sub (h : Nice d x) (g : Nice d y) : Nice d (x-y) := (normed _ _ _).sub_mem h g
theorem smul (c : ℚ) (h : Nice d x) : Nice d (c • x) := (normed _ _ _).smul_mem c h

theorem bd (h : Nice d x) : Nice (d-1) (bd x) := by
  refine ⟨h.grade.bd, h.cured.bd, ?_⟩
  cases k
  · trivial
  · intro i a ha; rw [push_bd, h.side i a ha, map_zero]

theorem face {z : Row (A.Tube (k+1))} (h : Nice d z) (i a) :
    Nice d (push (A.face i a) z) := by
  refine ⟨h.grade.push _, h.cured.push _, ?_⟩
  cases k
  · trivial
  · intro j b hb
    rw [push_push, face_face, ← push_push, h.side _ b hb, map_zero]

end Nice

/-- Horizontal differential. -/
def cut : Row (A.Tube (k+1)) →ₗ[ℚ] Row (A.Tube k) :=
  ∑ i, sgn i.val • push (A.face i M)

theorem cut_apply (x : Row (A.Tube (k+1))) :
    cut x = ∑ i, sgn i.val • push (A.face i M) x := by simp [cut, LinearMap.sum_apply]

theorem Nice.cut {x : Row (A.Tube (k+1))} (h : Nice d x) : Nice d (cut x) := by
  rw [cut_apply]
  exact (normed _ _ _).sum_mem (fun i _ => (h.face i M).smul _)

theorem cut_bd (x : Row (A.Tube (k+1))) : cut (bd x) = bd (cut x) := by
  simp [cut_apply, push_bd]

@[simp] theorem cut_cut (x : Row (A.Tube (k+2))) : cut (cut x) = 0 := by
  rw [cut_apply x, map_sum]
  simp only [map_smul, cut_apply, Finset.smul_sum, push_push]
  apply cancel; intro i j; rw [face_face]

abbrev Canvas (A : Aces C) := (k : ℕ) → Row (A.Tube k)

/-- Total differential. -/
def δ : A.Canvas →ₗ[ℚ] A.Canvas where
  toFun x k := sgn k • bd (x k) + cut (x (k+1))
  map_add' x y := by funext; simp; exact add_add_add_comm ..
  map_smul' c x := by funext; simp [smul_comm c]

theorem δ_apply (x : A.Canvas) (k) :
    δ x k = sgn k • bd (x k) + cut (x (k+1)) := rfl

@[simp] theorem δ_δ (x : A.Canvas) : δ (δ x) = 0 := by
  funext; simp [δ_apply, cut_bd]

/-- Chains of a given total degree (including normalization). -/
def tone (A : Aces C) (d : ℤ) : Submodule ℚ A.Canvas where
  carrier := { x | ∀ k : ℕ, Nice (d-k) (x k) }
  zero_mem' _ := Nice.zero
  add_mem' h g k := (h k).add (g k)
  smul_mem' c _ h k := (h k).smul c

theorem tone_δ {x} (h : x ∈ A.tone d) : δ x ∈ A.tone (d-1) := by
  intro k; rw [δ_apply]
  apply Nice.add
  · rw [sub_right_comm]; exact (h k).bd.smul _
  · rw [show d-1-k = d-(↑(k+1 : ℕ)) by omega]; exact (h _).cut

theorem tone_over {x} (h : x ∈ A.tone d) (hk : d < k) : x k = 0 :=
  (h k).grade.neg_degree (by omega)

/-! ### Single rows -/

def strip (k : ℕ) : Row (A.Tube k) →ₗ[ℚ] A.Canvas := LinearMap.single ℚ (fun i => Row (A.Tube i)) k

@[simp] theorem strip_here (x : Row (A.Tube k)) : strip k x k = x := Pi.single_eq_same ..

@[simp] theorem strip_away {i} (x : Row (A.Tube k)) (h : i ≠ k) :
    strip k x i = 0 := Pi.single_eq_of_ne h _

theorem tone_strip {x : Row (A.Tube k)} (h : Nice (d-k) x) : strip k x ∈ A.tone d := by
  intro i; by_cases e : i=k
  · subst i; simpa
  · simp [e]

theorem tone_sum {x} (h : x ∈ A.tone d) :
    ∑ k ∈ Finset.range (d.toNat+1), strip k (x k) = x := by
  funext k; rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · exact fun i _ hi => strip_away _ (Ne.symm hi)
  · intro hk; rw [Finset.mem_range] at hk
    rw [strip_here, tone_over h (by omega)]

@[elab_as_elim] theorem tone_ind {motive : A.Canvas → Prop} {x} (h : x ∈ A.tone d)
    (single : ∀ (k : ℕ) y, Nice (d-k) y → motive (strip k y))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  rw [← tone_sum h]
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) zero (fun k _ => single k _ (h k))

theorem δ_strip_zero (x : Row (A.Tube 0)) :
    δ (strip 0 x) = strip 0 (bd x) := by
  funext k; cases k <;> simp [δ_apply]

theorem δ_strip_succ (x : Row (A.Tube (k+1))) :
    δ (strip (k+1) x) = sgn (k+1) • strip (k+1) (bd x) + strip k (cut x) := by
  funext i
  by_cases e : i=k+1
  · subst i; simp [δ_apply]
  by_cases f : i=k
  · subst i; simp [δ_apply]
  simp [δ_apply,e,f]

/-! ### Homology -/

def tank (A : Aces C) (d : ℤ) : Ringlet A.Canvas where
  cy := A.tone d ⊓ δ.ker
  ex := (A.tone (d+1)).map δ

abbrev lap (A : Aces C) (d : ℤ) := (A.tank d).cy

theorem mem_lap {x} : x ∈ A.lap d ↔ x ∈ A.tone d ∧ δ x = 0 := Iff.rfl

/-- Rational exact cube "K".
This is the homology of the total complex. The horizontal axes encode short
sequences and the vertical axes encode isomorphisms. -/
abbrev K (A : Aces C) (d : ℤ) := (A.tank d).H

def ink : A.lap d →ₗ[ℚ] A.K d := (A.tank d).mkH

theorem ink_rep : Function.Surjective (ink (A := A) (d := d)) := (A.tank d).onto

theorem ink_zero (x : A.lap d) :
    ink x = 0 ↔ ∃ y ∈ A.tone (d+1), δ y = x.val := (A.tank d).zero_iff x

theorem ink_eq (x y : A.lap d) :
    ink x = ink y ↔ ∃ z ∈ A.tone (d+1), δ z = x.val - y.val := (A.tank d).eq_iff x y

theorem vanishes (x : A.K d) (hd : d < 0) : x = 0 := by
  obtain ⟨x,rfl⟩ := ink_rep x
  have : x = 0 := Subtype.ext (funext (fun k => tone_over x.property.1 (by omega)))
  rw [this, map_zero]

/-! ### Functoriality -/

namespace OK

variable {F : C ⥤ D}

def draft (h : A.OK B F) : A.Canvas →ₗ[ℚ] B.Canvas where
  toFun x k := push (h.on k) (x k)
  map_add' x y := by funext; simp
  map_smul' c x := by funext; simp

theorem draft_apply (h : A.OK B F) (x k) :
    h.draft x k = push (h.on k) (x k) := rfl

theorem draft_strip (h : A.OK B F) (x : Row (A.Tube k)) :
    h.draft (strip k x) = strip k (push (h.on k) x) := by
  funext i; by_cases e : i=k
  · subst i; simp [draft_apply]
  · simp [draft_apply,e]

theorem draft_tone (h : A.OK B F) (x) (hx : x ∈ A.tone d) :
    h.draft x ∈ B.tone d := by
  intro k; rw [draft_apply]
  refine ⟨(hx k).grade.push _, (hx k).cured.push _, ?_⟩
  cases k
  · trivial
  · intro i a ha; rw [push_push, on_face, ← push_push, (hx (_+1)).side i a ha, map_zero]

theorem draft_δ (h : A.OK B F) (x) : h.draft (δ x) = δ (h.draft x) := by
  funext; simp [draft_apply, δ_apply, cut_apply, push_bd, push_push, on_face]

theorem draft_lap (h : A.OK B F) (x) (hx : x ∈ A.lap d) :
    h.draft x ∈ B.lap d := by
  rw [mem_lap] at *
  exact ⟨h.draft_tone _ hx.1, by rw [← draft_δ, hx.2, map_zero]⟩

/-- Action on K of a short-preserving functor. -/
def map (h : A.OK B F) : A.K d →ₗ[ℚ] B.K d :=
  (A.tank d).map (B.tank d) h.draft h.draft_lap (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, h.draft_tone x hx, (h.draft_δ x).symm⟩)

@[simp] theorem map_ink (h : A.OK B F) (x : A.lap d) :
    h.map (ink x) = ink ⟨h.draft x, h.draft_lap _ x.property⟩ := rfl

@[simp] theorem map_id (x : A.K d) : (ok_id A).map x = x := by
  obtain ⟨x,rfl⟩ := ink_rep x
  rw [map_ink]; congr 1; apply Subtype.ext
  funext; simp [draft_apply, on_id]

theorem map_map {G} (h : A.OK B F) (g : B.OK S G) (x : A.K d) :
    g.map (h.map x) = (h.comp g).map x := by
  obtain ⟨x,rfl⟩ := ink_rep x
  simp only [map_ink]; congr 1; apply Subtype.ext
  funext; simp [draft_apply, push_push]
  rfl

theorem map_eq {G} (h : A.OK B F) (g : A.OK B G) (e : F = G) :
    h.map (d := d) = g.map := by cases e; rfl

end OK

end BSD.P6.PathMark.Aces
end
end OAI.NumberTheory.BirchSwinnertonDyer
