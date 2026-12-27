module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Pin.Pinned
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Aim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Extend

/-!
# Launching a recentering

Change rig to the pinned rig. In pulling a system back along
the forgetful functor we again maximalize the height, a harmless
extra step which simplifies interfaces.

Reduces the recentering lemma to its same-rig version (`Travel`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter
open CAT CategoryTheory MonoidalCategory
open P2.Count (Scale)
open Functor.Monoidal

variable {P : Places} {G : Rig} {σ : Scale}

/-- Maximalize after pulling back along an embedding of systems. -/
lemma lower_height {H : Rig} {S : System P H}
    (T : HSystem P G) (f : S.Embedding T.toSystem 1) :
    ∃ h, S.Maximal h ∧ ∀ {A} (x : S.gen.pt A), h x ≤ T.h (f.gen.map x) := by
  have ha : S.Admissible (fun x a => T.h (f.gen.map x) ≤ ↑a) := by
    constructor
    · intro A m
      rw [f.gen.map_test,T.h_test,WithTop.coe_zero]
    · intro A D x y a b h k
      rw [f.gen.map_ten,T.h_act,T.h_ten,WithTop.coe_add]
      exact add_le_add h k
    · intro A x a h u m
      have eq := f.Q_map u x (m.eval S.gen)
      rw [one_pow,one_mul,f.gen.map_test] at eq
      rw [← eq]
      exact WithTop.coe_le_coe.mp ((T.maximal.bound ..).trans h)
  obtain ⟨h,h₁,h₂⟩ := ha.exists_maximal
  exact ⟨h,h₁,fun _ => Cost.upper (fun _ he => h₂ he.le)⟩

namespace Pin

variable (B : PRE P G σ)

abbrev raw (X : Raw G) := X.pull (forget B)

lemma ten (X : Raw G) {a b : rig B}
    (x : (raw B X).pt a) (y : (raw B X).pt b) :
    x ⊗ₛ y = X.ten (A := (forget B).obj a) (B := (forget B).obj b) x y :=
  X.act_refl _

lemma label_ten (X : Raw G) {a b : Label σ}
    (x : B.point X a) (y : B.point X b) :
    (assign B).ten (X := raw B X) (A := a) (C := b) x y = B.ten x y := by
  rw [Assignment.ten,ten]
  rfl

abbrev sys := B.toSystem.pull (forget B)

abbrev emb : (sys B).Embedding B.toSystem 1 :=
  B.toSystem.pullEmb (forget B) (fun _ => rfl)

abbrev asn : Assigned P (rig B) σ where
  toSystem := sys B
  h := (lower_height B.toHSystem (emb B)).choose
  maximal := (lower_height B.toHSystem (emb B)).choose_spec.1
  toAssignment := assign B

lemma h_le {A} (x : (asn B).gen.pt A) :
    (asn B).h x ≤ B.h ((emb B).gen.map x) :=
  (lower_height B.toHSystem (emb B)).choose_spec.2 x

lemma h_zero {A} (x : (asn B).gen.pt A) (h : B.h ((emb B).gen.map x) = 0) :
    (asn B).h x = 0 :=
  le_antisymm ((h_le B x).trans h.le) ((asn B).h_nonneg x)

def c : ∀ (j : Option P) (_ : ℝ) (A), (asn B).st j A
  | none, t, A => B.c none t A
  | some v, t, A => B.c (some v) t A

lemma center (X : Raw G) (A : rig B) (x : (raw B X).pt A) :
    Centered (X := X) (A := (forget B).obj A) x → Centered x :=
  ((X.pullEmb _).centered_map x).mp

abbrev launched : PRE P (rig B) σ where
  toAssigned := asn B
  c := c B
  c_zero
    | none => B.c_zero none
    | some v => B.c_zero (some v)
  coil
    | none => (B.coil none).induce (fun _ x => x) 1 one_pos
        (fun _ _ => (one_mul _).symm) (fun _ _ => rfl) (label_ten B B.gen) (fun _ _ _ => rfl)
    | some v => (B.coil (some v)).induce (fun _ x => x) 1 one_pos
        (fun _ _ => (one_mul _).symm) (fun _ _ => rfl) (label_ten B (B.loc v)) (fun _ _ _ => rfl)
  ray_c
    | none => B.ray_c none
    | some v => B.ray_c (some v)
  centered_c
    | none, ht, A => center B B.gen ((assign B).F.obj A) (B.c none _ A) (B.centered_c none ht A)
    | some v, ht, A => center B (B.loc v) ((assign B).F.obj A) (B.c (some v) _ A) (B.centered_c (some v) ht A)
  h_c ht A := h_zero B _ (B.h_c ht A)
  R_c := B.R_c

def course (hd : ∀ A : G, Dense {x : B.gen.pt A | B.h x ≠ ⊤}) :
    Course (launched B) where
  d := d B
  act := d_act B
  ten A T := ten B B.gen (a := A) (b := T) _ _
  blk := d_blk B
  centered A := center B B.gen A (d B A) (d_centered B A)
  free A := h_zero B _ (d_free B A)
  dense A := (hd ((forget B).obj A)).mono (fun _ hx => ne_top_of_le_ne_top hx (h_le B (A := A) _))
  label _ := rfl

def includeRaw (X : Raw G) : X.Embedding (raw B X) (old B) 1 where
  pos := one_pos
  map x := x
  dist_map _ _ := (one_mul _).symm
  map_zero _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl
  map_shift t x := by rw [one_mul]
  map_act _ _ := rfl
  map_ten x y := by
    rw [ten]
    exact (X.act_refl _).symm
  map_blk _ _ _ := rfl

abbrev includeOld : B.toHSystem.Embedding (launched B).toHSystem 1 where
  F := old B
  cnt_obj _ := rfl
  gen := includeRaw B B.gen
  loc v := includeRaw B (B.loc v)
  map_R _ _ _ := rfl
  h_le {A} x := by
    rw [one_pow,Real.toNNReal_one,one_smul]
    exact h_le B (A := (old B).obj A) x

def start : ∀ (j : Option P) {A}, B.st j A → (launched B).st j A
  | none, _, x => x
  | some _, _, x => x

variable (j : Option P) {A D : Label σ}

lemma start_dist (x y : B.st j A) :
    dist (start B j x) (start B j y) = dist x y := by cases j <;> rfl

lemma start_zero : start B j (0 : B.st j A) = 0 := by cases j <;> rfl

lemma start_centered (x : B.st j A) : Centered x → Centered (start B j x) := by
  cases j with
  | none => exact center B B.gen ((assign B).F.obj A) x
  | some v => exact center B (B.loc v) ((assign B).F.obj A) x

lemma start_act (e : A ≅ D) (x : B.st j A) :
    start B j (B.act e x) = (launched B).act e (start B j x) := by cases j <;> rfl

lemma start_ten (x : B.st j A) (y : B.st j D) :
    start B j (B.ten x y) = (launched B).ten (start B j x) (start B j y) := by
  cases j with
  | none => exact (label_ten B B.gen x y).symm
  | some v => exact (label_ten B (B.loc v) x y).symm

lemma start_flow (x : B.st j A) (t) :
    start B j ((B.hot j A).flow x t) = ((launched B).hot j A).flow (start B j x) t := by
  cases j <;> rfl

def prepend {H : Rig} {C : Anchored P H σ}
    (J : Journey (launched B) C) : Journey B C where
  obeys
    | none, L, h => J.obeys none L ((emb B).gen.obeys h)
    | some v, L, h => J.obeys (some v) L (((emb B).loc v).obeys h)
  outDense := J.outDense
  pi j _ x := J.pi j (start B j x)
  pi_zero _ _ := by rw [start_zero,J.pi_zero]
  dist_le j _ x y := (J.dist_le j _ _).trans (start_dist B j x y).le
  dist_limit j _ x y := (J.dist_limit j (start B j x) (start B j y)).congr
    (fun _ => by rw [← start_flow, ← start_flow, start_dist])
  centered j _ _ h := J.centered j (start_centered B j _ h)
  pi_act _ _ _ _ _ := by rw [start_act,J.pi_act]
  pi_ten _ _ _ _ _ := by rw [start_ten,J.pi_ten]
  pi_flow _ _ _ _ ht := by rw [start_flow,J.pi_flow _ _ ht]
  pi_scale s x := J.pi_scale s (start B none x)
  norm x := J.norm (start B none x)
  height x := (J.height (start B none x)).trans (h_le B _)
  pi_special x v h := J.pi_special (start B none x) v h

theorem reduce (hd : ∀ A : G, Dense {x : B.gen.pt A | B.h x ≠ ⊤})
    (h : Travel (course B hd)) :
    ∃ (H : Rig) (C : Anchored P H σ), Nonempty (Recenter B C) := by
  obtain ⟨C,⟨J⟩,h⟩ := h
  obtain ⟨f⟩ := h (includeOld B) (fun _ => rfl)
  exact ⟨_,C,⟨prepend B J,f⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Recenter.Pin
