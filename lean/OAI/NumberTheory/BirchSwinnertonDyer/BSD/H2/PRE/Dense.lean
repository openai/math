module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HOps

/-!
# Dense restriction of a system with one-sided anchors

Same labels and locals; anchors reset to origin for irrelevant negative times.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

variable {P : Places} {G : Rig} {σ : Scale} {A C : Label σ}

namespace PRE
variable (B : PRE P G σ)

def thinAnchor : (j : Option P) → ℝ → (A : Label σ) →
    (B.toHSystem.dense.site j).pt (B.F.obj A)
  | none, t, A => ⟨B.c none (max t 0) A, B.mem_denseRegion _ (by
      rw [B.h_c (le_max_right t 0)]
      simp)⟩
  | some v, t, A => B.c (some v) (max t 0) A

abbrev thin : PRE P G σ where
  toHSystem := B.toHSystem.dense
  toAssignment := B.toAssignment
  c := B.thinAnchor
  c_zero j A := by
    cases j with
    | none =>
      apply Subtype.ext
      rw [thinAnchor]
      exact (by simp : B.c none (max 0 0) A = 0)
    | some v => simp [thinAnchor]
  coil j := by
    cases j with
    | none =>
      exact (B.coil none).induce (fun _ x => x.1) 1 one_pos
        (fun x y => (one_mul (dist x y)).symm) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht _ => by simp [thinAnchor, max_eq_left (show 0 ≤ t from ht)])
    | some v =>
      exact (B.coil (some v)).induce (fun _ x => x) 1 one_pos
        (fun x y => (one_mul (dist x y)).symm) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun t ht _ => by simp [thinAnchor, max_eq_left (show 0 ≤ t from ht)])

  ray_c j A := by
    intro s t hs ht
    have h : dist (B.c j (max s 0) A) (B.c j (max t 0) A) = |s - t| * √A.rate := by
      rw [max_eq_left hs, max_eq_left ht]
      exact B.ray_c _ A hs ht
    cases j <;> exact h
  centered_c j {t} _ A := by
    have h := B.centered_c j (le_max_right t 0) A
    cases j <;> exact h
  h_c {t} _ A := B.h_c (le_max_right t 0) A
  R_c v t A := B.R_c v (max t 0) A


theorem thin_dense (Z) : Dense {x : B.thin.gen.pt Z | B.thin.h x ≠ ⊤} :=
  B.dense_finite Z

theorem thin_c_loc (v : P) {t} (ht : 0 ≤ t) (A) :
    B.thin.c (some v) t A = B.c (some v) t A :=
  congrArg (fun t => B.c (some v) t A) (max_eq_left ht)

/-- Inclusion at generic label. -/
def inflate (x : B.thin.st none A) : B.st none A := x.1

theorem exists_inflate {x : B.st none A} (hx : B.h x ≠ ⊤) : ∃ y, B.inflate y = x :=
  ⟨⟨x,B.mem_denseRegion x hx⟩, rfl⟩

@[simp] theorem dist_inflate (x y : B.thin.st none A) :
    dist (B.inflate x) (B.inflate y) = dist x y := rfl

@[simp] theorem inflate_zero (A) : B.inflate (0 : B.thin.st none A) = 0 := rfl

@[simp] theorem centered_inflate (x : B.thin.st none A) :
    Centered (B.inflate x) ↔ Centered x := .rfl

theorem inflate_c {t} (ht : 0 ≤ t) (A) :
    B.inflate (B.thin.c none t A) = B.c none t A :=
  congrArg (fun t => B.c none t A) (max_eq_left ht)

@[simp] theorem inflate_act (e : A ≅ C) (x : B.thin.st none A) :
    B.inflate (B.thin.act e x) = B.act e (B.inflate x) := rfl


@[simp] theorem inflate_ten (x : B.thin.st none A) (y : B.thin.st none C) :
    B.inflate (B.thin.ten x y) = B.ten (B.inflate x) (B.inflate y) := rfl

@[simp] theorem inflate_mix (t) (x y : B.thin.st none A) :
    B.inflate (mix t x y) = mix t (B.inflate x) (B.inflate y) :=
  map_mix_of_dist B.inflate 1 (fun x y => (one_mul (dist x y)).symm) ..

@[simp] theorem inflate_scale (t) (x : B.thin.st none A) :
    B.inflate (scale t x) = scale t (B.inflate x) :=
  map_scale_of_mix _ (B.inflate_zero A) B.inflate_mix ..

@[simp] theorem inflate_inj (x y : B.thin.st none A) : B.inflate x = B.inflate y ↔ x = y :=
  ⟨Subtype.ext, congrArg _⟩

@[simp] theorem emits_inflate (x : B.thin.st none A) (f : Label.Map A C)
    (y : B.thin.st none C) :
    B.emits (B.inflate x) f (B.inflate y) ↔ B.thin.emits x f y :=
  B.inflate_inj (B.thin.act (Label.S f) (B.thin.ten x y)) (B.thin.ten x y)

@[simp] theorem h_inflate (x : B.thin.st none A) : B.h (B.inflate x) = B.thin.h x := rfl

@[simp] theorem R_inflate (v : P) (x : B.thin.st none A) :
    B.R v (B.inflate x) = B.thin.R v x := rfl

theorem thin_R_scale (v : P) (x : B.thin.st none A) (t) :
    B.thin.R v (scale t x) = B.R v (scale t (B.inflate x)) := by
  rw [← B.inflate_scale, B.R_inflate]

end PRE

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
