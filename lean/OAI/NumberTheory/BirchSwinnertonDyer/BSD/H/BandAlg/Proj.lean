module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.WittListen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ProjImpl

/-!
# Witt projections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField

namespace BandAlg

section
open Font
variable {p : Nat.Primes} (A : BandAlg (CPlus p)) (P : Page) (U V : Cell)

/-- Existence of a Witt projection with prescribed ghosts. -/
theorem exists_font_proj (x : Font p A) :
    ∃ y : Font p A, ∀ j, ghost j y = A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x) := by
  exact A.exists_font_proj_impl ..

def fontPrism : Prism (Font p A) :=
  A.pr.induce ghost (fun _ _ => ext_ghost) (fun j => (p:ℝ)^j) (Ink.pz_pos p)
    (fun P U x => (A.exists_font_proj P U x).choose)
    (fun j P U x => (A.exists_font_proj P U x).choose_spec j)

lemma fontPrism_spec (x : Font p A) (j : ℤ) :
    ghost j (A.fontPrism.proj P U x) =
      A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x) :=
  (A.exists_font_proj P U x).choose_spec j

def fontProj : Font p A →ₗ[Ink p] Font p A where
  __ := A.fontPrism.proj P U
  map_smul' r x := by
    change A.fontPrism.proj P U (r • x) = r • A.fontPrism.proj P U x
    apply ext_ghost; intro j
    rw [fontPrism_spec, ghost_smul, ghost_smul, proj_smul, fontPrism_spec]

lemma fontPrism_proj (x : Font p A) : A.fontPrism.proj P U x = A.fontProj P U x := rfl

lemma ghost_fontProj (x : Font p A) (j : ℤ) :
    ghost j (A.fontProj P U x) = A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x) :=
  fontPrism_spec ..

lemma ghost_zero_fontProj (x : Font p A) :
    ghost 0 (A.fontProj P U x) = A.pr.proj P U (ghost 0 x) := by simp [ghost_fontProj]

lemma phi_fontProj (x : Font p A) (j : ℤ) :
    phi j (A.fontProj P U x) = A.fontProj P (U.dilate ((p:ℝ)^j)) (phi j x) := by
  apply ext_ghost; intro i
  simp [ghost_phi, ghost_fontProj, zpow_add₀ (Ink.p_pos p).ne', Cell.dilate_mul]

end

open Twist
variable {p : Nat.Primes} (A : BandAlg (CPlus p)) (P : Page) (U V : Cell)
variable {K : Type} [Field K]

def twistProj : Twist (Font p A) K →ₗ[Ink p] Twist (Font p A) K :=
  mapLinear (A.fontProj P U)

lemma coeff_twistProj {ι : Type*} (b : Module.Basis ι ℤ (𝓞 K)) (i : ι)
    (x : Twist (Font p A) K) :
    coeff b i (A.twistProj P U x) = A.fontProj P U (coeff b i x) :=
  coeff_mapLinear ..

lemma twistProj_simple (r : Font p A) (x : 𝓞 K) :
    A.twistProj P U (r • inc _ x) = A.fontProj P U r • inc _ x :=
  mapLinear_simple ..

lemma twistProj_left (r : Font p A) :
    A.twistProj P U (algebraMap _ (Twist (Font p A) K) r) =
      algebraMap _ _ (A.fontProj P U r) :=
  mapLinear_left ..

lemma twistProj_base_mul (x : Twist (Ink p) K) (y : Twist (Font p A) K) :
    A.twistProj P U (base (Font p A) x * y) = base _ x * A.twistProj P U y :=
  mapLinear_base_mul ..

lemma twistProj_inc_mul (x : 𝓞 K) (y : Twist (Font p A) K) :
    A.twistProj P U (inc _ x * y) = inc _ x * A.twistProj P U y :=
  mapLinear_inc_mul ..


lemma eval_twistProj (x : Twist (Font p A) K) (j : ℤ) (σ : K →+* CPlus p) :
    eval j σ (A.twistProj P U x) = A.pr.proj P (U.dilate ((p:ℝ)^j)) (eval j σ x) := by
  induction x using Twist.induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x =>
    rw [twistProj_simple, eval_smul, eval_smul, eval_inc, ghost_fontProj, mul_comm,
      mul_comm (Font.ghost _ _), ← Algebra.smul_def, ← Algebra.smul_def, proj_smul]

lemma phi_twistProj (x : Twist (Font p A) K) (j : ℤ) :
    phi j (A.twistProj P U x) = A.twistProj P (U.dilate ((p:ℝ)^j)) (phi j x) := by
  induction x using Twist.induction with
  | zero => simp
  | add _ _ ih jh => simp [ih, jh]
  | simple r x => simp [phi_smul, phi_inc, twistProj_simple, phi_fontProj]

variable [NumberField K]

variable (K) in
def twistPrism : Prism (Twist (Font p A) K) :=
  A.pr.induce (fun j : ℤ × (K →+* CPlus p) => eval j.1 j.2)
    (fun _ _ h => ext_eval fun j σ => h (j,σ)) (fun j => (p:ℝ)^j.1)
    (fun _ => Ink.pz_pos ..) (fun P U x => A.twistProj P U x) (fun _ _ _ _ => eval_twistProj ..)

lemma twistPrism_proj (x : Twist (Font p A) K) :
    (A.twistPrism K).proj P U x = A.twistProj P U x := rfl

section
variable (x : Font p A)

@[simp] lemma fontProj_top : A.fontProj P ⊤ x = x :=
  A.fontPrism.proj_top P x

@[simp] lemma fontProj_bot : A.fontProj P ⊥ x = 0 :=
  A.fontPrism.proj_bot P x

lemma fontProj_proj :
    A.fontProj P U (A.fontProj P V x) = A.fontProj P (U ⊓ V) x :=
  A.fontPrism.proj_proj P U V x

@[simp] lemma fontProj_idem :
    A.fontProj P U (A.fontProj P U x) = A.fontProj P U x :=
  A.fontPrism.proj_idem P U x

variable {U V}

lemma fontProj_mono (h : U ≤ V) :
    A.fontProj P U (A.fontProj P V x) = A.fontProj P U x := by
  rw [fontProj_proj, inf_eq_left.mpr h]

lemma fontProj_disjoint (h : Disjoint U V) : A.fontProj P U (A.fontProj P V x) = 0 :=
  A.fontPrism.proj_disjoint h P x

lemma fontProj_one (h : 0 ∈ U) : A.fontProj P U (1 : Font p A) = 1 :=
  A.fontPrism.proj_one h P

lemma fontProj_one_eq_zero (h : 0 ∉ U) : A.fontProj P U (1 : Font p A) = 0 :=
  A.fontPrism.proj_one_eq_zero h P

lemma fontProj_tiling {ι : Type} {s : Finset ι} {v : ι → Cell} (h : Tiling U s v) :
    ∑ i ∈ s, A.fontProj P (v i) x = A.fontProj P U x :=
  A.fontPrism.proj_tiling P h x

lemma fontProj_band (Q : Page) (e : Axis) (a b : ℝ) :
    A.fontProj P (.band e a b) x = A.fontProj Q (.band e a b) x :=
  A.fontPrism.proj_band P Q _ _ _ x

lemma fontProj_cut_add (d : Plane) {b : ℝ} (hb : b ≠ 0) :
    A.fontProj P (.cut d b) x + A.fontProj P (.cut (-d) (-b)) x = x :=
  A.fontPrism.proj_cut_add P x d hb

lemma fontProj_absorb {Q : Page} {d e : Plane} (h : P.place d = Q.place e) (b : ℝ) :
    A.fontProj Q (.cut e b) (A.fontProj P (.cut d b) x) = A.fontProj P (.cut d b) x :=
  A.fontPrism.proj_absorb h b x
end

section
variable (x : Twist (Font p A) K)

@[simp] lemma twistProj_top : A.twistProj P ⊤ x = x :=
  (A.twistPrism K).proj_top P x

@[simp] lemma twistProj_bot : A.twistProj P ⊥ x = 0 :=
  (A.twistPrism K).proj_bot P x

lemma twistProj_proj :
    A.twistProj P U (A.twistProj P V x) = A.twistProj P (U ⊓ V) x :=
  (A.twistPrism K).proj_proj P U V x

@[simp] lemma twistProj_idem :
    A.twistProj P U (A.twistProj P U x) = A.twistProj P U x :=
  (A.twistPrism K).proj_idem P U x

variable {U V}

lemma twistProj_mono (h : U ≤ V) :
    A.twistProj P U (A.twistProj P V x) = A.twistProj P U x := by
  rw [twistProj_proj, inf_eq_left.mpr h]

lemma twistProj_disjoint (h : Disjoint U V) : A.twistProj P U (A.twistProj P V x) = 0 :=
  (A.twistPrism K).proj_disjoint h P x

lemma twistProj_one (h : 0 ∈ U) : A.twistProj P U (1 : Twist (Font p A) K) = 1 :=
  (A.twistPrism K).proj_one h P

lemma twistProj_one_eq_zero (h : 0 ∉ U) : A.twistProj P U (1 : Twist (Font p A) K) = 0 :=
  (A.twistPrism K).proj_one_eq_zero h P

lemma twistProj_tiling {ι : Type} {s : Finset ι} {v : ι → Cell} (h : Tiling U s v) :
    ∑ i ∈ s, A.twistProj P (v i) x = A.twistProj P U x :=
  (A.twistPrism K).proj_tiling P h x

lemma twistProj_band (Q : Page) (e : Axis) (a b : ℝ) :
    A.twistProj P (.band e a b) x = A.twistProj Q (.band e a b) x :=
  (A.twistPrism K).proj_band P Q _ _ _ x

lemma twistProj_cut_add (d : Plane) {b : ℝ} (hb : b ≠ 0) :
    A.twistProj P (.cut d b) x + A.twistProj P (.cut (-d) (-b)) x = x :=
  (A.twistPrism K).proj_cut_add P x d hb

lemma twistProj_absorb {Q : Page} {d e : Plane} (h : P.place d = Q.place e) (b : ℝ) :
    A.twistProj Q (.cut e b) (A.twistProj P (.cut d b) x) = A.twistProj P (.cut d b) x :=
  (A.twistPrism K).proj_absorb h b x
end


variable {U}

lemma fontProj_const (r : Ink p) (h : 0 ∈ U) :
    A.fontProj P U (algebraMap _ _ r) = algebraMap _ _ r := by
  simpa [Algebra.smul_def, A.fontProj_one _ h] using
    (A.fontProj P U).map_smul r (1 : Font p A)

lemma fontProj_const_eq_zero (r : Ink p) (h : 0 ∉ U) :
    A.fontProj P U (algebraMap _ _ r) = 0 := by
  simpa [Algebra.smul_def, A.fontProj_one_eq_zero _ h] using
    (A.fontProj P U).map_smul r (1 : Font p A)

lemma twistProj_const (r : Twist (Ink p) K) (h : 0 ∈ U) :
    A.twistProj P U (base _ r) = base _ r := by
  simpa [A.twistProj_one _ h] using A.twistProj_base_mul P U r 1

lemma twistProj_const_eq_zero (r : Twist (Ink p) K) (h : 0 ∉ U) :
    A.twistProj P U (base _ r) = 0 := by
  simpa [A.twistProj_one_eq_zero _ h] using A.twistProj_base_mul P U r 1

end BandAlg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
