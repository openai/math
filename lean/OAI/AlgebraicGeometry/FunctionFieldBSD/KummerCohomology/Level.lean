module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coeff

/-!
# Étale cohomology with μ_n; Kummer LES maps

All degrees. Pullback for arbitrary scheme morphisms, Kummer connecting map
whenever n invertible on X. `br` denotes untruncated H² of G_m.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {X Y Z : Scheme.{0}} {n m : ℕ} {i j : ℤ}

/-- Étale cohomology with μ_n. -/
abbrev H (n : ℕ) (X : Scheme.{0}) (i : ℤ) : Type 1 := (mu n X).H i

/-- Étale cohomology with G_m. -/
abbrev HU (X : Scheme.{0}) (i : ℤ) : Type 1 := (units X).H i

def pull (n : ℕ) (i : ℤ) (f : X ⟶ Y) : H n Y i →+ H n X i :=
  (muMap n f).H i

@[simp] lemma pull_id (n : ℕ) (i : ℤ) :
    pull n i (𝟙 X) = .id _ := by
  rw [pull, muMap_id, AbSh.Arrow.id_H]

lemma pull_comp (n : ℕ) (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull n i (f ≫ g) = (pull n i f).comp (pull n i g) := by
  unfold pull
  rw [muMap_comp, AbSh.Arrow.comp_H]

lemma pull_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : H n Z i) :
    pull n i (f ≫ g) x = pull n i f (pull n i g x) := by rw [pull_comp]; rfl

def pullU (i : ℤ) (f : X ⟶ Y) : HU Y i →+ HU X i :=
  (unitsMap f).H i

@[simp] lemma pullU_id (i : ℤ) :
    pullU i (𝟙 X) = .id _ := by
  rw [pullU, unitsMap_id, AbSh.Arrow.id_H]

lemma pullU_comp (i : ℤ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullU i (f ≫ g) = (pullU i f).comp (pullU i g) := by
  unfold pullU
  rw [unitsMap_comp, AbSh.Arrow.comp_H]

lemma pullU_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : HU Z i) :
    pullU i (f ≫ g) x = pullU i f (pullU i g x) := by rw [pullU_comp]; rfl

def lower (h : m ∣ n) (X : Scheme.{0}) (i : ℤ) : H n X i →+ H m X i :=
  (lowerMu h X).H i

lemma lower_self (hn : 0 < n) (X : Scheme.{0}) (i : ℤ) :
    lower (dvd_refl n) X i = .id _ := by
  rw [lower, lowerMu_self hn, AbSh.Hom.id_H]

lemma lower_lower {l : ℕ} (e : l ∣ m) (h : m ∣ n) (x : H n X i) :
    lower e X i (lower h X i x) = lower (e.trans h) X i x := by
  unfold lower
  rw [← lowerMu_comp e h, AbSh.Hom.comp_H]
  rfl

lemma lower_pull (h : m ∣ n) (f : X ⟶ Y) (x : H n Y i) :
    lower h X i (pull n i f x) = pull m i f (lower h Y i x) := by
  unfold lower pull
  rw [← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, lowerMu_muMap,
    AbSh.Arrow.comp_H, AbSh.Hom.arrow_H]
  rfl

def toU (n : ℕ) (X : Scheme.{0}) (i : ℤ) : H n X i →+ HU X i := (incl n X).H i

lemma toU_pull (f : X ⟶ Y) (x : H n Y i) :
    toU n X i (pull n i f x) = pullU i f (toU n Y i x) := by
  unfold toU pull pullU
  rw [← AbSh.Hom.arrow_H, ← AddMonoidHom.comp_apply, ← AbSh.Arrow.comp_H, incl_muMap,
    AbSh.Arrow.comp_H, AbSh.Hom.arrow_H]
  rfl

section

variable {S : Site} (A : AbSh S)

private lemma H_times (n : ℕ) (i : ℤ) :
    (n • AbSh.Hom.id A).H i = n • AddMonoidHom.id _ :=
  (map_nsmul (AbSh.Hom.HAdd i) n (AbSh.Hom.id A)).trans
    (congrArg (n • ·) (AbSh.Hom.id_H i))

end

lemma kill (x : H n X i) : n • x = 0 := by
  have e := H_times (mu n X) n i
  rw [killed, AbSh.Hom.zero_H] at e
  exact DFunLike.congr_fun e.symm x

lemma times_H (n : ℕ) (X : Scheme.{0}) (i : ℤ) :
    (times n X).H i = n • AddMonoidHom.id _ :=
  H_times _ n i

lemma toU_lower (h : m ∣ n) (x : H n X i) :
    toU m X i (lower h X i x) = (n / m) • toU n X i x := by
  unfold toU lower
  rw [← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_H, incl_lowerMu, AbSh.Hom.comp_H, times_H]
  rfl

/-- The positive connecting homomorphism. -/
def conn (h : Good n X) ⦃i j : ℤ⦄ (e : i+1 = j) : HU X i →+ H n X j :=
  h.shortExact.conn e

lemma les (h : Good n X) :
    Cx.LES (toU n X) (fun _ => n • AddMonoidHom.id _) (conn h) := by
  have t := h.shortExact.les
  rwa [funext (times_H n X)] at t

lemma pull_conn (h : Good n Y) (e : i+1 = j) (f : X ⟶ Y) (x : HU Y i) :
    pull n j f (conn h e x) = conn (h.pull f) e (pullU i f x) :=
  (h.shortExact.conn_arrow (h.pull f).shortExact (muMap n f) (unitsMap f) (unitsMap f)
    (incl_muMap ..) (times_unitsMap ..) e x).symm

lemma lower_conn (d : m ∣ n) (h : Good n X) (e : i+1 = j) (x : HU X i) :
    lower d X j (conn h e x) = conn (h.of_dvd d) e x := by
  have t := h.shortExact.conn_natural (h.of_dvd d).shortExact (lowerMu d X)
    (times (n / m) X) (.id _) (incl_lowerMu d X)
    (by rw [← times_mul, Nat.mul_div_cancel' d, AbSh.Hom.id_comp]) e x
  rw [AbSh.Hom.id_H] at t
  exact t.symm

/-- Untruncated étale-cohomological Brauer group H²(X,G_m). -/
abbrev br (X : Scheme.{0}) := HU X 2

abbrev brPull (f : X ⟶ Y) : br Y →+ br X := pullU 2 f

abbrev toBr (n : ℕ) (X : Scheme.{0}) : H n X 2 →+ br X := toU n X 2

lemma toBr_pull (f : X ⟶ Y) (x : H n Y 2) :
    toBr n X (pull n 2 f x) = brPull f (toBr n Y x) := toU_pull f x

lemma range_toBr (h : Good n X) (x : br X) :
    n • x = 0 ↔ ∃ y, toBr n X y = x := (les h).mid 2 x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
