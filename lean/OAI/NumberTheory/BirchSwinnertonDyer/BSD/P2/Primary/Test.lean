module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Blocks
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Kernel tests

The kernels of bounded matrices, uniformly in the tape width. Later,
in the pp argument, we also consider images (projections) of these.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat

variable {σ : Scale} {F : Level}
variable {a b c d : Coords σ} {u v : ℝ}

structure Test (F : Level) (a : Coords σ) where
  b : Coords σ
  M : Mat a b
  ok : Moderate σ F M

namespace Test

variable (A : Test F a)

def target (u : ℝ) : ℝ := (A.ok.up u).choose

lemma allowed (u) : Allowed σ F (A.target u - u) A.M :=
  (A.ok.up u).choose_spec.2

/-- The test on the literal tapes. -/
def wireK (u : ℝ) : Subobject (wire F a u) :=
  kernelSubobject (feed F u (A.target u) A.M)

lemma kernel_eq_of_le {v'} (h : Allowed σ F (v-u) A.M) (le : v ≤ v') :
    kernelSubobject (feed F u v A.M) = kernelSubobject (feed F u v' A.M) := by
  have hv : Allowed σ F (v'-v) (1 : Mat A.b A.b) := .one (sub_nonneg.mpr le)
  have e : (feed F u v A.M) ≫ feed F v v' (1 : Mat A.b A.b) = feed F u v' A.M := by
    rw [feed_comp h hv]; simp
  rw [← e, kernel_comp, kernel_eq_bot_iff.mpr (mono_feed hv .one), pull_bot]

lemma wireK_eq (h : Allowed σ F (v-u) A.M) :
    A.wireK u = kernelSubobject (feed F u v A.M) :=
  (le_total (A.target u) v).elim
    (A.kernel_eq_of_le (A.allowed u)) (fun k ↦ (A.kernel_eq_of_le h k).symm)

def k (u : ℝ) : ℝ := size (A.wireK u)

lemma k_zero : A.k 0 = 0 := by
  refine le_antisymm ((size_le_len _).trans ?_) (size_nonneg _)
  simp [len_wire]

lemma wireK_shift {p : Pole} (hp : Pin F p) (e : v-u = p.width) :
    (A.wireK v).pull (feed F u v (scalar F a p)) = A.wireK u := by
  let s := A.target u
  have h : Allowed σ F (s-u) A.M := A.allowed u
  let t := s + p.width
  have h' : Allowed σ F (t-v) A.M := h.mono (by unfold t; linarith)
  have et : t-s = p.width := by unfold t; abel
  rw [wireK_eq _ h', ← kernel_comp, scalar_comm _ hp e et h, kernel_comp,
    kernel_eq_bot_iff.mpr (mono_feed (hp.at_gap _ et) (scalar_inj ..)), pull_bot]
  rfl

variable (w : World σ F)

/-- Kernel in the world. -/
def ker (u) : Subobject (w.tape a u) :=
  (A.wireK u).fmap w.inc

lemma size_ker (u) : size (A.ker w u) = A.k u :=
  w.lenPres.size_fmap _

lemma ker_eq (h : Allowed σ F (v-u) A.M) :
    A.ker w u = kernelSubobject (w.through u v A.M) := by
  rw [ker, wireK_eq _ h, fmap_kernel]
  rfl

lemma slide {p : Pole} (hp : Pin F p) (e : v-u = p.width) :
    (A.ker w v).pull (w.slide a u v p) = A.ker w u := by
  unfold ker World.slide World.through
  rw [← fmap_pull, wireK_shift _ hp e]

lemma through_le {N : Mat c a}
    (h : Allowed σ F (v-u) N) (hz : ∀ᶠ n in σ.f, A.M n * N n = 0) :
    imageSubobject (w.through u v N) ≤ A.ker w v := by
  rw [ker_eq _ _ (A.allowed v), image_le_kernel_iff, World.through_comp _ h (A.allowed v)]
  exact (w.through_congr ((A.allowed v).comp h) (N := 0) hz).trans w.through_zero

/-! ## Closure for pp-tests -/

def pre {N : Mat c a} (hN : Moderate σ F N) : Test F c where
  b := A.b
  M n := A.M n * N n
  ok := A.ok.mul hN

lemma ker_pre {N : Mat c a} (hN : Allowed σ F (v-u) N) :
    (A.pre hN.moderate).ker w u = (A.ker w v).pull (w.through u v N) := by
  have h : Allowed σ F (A.target v-u) (A.pre hN.moderate).M := (A.allowed v).comp hN
  rw [ker_eq _ _ h, ker_eq _ _ (A.allowed v),
    ← kernel_comp, World.through_comp _ hN (A.allowed v)]
  rfl

private lemma allows_two (A B : Test F a) (u) :
    ∃ v, Allowed σ F (v-u) A.M ∧ Allowed σ F (v-u) B.M :=
  ⟨max (A.target u) (B.target u), (A.allowed u).mono (by gcongr; exact le_max_left ..),
    (B.allowed u).mono (by gcongr; exact le_max_right ..)⟩

lemma moderate_rows (B : Test F a) : Moderate σ F (rows A.M B.M) :=
  let ⟨_,h,k⟩ := allows_two A B 0
  (h.rows k).moderate

def both (B : Test F a) : Test F a where
  b := pair A.b B.b
  M := rows A.M B.M
  ok := A.moderate_rows B

lemma ker_lift {C : Type*} [Category* C] [Abelian C] {X Y Z : C} (s : BinSum Y Z)
    (f : X ⟶ Y) (g : X ⟶ Z) :
    kernelSubobject (s.lift f g) = kernelSubobject f ⊓ kernelSubobject g := by
  rw [← pull_bot, ← s.subobj_bot, BinSum.subobj_eq_pull, pull_inf,
    ← pull_comp, ← pull_comp, s.lift_fst, s.lift_snd, pull_bot, pull_bot]

lemma ker_both (B : Test F a) (u) :
    (A.both B).ker w u = A.ker w u ⊓ B.ker w u := by
  obtain ⟨v, h, k⟩ := allows_two A B u
  have h' : Allowed σ F (v-u) (A.both B).M := h.rows k
  rw [ker_eq _ _ h', ker_eq _ _ h, ker_eq _ _ k]
  change kernelSubobject (w.through _ _ (rows A.M B.M)) = _
  rw [World.through_rows _ h k, ker_lift]

def full (F : Level) (a : Coords σ) : Test F a := ⟨a, 0, .zero⟩
def empty (F : Level) (a : Coords σ) : Test F a :=
  ⟨a, 1, (Allowed.one le_rfl).moderate⟩

lemma ker_full : (full F a).ker w u = ⊤ := by
  rw [ker_eq _ _ (v := u) (show Allowed _ _ _ _ from (Allowed.zero (A := a) (B := a)))]
  change kernelSubobject (w.through _ _ (0 : Mat a a)) = _
  rw [World.through_zero, kernelSubobject_zero]

lemma ker_empty : (empty F a).ker w u = ⊥ := by
  have h : Allowed σ F (u-u) (empty F a).M := Allowed.one (by simp)
  rw [ker_eq _ _ h]
  change kernelSubobject (w.through _ _ (1 : Mat a a)) = _
  rw [World.through_one, kernel_eq_bot_iff]
  infer_instance

end BSD.P2.Primary.Test

end OAI.NumberTheory.BirchSwinnertonDyer
