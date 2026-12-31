module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Stone
import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.FlatMore
import Mathlib.Basic.ENNReal.Operations

/-!
# Cokernels of towers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Tower

open Function

variable {R : Type} [Ring R] {S T U : Tower R} {p : ℕ}

namespace Hom

variable (f : S ⟶t T)

@[instance_reducible] def coker : Tower R where
  X n := .quot _ (LinearMap.range (f.f n))
  down h := Submodule.mapQ _ _ (T.down h) <| by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(f.down_f h x).symm⟩
  down_self n x := by
    obtain ⟨y,rfl⟩ := (LinearMap.range (f.f n)).mkQ_surjective x
    simp
  down_down {i j k} h h' x := by
    obtain ⟨y,rfl⟩ := (LinearMap.range (f.f k)).mkQ_surjective x
    simp

def quot : T ⟶t f.coker where
  f n := (LinearMap.range (f.f n)).mkQ
  down_f _ _ := rfl

lemma quot_surjective (n) : Surjective (f.quot.f n) :=
  (LinearMap.range (f.f n)).mkQ_surjective

lemma quot_exact (n) : Exact (f.f n) (f.quot.f n) :=
  fun _ => Submodule.Quotient.mk_eq_zero _

@[simp] lemma quot_f (n x) : f.quot.f n (f.f n x) = 0 :=
  (f.quot_exact n _).2 ⟨_,rfl⟩

lemma lim_quot_surjective (hs : S.Epi) : Surjective f.quot.lim :=
  fun x => lim_exact_of_epi f f.quot hs f.quot_exact x fun n => f.quot_surjective n _

lemma L_quot_surjective (p) (hs : S.Epi) : Surjective (f.quot.L p) :=
  Ob.Lmap_surjective p (f.lim_quot_surjective hs)

lemma lim_quot_exact (mono : ∀ n, Injective (f.f n)) : Exact f.lim f.quot.lim :=
  f.lim_left_exact _ mono f.quot_exact

lemma L_quot_exact (p) (mono : ∀ n, Injective (f.f n)) :
    Exact (f.L p) (f.quot.L p) :=
  Ob.Lmap_exact p (f.lim_quot_exact mono)

lemma coker_flat (hs : S.Flat p) (ht : T.Flat p)
    (mono : ∀ n, Injective (f.f n)) : f.coker.Flat p :=
  flat_right f f.quot (fun n => ⟨mono n, f.quot_exact n, f.quot_surjective n⟩) hs ht

def desc (g : T ⟶t U) (h : ∀ n x, g.f n (f.f n x) = 0) : f.coker ⟶t U where
  f n := (LinearMap.range (f.f n)).liftQ (g.f n) <| by rintro _ ⟨x,rfl⟩; exact h n x
  down_f {_ n} j x := by
    obtain ⟨x,rfl⟩ := f.quot_surjective n x
    exact g.down_f j x

@[simp] lemma desc_quot (g : T ⟶t U) (h n x) :
    (f.desc g h).f n (f.quot.f n x) = g.f n x := rfl

@[simp] lemma desc_comp_quot (g : T ⟶t U) (h) :
    (f.desc g h).comp f.quot = g := rfl

lemma desc_inj_iff (g : T ⟶t U) (h n) :
    Injective ((f.desc g h).f n) ↔ Exact (f.f n) (g.f n) := by
  constructor
  · intro H x
    rw [← f.desc_quot g h, map_eq_zero_iff _ H, f.quot_exact n]
  · intro e
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := f.quot_surjective n x
    rw [desc_quot, e x, f.quot_exact n]
    exact fun v => v

lemma exact_of_one (g : T ⟶t U) (h : ∀ n x, g.f n (f.f n x) = 0)
    (hs : S.Flat p) (ht : T.Flat p) (hu : U.Budget p)
    (mono : Injective (f.f 1)) (e : Exact (f.f 1) (g.f 1)) (n) :
    Exact (f.f n) (g.f n) :=
  (f.desc_inj_iff g h n).mp <| injective_of_one _
    (f.coker_flat hs ht (f.injective_of_one hs ht.budget mono)) hu
    ((f.desc_inj_iff _ _ _).mpr e) _

lemma saturated (hs : S.Flat p) (ht : T.Flat p)
    (mono : ∀ n, Injective (f.f n)) (x) :
    T.lim.inc p x ∈ LinearMap.range (f.L p) ↔ x ∈ LinearMap.range f.lim := by
  change _ ∈ Set.range _ ↔ _ ∈ Set.range _
  rw [← f.L_quot_exact _ mono _, ← f.lim_quot_exact mono _, L_inc,
    map_eq_zero_iff _ (f.coker_flat hs ht mono).inc_injective]

end Hom

lemma Stone.coker {E : Point} {S T : Tower E.R}
    (hs : S.Stone) (ht : T.Stone) (f : S ⟶t T) : f.coker.Stone :=
  fun n => (ht n).module_quotient ((hs n).linear_range (f.f n))

namespace Flat

variable {E : Point} {T : Tower E.R}

lemma length_eq (h : T.Flat p) (n) :
    E.length (T.X n) = n * E.length (T.X 1) := by
  induction n with
  | zero =>
    let := h.step.subsingleton_zero
    rw [E.length_subsingleton]
    simp
  | succ n ih =>
    rw [E.length_exact _ _ (h.step.inj n) (h.step.exact n).linearMap_ker_eq.symm (h.epi _),
      ih, Nat.cast_succ, add_mul, one_mul]

lemma length_ne (h : T.Flat p) (fin : E.length (T.X 1) ≠ ⊤) (n) :
    E.length (T.X n) ≠ ⊤ := by
  rw [h.length_eq]
  exact ENNReal.mul_ne_top (by simp) fin

lemma rk_eq (h : T.Flat p) (fin : E.length (T.X 1) ≠ ⊤) (f : T ⟶t T)
    (idem : f.comp f = f) (n) :
    E.rk (f.f n) = n * E.rk (f.f 1) := by
  induction n with
  | zero =>
    let := h.step.subsingleton_zero
    rw [show f.f 0 = 0 from LinearMap.ext fun _ => Subsingleton.elim ..]
    simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← ih]
    exact E.rk_filtered_idem _ _ (h.step.inj n) (h.epi _) (h.step.exact n).linearMap_ker_eq.symm
      (LinearMap.ext fun x => f.respects h h n x)
      (LinearMap.ext fun x => (f.down_f _ x).symm)
      (congrArg (fun a => a.f (n+1)) idem) (h.length_ne fin _)

end Flat

end OAI.NumberTheory.Langlands.BlochKato.TP.Tower
