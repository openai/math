module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Moderately graded lists

A piece of bookkeeping for summing infinite families with decay:
graded finite multiplicities of at most moderate growth.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

noncomputable section

/-- A moderate family of lists indexed by natural-number degrees. -/
structure Grading {ι : Type*} (u : ι → ℝ) (J : ι → Type*) where
  deg : ∀ i, J i → ℕ
  finite : ∀ i n, Finite {j // deg i j ≤ n}
  moderate : Moderate (fun p : ι × ℕ => |u p.1| + ell p.2)
    (fun p => (Nat.card {j // deg p.1 j ≤ p.2} : ℝ))

namespace Grading

variable {ι : Type*} {u v : ι → ℝ} {J : ι → Type*} (G : Grading u J)

/-- Size parameter including degree. -/
abbrev param (x : Sigma J) : ℝ := |u x.1| + ell (G.deg x.1 x.2)

/-- Weight adjustment requiring decay with degree. -/
abbrev decay (w : ι → ℝ) (x : Sigma J) : ℝ := w x.1 - G.deg x.1 x.2

theorem moderate_deg : Moderate G.param (fun x => G.deg x.1 x.2) := by
  unfold param; growth_bound

theorem poly_base : Poly G.param (fun x => u x.1) := by
  unfold param; growth_bound

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Moderate.pair {a b : ι → ℕ}
    (ha : Moderate u (fun i => a i)) (hb : Moderate u (fun i => b i)) :
    Moderate u (fun i => Nat.pair (a i) (b i)) := by
  refine (((ha.max hb).add (Moderate.const u 1)).pow 2).of_le' fun i => ?_
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.pair_lt_max_add_one_sq (a i) (b i)).le

/-- A moderate injection into ℕ is an equivalent description. -/
theorem exists_code : ∃ c : ∀ i, J i → ℕ, (∀ i, Function.Injective (c i)) ∧
    Moderate G.param (fun x => c x.1 x.2) := by
  have := G.finite
  let e (i : ι) (n : ℕ) := Finite.equivFin {j // G.deg i j ≤ n}
  let d i n (j : J i) (h : G.deg i j ≤ n) := (e i n ⟨j,h⟩).val
  refine ⟨fun i j => Nat.pair (G.deg i j) (d i (G.deg i j) j le_rfl), ?_, ?_⟩
  · intro i j j' h
    obtain ⟨h₀,h₁⟩ := Nat.pair_eq_pair.mp h
    simp only [h₀] at h₁
    exact congrArg Subtype.val ((e _ _).injective (Fin.ext h₁))
  · refine G.moderate_deg.pair ?_
    refine (G.moderate.comp (fun x : Sigma J => (x.1, G.deg x.1 x.2))).of_le' fun x => ?_
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact (e _ _ _).isLt.le

theorem code_aux (d : ∀ i, J i → ℕ)
    (hc : ∃ c : ∀ i, J i → ℕ, (∀ i, Function.Injective (c i)) ∧
      Moderate (fun x : Sigma J => |u x.1| + ell (d x.1 x.2)) (fun x => c x.1 x.2)) :
    (∀ i n, Finite {j // d i j ≤ n}) ∧
    Moderate (fun p : ι × ℕ => |u p.1| + ell p.2)
      (fun p => (Nat.card {j // d p.1 j ≤ p.2} : ℝ)) := by
  obtain ⟨c,hi,h⟩ := hc
  obtain ⟨P,hP⟩ := h.bound
  let r i (n : ℕ) := Real.exp (P (|u i| + ell n))
  let f i n (j : {j // d i j ≤ n}) : Fin (⌊r i n⌋₊+1) := ⟨c i j, by
    refine Nat.lt_succ_of_le (Nat.le_floor ((le_abs_self _).trans ((hP ⟨i,j⟩).trans ?_)))
    rw [abs_of_nonneg (by positivity)]
    dsimp [r]
    gcongr
    simpa using j.property⟩
  have hf i n : Function.Injective (f i n) := fun _ _ h => Subtype.ext (hi i (congrArg Fin.val h))
  refine ⟨fun i n => Finite.of_injective _ (hf i n), ?_⟩
  refine Moderate.of_le' (f := fun p => r p.1 p.2 + 1) (by dsimp [r]; growth_bound) ?_
  rintro ⟨i,n⟩
  rw [abs_of_nonneg (by positivity)]
  refine (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (hf i n))).trans ?_
  rw [Nat.card_fin, Nat.cast_add, Nat.cast_one]
  exact add_le_add (Nat.floor_le (by dsimp [r]; positivity)) le_rfl

/-- Constructor from an injection. -/
def ofCode (d : ∀ i, J i → ℕ)
    (hc : ∃ c : ∀ i, J i → ℕ, (∀ i, Function.Injective (c i)) ∧
      Moderate (fun x : Sigma J => |u x.1| + ell (d x.1 x.2)) (fun x => c x.1 x.2)) :
    Grading u J where
  deg := d
  finite := (code_aux d hc).1
  moderate := (code_aux d hc).2

/-- Replace the degree function by any new one such that the old
degree is moderate with respect to the new grade parameter. -/
def regrade (d : ∀ i, J i → ℕ)
    (h : Moderate (fun x : Sigma J => |u x.1| + ell (d x.1 x.2)) (fun x => G.deg x.1 x.2)) :
    Grading u J :=
  ofCode d (by
    obtain ⟨c,hi,hc⟩ := G.exists_code
    exact ⟨c,hi,hc.mono (by unfold param; growth_bound)⟩)

@[simp] theorem regrade_deg (d : ∀ i, J i → ℕ) (h) : (G.regrade d h).deg = d := rfl

def reindex {κ : Type*} (r : κ → ι) :
    Grading (fun i => u (r i)) (fun i => J (r i)) where
  deg i := G.deg (r i)
  finite i := G.finite (r i)
  moderate := G.moderate.comp (fun p : κ × ℕ => (r p.1,p.2))

def mono (h : Poly v u) : Grading v J where
  deg := G.deg
  finite := G.finite
  moderate := G.moderate.mono (by growth_bound)

@[simp] theorem reindex_deg {κ : Type*} (r : κ → ι) (i) :
    (G.reindex r).deg i = G.deg (r i) := rfl
@[simp] theorem mono_deg (h : Poly v u) : (G.mono h).deg = G.deg := rfl

variable {K : ι → Type*}

def inject (f : ∀ i, K i → J i) (hf : ∀ i, Function.Injective (f i)) :
    Grading u K :=
  ofCode (fun i k => G.deg i (f i k)) (by
    obtain ⟨c,hi,hc⟩ := G.exists_code
    exact ⟨fun i k => c i (f i k), fun i => (hi i).comp (hf i),
      hc.comp (fun x : Sigma K => (⟨x.1, f x.1 x.2⟩ : Sigma J))⟩)

@[simp] theorem inject_deg (f : ∀ i, K i → J i) (hf) (i k) :
    (G.inject f hf).deg i k = G.deg i (f i k) := rfl

def subtype (p : ∀ i, J i → Prop) : Grading u (fun i => Subtype (p i)) :=
  G.inject (fun _ => Subtype.val) (fun _ => Subtype.val_injective)

@[simp] theorem subtype_deg (p : ∀ i, J i → Prop) (i j) :
    (G.subtype p).deg i j = G.deg i j := rfl

def nat (u : ι → ℝ) : Grading u (fun _ => ℕ) :=
  ofCode (fun _ n => n) ⟨fun _ n => n, fun _ => Function.injective_id, by growth_bound⟩

@[simp] theorem nat_deg (i n) : (nat u).deg i n = n := rfl

def ofFinite [∀ i, Finite (J i)] (h : Moderate u (fun i => Nat.card (J i))) :
    Grading u J :=
  ofCode (fun _ _ => 0) (by
    let e i := Finite.equivFin (J i)
    refine ⟨fun i j => e i j, fun i => Fin.val_injective.comp (e i).injective, ?_⟩
    refine Moderate.of_le' (f := fun x => Nat.card (J x.1)) (by growth_bound) fun x => ?_
    rw [abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr (e _ _).isLt.le)

@[simp] theorem ofFinite_deg [∀ i, Finite (J i)]
    (h : Moderate u (fun i => Nat.card (J i))) (i j) :
    (ofFinite h).deg i j = 0 := rfl

/-- Nested grading; pay the sum of degrees. -/
def sigma {L : ∀ i, J i → Type*} (H : Grading G.param (fun x => L x.1 x.2)) :
    Grading u (fun i => Sigma (L i)) :=
  ofCode (fun i y => G.deg i y.1 + H.deg ⟨i,y.1⟩ y.2) (by
    obtain ⟨c,hi,hc⟩ := G.exists_code
    obtain ⟨d,hj,hd⟩ := H.exists_code
    refine ⟨fun i y => Nat.pair (c i y.1) (d ⟨i,y.1⟩ y.2), ?_, ?_⟩
    · rintro i ⟨j,l⟩ ⟨j',l'⟩ h
      obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp h
      obtain rfl := hi i h₁
      obtain rfl := hj _ h₂
      rfl
    · let X := Σ i, Sigma (L i)
      let r (x : X) : Sigma J := ⟨x.1,x.2.1⟩
      let s (x : X) := H.deg (r x) x.2.2
      let t (x : X) := G.deg x.1 x.2.1
      let p (x : X) := |u x.1| + ell (↑(t x + s x) : ℝ)
      have h : Moderate p (fun x => (↑(t x + s x) : ℝ)) := by unfold p; growth_bound
      have ht : Moderate p (fun x => t x) := h.of_le' (by intro x; simp)
      have hs : Moderate p (fun x => s x) := h.of_le' (by intro x; simp)
      have hp : Poly p (fun x => G.param (r x)) := by
        refine Poly.add ?_ ht.ell
        unfold p r; growth_bound
      exact ((hc.comp r).mono hp).pair
        ((hd.comp (fun x : X => ⟨r x,x.2.2⟩)).mono (hp.abs.add hs.ell)))

@[simp] theorem sigma_deg {L : ∀ i, J i → Type*}
    (H : Grading G.param (fun x => L x.1 x.2)) (i y) :
    (G.sigma H).deg i y = G.deg i y.1 + H.deg ⟨i,y.1⟩ y.2 := rfl

def prod (H : Grading u K) : Grading u (fun i => J i × K i) :=
  let H' : Grading G.param (fun x => K x.1) :=
    (H.reindex Sigma.fst).mono G.poly_base
  (G.sigma (L := fun i _ => K i) H').inject
    (fun i y => ⟨y.1,y.2⟩) (by
      rintro i ⟨j,k⟩ ⟨j',k'⟩ h; cases h; rfl)

@[simp] theorem prod_deg (H : Grading u K) (i y) :
    (G.prod H).deg i y = G.deg i y.1 + H.deg i y.2 := rfl

end Grading

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
