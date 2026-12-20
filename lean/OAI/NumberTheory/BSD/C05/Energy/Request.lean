module

public import OAI.NumberTheory.BSD.C05.Energy.Paint
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Requests for charged tests

A request is a test and a finite family of scalar weights on flags (charges).
The raw object allows arbitrary swatches and signed weights so that requests
have ordinary linear algebra. Normally we use the positive cone of requests,
with nonnegative weights and positive semidefinite test.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Paints

open HeckeWeil.AR

/-- Test plus charges. -/
abbrev Request (P : Paint) (L : Type*) [RankLat L] :=
  P.Swatch × (ShaFiniteness.F L →₀ ℝ)

variable {P : Paint} {L M : Type*} [RankLat L] [RankLat M]
  {ι : Type*} [Fintype ι]

/-- Uncharged request. -/
def bare (X : P.Swatch) : Request P L := (X, 0)

/-- Single charge. -/
def atom (F : ShaFiniteness.F L) (a : ℝ) : Request P L := (0, .single F a)

/-- Request with indexed charges. -/
def ask (X : P.Swatch) (F : ι → ShaFiniteness.F L) (a : ι → ℝ) : Request P L :=
  (X, ∑ i, Finsupp.single (F i) (a i))

/-- Request with indexed indicator charges. -/
def bid (X : P.Swatch) (U : ι → L) : (ι → ℝ) → Request P L :=
  ask X (fun i => ShaFiniteness.indic (U i))

section Bare
variable (X Y : P.Swatch)

@[simp] theorem bare_fst : (bare X : Request P L).1 = X := rfl
@[simp] theorem bare_snd : (bare X : Request P L).2 = 0 := rfl
@[simp] theorem bare_zero : (bare 0 : Request P L) = 0 := rfl

theorem bare_nonneg {X : P.Swatch} (h : 0 ≤ X) :
    0 ≤ (bare X : Request P L) := ⟨h, le_rfl⟩

theorem bare_add :
    (bare (X+Y) : Request P L) = bare X + bare Y :=
  Prod.ext rfl (zero_add _).symm

theorem bare_smul (c : ℝ) :
    (bare (c • X) : Request P L) = c • bare X :=
  Prod.ext rfl (smul_zero _).symm

theorem bare_sum {α : Type*} (s : Finset α) (f : α → P.Swatch) :
    (bare (∑ i ∈ s, f i) : Request P L) = ∑ i ∈ s, bare (f i) := by
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end Bare

section Atom
variable (F : ShaFiniteness.F L) (a b : ℝ)

@[simp] theorem atom_fst : (atom F a : Request P L).1 = 0 := rfl
@[simp] theorem atom_snd : (atom F a : Request P L).2 = Finsupp.single F a := rfl
@[simp] theorem atom_zero : (atom F 0 : Request P L) = 0 := by
  apply Prod.ext <;> simp

theorem atom_nonneg {a : ℝ} (h : 0 ≤ a) :
    0 ≤ (atom F a : Request P L) :=
  ⟨le_rfl, Finsupp.single_nonneg.mpr h⟩

theorem atom_add :
    (atom F (a+b) : Request P L) = atom F a + atom F b := by
  apply Prod.ext <;> simp [Finsupp.single_add]

theorem smul_atom (c : ℝ) :
    c • (atom F a : Request P L) = atom F (c * a) := by
  apply Prod.ext <;> simp [Finsupp.smul_single]

end Atom

section Ask
variable (X Y : P.Swatch) (F : ι → ShaFiniteness.F L) (a b : ι → ℝ)

@[simp] theorem ask_fst : (ask X F a).1 = X := rfl

theorem ask_snd : (ask X F a).2 = ∑ i, Finsupp.single (F i) (a i) := rfl

@[simp] theorem ask_zero : ask X F 0 = bare X := by simp [ask, bare]

theorem ask_eq : ask X F a = bare X + ∑ i, atom (F i) (a i) := by
  apply Prod.ext <;> simp [ask_snd, Prod.fst_sum, Prod.snd_sum]

theorem ask_nonneg {X : P.Swatch} {a : ι → ℝ}
    (h : 0 ≤ X) (k : 0 ≤ a) : 0 ≤ ask X F a := by
  rw [ask_eq]
  exact add_nonneg (bare_nonneg h) (Finset.sum_nonneg fun i _ => atom_nonneg _ (k i))

theorem ask_add : ask (X+Y) F (a+b) = ask X F a + ask Y F b := by
  simp only [ask_eq, bare_add, Pi.add_apply, atom_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

theorem ask_smul (c : ℝ) :
    ask (c • X) F (c • a) = c • ask X F a := by
  simp only [ask_eq, bare_smul, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_atom]

theorem bare_add_ask : bare Y + ask X F a = ask (Y+X) F a := by
  rw [← ask_zero Y F, ← ask_add, zero_add]

theorem ask_add_bare : ask X F a + bare Y = ask (X+Y) F a := by
  rw [← ask_zero Y F, ← ask_add, add_zero]

theorem ask_bool (G : Bool → ShaFiniteness.F L) (c : Bool → ℝ) :
    ask X G c = bare X + (atom (G false) (c false) + atom (G true) (c true)) := by
  rw [ask_eq, Fintype.sum_bool, add_comm (atom ..)]

theorem ask_option (G : Option ι → ShaFiniteness.F L) (c : Option ι → ℝ) :
    ask X G c =
      ask X (fun i => G (some i)) (fun i => c (some i)) + atom (G none) (c none) := by
  rw [ask_eq, ask_eq, Fintype.sum_option]
  ac_rfl

theorem ask_sum_type {κ : Type*} [Fintype κ] (G : ι ⊕ κ → ShaFiniteness.F L) (c : ι ⊕ κ → ℝ) :
    ask (X+Y) G c =
      ask X (fun i => G (.inl i)) (fun i => c (.inl i)) +
      ask Y (fun i => G (.inr i)) (fun i => c (.inr i)) := by
  rw [ask_eq, bare_add, ask_eq, ask_eq, Fintype.sum_sum_type, add_add_add_comm]

end Ask

section Bid
variable (X Y : P.Swatch) (U : ι → L) (a b : ι → ℝ)

@[simp] theorem bid_fst : (bid X U a).1 = X := rfl

@[simp] theorem bid_zero : bid X U 0 = bare X := ask_zero ..

theorem bid_nonneg {X : P.Swatch} {a : ι → ℝ}
    (h : 0 ≤ X) (k : 0 ≤ a) : 0 ≤ bid X U a :=
  ask_nonneg _ h k

theorem bid_add : bid (X+Y) U (a+b) = bid X U a + bid Y U b :=
  ask_add ..

theorem bid_smul (c : ℝ) :
    bid (c • X) U (c • a) = c • bid X U a :=
  ask_smul ..

theorem bare_add_bid : bare Y + bid X U a = bid (Y+X) U a := bare_add_ask ..
theorem bid_add_bare : bid X U a + bare Y = bid (X+Y) U a := ask_add_bare ..

end Bid

namespace Request

theorem repr (q : Request P L) :
    q = bare q.1 + ∑ F ∈ q.2.support, atom F (q.2 F) := by
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, bare_snd, Prod.snd_sum, atom_snd, zero_add]
    exact q.2.sum_single.symm

/-- Transport a request by a map on flags. -/
def map (f : ShaFiniteness.F L → ShaFiniteness.F M) : Request P L →ₗ[ℝ] Request P M :=
  LinearMap.prodMap LinearMap.id (Finsupp.lmapDomain _ ℝ f)

section Map
variable (f : ShaFiniteness.F L → ShaFiniteness.F M)

@[simp] theorem map_fst (q : Request P L) : (map f q).1 = q.1 := rfl

theorem map_snd (q : Request P L) : (map f q).2 = q.2.mapDomain f := rfl

theorem map_nonneg {q : Request P L} (h : 0 ≤ q) : 0 ≤ map f q :=
  ⟨h.1, Finsupp.mapDomain_nonneg h.2⟩

@[simp] theorem map_bare (X : P.Swatch) : map f (bare X) = bare X := by
  apply Prod.ext <;> simp [map_snd]

@[simp] theorem map_atom (F : ShaFiniteness.F L) (a : ℝ) :
    map (P := P) f (atom F a) = atom (f F) a := by
  apply Prod.ext <;> simp [map_snd, Finsupp.mapDomain_single]

theorem map_ask (X : P.Swatch) (F : ι → ShaFiniteness.F L) (a : ι → ℝ) :
    map f (ask X F a) = ask X (fun i => f (F i)) a := by simp [ask_eq]

end Map

/-- A positive request with charges supported on flags satisfying `p`. -/
structure On (p : ShaFiniteness.F L → Prop) (q : Request P L) : Prop where
  nonneg : 0 ≤ q
  good : ∀ F ∈ q.2.support, p F

/-- Mixed charge condition (also require the first two requests nonnegative). -/
def Cross (q r h : Request P L) : Prop :=
  ∀ F, h.2 F ^ 2 ≤ q.2 F * r.2 F

section On
variable {p p' : ShaFiniteness.F L → Prop} {q r : Request P L}

theorem On.mono (h : q.On p) (hle : ∀ F, p F → p' F) : q.On p' :=
  ⟨h.nonneg, fun F hF => hle F (h.good F hF)⟩

theorem on_bare {X : P.Swatch} (h : 0 ≤ X) : (bare X).On p :=
  ⟨bare_nonneg h, by simp⟩

theorem on_atom {F : ShaFiniteness.F L} {a : ℝ} (hF : p F) (ha : 0 ≤ a) :
    (atom F a : Request P L).On p := by
  refine ⟨atom_nonneg _ ha, fun G h => ?_⟩
  by_cases e : F = G
  · exact e ▸ hF
  simp [e] at h

theorem on_zero : (0 : Request P L).On p := on_bare (X := 0) le_rfl

theorem On.add (h : q.On p) (k : r.On p) : (q+r).On p := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun F hF => ?_⟩
  rw [Finsupp.mem_support_iff, Prod.snd_add, Finsupp.add_apply] at hF
  by_cases hz : q.2 F = 0
  · rw [hz, zero_add] at hF
    exact k.good F (Finsupp.mem_support_iff.mpr hF)
  · exact h.good F (Finsupp.mem_support_iff.mpr hz)

theorem on_sum {α : Type*} {s : Finset α} {f : α → Request P L}
    (h : ∀ i ∈ s, (f i).On p) : (∑ i ∈ s, f i).On p :=
  Finset.sum_induction _ _ (fun _ _ => On.add) on_zero h

theorem on_ask {X : P.Swatch} (hX : 0 ≤ X)
    {F : ι → ShaFiniteness.F L} (hF : ∀ i, p (F i)) {a : ι → ℝ} (ha : 0 ≤ a) :
    (ask X F a).On p := by
  rw [ask_eq]
  exact (on_bare hX).add (on_sum fun i _ => on_atom (hF i) (ha i))

theorem On.map {p' : ShaFiniteness.F M → Prop} {f : ShaFiniteness.F L → ShaFiniteness.F M}
    (h : q.On p) (hf : ∀ F, p F → p' (f F)) : (Request.map f q).On p' := by
  rw [repr q, map_add, map_bare, map_sum]
  refine (on_bare h.nonneg.1).add (on_sum fun F hF => ?_)
  rw [map_atom]
  exact on_atom (hf F (h.good F hF)) (h.nonneg.2 F)

end On
end Request
end OAI.NumberTheory.BSD.Paints
