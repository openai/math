module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JV
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.PenRel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin

/-! # The ring of marker operators acting globally

`Globe` is the global ring for one arithmetic axis; bundled, including its
marker generators and associated fees.

`Globe.near` is a fee bound seen from a finite spot on that axis.
`Globe.Plays` describes the ring-action on a window localized at such a spot.

`Globe.Works` includes the nontrivial marker axioms:
* Extraction of JV (jet-bearing rectangles) from every such action.
* Approximate depth-shift units (uniformly over one prime),
  useful for showing linearity of window lengths.

This style of marker interface differs from the references; operators actually
used for phase extraction (e.g., diagonal division in a pair of markers)
are globally defined. Instead of exposing them, we require their properties
from any one slice of an action at once. Only unary operations are exposed,
and these pay controlled archimedean cost.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Filter

abbrev Intpt : Type := integralClosure ℤ (AlgClosure ℚ)

/-- Integral argument of a pen command; put acts via 1. -/
def Nib.center {A : Type} [One A] : Nib A → A
  | .read a _ => a
  | .put .. => 1

/-- Cost profile for unary operations. -/
structure PenRates (r : Intpt → ℝ) : Prop where
  nonneg (a) : 0 ≤ r a
  zero : r 0 = 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ a, ∀ᶠ N : ℕ in atTop, r (a + N) ≤ C * Real.log N

/-- Global operator ring with marker operations. -/
structure Globe where
  S : Type 1
  [ring : Ring S]
  pays : S → Pin → Prop
  exists_pays (s) : ∃ P, pays s P
  pays_mono {s P Q} : pays s P → P ≤ Q → pays s Q
  pays_inf {s P Q} : pays s P → pays s Q → pays s (P ⊓ Q)
  pays_zero (P) : pays 0 P
  pays_one : pays 1 0
  pays_neg {s P} : pays s P → pays (-s) P
  pays_add {s t P} : pays s P → pays t P → pays (s+t) P
  pays_mul {s t P Q} : pays s P → pays t Q → pays (s*t) (P+Q)
  op : ℕ → Nib Intpt → S
  penRel : PenRel op
  rate : Intpt → ℝ
  penRates : PenRates rate
  pays_op (x n) : pays (op x n) ((rate n.center * aperture x) • Pin.H)
  eventually_commute (s : S) : ∀ᶠ x in atTop, ∀ n, Commute s (op x n)

attribute [instance] Globe.ring

def Globe.charge (G : Globe) (x : ℕ) (n : Nib Intpt) : ℝ :=
  G.rate n.center * aperture x

variable {p : ℕ} [Fact p.Prime]

abbrev Face.globePin (f : Face p) : PinPoint :=
  ⟨f.abv, (rat p).toPlace, f.abv_rat⟩

lemma Face.H_globePin (f : Face p) : Pin.H f.globePin = 0 := by
  rw [Pin.H,Pin.base_apply,ite_eq_right]
  intro h
  cases h

/-- Valuation predicates common to spot U. -/
def Spot.lens (U : Spot p) (D : ℝ) : Lens Intpt where
  p := p
  depth := D
  ge a t := ∀ f ∈ U, f.abv a ≤ Real.exp (-t * Real.log p)
  le a t := a ≠ 0 ∧ ∀ f ∈ U, Real.exp (-t * Real.log p) ≤ f.abv a

namespace Globe

variable (G : Globe)

/-- Pays some fee bounded by t on U (in valuation units). -/
def near (U : Spot p) (s : G.S) (t : ℝ) : Prop :=
  ∃ P : Pin, G.pays s P ∧ ∀ f ∈ U, P f.globePin ≤ t * Real.log p

section near

theorem charge_nonneg (x n) : 0 ≤ G.charge x n :=
  mul_nonneg (G.penRates.nonneg _) (aperture_pos _).le

theorem pays_cut (x : ℕ) (t : ℝ) : G.pays (G.op x (.read 0 t)) 0 := by
  simpa only [Nib.center,G.penRates.zero,zero_mul,zero_smul] using G.pays_op x (.read 0 t)

theorem pays_sub {s t : G.S} {P : Pin} (h : G.pays s P) (k : G.pays t P) :
    G.pays (s-t) P := by
  rw [sub_eq_add_neg]
  exact G.pays_add h (G.pays_neg k)

theorem pays_sum {ι : Type*} (I : Finset ι) (f : ι → G.S) {P : Pin}
    (h : ∀ i ∈ I, G.pays (f i) P) : G.pays (∑ i ∈ I, f i) P := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact G.pays_zero _
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact G.pays_add (h _ (Finset.mem_insert_self ..))
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem near_zero (U : Spot p) (t : ℝ) : G.near U 0 t := by
  refine ⟨(t * Real.log p) • Pin.base (rat p).toPlace, G.pays_zero _, fun _ _ => ?_⟩
  rw [Voice.smul_apply,Pin.base_apply,ite_eq_left rfl,mul_one]

theorem near_one (U : Spot p) : G.near U 1 0 :=
  ⟨0, G.pays_one, by simp⟩

theorem near_of_arch (U : Spot p) {s : G.S} {c : ℝ} (h : G.pays s (c • Pin.H)) :
    G.near U s 0 :=
  ⟨_, h, fun f _ => by simp [f.H_globePin]⟩

theorem near_op (U : Spot p) (x n) : G.near U (G.op x n) 0 :=
  G.near_of_arch U (G.pays_op x n)

variable {G} {U : Spot p} {s r : G.S} {t w : ℝ}

theorem near.neg (h : G.near U s t) : G.near U (-s) t :=
  h.imp fun _ h => ⟨G.pays_neg h.1,h.2⟩

theorem near.add (h : G.near U s t) (k : G.near U r t) : G.near U (s+r) t := by
  obtain ⟨P,h,he⟩ := h
  obtain ⟨Q,k,ke⟩ := k
  refine ⟨P ⊔ Q,G.pays_add (G.pays_mono h le_sup_left) (G.pays_mono k le_sup_right),?_⟩
  exact fun _ hf => max_le (he _ hf) (ke _ hf)

theorem near.sub (h : G.near U s t) (k : G.near U r t) : G.near U (s-r) t := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem near.mul (h : G.near U s t) (k : G.near U r w) : G.near U (s*r) (t+w) := by
  obtain ⟨P,h,he⟩ := h
  obtain ⟨Q,k,ke⟩ := k
  exact ⟨P+Q,G.pays_mul h k,fun _ hf => by
    rw [add_mul]
    exact add_le_add (he _ hf) (ke _ hf)⟩

theorem near.mul_left (h : G.near U s t) (k : G.near U r 0) : G.near U (s*r) t :=
  (add_zero t) ▸ h.mul k

theorem near.mul_right (h : G.near U s 0) (k : G.near U r t) : G.near U (s*r) t :=
  (zero_add t) ▸ h.mul k

theorem near.mono (h : G.near U s t) (k : t ≤ w) : G.near U s w := by
  have hp : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  obtain ⟨P,h,he⟩ := h
  exact ⟨P,h,fun _ hf => (he _ hf).trans (mul_le_mul_of_nonneg_right k hp)⟩

theorem near_sum {ι : Type*} (I : Finset ι) (f : ι → G.S)
    (h : ∀ i ∈ I, G.near U (f i) t) : G.near U (∑ i ∈ I, f i) t := by
  classical
  induction I using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact G.near_zero _ _
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

end near

/-- Local subring. -/
def subring (U : Spot p) : Subring G.S where
  carrier := {s | G.near U s 0}
  add_mem' := fun {_ _} => near.add
  zero_mem' := G.near_zero _ _
  neg_mem' := fun {_} => near.neg
  mul_mem' := fun {_ _} => near.mul_left
  one_mem' := G.near_one _

variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]

/-- Laws for an action on a local window, from elements near with nonpositive fee. -/
structure Plays (U : Spot p) (D : ℝ) (deep : ℝ → Submodule E.R V)
    (run : (G.subring U) →+* Module.End E.R V) : Prop where
  stone : E.Stone V
  finite : E.length V < ⊤
  depth_nonneg : 0 ≤ D
  deep_antitone : Antitone deep
  deep_zero : deep 0 = ⊤
  deep_last : deep D = ⊥
  deep_compact (d) : E.Compact (deep d : Set V)
  gain {s : G.subring U} {d t v} :
    G.near U s (-t) → 0 ≤ d → 0 ≤ t → v ∈ deep d → run s v ∈ deep (d+t)
  through {s r : G.subring U} {q : G.S} {t d v} :
    G.near U q t → q * (s : G.S) = r → 0 ≤ t → 0 ≤ d → d ≤ D →
    run s v ∈ deep d → run r v ∈ deep (d-t)

/-- Nibs as elements of the local subring. -/
def opAt (U : Spot p) (x : ℕ) (n : Nib Intpt) : G.subring U :=
  ⟨G.op x n, G.near_op U x n⟩

theorem penRel_opAt (U : Spot p) : PenRel (G.opAt U) :=
  PenRel.of_map (G.subring U).subtype Subtype.val_injective G.penRel

def pens {R : Type} [Ring R] [Module R V]
    {U : Spot p} (run : (G.subring U) →+* Module.End R V) :
    Pens Intpt R V := ⟨fun x n => run (G.opAt U x n)⟩

theorem penLaws_pens {R : Type} [Ring R] [Module R V]
    {U : Spot p} (run : (G.subring U) →+* Module.End R V) : PenLaws (G.pens run) :=
  (Pens.laws_iff _).mpr ((G.penRel_opAt U).map run)

/-- Marker supply hypothesis. -/
structure Works : Prop where
  jv {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]
      {p : ℕ} [Fact p.Prime] {U : Spot p} {D} {deep : ℝ → Submodule E.R V} {run} :
    G.Plays (E := E) U D deep run → JV (E := E) (U.lens D) (G.pens run) deep
  slide {p : ℕ} [Fact p.Prime] (U : Spot p) (t : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ u : G.Sˣ, G.near U ↑u (-t + ε) ∧ G.near U ↑(u⁻¹) (t + ε)

end Globe

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
