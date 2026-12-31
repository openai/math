module

public import OAI.NumberTheory.Langlands.BlochKato.Price.SpaceAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.PhaseResult
import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.SpaceDirected
import Mathlib.Order.Extension.Well
import OAI.NumberTheory.Langlands.BlochKato.Price.Chain
import OAI.NumberTheory.Langlands.BlochKato.Price.Profile.Space.SpaceFresh

/-!
# Phase-space saturation

We seek a phase space where, for a fixed size bound, all possible types of
tuples over tuples are realized. To iterate we use terms naming witnesses.
Process them in a well order extending dependency: if a request for
witnesses uses a tuple of existing positions, it'll get processed after
all of those have appeared.
-/

noncomputable section

/-!
## Saturation for a given arity
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I A : Type} [NormedField k] [IsUltrametricDist k]

/-- Every possible type of the given arity over parameters of that
arity is realized. -/
structure Profile.Saturated (φ : Profile k I) (A : Type) : Prop where
  space : φ.Space Set.univ
  witness (x : A → I) (ψ : Profile k (A ⊕ A)) (h : ψ.Space Set.univ)
    (eq : φ.pull x = ψ.pull Sum.inl) :
    ∃ y : A → I, φ.pull (Sum.elim x y) = ψ

namespace Saturation

section

open _root_.Set

/-- Names of tuples; one initial tuple; one tuple per diagram over
parameters (positions from earlier tuples). -/
inductive Node (k A : Type) [NormedField k] where
  | start
  | ask (family : A → Node k A) (index : A → A) (φ : Profile k (A ⊕ A))

abbrev Position (k A : Type) [NormedField k] := Node k A × A

def earlier (u : Node k A) : Node k A → Prop
  | .start => False
  | .ask f _ _ => ∃ i, f i = u

instance : WellFounded (earlier (k := k) (A := A)) := by
  constructor
  intro v
  induction v with
  | start => exact .intro _ (fun _ h => False.elim h)
  | ask f i φ ih =>
    constructor
    rintro u ⟨a, rfl⟩
    exact ih a

def labels (s : Set (Node k A)) : Set (Position k A) :=
  Prod.fst ⁻¹' (insert .start s)

def goal (t : Node k A) (φ : Profile k (Position k A)) : Prop :=
  match t with
  | .start => True
  | .ask f g ψ =>
    let x i := (f i, g i)
    ψ.Space univ → φ.pull x = ψ.pull Sum.inl →
      ∃ y, φ.pull (Sum.elim x y) = ψ

variable [SpaceAPI] [Nonempty A]

theorem upper [LinearOrder (Node k A)]
    (s : Set (Node k A)) (low : ∀ i ∈ s, Iic i ⊆ s)
    (d : s → Profile k (Position k A)) (hd : ∀ i, (d i).Space (labels (Iic i.val)))
    (chain : ∀ i j, i < j → d i ≤ d j) :
    ∃ φ : Profile k (Position k A), φ.Space (labels s) ∧ ∀ i, d i ≤ φ := by
  rcases isEmpty_or_nonempty s with h|h
  · obtain ⟨_, p, _⟩ := GeoAPI.point (k := k) ()
    have ne : (labels s).Nonempty := ⟨(.start, Classical.ofNonempty), .inl rfl⟩
    exact ⟨_, p.atlas.pull_cut (f := fun _ => ()) (fun _ _ => rfl) ne, isEmptyElim⟩
  have eq : labels s = ⋃ i : s, labels (Iic i.val) := by
    refine subset_antisymm ?_ (iUnion_subset fun i => preimage_mono
      (insert_subset_insert (low _ i.property)))
    rintro x (hx|hx)
    · exact mem_iUnion.mpr ⟨h.some, .inl hx⟩
    · exact mem_iUnion.mpr ⟨⟨_, hx⟩, .inr le_rfl⟩
  have mono {i j : s} (lt : i < j) : labels (Iic i.val) ⊆ labels (Iic j.val) :=
    preimage_mono (insert_subset_insert (Iic_subset_Iic.mpr lt.le))
  rw [eq]
  refine Profile.directed_union _ d hd (fun i j => ?_)
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact ⟨j, mono lt, chain _ _ lt, subset_rfl, le_rfl⟩
  · exact ⟨i, subset_rfl, le_rfl, subset_rfl, le_rfl⟩
  · exact ⟨i, subset_rfl, le_rfl, mono lt, chain _ _ lt⟩

theorem attempt {s : Set I} {φ : Profile k I} (h : φ.Space s)
    (x : A → I) (hx : ∀ i, x i ∈ s) (ψ : Profile k (A ⊕ A))
    (y : A → I) (inj : Function.Injective y) (fresh : ∀ i, y i ∉ s) :
    ∃ θ : Profile k I, θ.Space (s ∪ range y) ∧ φ ≤ θ ∧
      ∀ ξ : Profile k I, ξ.Space univ → θ ≤ ξ →
        ψ.Space univ → ξ.pull x = ψ.pull Sum.inl → ξ.pull (Sum.elim x y) = ψ := by
  by_cases ok : ψ.Space univ ∧ φ.pull x = ψ.pull Sum.inl
  · obtain ⟨θ, g, le, eq⟩ := h.fresh x hx ψ ok.1 ok.2 y inj fresh
    refine ⟨θ, g, le, fun ξ c l _ _ => Eq.trans ?_ eq⟩
    apply c.sub_pull g (subset_univ _) l
    rintro (i|i)
    · exact .inl (hx i)
    · exact .inr ⟨_, rfl⟩
  -- Ineligible request; add repeated labels instead.
  have e : (φ.pull (Sum.elim x x)).Space univ :=
    h.tuple (by rintro (i|i) <;> exact hx i)
  obtain ⟨θ, g, le, -⟩ := h.fresh x hx _ e (by rw [h.atlas.comp]; rfl) y inj fresh
  exact ⟨θ, g, le, fun ξ c l p eq =>
    False.elim (ok ⟨p, (c.sub_pull h (subset_univ _) (le.trans l) hx).symm.trans eq⟩)⟩

theorem step [LinearOrder (Node k A)] (lt : earlier ≤ ((· < ·) : Node k A → _))
    (t : Node k A) (φ : Profile k (Position k A))
    (h : φ.Space (labels (Iio t))) :
    ∃ θ : Profile k (Position k A), θ.Space (labels (Iic t)) ∧ φ ≤ θ ∧
      ∀ ξ : Profile k (Position k A), ξ.Space (labels univ) → θ ≤ ξ → goal t ξ := by
  cases t with
  | start =>
    rw [← Iio_insert, labels, insert_idem]
    exact ⟨φ, h, le_rfl, fun _ _ _ => trivial⟩
  | ask f g ψ =>
    let t := Node.ask f g ψ
    let y : A → Position k A := Prod.mk t
    obtain ⟨θ, c, le, solve⟩ := attempt h (fun i => (f i, g i))
      (fun i => .inr (lt _ _ ⟨i, rfl⟩)) ψ y
      (fun _ _ e => congrArg Prod.snd e)
      (fun _ => by rintro (e|e); cases e; exact lt_irrefl t e)
    have eq : labels (Iic t) = labels (Iio t) ∪ range y := by
      ext ⟨a, i⟩
      simp [labels, y, le_iff_lt_or_eq, @eq_comm _ t a, or_assoc]
    rw [eq]
    have : labels (univ : Set (Node k A)) = univ := by simp [labels]
    rw [this]
    exact ⟨θ, c, le, fun ξ h l p e => ⟨y, solve ξ h l p e⟩⟩

theorem saturated :
    ∃ (I : Type) (φ : Profile k I), φ.Saturated A := by
  obtain ⟨r, lt, hr⟩ := WellFounded.exists_well_order_ge
    (earlier : Node k A → Node k A → Prop)
  let := IsWellOrder.linearOrder r
  have wf : WellFounded ((· < ·) : Node k A → _) := IsWellOrder.wf (r := r)
  obtain ⟨φ, h, ok⟩ := in_order wf
    (fun s φ => Profile.Space φ (labels s))
    (· ≤ ·) goal le_trans upper (step lt)
  have : labels (univ : Set (Node k A)) = univ := by simp [labels]
  rw [this] at h
  refine ⟨_, φ, h, fun x ψ p e => ?_⟩
  exact ok (.ask (Prod.fst ∘ x) (Prod.snd ∘ x) ψ) p e

end

variable [SpaceAPI] {J : Type} {ψ : Profile k J} {φ : Profile k I}

/-!
## Extending a phase embedding by saturation
-/

open scoped Classical

theorem extend [Nonempty A] (h : ψ.Saturated A)
    (e : I ↪ A) (hφ : φ.Space Set.univ)
    (t : Set I) (ne : t.Nonempty) (f : I → J)
    (eq : (ψ.pull f).cut t = φ.cut t) :
    ∃ g : I → J, ψ.pull g = φ ∧ Set.EqOn g f t := by
  let i₀ := ne.choose
  have h₀ : i₀ ∈ t := ne.choose_spec
  let r : A → I := Function.extend e id (fun _ => i₀)
  let l : A → I := fun a => if r a ∈ t then r a else i₀
  let p := Sum.elim l r
  have hl (a) : l a ∈ t := by unfold l; split <;> assumption
  let q : I → A ⊕ A := fun i => if i ∈ t then Sum.inl (e i) else Sum.inr (e i)
  have re (i) : r (e i) = i := e.injective.extend_apply _ _ _
  have pq : p ∘ q = id := by
    funext i
    by_cases hi : i ∈ t <;> simp [p, q, l, hi, re]
  let x := f ∘ l
  have hx : ψ.pull x = (φ.pull p).pull Sum.inl := by
    rw [← h.space.tuple_face f hl, eq, Profile.face_pull _ hl, hφ.atlas.comp]
    rfl
  obtain ⟨y, hy⟩ := h.witness x _
    (hφ.tuple (f := p) fun _ => Set.mem_univ _) hx
  refine ⟨Sum.elim x y ∘ q, ?_, ?_⟩
  · rw [← h.space.atlas.comp, hy, hφ.atlas.comp, pq, Profile.pull_id]
  · intro i hi
    simp [q, x, l, hi, re]

theorem universal_of_saturated [Nonempty A] (h : ψ.Saturated A)
    (metric : ∀ i j, ψ.width {i, j} = 0 → i = j)
    {Λ : Type} (e : Λ ↪ A) :
    ψ.Universal Λ where
  space := h.space
  metric := metric
  extend {I} small {φ} hφ t f embed := by
    let a := small.some.trans e
    by_cases ne : t.Nonempty
    · exact extend h a hφ t ne f (embed ne)
    obtain ⟨i, _⟩ := hφ.nonempty
    have eq : (ψ.pull f).cut {i} = φ.cut {i} :=
      (GeoAPI.point (k := k) i).unique
        (h.space.atlas.pull_cut (fun _ _ => Set.mem_univ _) (Set.singleton_nonempty i))
        (hφ.face (Set.subset_univ _) (Set.singleton_nonempty i))
    obtain ⟨g, hg, -⟩ := extend h a hφ {i} (Set.singleton_nonempty i) f eq
    exact ⟨g, hg, fun _ hi => False.elim (ne ⟨_, hi⟩)⟩

/-!
## Separating distance-zero labels

Pass to representatives, preserving saturation.
-/

theorem separate (h : φ.Saturated A) :
    ∃ (J : Type) (ψ : Profile k J),
      ψ.Saturated A ∧ ∀ i j, ψ.width {i, j} = 0 → i = j := by
  classical
  have geo := h.space.geo
  have all (i : I) := Set.mem_univ i
  let r : Setoid I :=
    { r := fun i j => φ.dist i j = 0
      iseqv :=
        { refl := fun i => geo.dist_self (all i)
          symm := fun h => (φ.dist_comm _ _).trans h
          trans := fun {i j k} ij jk => by
            refine le_antisymm ?_ (geo.dist_nonneg (all i) (all k))
            simpa [ij, jk] using geo.triangle (all i) (all j) (all k) } }
  let J := Quotient r
  let f : J → I := Quotient.out
  have : Nonempty J := ⟨Quotient.mk r h.space.nonempty.choose⟩
  refine ⟨J, φ.pull f, ⟨h.space.tuple (fun _ => all _), ?_⟩, ?_⟩
  · intro x ψ g eq
    rw [h.space.atlas.comp] at eq
    obtain ⟨y, e⟩ := h.witness (f ∘ x) ψ g eq
    let z := fun i => Quotient.mk r (y i)
    refine ⟨z, ?_⟩
    rw [h.space.atlas.comp, ← e]
    apply h.space.tuple_eq (fun _ => all _) (fun _ => all _)
    rintro (i | i)
    · exact geo.dist_self (all _)
    · have : r.r (f (z i)) (y i) := Quotient.exact (Quotient.out_eq _)
      exact this
  · intro i j eq
    have rel : r.r (f i) (f j) := (φ.pull_dist f _ _).symm.trans eq
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound rel).trans (Quotient.out_eq j))

/-!
## A universal phase space
-/

end Saturation

open Saturation

public theorem exists_universal [SpaceAPI] (k : Type) [NormedField k] [IsUltrametricDist k]
    (Λ : Type) :
    ∃ (J : Type) (ψ : Profile k J), ψ.Universal Λ := by
  obtain ⟨_, _, h⟩ := saturated (k := k) (A := Option Λ)
  obtain ⟨J, ψ, h, metric⟩ := separate h
  exact ⟨J, ψ, universal_of_saturated h metric ⟨some, Option.some_injective _⟩⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
