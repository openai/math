module

public import OAI.MathematicalPhysics.NewtonianGravity.Cluster
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Center
public import OAI.MathematicalPhysics.NewtonianGravity.UArc

/-!
# Binary, sites, and roots

In the volume bounds of Paper I (X, S), we often consider the situation
where there's one persistent close pair (binary). We track its CM as
though it were a single particle, thus working with `n-1` *sites*. Two
of the sites are designated as siblings; joining these yields the root
system with `n-2` particles.

This file fixes labels and coordinate conventions, as well as
`Sep`, `USep`, `TwoModes` (short-mode and separation conditions)
and the `Opening` predicate.
* `Site κ`: A and B (the siblings), and an outsider site for each
  element of κ. Root labels are `Option κ`, with `none` for the sibling
  cluster.
* `Sites m κ`: specification of sites for the mass system `m`.
* `Sites.Y`: sibling displacement (B − A).
* `Sites.X`: outsider displacements relative to sibling CM.
* `Sites.x`: internal binary displacement.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

abbrev Site (κ : Type) := Bool ⊕ κ

variable {ι κ : Type}

namespace Site

def A : Site κ := .inl false
def B : Site κ := .inl true
def out (k : κ) : Site κ := .inr k

def root : Site κ → Option κ
  | .inl _ => none
  | .inr k => some k

@[elab_as_elim]
theorem cases {motive : Site κ → Prop} (i : Site κ)
    (a : motive A) (b : motive B) (o : ∀ k, motive (out k)) : motive i := by
  rcases i with (_|_)|k
  · exact a
  · exact b
  · exact o k

@[simp] theorem A_ne_B : A ≠ (B : Site κ) := nofun
@[simp] theorem B_ne_A : B ≠ (A : Site κ) := nofun
@[simp] theorem A_ne_out {k : κ} : A ≠ out k := nofun
@[simp] theorem B_ne_out {k : κ} : B ≠ out k := nofun
@[simp] theorem out_ne_A {k : κ} : out k ≠ A := nofun
@[simp] theorem out_ne_B {k : κ} : out k ≠ B := nofun

@[simp] theorem out_inj {k l : κ} : out k = out l ↔ k = l := ⟨Sum.inr.inj, congrArg _⟩

@[simp] theorem root_A : (A : Site κ).root = none := rfl
@[simp] theorem root_B : (B : Site κ).root = none := rfl
@[simp] theorem root_out (k : κ) : (out k).root = some k := rfl

theorem sum [Fintype κ] {M : Type*} [AddCommMonoid M] (f : Site κ → M) :
    ∑ i, f i = f A + f B + ∑ k, f (out k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, add_comm (f _)]
  rfl

theorem card [Fintype κ] : Fintype.card (Site κ) = 2 + Fintype.card κ := by
  rw [Fintype.card_sum, Fintype.card_bool]

end Site

/-- Site assignment. We keep the two particles of the binary ordered for
convenience in coordinates. -/
@[ext]
structure Sites (m : Mass ι) (κ : Type) where
  part : Site κ → Finset ι
  bin : Site κ
  fst : ι
  snd : ι
  hm : m.Pos
  disj : Pairwise fun i j => Disjoint (part i) (part j)
  cover : ∀ p, ∃ i, p ∈ part i
  card_one : ∀ {i}, i ≠ bin → (part i).card = 1
  mem_bin : ∀ {p}, p ∈ part bin ↔ p = fst ∨ p = snd
  ne : fst ≠ snd

namespace Sites

open Site
variable {m : Mass ι} (s : Sites m κ) {d : ℕ}

instance [Finite ι] [Finite κ] : Finite (Sites m κ) :=
  letI := Fintype.ofFinite ι
  Finite.of_injective (fun s => (s.part, s.bin, s.fst, s.snd)) <| by
    intro s t h
    simpa only [Sites.ext_iff, Prod.mk.injEq] using h

noncomputable instance [Finite ι] [Finite κ] : Fintype (Sites m κ) := Fintype.ofFinite _

section Finite

open Finset
variable {i j : Site κ} {p : ι}

theorem fst_mem : s.fst ∈ s.part s.bin := s.mem_bin.mpr (.inl rfl)

theorem snd_mem : s.snd ∈ s.part s.bin := s.mem_bin.mpr (.inr rfl)

theorem part_bin [DecidableEq ι] : s.part s.bin = {s.fst, s.snd} :=
  Finset.ext fun _ => by rw [s.mem_bin, mem_insert, mem_singleton]

theorem card_bin : (s.part s.bin).card = 2 := by
  classical
  rw [s.part_bin, card_pair s.ne]

theorem exists_singleton (h : i ≠ s.bin) : ∃ p, s.part i = {p} :=
  card_eq_one.mp (s.card_one h)

theorem part_singleton (h : i ≠ s.bin) (hp : p ∈ s.part i) :
    s.part i = {p} := by
  obtain ⟨q, e⟩ := s.exists_singleton h
  rw [e, mem_singleton] at hp
  exact hp ▸ e

theorem nonempty (i) : (s.part i).Nonempty := by
  by_cases h : i = s.bin
  · exact h ▸ ⟨_, s.fst_mem⟩
  · obtain ⟨p, e⟩ := s.exists_singleton h
    exact e ▸ singleton_nonempty p

theorem eq_of_mem (hi : p ∈ s.part i) (hj : p ∈ s.part j) :
    i = j := by_contra fun h => disjoint_left.mp (s.disj h) hi hj

theorem biUnion [DecidableEq ι] [Fintype ι] [Fintype κ] :
    univ.biUnion s.part = univ := by
  refine eq_univ_of_forall fun p => mem_biUnion.mpr ?_
  obtain ⟨i, hi⟩ := s.cover p
  exact ⟨i, mem_univ _, hi⟩

theorem pairwiseDisjoint [Fintype κ] :
    (↑(univ : Finset (Site κ)) : Set _).PairwiseDisjoint s.part :=
  fun _ _ _ _ h => s.disj h

include s in
theorem card [Fintype ι] [Fintype κ] : Fintype.card ι = Fintype.card κ + 3 := by
  classical
  have h (i) : (s.part i).card = 1 + if i = s.bin then 1 else 0 := by
    by_cases hi : i = s.bin
    · rw [ite_eq_left hi, hi]; exact s.card_bin
    · rw [ite_eq_right hi]; exact s.card_one hi
  have c := card_biUnion s.pairwiseDisjoint
  rw [s.biUnion, card_univ] at c
  rw [c, sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_const, card_univ,
    Site.card, sum_ite_eq', ite_eq_left (mem_univ _), smul_eq_mul, mul_one, Nat.add_comm 2]

theorem exists_of_ne [Fintype ι] [Fintype κ] (hm : m.Pos)
    (hc : Fintype.card ι = Fintype.card κ + 3) {p q : ι} (hne : p ≠ q) :
    ∃ s : Sites m κ, s.fst = p ∧ s.snd = q := by
  classical
  let e : Site κ ≃ {r : ι // r ≠ q} := Fintype.equivOfCardEq <| by
    rw [Site.card, Fintype.card_subtype_compl, hc, Fintype.card_unique (α := {r : ι // r = q})]
    omega
  let b := e.symm ⟨p, hne⟩
  let c (i : Site κ) : Finset ι := if i = b then {↑(e i), q} else {↑(e i)}
  have mem {r : ι} {i} : r ∈ c i ↔ r = e i ∨ r = q ∧ i = b := by
    by_cases h : i = b
    · simp only [c, ite_eq_left h, mem_insert, mem_singleton, and_iff_left h]
    · simp only [c, ite_eq_right h, mem_singleton, h, and_false, or_false]
  refine ⟨⟨c, b, p, q, hm, ?_, ?_, ?_, ?_, hne⟩, rfl, rfl⟩
  · refine fun i j h => disjoint_left.mpr fun {r} hi hj => ?_
    rcases mem.mp hi with rfl | ⟨rfl, hi⟩
    · rcases mem.mp hj with eij | he
      · exact h (e.injective (Subtype.ext eij))
      · exact (e i).property he.1
    · rcases mem.mp hj with eq | he
      · exact (e j).property eq.symm
      · exact h (hi.trans he.2.symm)
  · intro r
    by_cases hr : r = q
    · exact ⟨b, mem.mpr (.inr ⟨hr, rfl⟩)⟩
    · refine ⟨e.symm ⟨r, hr⟩, mem.mpr (.inl ?_)⟩
      rw [e.apply_symm_apply]
  · intro i h
    simp only [c, ite_eq_right h, card_singleton]
  · intro r
    rw [mem, and_iff_left rfl]
    simp only [b, e.apply_symm_apply]

theorem exists_of_pair [Fintype ι] [Fintype κ] (hm : m.Pos)
    (hc : Fintype.card ι = Fintype.card κ + 3) {t : Finset ι} (ht : t.card = 2) :
    ∃ s : Sites m κ, s.part s.bin = t := by
  classical
  obtain ⟨p, q, h, rfl⟩ := card_eq_two.mp ht
  obtain ⟨s, rfl, rfl⟩ := exists_of_ne hm hc h
  exact ⟨s, s.part_bin⟩

def rename (e : Equiv.Perm (Site κ)) : Sites m κ where
  part i := s.part (e i)
  bin := e.symm s.bin
  fst := s.fst
  snd := s.snd
  hm := s.hm
  ne := s.ne
  disj _ _ h := s.disj (e.injective.ne h)
  cover p := by
    obtain ⟨i, hi⟩ := s.cover p
    exact ⟨e.symm i, by rwa [e.apply_symm_apply]⟩
  card_one h := s.card_one (mt e.eq_symm_apply.mpr h)
  mem_bin := by intro p; rw [e.apply_symm_apply, s.mem_bin]

theorem rename_bin (e : Equiv.Perm (Site κ)) :
    (s.rename e).part (s.rename e).bin = s.part s.bin :=
  congrArg s.part (e.apply_symm_apply _)

theorem rename_part (e : Equiv.Perm (Site κ)) (i) :
    (s.rename e).part i = s.part (e i) := rfl

theorem permAB (hne : i ≠ j) :
    ∃ e : Equiv.Perm (Site κ), e A = i ∧ e B = j := by
  classical
  let u := Equiv.swap A i
  have h : u A = i := Equiv.swap_apply_left _ _
  have h' : i ≠ u B := h ▸ u.injective.ne A_ne_B
  exact ⟨u.trans (Equiv.swap (u B) j),
    (congrArg _ h).trans (Equiv.swap_apply_of_ne_of_ne h' hne), Equiv.swap_apply_left _ _⟩

theorem withAB (hne : i ≠ j) :
    ∃ s' : Sites m κ, s'.part A = s.part i ∧ s'.part B = s.part j ∧
      s'.part s'.bin = s.part s.bin := by
  obtain ⟨e, rfl, rfl⟩ := permAB hne
  exact ⟨s.rename e, rfl, rfl, s.rename_bin e⟩

end Finite

section Coordinates

open ContinuousLinearMap

/-- Site mass. -/
def wt : Mass (Site κ) := m.lump s.part

theorem wt_pos : s.wt.Pos := fun i => s.hm.weight_pos (s.nonempty i)

/-- Site CM. -/
def pos (i : Site κ) : Config ι d →L[ℝ] V d := m.center (s.part i)

/-- Edge displacement (second minus first). -/
def edge (i j : Site κ) : Config ι d →L[ℝ] V d := s.pos j - s.pos i

/-- Sibling edge. -/
def Y : Config ι d →L[ℝ] V d := s.edge A B

/-- Binary edge. -/
def x : Config ι d →L[ℝ] V d := (proj s.snd : Config ι d →L[ℝ] V d) - proj s.fst

open Classical in
/-- Sibling cluster. -/
def sib := s.part A ∪ s.part B

theorem mem_sib {p} : p ∈ s.sib ↔ p ∈ s.part A ∨ p ∈ s.part B := by
  classical
  exact Finset.mem_union

theorem sib_eq [DecidableEq ι] : s.sib = s.part A ∪ s.part B :=
  Finset.ext fun _ => s.mem_sib.trans Finset.mem_union.symm

theorem sib_nonempty : s.sib.Nonempty := by
  obtain ⟨p, hp⟩ := s.nonempty A
  exact ⟨p, s.mem_sib.mpr (.inl hp)⟩

/-- Sibling CM. -/
def base : Config ι d →L[ℝ] V d := m.center s.sib

/-- Relative root coordinates. -/
def X : Config ι d →L[ℝ] Config κ d := pi fun k => s.pos (out k) - s.base

theorem edge_eq (i j) (q : Config ι d) :
    s.edge i j q = s.pos j q - s.pos i q := rfl

theorem Y_eq (q : Config ι d) : s.Y q = s.pos B q - s.pos A q := rfl

theorem x_eq (q : Config ι d) : s.x q = q s.snd - q s.fst := rfl

theorem X_apply (q : Config ι d) (k : κ) :
    s.X q k = s.pos (out k) q - s.base q := rfl

/-- Coefficient of the sibling displacement in the coordinate of a site
relative to its root. -/
def coeff : Site κ → ℝ
  | .inl false => -(s.wt B / (s.wt A + s.wt B))
  | .inl true => s.wt A / (s.wt A + s.wt B)
  | .inr _ => 0

/-- Embed root relative coordinates as root configurations in the sibling frame. -/
def embed : Config κ d →L[ℝ] Config (Option κ) d :=
  pi fun r => r.elim 0 proj

/-- Root displacement. -/
def redge (i j : Site κ) : Config κ d →L[ℝ] V d :=
  ((proj j.root : Config (Option κ) d →L[ℝ] V d) - proj i.root).comp embed

/-- Masses of roots. -/
def rmass : Mass (Option κ) := fun r => r.elim (s.wt A + s.wt B) fun k => s.wt (out k)

theorem rootMass_pos : s.rmass.Pos := by
  intro r
  cases r with
  | none => exact add_pos (s.wt_pos _) (s.wt_pos _)
  | some k => exact s.wt_pos (out k)

/-- Angular momentum of the root system, computed from relative data
via its centered form. -/
def rootJ [Fintype κ] (X₀ p : Config κ d) : Biv d :=
  s.rmass.cJ Finset.univ (embed X₀, embed p)

theorem wt_sib : m.weight s.sib = s.wt A + s.wt B := by
  classical
  rw [s.sib_eq]
  exact m.weight_union (s.disj A_ne_B)

theorem smul_base (q : Config ι d) :
    (s.wt A + s.wt B) • s.base q = s.wt A • s.pos A q + s.wt B • s.pos B q := by
  classical
  rw [← s.wt_sib]
  change _ • m.center _ q = m.weight _ • m.center _ q + m.weight _ • m.center _ q
  rw [s.hm.smul_center, s.hm.smul_center, s.hm.smul_center, s.sib_eq,
    Finset.sum_union (s.disj A_ne_B)]

@[simp] theorem embed_none (X₀ : Config κ d) : embed X₀ none = 0 := rfl
@[simp] theorem embed_some (X₀ : Config κ d) (k : κ) : embed X₀ (some k) = X₀ k := rfl

theorem pos_sub_base (q : Config ι d) (i) :
    s.pos i q - s.base q = embed (s.X q) i.root + s.coeff i • s.Y q := by
  have h := (add_pos (s.wt_pos A) (s.wt_pos B)).ne'
  cases i using Site.cases with
  | a =>
    rw [root_A, embed_none, zero_add, Y_eq]
    apply smul_right_injective _ h
    beta_reduce
    have he : (s.wt A + s.wt B) * s.coeff A = -s.wt B :=
      (mul_neg _ _).trans (congrArg _ (mul_div_cancel₀ _ h))
    rw [smul_sub, smul_base, add_smul, smul_smul, he, neg_smul, smul_sub, neg_sub]
    exact add_sub_add_left_eq_sub _ _ _
  | b =>
    rw [root_B, embed_none, zero_add, Y_eq]
    apply smul_right_injective _ h
    beta_reduce
    have he : (s.wt A + s.wt B) * s.coeff B = s.wt A := mul_div_cancel₀ _ h
    rw [smul_sub, smul_base, add_smul, smul_smul, he, smul_sub]
    exact add_sub_add_right_eq_sub _ _ _
  | o k =>
    rw [root_out, embed_some, show s.coeff (out k) = 0 from rfl, zero_smul, add_zero, X_apply]

theorem redge_eq (X₀ : Config κ d) (i j : Site κ) :
    redge i j X₀ = embed X₀ j.root - embed X₀ i.root := rfl

/-- Edge in terms of root and sibling coordinates. -/
def liftEdge (i j : Site κ) (p : Config κ d) (z : V d) : V d :=
  redge i j p + (s.coeff j - s.coeff i) • z

theorem edge_lift (q : Config ι d) (i j) : s.edge i j q = s.liftEdge i j (s.X q) (s.Y q) := by
  rw [edge_eq, ← sub_sub_sub_cancel_right _ _ (s.base q), pos_sub_base, pos_sub_base,
    liftEdge, redge_eq, sub_smul]
  exact add_sub_add_comm _ _ _ _

end Coordinates

/-! ## Hyperreal accessors -/

variable [World]
open Ul

@[ultra] def upos (i : Site κ) : Ul (Config ι d) → Ul (V d) := m.uc (s.part i)

@[ultra] def uedge (i j : Site κ) (q : Ul (Config ι d)) := s.upos j q - s.upos i q

@[ultra] def uY (q : Ul (Config ι d)) := s.uedge A B q

@[ultra] def ux (q : Ul (Config ι d)) := q.at s.snd - q.at s.fst

@[ultra] def ubase : Ul (Config ι d) → Ul (V d) := m.uc s.sib

@[ultra] def uX : Ul (Config ι d) → Ul (Config κ d) := std (fun q => s.X q)

@[ultra] def uredge (i j : Site κ) : Ul (Config κ d) → Ul (V d) := std (fun p => redge i j p)

@[ultra] def uliftEdge (i j : Site κ) (p : Ul (Config κ d)) (z : Ul (V d)) :=
  uredge i j p + std (s.coeff j - s.coeff i) • z

@[ultra] def urootJ [Fintype κ] : Ul (Config κ d) → Ul (Config κ d) → Ul (Biv d) :=
  fun p q => std s.rootJ p q

theorem uX_at (q : Ul (Config ι d)) (k : κ) :
    (s.uX q).at k = s.upos (out k) q - s.ubase q := by
  transfer
  rfl

theorem uedge_lift (q : Ul (Config ι d)) (i j) :
    s.uedge i j q = s.uliftEdge i j (s.uX q) (s.uY q) := by
  transfer
  exact s.edge_lift _ _ _

theorem uedge_swap (q : Ul (Config ι d)) (i j) : s.uedge j i q = -s.uedge i j q :=
  (neg_sub _ _).symm

theorem uredge_swap (p : Ul (Config κ d)) (i j : Site κ) :
    uredge j i p = -uredge i j p := by
  transfer
  rw [redge_eq, redge_eq, neg_sub]

omit [World] in
theorem sib_cases {i j : Site κ} (h : i ≠ j) (hr : i.root = j.root) :
    i = A ∧ j = B ∨ i = B ∧ j = A := by
  cases i using Site.cases <;> cases j using Site.cases <;> simp_all

theorem un_sib (q : Ul (Config ι d))
    {i j : Site κ} (h : i ≠ j) (hr : i.root = j.root) :
    un (s.uedge i j q) = un (s.uY q) := by
  rcases sib_cases h hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [s.uedge_swap]
    transfer
    exact norm_neg _

/-! ## Opening and separation predicates -/

open scoped Gauge
variable (g : Gauge (Ul ℝ))

/-- A sibling pair in separation. -/
structure Opening (q v : Ul (Config ι d)) : Prop where
  sep : un (s.uY q) ≼⟦g⟧ 1
  speed : un (s.uY v) ≍⟦g⟧ 1
  fast : 1 ≺₀ un (s.uY q) * un (s.uY v)^2
  outward : 0 ≤ inn (s.uY q) (s.uY v)
  binary : un (s.ux q) ≺₀ un (s.uY q)
  vel : ∀ i, un (s.upos i v) ≼⟦g⟧ 1
  far : ∀ ⦃i j : Site κ⦄, i.root ≠ j.root → 1 ≺⟦g⟧ un (s.uedge i j q)

end Sites

open Ul
variable {d : ℕ}

/-- A cluster separated by `δ`. -/
def Sep (q : Config ι d) (δ : ℝ) (s : Finset ι) : Prop :=
  s.Nonempty ∧ ∀ i ∈ s, ∀ j ∉ s, δ ≤ ‖q i - q j‖

/-- Relative variant. -/
def SepIn (q : Config ι d) (δ : ℝ) (G s : Finset ι) : Prop :=
  s.Nonempty ∧ s ⊆ G ∧ ∀ i ∈ s, ∀ j ∈ G, j ∉ s → δ ≤ ‖q i - q j‖

variable [World]

/-- `Sep` with internal configuration and distance parameter (transfer if `ι` finite). -/
@[ultra] def USep (q : Ul (Config ι d)) (δ : Ul ℝ) (s : Finset ι) : Prop :=
  s.Nonempty ∧ ∀ i ∈ s, ∀ j ∉ s, δ ≤ un (q.at i - q.at j)

@[ultra] def USepIn (q : Ul (Config ι d)) (δ : Ul ℝ) (G s : Finset ι) : Prop :=
  s.Nonempty ∧ s ⊆ G ∧ ∀ i ∈ s, ∀ j ∈ G, j ∉ s → δ ≤ un (q.at i - q.at j)

open scoped Gauge

/-- For every assignment of sites: if the binary and the sibling
displacement are short, all exterior distances are long. This is what
we need from exclusion of third short modes. -/
def TwoModes (m : Mass ι) (κ : Type) (g : Gauge (Ul ℝ)) (q : Ul (Config ι d)) : Prop :=
  ∀ (s : Sites m κ), un (s.ux q) ≼⟦g⟧ 1 → un (s.uY q) ≼⟦g⟧ 1 →
    ∀ ⦃i j : Site κ⦄, i.root ≠ j.root → 1 ≺⟦g⟧ un (s.uedge i j q)

end OAI.MathematicalPhysics.NewtonianGravity.One
