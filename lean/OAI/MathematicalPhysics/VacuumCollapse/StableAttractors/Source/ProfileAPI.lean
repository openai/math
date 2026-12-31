module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Profile

/-!
# Profiles and admissible schedules [V] F2

Basic API for the comoving version of F2.1. For qualitative regularity
we take finite menus, with support away from the longitudinal axis.
`Playlist`: finite range of profiles; `Cue` in parameter families
(finite range over ℤ even as functions of parameter; common support
range locally in parameters).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl Wedge

variable {B B' : Set (X 3)} {φ ψ : Profile}

/-- A compact support range off the angular axis. -/
structure Tight (B : Set (X 3)) : Prop where
  compact : IsCompact B
  offAxis : ∀ x ∈ B, X.tail x ≠ 0

theorem Tight.empty : Tight ∅ := ⟨isCompact_empty, fun _ h => h.elim⟩

theorem Tight.union (h : Tight B) (h' : Tight B') : Tight (B ∪ B') :=
  ⟨h.compact.union h'.compact, fun x hx => hx.elim (h.offAxis x) (h'.offAxis x)⟩

theorem Tight.biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    {f : ι → Set (X 3)} (hf : ∀ i ∈ s, Tight (f i)) :
    Tight (⋃ i ∈ s, f i) := by
  refine ⟨hs.isCompact_biUnion (fun i hi => (hf i hi).compact), ?_⟩
  intro x hx
  obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
  exact (hf i hi).offAxis x hx

namespace Valid

theorem reg (h : Valid φ) (x : X 3) : CAt ⊤ φ x := h.smooth x (mem_univ _)

theorem tight (h : Valid φ) : Tight (tsupport φ) := ⟨h.compact, h.offAxis⟩

theorem mk' (hB : Tight B) (hs : ∀ x, CAt ⊤ φ x) (h : tsupport φ ⊆ B) :
    Valid φ :=
  ⟨fun x _ => hs x, hB.compact.of_isClosed_subset (isClosed_tsupport φ) h,
    fun x hx => hB.offAxis x (h hx)⟩

theorem zero : Valid 0 :=
  mk' Tight.empty (fun _ => contDiffAt_const) (by simp)

theorem add (h : Valid φ) (h' : Valid ψ) : Valid (φ + ψ) :=
  mk' (h.tight.union h'.tight) (fun x => (h.reg x).add (h'.reg x))
    (tsupport_add φ ψ)

theorem smul (h : Valid φ) (a : ℝ) : Valid (a • φ) :=
  mk' h.tight (fun x => (h.reg x).const_smul a)
    (tsupport_smul_subset_right (fun _ => a) φ)

end Valid

/-- The vector space of valid profiles. -/
def controlProfiles : Submodule ℝ Profile where
  carrier := {φ | Valid φ}
  zero_mem' := Valid.zero
  add_mem' := Valid.add
  smul_mem' a _ h := Valid.smul h a

theorem Valid.neg (h : Valid φ) : Valid (-φ) :=
  controlProfiles.neg_mem h

theorem Valid.sub (h : Valid φ) (h' : Valid ψ) : Valid (φ - ψ) :=
  controlProfiles.sub_mem h h'

theorem Valid.sum {ι : Type*} {s : Finset ι} {f : ι → Profile}
    (h : ∀ i ∈ s, Valid (f i)) : Valid (∑ i ∈ s, f i) :=
  controlProfiles.sum_mem h

/-- Schedules of regular profiles. Finitely many profile choices. -/
structure Playlist (k : ℕ∞) (φ : Schedule) : Prop where
  finite : (range φ).Finite
  tight (n : ℤ) : Tight (tsupport (φ n))
  reg (n : ℤ) (x : X 3) : CAt k (φ n) x

/-- Parametrized schedules. Finitely many profile families.
Locally common support range as well as joint regularity at the parameter. -/
structure Cue {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (k : ℕ∞) (φ : P → Schedule) (p : P) : Prop where
  finite : (range fun n q => φ q n).Finite
  tight : ∃ B, Tight B ∧ ∀ᶠ q in 𝓝 p, ∀ n, tsupport (φ q n) ⊆ B
  reg (n : ℤ) (x : X 3) :
    CAt k (fun z : P × X 3 => φ z.1 n z.2) (p, x)

/-- Comoving coordinates at a given aligned position and relative time. -/
def locate (v : Rates) (t : ℝ) (x : X 3) : X 3 :=
  dil v (Real.exp (v.κ * t))⁻¹ (x - focus)

/-- Indices whose support range includes a given position. -/
def audience (B : Set (X 3)) (v : Rates) (L t : ℝ) (x : X 3) : Set ℤ :=
  { n | locate v (t - n * L) x ∈ B }

/-- Differentiability cost on the input profile. -/
def Word.need (w : Word) (c : Config) : ℕ := c.moments + w.order

private theorem finite_transform {α β γ : Type} {f : α → β}
    (hf : (range f).Finite) (g : β → γ) : (range (g ∘ f)).Finite :=
  range_comp g f ▸ hf.image g

namespace Playlist

variable {F : Schedule} {k l : ℕ∞}

theorem mk_const (h : Tight (tsupport φ)) (hf : ∀ x, CAt k φ x) :
    Playlist k (fun _ => φ) := ⟨finite_range_const, fun _ => h, fun _ => hf⟩

theorem lower (h : Playlist k F) (hl : l ≤ k) : Playlist l F :=
  ⟨h.finite, h.tight, fun n x => (h.reg n x).of_le (WithTop.coe_le_coe.mpr hl)⟩

theorem reindex (h : Playlist k F) (ν : ℤ → ℤ) : Playlist k (fun n => F (ν n)) :=
  ⟨h.finite.subset (range_comp_subset_range ν _), fun _ => h.tight _, fun _ => h.reg _⟩

theorem active (h : Playlist k F) : ∃ B, Tight B ∧ ∀ n, tsupport (F n) ⊆ B := by
  refine ⟨_, Tight.biUnion h.finite (f := tsupport) ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact h.tight n
  · exact fun n => subset_biUnion_of_mem (mem_range_self n)

theorem cue {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : Playlist k F) (p : P) :
    Cue k (fun _ => F) p := by
  constructor
  · exact finite_transform h.finite (fun a (_ : P) => a)
  · obtain ⟨B, hB, e⟩ := h.active
    exact ⟨B, hB, .of_forall (fun _ => e)⟩
  · exact fun n x => (h.reg n x).comp (p, x) contDiffAt_snd

end Playlist

theorem Valid.playlist (h : Valid φ) : Playlist ⊤ (fun _ => φ) :=
  Playlist.mk_const h.tight h.reg

namespace Cue

variable {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P']
  {p : P} {F : P → Schedule} {k l : ℕ∞}

theorem mk_const (φ : P → Profile) (hB : Tight B)
    (h : ∀ᶠ q in 𝓝 p, tsupport (φ q) ⊆ B)
    (hf : ∀ x, CAt k (fun z : P × X 3 => φ z.1 z.2) (p, x)) :
    Cue k (fun q _ => φ q) p :=
  ⟨finite_range_const, ⟨B, hB, h.mono (fun _ e _ => e)⟩, fun _ => hf⟩

theorem lower (h : Cue k F p) (hl : l ≤ k) : Cue l F p :=
  ⟨h.finite, h.tight, fun n x => (h.reg n x).of_le (WithTop.coe_le_coe.mpr hl)⟩

theorem reindex (h : Cue k F p) (ν : ℤ → ℤ) : Cue k (fun q n => F q (ν n)) p := by
  obtain ⟨B, hB, e⟩ := h.tight
  exact ⟨h.finite.subset (range_comp_subset_range ν (fun n q => F q n)),
    ⟨B, hB, e.mono (fun _ e n => e _)⟩, fun _ => h.reg _⟩

theorem comp {p' : P'} {f : P' → P} (h : Cue k F (f p')) (hf : CAt k f p') :
    Cue k (fun q => F (f q)) p' := by
  obtain ⟨B, hB, e⟩ := h.tight
  constructor
  · exact finite_transform h.finite (fun a q => a (f q))
  · exact ⟨B, hB, hf.continuousAt.eventually e⟩
  · intro n x
    exact (h.reg n x).comp (p', x) ((hf.comp (p', x) contDiffAt_fst).prodMk contDiffAt_snd)

theorem playlist (h : Cue k F p) : Playlist k (F p) := by
  obtain ⟨B, hB, e⟩ := h.tight
  constructor
  · exact finite_transform h.finite (fun a => a p)
  · intro n
    exact ⟨hB.compact.of_isClosed_subset (isClosed_tsupport _) (e.self_of_nhds n),
      fun x hx => hB.offAxis x (e.self_of_nhds n hx)⟩
  · exact fun n x => (h.reg n x).comp x (contDiffAt_const.prodMk contDiffAt_id)

end Cue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
