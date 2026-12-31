module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Site
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Unary

/-!
# Patching local answers on a page
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Gait

variable {D : Cadre K} {R : Rates K} {S : Finset (Place ℚ)}
  {U : Coef}

namespace Site

variable (c : Site D S)

/-- Matching local answers after normalization. -/
def Reads (g : Place ℚ → D.M U) (y : D.X U c.page) : Prop :=
  ∀ v ∈ S, (y : D.M U) - g v ∈ D.X U (c.kernel v)

/-- Given the normalized local answers, the page is uniquely prescribed. -/
lemma patch (eqp : D.Equipped R)
    (g : Place ℚ → D.M U)
    (hg : ∀ v, g v ∈ D.X U (c.perch v))
    (hn : g (firstPlace S) ∈ D.X U (c.perch (firstPlace S) - c.head)) :
    ∃! y, c.Reads g y := by
  have mo : Monotone (D.X U) := (eqp.rect U).mono
  -- First patch at the roomy box.
  choose f hf fe using fun p : c.grid => c.mem_grid.mp p.property
  obtain ⟨y, ⟨mem, read⟩, uniq⟩ := eqp.patch c.x c.apart c.fee
    (fun p => c.extra (f p)) (fun p => by rw [← fe p]; exact c.extra_cut _)
    (fun p => g (f p)) (fun p => mo (le_add_of_nonneg_left c.room_nn) (hg (f p)))
  have reads v (hv : v ∈ S) : y - g v ∈ D.X U (c.kernel v) := by
    let p : c.grid := ⟨_, c.mem_grid.mpr ⟨v, hv, rfl⟩⟩
    have e : f p = v := c.cut_inj (fe p)
    simpa only [e] using! read p
  -- Recover the header condition.
  have page : y ∈ D.X U c.page := by
    rw [← c.page_inf, show ∀ a b, D.X U (a ⊓ b) = D.X U a ⊓ D.X U b from (eqp.rect U).inf]
    refine ⟨mem, ?_⟩
    rw [← sub_add_cancel y (g (firstPlace S))]
    refine Submodule.add_mem _ (mo ?_ (reads _ c.first)) (mo ?_ hn)
    · exact sub_le_sub_left (Finsupp.single_le_single.mpr c.head_le) _
    · exact sub_le_sub_right (le_add_of_nonneg_left c.room_nn) _
  -- Use uniqueness at the same grid.
  refine ⟨⟨y, page⟩, reads, fun z hz => Subtype.ext (uniq z ⟨mo c.page_le z.property, ?_⟩)⟩
  intro p
  rw [← fe p]
  exact hz _ (hf p)

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]

variable {c} {y y' : D.X U c.page} {g g' : Place ℚ → D.M U}

lemma Reads.add (h : c.Reads g y) (h' : c.Reads g' y') :
    c.Reads (g + g') (y + y') := by
  intro v hv
  rw [Submodule.coe_add, Pi.add_apply, add_sub_add_comm]
  exact Submodule.add_mem _ (h v hv) (h' v hv)

lemma Reads.smul (h : c.Reads g y) (r : D.E.R) : c.Reads (r • g) (r • y) := by
  intro v hv
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ← smul_sub]
  exact Submodule.smul_mem _ _ (h v hv)

lemma Reads.diff (h : c.Reads g y) (h' : c.Reads g' y') (l : ℕ) :
    c.Reads (g - l • g') (y - l • y') := by
  simpa only [neg_smul, Nat.cast_smul_eq_nsmul, sub_eq_add_neg] using h.add (h'.smul (-l))

lemma Reads.map (h : c.Reads g y) {V : Coef} (f : U →+ V) :
    c.Reads (D.map f ∘ g) (D.xmap f c.page y) := by
  intro v hv
  change D.map f (y : D.M U) - D.map f (g v) ∈ _
  rw [← map_sub]
  exact D.goes f _ (h v hv)

end

end Site

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
