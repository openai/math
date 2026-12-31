module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wide
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-! # Restriction to quotient labels -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Function Set Packet

variable {G H : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [CompactSpace H]

namespace Packet

open MeasureTheory.Langlands

variable (φ : H →ₜ* G) (hφ : Surjective φ)

/-- Pull back a cell by a quotient map. -/
def Cell.pull (c : Cell G) : Cell H where
  set := TimeGroup.map φ ⁻¹' c.set
  rect := by
    obtain ⟨a,b,u,hu,hj,e⟩ := c.rect
    rw [e]
    exact ⟨a,b,φ ⁻¹' u,hu.preimage φ.continuous,hj.preimage' φ.continuous
      (haarProb_preserving φ hφ).quasiMeasurePreserving
      (isClosed_closure.preimage φ.continuous).isCompact, rfl⟩
  nonempty := by
    refine c.nonempty.preimage ?_
    rintro ⟨x,g⟩
    obtain ⟨h,rfl⟩ := hφ g
    exact ⟨⟨x,h⟩,rfl⟩

theorem Cell.map_mem (c : Cell G) {x} (hx : x ∈ closure (c.pull φ hφ).set) :
    TimeGroup.map φ x ∈ closure c.set :=
  (TimeGroup.map φ).continuous.closure_preimage_subset _ hx

theorem Cell.strip_pull (c : Cell G) (a : ℝ) :
    (c.pull φ hφ).strip a = (c.strip a).pull φ := by
  ext
  rw [Cell.strip_apply, Profile.pull_apply, Cell.strip_apply]
  rfl

theorem Cell.FinePitch.pull {p : Cell H → Prop} (h : Cell.FinePitch p) :
    Cell.FinePitch (fun c => p (c.pull φ hφ)) := by
  intro t
  obtain ⟨U,hu,h⟩ := h t
  exact ⟨U, hu, fun c hc => h _ fun _ hx => hc _ (c.map_mem φ hφ hx)⟩

def Strip.pull (s : Strip G) : Strip H :=
  ⟨s.cell.pull φ hφ, _, s.pos⟩

theorem Strip.profile_pull (s : Strip G) :
    (s.pull φ hφ).profile = s.profile.pull φ :=
  Cell.strip_pull φ hφ ..

variable {x y : Strip G} {b : Cell G} {d : ℝ}

theorem MatchEarly.pull (h : MatchEarly x y b d) :
    MatchEarly (x.pull φ hφ) (y.pull φ hφ) (b.pull φ hφ) d := by
  refine ⟨?_, fun _ hu => h.2 _ (y.cell.map_mem φ hφ hu)⟩
  intro z hz u hu
  change TimeGroup.map φ (u * z⁻¹) ∈ y.cell.set
  rw [map_mul, map_inv]
  exact h.1 _ (b.map_mem φ hφ hz) (x.cell.map_mem φ hφ hu)

theorem MatchLate.pull (h : MatchLate x y b d) :
    MatchLate (x.pull φ hφ) (y.pull φ hφ) (b.pull φ hφ) d := by
  refine ⟨?_, fun _ hu => h.2 _ (x.cell.map_mem φ hφ hu)⟩
  intro z hz u hu
  change TimeGroup.map φ (u * z) ∈ y.cell.set
  rw [map_mul]
  exact h.1 _ (b.map_mem φ hφ hz) (x.cell.map_mem φ hφ hu)

end Packet

namespace EpochWire

variable {R : Arith} {P : PrimePlaces R} {m : PrimeMotion P H}
  (Q : EpochWire R H) (φ : H →ₜ* G)

/-- Restriction to quotient labels. -/
@[implicit_reducible]
def down : EpochWire R G :=
  ⟨Q.bundle, fun f => Q.slot (f.pull φ)⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem slot_down (f) : (Q.down φ).slot f = Q.slot (f.pull φ) := rfl

omit [CompactSpace G] in
theorem shift_down (t f) : (Q.down φ).shift t f = Q.shift t (f.pull φ) := by
  rw [shift, shift, slot_down]
  congr 1
  ext
  simp [Profile.right_apply]

variable {Q} (hφ : Surjective φ) {w : ℝ}

omit [CompactSpace G] in
theorem Cheap.down (h : Q.Cheap) : (Q.down φ).Cheap := by
  simp only [Cheap, shift_down]
  exact fun f => h (f.pull φ)

include hφ

theorem TinyPitch.down (h : Q.TinyPitch w) : (Q.down φ).TinyPitch w := by
  simp only [TinyPitch, shift_down]
  unfold TinyPitch at h
  have h := h.pull φ hφ
  simp_rw [Cell.strip_pull, Profile.mass_pull _ φ hφ, Profile.moment_pull _ φ hφ] at h
  exact h

theorem mask_down (b : Cell G) (n : ℝ) (p) :
    mask (m.map φ) b n p = mask m (b.pull φ hφ) n p := by
  ext ω
  simp only [mask, Cell.pull, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [map_inv]
  rfl

theorem Budget.down {b : Cell G} {d : ℝ} {X Y}
    (h : Q.Budget m (b.pull φ hφ) d X Y) :
    (Q.down φ).Budget (m.map φ) b d X Y := by
  simp_rw [Budget, mask_down φ hφ]
  exact h

theorem ClosePitch.down (h : Q.ClosePitch m) :
    (Q.down φ).ClosePitch (m.map φ) := by
  intro M
  obtain ⟨p,hp,h⟩ := h M
  refine ⟨_, hp.pull φ hφ, ?_⟩
  intro x y hx hy px py b d hd
  obtain ⟨h,g⟩ := h (x.pull φ hφ) (y.pull φ hφ) hx hy px py (b.pull φ hφ) d hd
  simp only [shift_down, ← Strip.profile_pull φ hφ]
  exact ⟨fun he => (h (he.pull φ hφ)).down φ hφ, fun hl => (g (hl.pull φ hφ)).down φ hφ⟩

theorem Wide.down (h : Q.Wide m w) :
    (Q.down φ).Wide (m.map φ) w := by
  have ht := h.tinyPitch.down φ hφ
  refine Ready.wide ?_ ht (h.closePitch.down φ hφ)
  refine ⟨h.neutral, h.rank_pos, h.width_pos, ?_, ?_, h.cheap.down φ, ht.tiny⟩
  · intro f
    rw [slot_down, h.slot_rank, Profile.mass_pull _ φ hφ]
    rfl
  · intro f g
    rw [slot_down, slot_down, slot_down, ← h.slot_sup]
    rfl

end EpochWire

end OAI.NumberTheory.Langlands.ArithmeticIntersections
