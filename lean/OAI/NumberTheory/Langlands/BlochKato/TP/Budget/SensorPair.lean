module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Epoch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Label.Alphabet
import OAI.NumberTheory.Langlands.BlochKato.TP.Palette
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# High-band sensors

A pairing of a high-band subgroup with a through-zero sensor subring.
On bounded bits, sensor membership must be tested by projecting to high;
all sensor bits must be bounded. Such pairings are closed under intersections.
With the high lifting hypothesis (Shimmers, in particular Luminous),
we have exact lifting also in every sensor, and hence exact transfer of
pulse lengths -- in fact also *transition costs* between sensors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {E : Point} [Module E.R R]

namespace Budget

/-- Bounded on through-zero ring, i.e. fits some homogeneous ray. -/
def Tame (B : Budget R U) (e : B.Trunc) : Prop :=
  ∃ a, e.val ∈ B.ray .unit a

/-- Sensor pairing, high subgroup H with sensor A. -/
structure SensorPair (B : Budget R U) (E : Point) [Module E.R R]
    [B.toSpectrum.Resonates E]
    (H : AddSubgroup R) (A : Subring B.Trunc) : Prop where
  compact : E.Compact (H : Set R)
  le : ∃ p, H ≤ B.wire .high p
  closed : E.Compact (A : Set B.Trunc)
  quiet_le : B.quiet ≤ A
  test {e : B.Trunc} (he : IsIdempotentElem e) :
    e ∈ A ↔ B.Tame e ∧ B.slice .high e.val ∈ H

variable [B.toSpectrum.Resonates E] [B.FiniteLength E]

omit [Module ℝ U] in
theorem stone_pulse (B : Budget R U) (E : Point) [Module E.R R]
    [B.toSpectrum.Resonates E] [B.FiniteLength E] (G : Type) [AddCommGroup G] [Finite G] :
    E.Stone (Pulse B G) :=
  Color.stone G (B.toSpectrum.stone_trunc E (B.stone E)) (B.quiet_compact E)

namespace SensorPair

variable {H K : AddSubgroup R} {A C : Subring B.Trunc} (h : B.SensorPair E H A)

include h

theorem tidy : E.Tidy H := by
  obtain ⟨p,hp⟩ := h.le
  exact ⟨B.stone E, h.compact, ne_top_of_le_ne_top (B.wire_finite E Band.high_pos p)
    (E.h_mono hp le_rfl)⟩

theorem inf (k : B.SensorPair E K C) : B.SensorPair E (H ⊓ K) (A ⊓ C) where
  compact := (B.stone E).inter h.compact k.compact
  le := h.le.imp fun _ hp => inf_le_left.trans hp
  closed := (B.toSpectrum.stone_trunc E (B.stone E)).inter h.closed k.closed
  quiet_le := le_inf h.quiet_le k.quiet_le
  test he := (and_congr (h.test he) (k.test he)).trans and_and_and_comm |>.trans
    (and_congr and_self_iff Iff.rfl)

omit h in
theorem iInf {ι : Sort*} [Nonempty ι] {H : ι → AddSubgroup R} {A : ι → Subring B.Trunc}
    (h : ∀ i, B.SensorPair E (H i) (A i)) :
    B.SensorPair E (⨅ i, H i) (⨅ i, A i) where
  compact := by rw [AddSubgroup.coe_iInf]; exact (B.stone E).iInter fun i => (h i).compact
  le := by
    obtain ⟨i⟩ : Nonempty ι := inferInstance
    exact (h i).le.imp fun _ hp => (iInf_le _ i).trans hp
  closed := by
    rw [Subring.coe_iInf]
    exact (B.toSpectrum.stone_trunc E (B.stone E)).iInter fun i => (h i).closed
  quiet_le := le_iInf fun i => (h i).quiet_le
  test he := by
    simp only [Subring.mem_iInf, AddSubgroup.mem_iInf, (h _).test he, forall_and, forall_const]

omit [B.FiniteLength E] in
theorem lift (hs : B.Shimmers) {x : R} (hx : x ∈ H) :
    ∃ e ∈ A, IsIdempotentElem e ∧ B.slice .high e.val = x := by
  obtain ⟨p,hp⟩ := h.le
  obtain ⟨a,e,he,ha,rfl⟩ := hs (hp hx)
  exact ⟨e,(h.test he).mpr ⟨⟨a,ha⟩,hx⟩,he,rfl⟩

open Label

omit [B.FiniteLength E] in
theorem part_le (k : B.SensorPair E K C) (hk : H ≤ K)
    (G : Type*) [AddCommGroup G] :
    Color.part B.quiet A G ≤ Color.part B.quiet C G := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Color.mem_part.mp hx
  refine Color.mem_part.mpr ⟨y, fun i => ?_,rfl⟩
  obtain ⟨a,b⟩ := (h.test (cell_idem ..)).mp (hy i)
  exact (k.test (cell_idem ..)).mpr ⟨a,hk b⟩

omit [B.FiniteLength E] in
theorem toll_bool (hs : B.Shimmers) (k : B.SensorPair E K C) :
    toll E C A Bool = E.h (H : Set R) K := by
  rw [Label.toll_bool]
  let T : Set B.Trunc := {e | e ∈ A ∧ IsIdempotentElem e}
  let f : B.Trunc → R := fun e => B.slice .high e.val
  have hf : E.Equivar f := (B.equiv_slice E _).comp (B.equiv_val E)
  have hs' : E.Stable T :=
    fun _ _ he => ⟨h.closed.stable _ he.1, he.2.map (Label.subst E _ _)⟩
  have hT : f '' T = H := by
    ext x
    constructor
    · rintro ⟨e,⟨a,b⟩,rfl⟩
      exact ((h.test b).mp a).2
    · intro hx
      obtain ⟨e,a,b,hx⟩ := h.lift hs hx
      exact ⟨e,⟨a,b⟩,hx⟩
  have he : T ∩ (C : Set B.Trunc) = T ∩ f ⁻¹' K := by
    ext e
    rw [Set.mem_inter_iff, Set.mem_inter_iff]
    apply and_congr_right
    rintro ⟨a,b⟩
    exact (k.test b).trans (and_iff_right ((h.test b).mp a).1)
  rw [← hs'.h_local, he, hs'.h_local, hf.h_preimage, hT]

theorem toll_alpha (hs : B.Shimmers) (k : B.SensorPair E K C)
    (α : Type) [Finite α] [Nonempty α] :
    toll E C A α = ENNReal.ofReal (factor α) * E.h (H : Set R) K := by
  rw [← h.toll_bool hs k]
  apply toll_eq E C h.closed.stable
  rw [h.toll_bool hs k]
  exact ne_top_of_le_ne_top h.tidy.finite
    (E.h_mono le_rfl (Set.singleton_subset_iff.mpr K.zero_mem))

theorem part_cost (hs : B.Shimmers) (k : B.SensorPair E K C)
    (G : Type) [AddCommGroup G] [Finite G] :
    E.h (Color.part B.quiet A G : Set (Pulse B G)) (Color.part B.quiet C G) =
      ENNReal.ofReal (factor G) * E.h (H : Set R) K := by
  rw [← h.toll_alpha hs k]
  let := action E B.Trunc G
  have he : (Color.part B.quiet A G : Set (Pulse B G)) =
      Color.of B.quiet '' words A G := Set.ext fun _ => Color.mem_part
  have hf : Color.of B.quiet ⁻¹' (Color.part B.quiet C G : Set (Pulse B G)) =
      words C G := Set.ext fun _ => Color.of_mem_part k.quiet_le
  rw [he, ← (Color.equivar_of E).h_preimage, hf]
  rfl

/-- Exact pulse size. -/
theorem part_size_of_quiet (hs : B.Shimmers) (hq : B.SensorPair E ⊥ B.quiet)
    (G : Type) [AddCommGroup G] [Finite G] :
    E.size (Color.part B.quiet A G) = ENNReal.ofReal (factor G) * E.size H := by
  simpa only [Color.part_self, AddSubgroup.coe_bot, Point.size] using h.part_cost hs hq G

theorem part_tidy_of_quiet (hs : B.Shimmers) (hq : B.SensorPair E ⊥ B.quiet)
    (G : Type) [AddCommGroup G] [Finite G] :
    E.Tidy (Color.part B.quiet A G) where
  stone := B.stone_pulse E G
  compact := Color.compact_part G (B.toSpectrum.stone_trunc E (B.stone E)) h.closed
  finite := by
    rw [h.part_size_of_quiet hs hq G]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.tidy.finite

end SensorPair
end Budget
end OAI.NumberTheory.Langlands.BlochKato.TP
