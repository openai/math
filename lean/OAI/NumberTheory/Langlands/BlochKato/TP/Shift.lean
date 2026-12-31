module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Convolution

/-!
# Shifting a layer by a variable background cost

In particular: changing the tacit slope in a budget. Needed to pass between
finite displays and a common infinite-axes wire.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

variable {R : Type} [CommRing R] {A : Spectrum R}
variable {U : Type} [AddCommGroup U] {I : Band} {p : ℝ → U}

namespace Layer

theorem ext {V : Type} [Preorder V] {L L' : Layer A V}
    (h : ∀ I d, L.level I d = L'.level I d) : L = L' := by
  have h' : L.level = L'.level := funext fun I => funext (h I)
  cases L; cases L'; cases h'; rfl

section

variable [PartialOrder U] [IsOrderedAddMonoid U] (L : Layer A U)

/-- Shift by a background profile. -/
def shift (p : ℝ → U) : Layer A U where
  level I d := L.family I (fun r => p r + d)
  le_part I _ := L.family_le_part I _
  mono h hd := L.family_mono h fun _ _ => add_le_add le_rfl hd
  slice_mem := by intro _ _ _; exact L.slice_mem_family

theorem level_shift (p : ℝ → U) (I : Band) (d : U) :
    (L.shift p).level I d = L.family I (fun r => p r + d) := rfl

variable [Module ℝ U]

theorem Closed.shift {L : Layer A U} (hc : L.Closed) (p : ℝ → U) :
    (L.shift p).Closed := by
  intro I d e x he hx
  rw [level_shift]
  apply hc.family he
  intro ε hε
  simpa only [level_shift, add_assoc] using hx ε hε

/-- Shifting preserves the whole variable-profile calculus, not just constants. -/
theorem family_shift [PosSMulMono ℝ U] (hc : L.Closed) {q : ℝ → U} (hq : I.Lip q) :
    (L.shift p).family I q = L.family I (fun r => p r + q r) := by
  apply le_antisymm
  · obtain ⟨a, hq⟩ := hq
    intro x hx
    refine ⟨hx.1, fun J hJ d hd => ?_⟩
    -- Need test p+q ≤ d. On short K, test q ≤ q₀+εa, costing at most ε(a+a) extra.
    refine hc (add_nonneg hq.nonneg hq.nonneg) (fun ε hε => ?_)
    refine J.induction_small (fun K => A.slice K x ∈ L.level K (d + ε • (a + a))) hε ?_ ?_
    · intro K hK hk
      have hi := hK.trans hJ
      have hu := hx.2 K hi _ (fun _ hr => (hq.mono hi).small hk hr K.lo_mem)
      rw [level_shift] at hu
      refine L.family_le_level (fun r hr => ?_) hu
      calc _ ≤ p r + ((q r + ε • a) + ε • a) :=
               add_le_add le_rfl (add_le_add ((hq.mono hi).small hk K.lo_mem hr) le_rfl)
           _ ≤ d + (ε • a + ε • a) := by
               rw [add_assoc, ← add_assoc (p r)]
               exact add_le_add (hd _ (Band.range_mono hK hr)) le_rfl
           _ = d + ε • (a + a) := by rw [smul_add]
    · intro _ _ _ _ hs hL hH
      rw [A.slice_split hs, L.split hs]
      exact AddSubgroup.add_mem_sup hL hH
  · intro x hx
    refine ⟨hx.1, fun J _ d hd => ?_⟩
    rw [level_shift]
    exact L.slice_mem_family_of_le hx (fun r _ hr => add_le_add le_rfl (hd r hr))

end

variable [Lattice U] (L : Layer A U)

/-- Constructing budgets from bounded spectral levels. -/
structure BoxLaw : Prop where
  one (a : ℝ) (ha : 0 < a) : (1 : R) ∈ L.level (.upto a ha) 0
  mul {I J : Band} {d e : U} {x y : R} :
    x ∈ L.level I d → y ∈ L.level J e → x * y ∈ L.level (I + J) (d + e)
  inf (I : Band) (d e : U) : L.level I (d ⊓ e) = L.level I d ⊓ L.level I e

def toBudget (h : L.BoxLaw) : Budget R U where
  toSpectrum := A
  box d :=
    { carrier := {x | ∀ (a : ℝ) (ha : 0 < a), A.cut a x ∈ L.level (.upto a ha) d}
      zero_mem' := fun _ _ => by rw [map_zero]; exact AddSubgroup.zero_mem _
      add_mem' := fun hx hy a ha => by
        rw [map_add]; exact AddSubgroup.add_mem _ (hx a ha) (hy a ha)
      neg_mem' := fun hx a ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ (hx a ha) }
  box_inf d e := by
    ext x
    change (∀ a ha, A.cut a x ∈ L.level (.upto a ha) (d ⊓ e)) ↔
      (∀ a ha, A.cut a x ∈ L.level (.upto a ha) d) ∧
      ∀ a ha, A.cut a x ∈ L.level (.upto a ha) e
    simp only [h.inf, AddSubgroup.mem_inf, forall_and]
  one_mem := by
    intro a ha
    rw [A.cut_one ha]
    exact h.one a ha
  cut_mem a hx := by
    intro b hb
    rw [A.cut_comm]
    exact L.cut_mem _ (hx b hb)
  mul_mem hx hy := by
    intro a ha
    rw [← A.cut_mul_cut_cut]
    have := L.slice_mem (.upto a ha) (h.mul (hx a ha) (hy a ha))
    rwa [A.slice_upto] at this

theorem toBudget_spectrum (h : L.BoxLaw) : (L.toBudget h).toSpectrum = A := rfl

theorem toBudget_wire (h : L.BoxLaw) (I : Band) (d : U) :
    (L.toBudget h).wire I d = L.level I d := by
  apply le_antisymm
  · intro x hx
    have := L.slice_mem I (hx.2 I.hi I.hi_pos)
    rwa [(A.below_of_mem_part hx.1).eq, A.mem_part.mp hx.1] at this
  · intro x hx
    refine ⟨L.le_part _ _ hx, fun a ha => ?_⟩
    rw [← A.slice_upto a ha]
    exact L.slice_mem _ hx

theorem toBudget_layer (h : L.BoxLaw) : (L.toBudget h).layer = L :=
  Layer.ext (toBudget_wire L h)

theorem toBudget_closed [Module ℝ U] (h : L.BoxLaw) (hc : L.Closed) :
    (L.toBudget h).Closed := by
  unfold Budget.Closed
  rwa [toBudget_layer]

theorem toBudget_family (h : L.BoxLaw) (I : Band) (p : ℝ → U) :
    (L.toBudget h).family I p = L.family I p :=
  congrArg (fun T : Layer A U => T.family I p) (toBudget_layer L h)

end Layer

namespace Budget

variable [Lattice U] [IsOrderedAddMonoid U] [Module ℝ U] [PosSMulMono ℝ U]
variable (B : Budget R U)

omit [IsOrderedAddMonoid U] [Module ℝ U] [PosSMulMono ℝ U] in
theorem static_mem_family {x : R} (hx : B.Static x) (hp : x ∈ B.box (p 0))
    (a : ℝ) (ha : 0 < a) : x ∈ B.family (.upto a ha) p := by
  rw [mem_family]
  refine ⟨(B.mem_part_upto a ha).mpr (hx.below ha), fun J _ d hd => ?_⟩
  rcases J.lo_nonneg.eq_or_lt with h|h
  · exact B.slice_mem J (B.box_mono (hd 0 ⟨h.ge, J.hi_pos.le⟩) hp)
  rw [B.slice_zero_of_below (hx.below h)]
  exact AddSubgroup.zero_mem _

theorem shift_boxLaw (hc : B.Closed) (s : U) : (B.layer.shift (fun r => r • s)).BoxLaw where
  one a ha :=
    B.static_mem_family B.static_one (by simp only [zero_smul, add_zero]; exact B.one_mem) a ha
  mul := mul_mem_ribbon hc
  inf I d e := by
    simpa only [Layer.level_shift, add_inf] using
      family_inf hc (I.lip_affine s d) (I.lip_affine s e)

/-- Change of background slope. -/
def shift (hc : B.Closed) (s : U) : Budget R U :=
  (B.layer.shift (fun r => r • s)).toBudget (B.shift_boxLaw hc s)

theorem shift_wire (hc : B.Closed) (s : U) (I : Band) (d : U) :
    (B.shift hc s).wire I d = B.ribbon I s d :=
  Layer.toBudget_wire ..

theorem shift_closed (hc : B.Closed) (s : U) : (B.shift hc s).Closed :=
  Layer.toBudget_closed _ _ (hc.shift _)

theorem shift_family (hc : B.Closed) (s : U) (hp : I.Lip p) :
    (B.shift hc s).family I p = B.family I (fun r => r • s + p r) :=
  (Layer.toBudget_family _ _ _ _).trans (B.layer.family_shift hc hp)

end Budget

end OAI.NumberTheory.Langlands.BlochKato.TP
