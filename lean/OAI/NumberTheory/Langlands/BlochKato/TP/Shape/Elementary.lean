module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Shape
import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Lip

/-!
# Basic shapes and meet operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}

section Constructors

/-- Whole wire regardless of depth. -/
def flat (B : Budget R U) (S : Type) : Shape B S where
  level I p _ := B.wire I p

/-- Zero at positive depth. -/
def sharp (B : Budget R U) : Shape B ℝ where
  level I p t := if t ≤ 0 then B.wire I p else ⊥

def meet (X Y : Shape B S) : Shape B S where
  level I p t := X.level I p t ⊓ Y.level I p t

/-- Meet of any family (empty gives whole wire). -/
def meetAll {ι : Sort*} (X : ι → Shape B S) : Shape B S where
  level I p t := B.wire I p ⊓ ⨅ i, (X i).level I p t

end Constructors

theorem meet_level (X Y : Shape B S) (I : Band) (p : U) (t : S) :
    (X.meet Y).level I p t = X.level I p t ⊓ Y.level I p t := rfl

theorem mem_meetAll_level {ι : Sort*} (X : ι → Shape B S)
    {I : Band} {p : U} {t : S} {x : R} :
    x ∈ (meetAll X).level I p t ↔ x ∈ B.wire I p ∧ ∀ i, x ∈ (X i).level I p t := by
  simp only [meetAll, AddSubgroup.mem_inf, AddSubgroup.mem_iInf]

section

variable [AddCommGroup S] [Lattice S]

theorem flat_family (B : Budget R U) (I : Band) (C : ℝ → U) (v : ℝ → S) :
    (flat B S).family I C v = B.family I C :=
  le_antisymm
    (fun _ hx => ⟨hx.1, fun J hJ p hp => hx.2 J hJ p 0 hp (fun _ _ => posPart_nonneg _)⟩)
    (fun _ hx => ⟨hx.1, fun J hJ p _ hp _ => hx.2 J hJ p hp⟩)

theorem meet_family (X Y : Shape B S) (I : Band) (C : ℝ → U) (v : ℝ → S) :
    (X.meet Y).family I C v = X.family I C v ⊓ Y.family I C v := by
  ext
  simp only [mem_family, meet_level, AddSubgroup.mem_inf, forall_and]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

theorem meetAll_family {ι : Sort*} (X : ι → Shape B S) (I : Band) (C : ℝ → U) (v : ℝ → S) :
    (meetAll X).family I C v = B.family I C ⊓ ⨅ i, (X i).family I C v := by
  ext
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_iInf]
  constructor
  · intro hx
    exact ⟨⟨hx.1, fun J hJ p hp =>
      (hx.2 J hJ p 0 hp (fun _ _ => posPart_nonneg _)).1⟩,
      fun i => ⟨hx.1, fun J hJ p t hp ht =>
        ((mem_meetAll_level X).mp (hx.2 J hJ p t hp ht)).2 i⟩⟩
  · intro hx
    exact ⟨hx.1.1, fun J hJ p t hp ht =>
      (mem_meetAll_level X).mpr ⟨hx.1.2 J hJ p hp, fun i => (hx.2 i).2 J hJ p t hp ht⟩⟩

end

variable [Module ℝ U] [AddCommGroup S] [Lattice S] [Module ℝ S]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U] [IsOrderedAddMonoid S] [PosSMulMono ℝ S]

theorem flat_regular (h : B.Closed) : (flat B S).Regular where
  zero _ _ := rfl
  pos _ _ _ := rfl
  mono hi hp _ := B.wire_mono hi hp
  slice_mem _ hx := B.slice_mem_wire _ hx.2
  closed hd _ hx := h hd hx
  mul _ _ := B.mul_mem_wire

theorem Regular.meet {X Y : Shape B S} (hX : X.Regular) (hY : Y.Regular) :
    (X.meet Y).Regular where
  zero _ _ := by rw [meet_level, hX.zero, hY.zero, inf_idem]
  pos _ _ _ := by rw [meet_level, meet_level, hX.pos, hY.pos]
  mono hi hp ht := inf_le_inf (hX.mono hi hp ht) (hY.mono hi hp ht)
  slice_mem _ hx := ⟨hX.slice_mem _ hx.1, hY.slice_mem _ hx.2⟩
  closed hd he hx := ⟨hX.closed hd he fun ε hε => (hx ε hε).1,
    hY.closed hd he fun ε hε => (hx ε hε).2⟩
  mul hi hj hx hy := ⟨hX.mul hi hj hx.1 hy.1, hY.mul hi hj hx.2 hy.2⟩

theorem meetAll_regular (h : B.Closed) {ι : Sort*} {X : ι → Shape B S}
    (hX : ∀ i, (X i).Regular) : (meetAll X).Regular where
  zero I p := by
    ext
    rw [mem_meetAll_level]
    exact ⟨And.left, fun hx => ⟨hx, fun i => ((hX i).zero I p).ge hx⟩⟩
  pos I p t := congrArg (B.wire I p ⊓ ·) (iInf_congr fun i => (hX i).pos I p t)
  mono hi hp ht :=
    inf_le_inf (B.wire_mono hi hp) (iInf_mono fun i => (hX i).mono hi hp ht)
  slice_mem J hx := by
    rw [mem_meetAll_level] at hx ⊢
    exact ⟨B.slice_mem_wire _ hx.1.2, fun i => (hX i).slice_mem _ (hx.2 i)⟩
  closed hd he hx := by
    simp only [mem_meetAll_level] at hx ⊢
    exact ⟨h hd (fun ε hε => (hx ε hε).1),
      fun i => (hX i).closed hd he (fun ε hε => (hx ε hε).2 i)⟩
  mul hi hj hx hy := by
    rw [mem_meetAll_level] at hx hy ⊢
    exact ⟨B.mul_mem_wire hx.1 hy.1, fun i => (hX i).mul hi hj (hx.2 i) (hy.2 i)⟩

omit [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U] in
theorem mem_sharp_level {I : Band} {p : U} {t : ℝ} {x : R} :
    x ∈ (sharp B).level I p t ↔ x ∈ B.wire I p ∧ (0 < t → x = 0) := by
  simp only [sharp]
  split
  next ht => simp [not_lt.mpr ht]
  next ht =>
    rw [AddSubgroup.mem_bot]
    exact ⟨by rintro rfl; simp, fun h => h.2 (not_le.mp ht)⟩

theorem sharp_regular (h : B.Closed) : (sharp B).Regular where
  zero _ _ := by simp [sharp]
  pos I p t := by
    ext
    rw [mem_sharp_level, mem_sharp_level, posPart_pos_iff]
  mono hi hp ht := by
    intro x hx
    rw [mem_sharp_level] at hx ⊢
    exact ⟨B.wire_mono hi hp hx.1, fun h0 => hx.2 (h0.trans_le ht)⟩
  slice_mem _ hx := by
    rw [mem_sharp_level] at hx ⊢
    exact ⟨B.slice_mem_wire _ hx.1.2, fun ht => by rw [hx.2 ht, map_zero]⟩
  closed := by
    intro I p d t x e hd he hx
    simp only [mem_sharp_level] at hx ⊢
    refine ⟨h hd (fun ε hε => (hx ε hε).1), fun ht => ?_⟩
    have he' : 0 < e + 1 := add_pos_of_nonneg_of_pos he one_pos
    have he'' : e < e + 1 := lt_add_of_pos_right _ one_pos
    exact (hx _ (div_pos ht he')).2 (sub_pos.mpr
      ((mul_lt_mul_of_pos_left he'' (div_pos ht he')).trans_eq (div_mul_cancel₀ t he'.ne')))
  mul := by
    intro _ _ _ _ s t _ _ _ _ hx hy
    rw [mem_sharp_level] at hx hy ⊢
    refine ⟨B.mul_mem_wire hx.1 hy.1, fun hst => ?_⟩
    rcases lt_or_ge 0 s with hs|hs
    · rw [hx.2 hs, zero_mul]
    · rw [hy.2 (hst.trans_le (add_le_of_nonpos_left hs)), mul_zero]

/-- On a positive band, a sharp cone at positive depth has no nonzero parts. -/
theorem sharp_cone (h : B.Closed) {I : Band} (hi : I.Pos) {t : ℝ} (ht : 0 < t)
    (a : U) : (sharp B).cone I a t = ⊥ := by
  obtain ⟨p, hp⟩ := (I.lip_smul a).exists_bound
  apply le_bot_iff.mp
  intro x hx
  have hx' := (sharp_regular h).family_le_level hp (t := I.lo • t)
    (fun _ hr => (smul_le_smul_of_nonneg_right hr.1 ht.le).trans (le_posPart _)) hx
  exact AddSubgroup.mem_bot.mpr ((mem_sharp_level.mp hx').2 (smul_pos hi ht))

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape
