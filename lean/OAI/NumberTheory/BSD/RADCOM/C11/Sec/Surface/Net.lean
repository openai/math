module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Model

/-!
# The surface net and its vertical slices

`netOn`: impose return into F on selected graphs.
`net`: all graphs.
`slice`: vertical slice after vanishing on the previous columns.

When we slice on sufficiently many columns, length of the net is the
sum of lengths of the slice images.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
open Sheet SectCode C11EC OAI.NumberTheory.HeckeWeil.AR

variable {I J Λ : Type} [Fintype I] [Fintype J]
  {C : Sheet} [C.Linear KB] {V : C.Ob}
  (p : SitePlane I J) (g : Grid V I Λ) (A : Atlas I Λ)
  [C.Length] [C.Complete]
  (F : J → C.Cut) (b : J → Γ)

def netOn (T : Finset J) : C.Cut :=
  (p.code g A).tests (fun i : T × Γ ↦ ![p.atGraph b i.1 i.2, i.2]) (fun i ↦ F i.1)

def net : C.Cut := p.netOn g A F b Finset.univ

@[wt] theorem netOn_le (T) : p.netOn g A F b T ≤ (p.code g A).obj.full :=
  tests_le_full ..

@[wt] theorem net_le : p.net g A F b ≤ (p.code g A).obj.full := netOn_le ..

theorem le_netOn (T) {X} :
    X ≤ p.netOn g A F b T ↔ X ≤ (p.code g A).obj.full ∧
      ∀ j ∈ T, ∀ z, (p.code g A).valAt X ![p.atGraph b j z, z] ≤ F j := by
  simp only [netOn, le_tests_iff, Prod.forall, Subtype.forall, valAt]

theorem netOn_empty : p.netOn g A F b ∅ = (p.code g A).obj.full :=
  le_antisymm (netOn_le ..) (by simp [le_netOn])

theorem netOn_at {T j} (hj : j ∈ T) (z) :
    (p.code g A).valAt (p.netOn g A F b T) ![p.atGraph b j z, z] ≤ F j :=
  ((p.le_netOn g A F b T).mp le_rfl).2 j hj z

def axis : ℕ ↪ Γ := Infinite.natEmbedding _

def previous (i : ℕ) : Finset Γ := (Finset.range i).map axis

@[simp] theorem card_previous (i) : (previous i).card = i := by simp [previous]

theorem axis_notMem (i) : axis i ∉ previous i := by simp [previous]

abbrev vertical (i : ℕ) : SectCode V Γ := g.sec A p.y (p.column (axis i))

variable [Fintype Λ] [C.Reg] [CodeFacts]

def cutMap (i : ℕ) : (p.code g A).obj.Hom (p.vertical g A i).obj :=
  (p.restrict_column g A (axis i)).choose

def remainder : ℕ → C.Cut
  | 0 => p.net g A F b
  | i+1 => remainder i ⊓ (p.cutMap g A i).arr.ker

def slice (i : ℕ) : C.Cut := (p.cutMap g A i).arr.map (p.remainder g A F b i)

section
omit [C.Length] [C.Complete]

theorem slice_at (i z) :
    (p.vertical g A i).valAt (p.slice g A F b i) z =
      (p.code g A).valAt (p.remainder g A F b i) ![axis i,z] :=
  (p.restrict_column g A (axis i)).choose_spec _ _

@[wt] theorem slice_le (i) : p.slice g A F b i ≤ (p.vertical g A i).obj.full := by
  unfold slice
  wt

theorem remainder_anti : Antitone (p.remainder g A F b) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rw [remainder]
  exact inf_le_left

theorem remainder_net (i) : p.remainder g A F b i ≤ p.net g A F b :=
  p.remainder_anti g A F b (Nat.zero_le i)

end

@[wt] theorem remainder_le (i) : p.remainder g A F b i ≤ (p.code g A).obj.full :=
  (p.remainder_net ..).trans (p.net_le ..)

theorem remainder_at (i j z) :
    (p.code g A).valAt (p.remainder g A F b i) ![p.atGraph b j z, z] ≤ F j :=
  ((p.code g A).valAt_mono (p.remainder_net ..) _).trans
    (p.netOn_at g A F b (Finset.mem_univ j) z)

theorem slice_cross (i j z) (h : axis i = p.atGraph b j z) :
    (p.vertical g A i).valAt (p.slice g A F b i) z ≤ F j := by
  rw [slice_at, h]
  exact p.remainder_at ..

omit [C.Length] [C.Complete] in
theorem remainder_zero {i s} (hs : s ∈ previous i) (z) :
    (p.code g A).valAt (p.remainder g A F b i) ![s,z] = ⊥ := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hs
  have le := p.remainder_anti g A F b (show k + 1 ≤ i from Finset.mem_range.mp hk)
  rw [remainder] at le
  let X := p.remainder g A F b i
  have hz : (p.cutMap g A k).arr.map X = ⊥ :=
    bot_unique (((p.cutMap g A k).arr.map_mono (le.trans inf_le_right)).trans (by simp))
  exact ((p.restrict_column g A (axis k)).choose_spec X z).symm.trans (by
    change (p.vertical g A k).valAt ((p.cutMap g A k).arr.map X) _ = _
    rw [hz, valAt_bot])

theorem slice_sum (n) (h : ∀ i, p.total A i 0 0 < (n : ℕ)) :
    ∑ i ∈ Finset.range n, len (p.slice g A F b i) = len (p.net g A F b) := by
  have e (i) : len (p.slice g A F b i) =
      len (p.remainder g A F b i) - len (p.remainder g A F b (i+1)) := by
    rw [slice, Arr.len_map (by wt), remainder]
    rfl
  simp_rw [e]
  rw [Finset.sum_range_sub', remainder]
  suffices p.remainder g A F b n = ⊥ by simp [this]
  have hd := p.detects_over g A (previous n) (by simpa)
  refine bot_unique (le_trans ?_ hd.via_bot.le)
  refine (via_iff (by wt)).mpr fun a ha ↦ ?_
  rw [show a = ![a 0,a 1] by funext k; fin_cases k <;> rfl]
  exact (p.remainder_zero g A F b ha _).le

end OAI.NumberTheory.BSD.RADCOM.C11.SitePlane
