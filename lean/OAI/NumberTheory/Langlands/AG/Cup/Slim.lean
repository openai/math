module

public import OAI.NumberTheory.Langlands.AG.DimAPI
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Dimension estimates for subsets in charted spaces
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space Set

variable {k : Type} [Field k] {X Y : Space k} {s t : Set X.Pt}
variable {f : X ⟶ Y} {x : X.Pt} {m n : ℤ}

/-- Subset of dimension ≤ n. -/
def Slim (s : Set X.Pt) (n : ℤ) : Prop := dimSet s ≤ dimBound n

lemma lt_step (a : ℕ∞) (n : ℤ) :
    (a : WithBot ℕ∞) ≤ dimBound n ↔ (a : WithBot ℕ∞) < dimBound (n+1) := by
  cases n with
  | ofNat n =>
    change (a : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) ↔
      (a : WithBot ℕ∞) < (((n+1 : ℕ) : ℕ∞) : WithBot ℕ∞)
    rw [WithBot.coe_le_coe, WithBot.coe_lt_coe]
    induction a with
    | top => simp
    | coe a => rw [Nat.cast_le, Nat.cast_lt]; omega
  | negSucc n =>
    cases n with
    | zero => simp [dimBound]
    | succ n =>
      rw [dimBound_neg (by omega), dimBound_neg (by omega)]
      simp

lemma top_min (hd : DimLE X n) (hx : HasDim x n) : IsMin x := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx.nonneg
  intro y hy
  by_contra! h
  have l : (dimCl y : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) :=
    (dimCl_le_dim y).trans hd
  have h' := (dimCl_add_one_le (lt_of_le_not_ge hy h)).trans (WithBot.coe_le_coe.mp l)
  rw [(hasDim_natCast ..).mp hx] at h'
  exact (Nat.not_succ_le_self n) (by exact_mod_cast h')

lemma Slim.subset (h : Slim s n) (sub : t ⊆ s) : Slim t n :=
  le_trans (dimSet_mono sub) h

lemma Slim.mono (h : Slim s m) (hm : m ≤ n) : Slim s n :=
  le_trans h (dimBound_mono hm)

lemma Slim.of_dim (h : DimLE X n) (s : Set X.Pt) : Slim s n :=
  le_trans dimSet_le_dim h

lemma Slim.union (h : Slim s n) (h' : Slim t n) : Slim (s ∪ t) n := by
  rw [Slim,dimSet_union]
  exact sup_le h h'

lemma Slim.of_miss (hd : DimLE X (n+1)) (h : ∀ x ∈ s, ¬ HasDim x (n+1)) :
    Slim s n :=
  dimSet_le_iff.mpr fun x hx =>
    (lt_step ..).mpr (((dimCl_le_dim x).trans hd).lt_of_ne (h x hx))

lemma Slim.miss (h : Slim s n) (hx : HasDim x (n+1)) : x ∉ s := by
  intro hxs
  exact ((lt_step ..).mp (dimSet_le_iff.mp h x hxs)).ne hx

variable [ChartDimAPI k]

lemma Slim.of_dense (hx : Charted X) (hd : DimLE X (n+1))
    (hc : IsClosed s) (h : Dense sᶜ) : Slim s n := by
  have hy := hx.red hc.isOpen_compl.isLocallyClosed
  have e : DenseRange (ptMap (X.red sᶜ).ι) := by
    rwa [DenseRange, range_red]
  refine .of_miss hd (fun x hxs hxd => ?_)
  have l := hy.hits_dense hx e hd hxd
  rw [range_red] at l
  exact l hxs

lemma Slim.image (h : Slim s n) (hx : Charted X) (hy : Charted Y) (f : X ⟶ Y) :
    Slim (ptMap f '' s) n := by
  apply dimSet_le_iff.mpr
  rintro _ ⟨x,hxs,rfl⟩
  exact le_trans (WithBot.coe_le_coe.mpr (hx.dimCl_map_le hy f x)) (dimSet_le_iff.mp h _ hxs)

lemma Slim.range (hx : Charted X) (hy : Charted Y) (hd : DimLE X n) (f : X ⟶ Y) :
    Slim (Set.range (ptMap f)) n := by
  rw [← image_univ]
  exact (of_dim hd _).image hx hy _

lemma Slim.dimLE (h : Slim (Set.range (ptMap f)) n)
    (hx : Charted X) (hy : Charted Y) (hf : Immersion f) : DimLE X n :=
  le_trans (dimSet_range (hx.dimCl_immersion hy hf)).ge h

lemma Slim.dim_red (h : Slim s n) (hx : Charted X) (hc : IsClosed s) :
    DimLE (X.red s).space n := by
  refine Slim.dimLE ?_ (hx.red hc.isLocallyClosed) hx (hx.red_immersion hc.isLocallyClosed)
  rwa [range_red]

/-- Whole space irreducible of top dimension. -/
def Whole (X : Space k) (n : ℤ) : Prop :=
  ∃ x : X.Pt, HasDim x n ∧ Dense ({x} : Set X.Pt)

omit [ChartDimAPI k] in
lemma Whole.irred (w : Whole X n) : IrreducibleSpace X.Pt := by
  obtain ⟨_,_,hx⟩ := w
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hx.closure_eq]
  exact isIrreducible_singleton.closure

omit [ChartDimAPI k] in
lemma Whole.dense (w : Whole X (n+1)) (h : Slim s n) : Dense sᶜ := by
  obtain ⟨_,hd,hx⟩ := w
  exact hx.mono (singleton_subset_iff.mpr (h.miss hd))

lemma Whole.unique (w : Whole X n) (hx : Charted X) (hd : DimLE X n) {x y : X.Pt}
    (h : HasDim x n) (h' : HasDim y n) : x = y := by
  have := hx.t0
  obtain ⟨z,_,hz⟩ := w
  have l : z ≤ x := pt_le_iff.mpr (hz x)
  have l' : z ≤ y := pt_le_iff.mpr (hz y)
  exact (l.antisymm (top_min hd h l)).symm.trans (l'.antisymm (top_min hd h' l'))

lemma Whole.closedImm (hx : Charted X) (hy : Charted Y) (hf : ClosedImm f)
    {y : Y.Pt} (hyd : HasDim y n)
    (hr : Set.range (ptMap f) = closure ({y} : Set Y.Pt)) :
    Whole X n := by
  obtain ⟨x,rfl⟩ := hr.ge (subset_closure (Set.mem_singleton y))
  refine ⟨x, (hx.hasDim_immersion hy (ChartDimAPI.closed_immersion hf) x).mp hyd, ?_⟩
  intro z
  have h := hf.pt.isClosedMap _ (isClosed_closure (s := {x}))
  have hrz := hr.le (Set.mem_range_self z)
  obtain ⟨z',hz',e⟩ := closure_minimal
    (by simpa using mem_image_of_mem (ptMap f) (subset_closure (Set.mem_singleton x))) h hrz
  exact (hf.pt.injective e) ▸ hz'

lemma whole_red (hx : Charted X) (hd : HasDim x n) :
    Whole (X.red (closure {x})).space n :=
  .closedImm (hx.red isClosed_closure.isLocallyClosed) hx
    (hx.red_closed isClosed_closure) hd (range_red _)

end Cup
end OAI.NumberTheory.Langlands.AG
