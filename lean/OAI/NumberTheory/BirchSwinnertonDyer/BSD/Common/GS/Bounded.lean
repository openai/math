module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.BoundedImpl

/-!
# Bounded local points

Topological results on `G.bounded` for semiabelian varieties over local fields.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open scoped Analytic
open CategoryTheory Filter Function

namespace GS

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

variable (G : GS F) [G.IsSemiAV]

theorem isCompact_bounded : IsCompact (G.bounded : Set (G.pts F)) := by
  exact Neron.Impl.isCompact_bounded G

theorem isOpen_bounded : IsOpen (G.bounded : Set (G.pts F)) := by
  exact Neron.Impl.isOpen_bounded G

instance : CompactSpace G.bounded :=
  isCompact_iff_compactSpace.mp G.isCompact_bounded

theorem fg_quot_bounded : Module.Finite ℤ (G.pts F ⧸ G.bounded) := by
  exact Neron.Impl.fg_quot_bounded G

theorem free_quot_bounded : Module.Free ℤ (G.pts F ⧸ G.bounded) := by
  exact Neron.Impl.free_quot_bounded G

attribute [instance] fg_quot_bounded free_quot_bounded

theorem mem_bounded_of_nsmul_mem (n : ℕ) (hn : n ≠ 0) (x : G.pts F)
    (hx : n • x ∈ G.bounded) : x ∈ G.bounded := by
  let q := QuotientAddGroup.mk' G.bounded
  have : q (n • x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hx
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ] at this
  exact (QuotientAddGroup.eq_zero_iff _).mp ((smul_eq_zero.mp this).resolve_left (by exact_mod_cast hn))

section Change

variable {L : Type} [NontriviallyNormedField L] [LocalFld L]

theorem mem_bounded_baseChange (f : F →+* L) (hf : Continuous f) (x : G.pts F) :
    G.map (g := f) f rfl x ∈ (G.bc f).bounded ↔ x ∈ G.bounded := by
  exact Neron.Impl.mem_bounded_baseChange G f hf x

end Change

section Exact

-- Fresh variables for clarity.
variable {X Y Z : GS F} [X.IsSemiAV] [Y.IsSemiAV]
  {i : X ⟶ Y} {j : Y ⟶ Z}

theorem SmoothExact.mem_bounded_iff [Z.IsSemiAV] (h : SmoothExact i j)
    (x : X.pts F) :
    i.app _ x ∈ Y.bounded ↔ x ∈ X.bounded := by
  exact Neron.Impl.mem_bounded_iff h x

theorem SmoothExact.bounded_exact [Z.IsSemiAV] (h : SmoothExact i j) :
    Exact i.bounded j.bounded := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (h.exact _ y.val).mp (congrArg Subtype.val hy)
    exact ⟨⟨x,(h.mem_bounded_iff _).mp (hx.symm ▸ y.2)⟩,Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext ((h.exact _).apply_apply_eq_zero x.val)

omit [X.IsSemiAV] [Y.IsSemiAV] in
-- uniform hypotheses on the sequence
theorem SmoothExact.finite_coker_bounded [X.IsSemiAV] [Y.IsSemiAV]
    {i : X ⟶ Y} {j : Y ⟶ Z} [Z.IsSemiAV] (h : SmoothExact i j) :
    Finite (Z.bounded ⧸ j.bounded.range) := by
  exact Neron.Impl.finite_coker_bounded h

theorem bounded_eq_top_of_isAV (W : GS F) [W.IsAV] : W.bounded = ⊤ := by
  exact Neron.Impl.bounded_eq_top_of_isAV W

theorem SmoothExact.exists_nsmul_sub_mem_bounded [Z.IsAV] (h : SmoothExact i j) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : Y.pts F, ∃ x : X.pts F, n • y - i.app _ x ∈ Y.bounded := by
  have := h.finite_coker_bounded
  let n := Nat.card (Z.bounded ⧸ j.bounded.range)
  refine ⟨n,Nat.card_pos.ne',fun y => ?_⟩
  let z : Z.bounded := ⟨j.app _ y, by rw [bounded_eq_top_of_isAV]; trivial⟩
  have : n • z ∈ j.bounded.range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change (QuotientAddGroup.mk' _) _ = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨b,hb⟩ := this
  have hb' : j.app _ b.val = n • j.app _ y := congrArg Subtype.val hb
  obtain ⟨x,hx⟩ := (h.exact _ (n • y - b.val)).mp (by
    rw [map_sub, map_nsmul, hb', sub_self])
  exact ⟨x,by rw [hx,sub_sub_cancel]; exact b.2⟩

end Exact

theorem Gm.mem_bounded_iff (x : (Gm F).pts F) :
    x ∈ (Gm F).bounded ↔ ‖(Additive.toMul x : Fˣ).val‖ = 1 := by
  exact Neron.Impl.mem_bounded_Gm x

theorem splitTorus_mem_bounded_iff {ι : Type} [Finite ι]
    (x : (splitTorus F ι).pts F) :
    x ∈ (splitTorus F ι).bounded ↔ ∀ i, ‖(Additive.toMul (x i) : Fˣ).val‖ = 1 := by
  exact Neron.Impl.mem_bounded_splitTorus x

section Global

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem eventually_mem_bounded (X : GS K) [X.FiniteType] (x : X.pts K) :
    ∀ᶠ v : FPlace K in cofinite,
      X.extend K v.Completion x ∈ (X.bc (algebraMap K v.Completion)).bounded := by
  exact Neron.Impl.eventually_mem_bounded X x

end Global

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
