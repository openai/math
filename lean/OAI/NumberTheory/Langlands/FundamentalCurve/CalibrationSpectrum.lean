module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Compare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace

variable {G H : Ground}

namespace Ground
variable (G) [G.Places] [G.OrbitRules]

/-- Compact orbit of a rational place. -/
def cell (v : Option Nat.Primes) : Compacts G.Pt := ⟨G.place ⁻¹' {v}, OrbitRules.compact v⟩

theorem mem_cell (x v) : x ∈ G.cell v ↔ G.place x = v := .rfl
theorem cell_open (v) : IsOpen (G.cell v : Set G.Pt) := OrbitRules.open_fiber v
theorem cell_nonempty (v) : (G.cell v : Set G.Pt).Nonempty :=
  OrbitRules.surjective v

theorem stamp_smul (z : G.Z) (x : G.Pt) : G.place (z • x) = G.place x :=
  Eq.symm ((OrbitRules.place_eq ..).mpr ⟨z,rfl⟩)

end Ground

variable {k l : Type} [CommRing k] [CommRing l]
variable {D : Display k} {E : Display l}
variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}

/-- Minimal nonempty invariant closed locus (written in complementary opens). -/
structure MinimalInvariant (T : G.Z → DisplayMap D D) (U : D.Patch) : Prop where
  ne_top : U ≠ ⊤
  invariant (z) : U.restrict (T z) = U
  maximal {V : D.Patch} : V ≠ ⊤ → (∀ z, V.restrict (T z) = V) → U ≤ V → V = U


theorem MinimalInvariant.map {U} (h : MinimalInvariant T U) (w : UnaryWitness T S) :
    MinimalInvariant S (w.patch U) where
  ne_top := by simpa using h.ne_top
  invariant z := by
    obtain ⟨z,rfl⟩ := w.motion.surjective z
    rw [← w.turn_patch, h.invariant]
  maximal {V} := by
    obtain ⟨V,rfl⟩ := w.patch.surjective V
    intro nt i le
    congr 1
    apply h.maximal
    · rintro rfl
      exact nt (map_top _)
    · intro z
      apply w.patch.injective
      rw [w.turn_patch, i]
    · exact w.patch.le_iff_le.mp le

variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]

namespace Marks.Spectrum

variable (h : M.Spectrum T) {s t : Compacts G.Pt}
include h

theorem patch_injective : Function.Injective M.patch :=
  fun _ _ e => le_antisymm (h.patches.mp e.ge) (h.patches.mp e.le)

theorem le_point {x} : M.patch s ≤ M.patch {x} ↔ x ∈ s :=
  h.patches.trans Set.singleton_subset_iff

theorem point_inj {x y} (e : M.patch {x} = M.patch {y}) : x = y :=
  h.le_point.mp e.ge

theorem le_patch {U : D.Patch} :
    U ≤ M.patch s ↔ ∀ x ∈ s, U ≤ M.patch {x} :=
  ⟨fun i _ hx => i.trans (h.le_point.mpr hx),
   fun f X _ hq => (h.union ..).mpr (fun x hx => f x hx X hq)⟩

theorem proper {s} : M.patch s ≠ ⊤ ↔ (s : Set G.Pt).Nonempty := by
  rw [Ne, ← h.patch_bot, h.patch_injective.eq_iff]
  rw [← SetLike.coe_set_eq, Compacts.coe_bot]
  exact Set.nonempty_iff_ne_empty.symm


theorem patch_turn (z : G.Z) (e : ∀ x, z • x ∈ s ↔ x ∈ t) :
    (M.patch s).restrict (T z) = M.patch t := by
  have i : (Pattern.baseOn s).turn z = .baseOn t := by
    apply Pattern.ext' (Set.ext e)
    intro x
    exact mul_zero _
  unfold Marks.patch m
  rw [← Eqn.patch_restrict, h.turn, i]

theorem patch_turn_singleton (x) (z : G.Z) :
    (M.patch {x}).restrict (T z⁻¹) = M.patch {z • x} :=
  h.patch_turn _ (fun _ => inv_smul_eq_iff)



theorem point_coatom (x) : IsCoatom (M.patch {x}) := by
  refine ⟨h.proper.mpr ⟨x,rfl⟩, ?_⟩
  intro U lt
  obtain ⟨s,rfl⟩ := h.upper lt.le
  by_contra bad
  obtain ⟨y,hy⟩ := h.proper.mp bad
  have xy : y = x := (h.patches.mp lt.le) hy
  subst y
  exact lt.not_ge (h.le_point.mpr hy)

theorem coatom_point {U : D.Patch} (c : IsCoatom U) (le : M.patch s ≤ U) :
    ∃ x ∈ s, U = M.patch {x} := by
  obtain ⟨t,rfl⟩ := h.upper le
  obtain ⟨x,hx⟩ := h.proper.mp c.1
  refine ⟨x,h.patches.mp le hx, ?_⟩
  by_contra bad
  exact (h.point_coatom x).1 (c.2 _ ((h.le_point.mpr hx).lt_of_ne bad))

variable [G.Places] [G.OrbitRules]

theorem le_cell {U : D.Patch} (nt : U ≠ ⊤) (i : ∀ z, U.restrict (T z) = U) :
    ∃ v, U ≤ M.patch (G.cell v) := by
  obtain ⟨x,hx⟩ := h.invariant nt i
  refine ⟨G.place x,h.le_patch.mpr ?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := (Ground.OrbitRules.place_eq x y).mp (Eq.symm hy)
  rw [← i z⁻¹, ← h.patch_turn_singleton]
  exact Patch.restrict_mono hx _


theorem minimal_cell (v) : MinimalInvariant T (M.patch (G.cell v)) where
  ne_top := h.proper.mpr (G.cell_nonempty v)
  invariant z := h.patch_turn z fun x => by
    rw [G.mem_cell, G.mem_cell, G.stamp_smul]
  maximal nt i le := by
    obtain ⟨w, hw⟩ := h.le_cell nt i
    obtain ⟨x, hx⟩ := G.cell_nonempty w
    have vx : G.place x = v := (h.patches.mp (le.trans hw)) hx
    have : v = w := vx.symm.trans hx
    rw [← this] at hw
    exact hw.antisymm le

theorem minimal_iff {U : D.Patch} :
    MinimalInvariant T U ↔ ∃ v, U = M.patch (G.cell v) := by
  constructor
  · intro i
    obtain ⟨v,le⟩ := h.le_cell i.ne_top i.invariant
    have m := h.minimal_cell v
    exact ⟨v,(i.maximal m.ne_top m.invariant le).symm⟩
  · rintro ⟨v,rfl⟩
    exact h.minimal_cell v

end Marks.Spectrum

namespace UnaryWitness

variable [G.Places] [H.Places] [G.OrbitRules] [H.OrbitRules]
variable (w : UnaryWitness T S) (m : M.Spectrum T) (n : N.Spectrum S)
include m n

theorem map_point (x) : ∃ y, w.patch (M.patch {x}) = N.patch {y} := by
  obtain ⟨v,e⟩ := n.minimal_iff.mp ((m.minimal_cell (G.place x)).map w)
  obtain ⟨y,_,i⟩ := n.coatom_point
    ((w.patch.isCoatom_iff _).mpr (m.point_coatom x))
    (e.ge.trans (w.patch.monotone (m.le_point.mpr rfl)))
  exact ⟨_,i⟩


theorem continuous_map {f : G.Pt → H.Pt} (hf : ∀ x, w.patch (M.patch {x}) = N.patch {f x}) :
    Continuous f := by
  let : T2Space G.Pt := Ground.OrbitRules.t2
  refine continuous_def.mpr fun U o => isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  let v := G.place x
  obtain ⟨u,e⟩ := n.minimal_iff.mp ((m.minimal_cell v).map w)
  have ev (z : G.Pt) : f z ∈ H.cell u ↔ z ∈ G.cell v := by
    rw [← n.le_point, ← e, ← hf, w.patch.le_iff_le, m.le_point]
  let s : Compacts H.Pt :=
    ⟨(H.cell u : Set H.Pt) \ U, (H.cell u).isCompact.diff o⟩
  obtain ⟨V,e'⟩ := w.patch.surjective (N.patch s)
  obtain ⟨t,rfl⟩ := m.upper (show M.patch (G.cell v) ≤ V by
    rw [← w.patch.le_iff_le, e, e', n.patches]
    exact Set.sdiff_subset)
  have et (z : G.Pt) : f z ∈ s ↔ z ∈ t := by
    rw [← n.le_point, ← e', ← hf, w.patch.le_iff_le, m.le_point]
  refine ⟨_,?_,(G.cell_open v).sdiff t.isCompact.isClosed, rfl, ?_⟩
  · intro z hz
    by_contra bad
    exact hz.2 ((et z).mp ⟨(ev z).mpr hz.1, bad⟩)
  · exact fun i => ((et x).mpr i).2 hx


/-- The motion-equivariant homeomorphism of compact-place points, preserving
the closed locus of each point. -/
theorem match_points :
    ∃ e : G.Pt ≃ₜ H.Pt, ∀ x, w.patch (M.patch {x}) = N.patch {e x} := by
  choose f hf using w.map_point m n
  choose g hg using w.symm.map_point n m
  change ∀ y, w.patch.symm (N.patch {y}) = M.patch {g y} at hg
  let e : G.Pt ≃ₜ H.Pt :=
    { toFun := f
      invFun := g
      left_inv x := m.point_inj <| by rw [← hg, ← hf, w.patch.symm_apply_apply]
      right_inv y := n.point_inj <| by rw [← hf, ← hg, w.patch.apply_symm_apply]
      continuous_toFun := w.continuous_map m n hf
      continuous_invFun := w.symm.continuous_map n m hg }
  exact ⟨e,hf⟩

end UnaryWitness

/-- Unary witness lined up on points. -/
structure Lined (w : UnaryWitness T S) (M : Marks G.Pt D) (N : Marks H.Pt E)
    (e : G.Pt ≃ₜ H.Pt) : Prop where
  m : M.Unary T
  n : N.Unary S
  point (x) : w.patch (M.patch {x}) = N.patch {e x}

namespace Lined

variable {w : UnaryWitness T S} {e : G.Pt ≃ₜ H.Pt}
variable (h : Lined w M N e)
include h

theorem symm : Lined w.symm N M e.symm where
  m := h.n
  n := h.m
  point y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    change w.patch.symm _ = _
    rw [← h.point, w.patch.symm_apply_apply, e.symm_apply_apply]


theorem smul (z : G.Z) (x : G.Pt) : e (z • x) = w.motion z • e x := by
  apply h.n.spectrum.point_inj
  rw [← h.point, ← h.m.spectrum.patch_turn_singleton, w.turn_patch, h.point,
      map_inv, h.n.spectrum.patch_turn_singleton]

theorem patch {s t} (st : ∀ x, e x ∈ t ↔ x ∈ s) :
    w.patch (M.patch s) = N.patch t := by
  suffices ∀ U, U ≤ w.patch (M.patch s) ↔ U ≤ N.patch t from
    le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl)
  intro U
  obtain ⟨U,rfl⟩ := w.patch.surjective U
  rw [w.patch.le_iff_le, h.m.spectrum.le_patch, h.n.spectrum.le_patch,
      e.surjective.forall]
  simp only [st, ← h.point, w.patch.le_iff_le]

theorem m_map {s t} (st : ∀ x, e x ∈ t ↔ x ∈ s) :
    w.eqn (M.m s) = N.m t := by
  suffices ∀ I, I ≤ w.eqn (M.m s) ↔ I ≤ N.m t from
    le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl)
  intro I
  obtain ⟨I,rfl⟩ := w.eqn.surjective I
  rw [w.eqn.le_iff_le, h.m.le_m_iff, h.n.le_m_iff, ← w.patch_eqn,
    ← h.patch st, w.patch.le_iff_le]

end Lined
end OAI.NumberTheory.Langlands.FundamentalCurve
