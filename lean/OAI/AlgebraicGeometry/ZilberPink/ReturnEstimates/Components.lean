module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Propagate
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import OAI.AlgebraicGeometry.ZilberPink.AG.QPt

/-!
# The components of a root chart

Connected components are irreducible components.
The hull (closure of a component) is a Zariski closed irreducible
set defined over algebraic numbers, indeed a component of the raw
equations. It's already the Zariski closure of the germ; the germ of
the hull is just that of the base.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter Set AG MvPolynomial

namespace Root

variable {ι : Type} [Fintype ι] (r : Root ι)
variable {x y : ι → ℂ} {s : Set (ι → ℂ)}

/-- The zero locus of raw equations. -/
def zeros : Set (ι → ℂ) := {x | ∀ i, aeval x (r.raw i) = 0}

/-- Denominator open. -/
def principal : Set (ι → ℂ) := {x | aeval x r.denom ≠ 0}

theorem base_eq : r.base = r.zeros ∩ r.principal := ext fun _ => r.mem_base

theorem base_zeros : r.base ⊆ r.zeros := r.base_eq ▸ inter_subset_left

theorem base_principal : r.base ⊆ r.principal := r.base_eq ▸ inter_subset_right

theorem zc_zeros : ZC r.zeros := by
  rw [zeros, ofPred_forall]
  exact zc_iInter fun i =>
    zc_singleton.preimage (Morph.aeval Morph.id.apply (r.raw i))

theorem defined_zeros : Defined r.zeros := by
  rw [zeros, ofPred_forall]
  have d := defined_singleton.mpr (show QPt (0 : ℂ) by intro; simp)
  exact defined_iInter fun i =>
    d.preimage (QMorph.aeval_int QMorph.id.apply (r.raw i))

theorem zo_principal : ZO r.principal :=
  (Morph.aeval Morph.id.apply r.denom).zo_nz

theorem zlc_base : ZLC r.base :=
  r.base_eq ▸ r.zc_zeros.zlc.inter r.zo_principal.zlc

theorem base_germ_of_zeros (hx : x ∈ r.base) :
    r.base ∈ 𝓝[r.zeros] x := by
  rw [r.base_eq]
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds
      (r.zo_principal.isOpen.mem_nhds (r.base_principal hx)))

/-- Propagate germ containment in an affine closed variety. -/
theorem propagate_maps {κ : Type} [Fintype κ] {b : (ι → ℂ) → κ → ℂ}
    (hs : s ⊆ r.base) (hc : IsPreconnected s)
    (han : ∀ z ∈ s, ∀ {g}, r.Stem z g → AnalyticAt ℂ (b ∘ g) (r.param z))
    {Z : Set (κ → ℂ)} (hz : ZC Z)
    (hx : x ∈ s) (h : ∀ᶠ y in 𝓝[r.base] x, b y ∈ Z) :
    MapsTo b s Z := by
  intro y hy
  by_contra hn
  obtain ⟨p, ne, zero⟩ := Imm.id.sep_poly hz hn
  have ev : (fun w => aeval (b w) p) =ᶠ[𝓝[r.base] y] 0 :=
    r.propagate_zero hs hc
      (fun z hz _ hg => (analytic_poly p _).comp (han z hz hg))
      hx (h.mono fun _ hw => zero _ hw) hy
  exact ne (ev.self_of_nhdsWithin (hs hy))

theorem mem_hull (hx : x ∈ r.base) : x ∈ r.hull x :=
  subset_closure (mem_connectedComponentIn hx)

theorem hull_minimal (hx : x ∈ r.base) (hc : ZC s) (hs : s ∈ 𝓝[r.base] x) :
    r.hull x ⊆ s :=
  closure_minimal
    (r.propagate_maps (b := id) (connectedComponentIn_subset ..)
      isPreconnected_connectedComponentIn (fun _ _ _ h => h.analytic) hc
      (mem_connectedComponentIn hx) hs)
    hc.isClosed

theorem hull_eq_of_mem (hy : y ∈ connectedComponentIn r.base x) :
    r.hull y = r.hull x :=
  congrArg closure (connectedComponentIn_eq hy).symm

theorem component_eq (h : Comp r.base s) (hx : x ∈ s) :
    connectedComponentIn r.base x = s := by
  have conn := h.zi.connected_of_zlc (h.zlc r.zlc_base)
  have sub := conn.isPreconnected.subset_connectedComponentIn hx h.subset
  obtain ⟨u, hu, ⟨y,hy,hyu⟩, hu'⟩ := h.exists_open
  have hz : r.hull x ⊆ zcl s := by
    rw [← r.hull_eq_of_mem (sub hy)]
    refine r.hull_minimal (h.subset hy) zc_zcl ?_
    exact mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (hu.isOpen.mem_nhds hyu)))
      (hu'.trans subset_zcl)
  refine Subset.antisymm ?_ sub
  rw [← h.inter_zcl]
  exact subset_inter (connectedComponentIn_subset ..) (subset_closure.trans hz)

theorem comp_component (hx : x ∈ r.base) : Comp r.base (connectedComponentIn r.base x) := by
  obtain ⟨s,h,hx⟩ := exists_mem_comp hx
  rwa [r.component_eq h hx]

theorem hull_eq_zcl_component (hx : x ∈ r.base) :
    r.hull x = zcl (connectedComponentIn r.base x) :=
  ((r.comp_component hx).zk r.zlc_base.zk).closure_eq

theorem base_inter_hull (hx : x ∈ r.base) :
    r.base ∩ r.hull x = connectedComponentIn r.base x := by
  rw [r.hull_eq_zcl_component hx, (r.comp_component hx).inter_zcl]

theorem comp_zeros (hx : x ∈ r.base) : Comp r.zeros (r.hull x) := by
  have h := r.comp_component hx
  conv at h => lhs; rw [r.base_eq]
  obtain ⟨hn,s,hs,he⟩ := (comp_inter_iff r.zo_principal).mp h
  rw [he] at hn
  rw [r.hull_eq_zcl_component hx, he, hs.zi.zcl_inter r.zo_principal hn,
    (hs.zc r.zc_zeros).zcl_eq]
  exact hs

theorem hull_zeros (hx : x ∈ r.base) : r.hull x ⊆ r.zeros :=
  (r.comp_zeros hx).subset

theorem zc_hull (hx : x ∈ r.base) : ZC (r.hull x) :=
  (r.comp_zeros hx).zc r.zc_zeros

theorem zi_hull (hx : x ∈ r.base) : ZI (r.hull x) :=
  (r.comp_zeros hx).zi

theorem defined_hull (hx : x ∈ r.base) : Defined (r.hull x) :=
  (r.comp_zeros hx).defined r.defined_zeros

theorem zcl_eq (hx : x ∈ r.base) (hs : s ∈ 𝓝[r.base] x) (hsub : s ⊆ r.hull x) :
    zcl s = r.hull x :=
  (zcl_minimal hsub (r.zc_hull hx)).antisymm (r.hull_minimal hx zc_zcl
    (mem_of_superset hs subset_zcl))

theorem hull_germ (hx : x ∈ r.base) : r.hull x ∈ 𝓝[r.base] x :=
  mem_of_superset (r.component_germ hx) subset_closure

theorem hull_germ_of_zeros (hx : x ∈ r.base) : r.hull x ∈ 𝓝[r.zeros] x :=
  nhdsWithin_le_of_mem (r.base_germ_of_zeros hx) (r.hull_germ hx)

theorem nhdsWithin_hull (hx : x ∈ r.base) :
    𝓝[r.hull x] x = 𝓝[r.base] x :=
  le_antisymm ((nhdsWithin_mono _ (r.hull_zeros hx)).trans
    (nhdsWithin_le_of_mem (r.base_germ_of_zeros hx)))
    (nhdsWithin_le_of_mem (r.hull_germ hx))

/-- Finding a new center near any point on the hull. -/
theorem Represents.frequently {r : Root ι} {Z} (h : r.Represents Z) (hx : x ∈ Z) :
    ∃ᶠ y in 𝓝 x, y ∈ r.base ∧ r.hull y = Z := by
  obtain ⟨_,_,rfl⟩ := h
  exact (mem_closure_iff_frequently.mp hx).mono fun _ hy =>
    ⟨connectedComponentIn_subset _ _ hy, r.hull_eq_of_mem hy⟩

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
