module

public import OAI.NumberTheory.Transcendence.Groups.Group.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.FiniteTest
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Shared.TraceConjugacy
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Local

/-!
# Finite trace frame in an algebraic group
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open OAI.NumberTheory.Transcendence Groups Matrix Filter _root_.Topology Set

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev mat (P : Subgroup (GL n ℂ)) := (Units.coeHom (Matrix n n ℂ)).comp P.subtype

theorem inner (α : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ) :
    ∃ u : GL n ℂ, ∀ x, α x = u.val * x * (u⁻¹).val := by
  obtain ⟨u,e⟩ := inner_matrix_local α.toAlgHom
  refine ⟨u⁻¹, fun x => ?_⟩
  rw [inv_inv, mul_assoc, e, ← mul_assoc, Units.inv_mul, one_mul]
  rfl

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Γ]

/-- The reference matrix representation is on G, taking values
in P. Recover representations of Γ from finite Hecke tests. -/
theorem choose_frame {P : Subgroup (GL n ℂ)} (r : G →* P) (H : Subgroup G) (i : Γ →* H)
    (closed : ZClosed (P : Set (GL n ℂ))) (center : Subgroup.center P = ⊥)
    (cont : Continuous r)
    {E : Set G} (h1 : 1 ∈ E) (hc : IsPreconnected E) (hd : E ⊆ closure (H : Set G))
    (span : Submodule.span ℂ (((mat P).comp r) '' E) = ⊤)
    (zd : (P : Set _) ⊆ zClosure ((P.subtype.comp r) '' E))
    (inj : Function.Injective i) (fg : Group.FG Γ)
    {U : Set H} (ell : ∃ x : H, U ∈ 𝓝 x ∧ x⁻¹ ∈ U) :
    ∃ S ⊆ U, S.Finite ∧
      ∀ ρ : Γ →* P, Full ρ → Test (((mat P).comp r).comp H.subtype) i (mat P) S ρ →
        ∃ u : GL n ℂ, ∀ g : Γ, (ρ g).val = u * (r (i g)).val * u⁻¹ := by
  let R := (mat P).comp r
  have nhspan := @span_nhds G _ _ _ H E n _ _ h1 hc hd R
    (Units.continuous_val.comp (continuous_subtype_val.comp cont)) span
  obtain ⟨x,xu,xi⟩ := ell
  suffices det : ∀ B ∈ 𝓝 (1 : H), ∃ S ⊆ B, S.Finite ∧
      ∀ α : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ,
        (∀ h ∈ S, α (R h) ∈ range (mat P)) → MapsTo α (range (mat P)) (range (mat P)) by
    obtain ⟨S,su,fs,hs⟩ := finite_frame (R.comp H.subtype) i (mat P) inj fg
      (fun h => ⟨_,rfl⟩)
      (by
        intro a ha
        have : a ∈ Subgroup.center P :=
          Subgroup.mem_center_iff.mpr fun b => Subtype.ext (Units.ext (ha b).symm)
        rwa [center] at this)
      (fun _ _ => nhspan) det U x xu xi
    refine ⟨S,su,fs,fun ρ full test => ?_⟩
    obtain ⟨α,-,e⟩ := hs ρ full test
    obtain ⟨u,hu⟩ := inner α
    exact ⟨u,fun g => Units.ext ((e g).symm.trans (hu _))⟩
  intro B hb
  let v := P.subtype.comp r
  let Z (b : B) := {u : GL n ℂ | u * v b.val * u⁻¹ ∈ P}
  obtain ⟨t,ht⟩ := exists_finite_iInter_zClosed (f := Z) fun b =>
    closed.preimage ((regular_id.mul regular_const).mul regular_id.inv)
  refine ⟨_, image_subset_iff.mpr (fun b _ => b.property),
    t.finite_toSet.image Subtype.val, fun α preserve => ?_⟩
  obtain ⟨u,hu⟩ := inner α
  have mem : u ∈ ⋂ b, Z b := by
    rw [← ht]
    refine mem_iInter₂.mpr fun b hb => ?_
    obtain ⟨p,e⟩ := preserve _ ⟨b,hb,rfl⟩
    have e' : u * v b.val * u⁻¹ = p.val := Units.ext (e.trans (hu _)).symm
    exact show _ ∈ P from e'.symm ▸ p.property
  let f := MulAut.conj u
  let W := f ⁻¹' (P : Set _)
  have cw : ZClosed W := closed.preimage (regular_mulAut_conj _)
  have near : ∀ᶠ g in 𝓝 (1 : H), ∀ h : H, f (v h) ∈ P → f (v (h*g : H)) ∈ P := by
    filter_upwards [hb] with g hg h hh
    rw [Subgroup.coe_mul, map_mul, map_mul]
    exact P.mul_mem hh (mem_iInter.mp mem ⟨g,hg⟩)
  have sub : E ⊆ v ⁻¹' W :=
    (propagate h1 hc hd (fun h => f (v h) ∈ P) (by simp) near).1.trans
      (closure_minimal (image_subset_iff.mpr subset_rfl)
        (cw.isClosed_euclidean.preimage (continuous_subtype_val.comp cont)))
  have wp := zd.trans (zClosure_minimal (image_subset_iff.mpr sub) cw)
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨_,wp p.property⟩,(hu _).symm⟩

variable {P : Subgroup (GL n ℂ)}

lemma dense_map_of_index (conn : ZConnected (P : Set (GL n ℂ))) (f : Γ →* GL n ℂ)
    (zd : (P : Set _) ⊆ zClosure (range f))
    (Δ : Subgroup Γ) (hΔ : Δ.FiniteIndex) :
    (P : Set (GL n ℂ)) ⊆ zClosure (Δ.map f : Set (GL n ℂ)) := by
  have incl : P ≤ zSubgroupClosure (f.range : Set (GL n ℂ)) :=
    show (P : Set (GL n ℂ)) ⊆
      (zSubgroupClosure (f.range : Set (GL n ℂ)) : Set (GL n ℂ)) by
      rw [coe_zSubgroupClosure]
      exact zd
  have index : (Δ.map f).relIndex f.range ≠ 0 := by
    rw [← Subgroup.index_comap, ← Subgroup.finiteIndex_iff]
    exact Subgroup.finiteIndex_of_le (H := Δ) fun _ h => ⟨_,h,rfl⟩
  rw [← coe_zSubgroupClosure]
  exact ((conn.le_zIdentityComponent incl).trans
    (zIdentityComponent_zSubgroupClosure_mono index)).trans (zIdentityComponent_le _)

lemma full_of_dense (conn : ZConnected (P : Set (GL n ℂ))) (center : Subgroup.center P = ⊥)
    (ρ : Γ →* P) (zd : (P : Set _) ⊆ zClosure (range (P.subtype.comp ρ))) :
    Full ρ := by
  intro Δ hΔ p comm
  suffices p ∈ Subgroup.center P by rwa [center] at this
  refine Subgroup.mem_center_iff.mpr fun g => Subtype.ext ?_
  have hc : ZClosed {x | x * p.val = p.val * x} :=
    (regular_id.mul regular_const).zClosed_eq (regular_const.mul regular_id)
  refine zClosure_minimal ?_ hc (dense_map_of_index conn _ zd Δ hΔ g.property)
  rintro _ ⟨a,ha,rfl⟩
  exact congrArg Subtype.val (comm a ha).symm

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
