module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.RoomForm
import OAI.NumberTheory.Langlands.BlochKato.GCC.LieWindow
import OAI.NumberTheory.Langlands.LieCompact
import all OAI.NumberTheory.Langlands.LAG.CompactClosure
import all OAI.NumberTheory.Langlands.LAG.Polar
import OAI.NumberTheory.Langlands.LAG.PolarForm
import OAI.NumberTheory.Langlands.LAG.Test.Detector
import OAI.NumberTheory.Langlands.LAG.Char
import OAI.NumberTheory.Langlands.Balance.Stability

/-! # Complexify the identity component -/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LAG
open _root_.Matrix Module Set

variable {n : Type} [Fintype n] [DecidableEq n]
  {A : Type} [Group A] [Coord ℂ A] [RegularGroup ℂ A] [Affine ℂ A]
  [TopologicalSpace A] [CompatibleTopology ℂ A]

private lemma polarConnected
    (f : A →* (Matrix n n ℂ)ˣ) (hf : CoordEmbedding ℂ f)
    (hs : ∀ g : A, star (f g) ∈ range f)
    {H : Subgroup A} (h : CompactForm H) (c : IsPreconnected (H : Set A)) :
    ConnectedSpace A := by
  let := CompatibleTopology.isTopologicalGroup ℂ A
  suffices connectedComponent (1 : A) = univ by
    rw [connectedSpace_iff_univ, ← this]
    exact isConnected_connectedComponent
  rw [eq_univ_iff_forall]
  intro g
  obtain ⟨d,u,e⟩ := spectral (f g)
  let b (t : ℂ) := place u (arc d t)
  have mem (t) : b t ∈ range f := by
    apply zClosure_minimal _ hf.zClosed_range (place_zClosure _ (arc_zClosure ..))
    rw [← e]
    rintro _ ⟨i,rfl⟩
    exact f.range.pow_mem (f.range.mul_mem (hs _) ⟨_,rfl⟩) _
  choose a ea using mem
  have ca : Continuous a := by
    rw [hf.isEmbedding.continuous_iff]
    rw [show f ∘ a = b from funext ea]
    refine (place_regular u).continuous.comp (continuous_pi fun i => ?_)
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · change Continuous (fun t : ℂ => Complex.exp (d i * t))
      fun_prop
    · change Continuous (fun t : ℂ => (Complex.exp (d i * t))⁻¹)
      apply Continuous.inv₀ (by fun_prop) fun _ => Complex.exp_ne_zero _
  have a0 : a 0 = 1 := hf.isEmbedding.injective (by simp [ea,b,arc_zero])
  let p (t : ℂ) := g * (a t)⁻¹
  have k : p (1/2) ∈ unitaryPart f := by
    have sq : star (f (a (1/2))) * f (a (1/2)) = place u (arc d 1) := by
      rw [ea,place_star,arc_star,← map_mul,arc_mul]
      norm_num [map_ofNat]
    change star (f (g * _)) * f (g * _) = 1
    rw [map_mul, map_inv, star_mul, star_inv, mul_assoc, ← mul_assoc (star (f g)), e, ← sq]
    group
  obtain ⟨x,hx⟩ := h.conjugates (hf.compactForm hs).isCompact
  have tail : p (1/2) ∈ connectedComponent 1 :=
    (c.image (fun y => x⁻¹*y*x) (by fun_prop)).subset_connectedComponent
      ⟨1,H.one_mem,by group⟩ ⟨_,hx _ k,by group⟩
  rw [← connectedComponent_eq_iff_mem.mpr tail]
  exact (isPreconnected_range (f := p) (by unfold p; fun_prop)).subset_connectedComponent
    ⟨_,rfl⟩ ⟨0,by simp [p,a0]⟩

-- As in LAG.CompactClosure, use Balance stability with one detector.
private lemma stableConnected
    (red : HasSemisimpleEmbedding ℂ A)
    {H : Subgroup A} (h : CompactForm H) (c : IsPreconnected (H : Set A)) :
    ConnectedSpace A := by
  obtain ⟨V,s,emb⟩ := red
  let b := finBasis ℂ V
  let f := (basisUnits b).toMonoidHom.comp V.ρ.asGroupHom
  have i : V.Iso (Balance.rep f) := V.iso_ofMatrix b
  have e : CoordEmbedding ℂ f := (basis_embed b).comp emb
  obtain ⟨X,t⟩ := Test.detector e.zClosed_range
  obtain ⟨p,hp⟩ : ∃ p, X.Stable (fun a => p * f a * p⁻¹) :=
    Balance.exists_stable f (i.semisimple.mp s) (MonoidHom.toHomUnits X.r)
      (fun x => Units.ext (X.star_eq x))
  let m := (MulAut.conj p).toMonoidHom
  have ce : CoordEmbedding ℂ (fun x => p * x * p⁻¹) :=
    .of_leftInverse (r := fun x => p⁻¹ * x * p)
      (by fun_prop) (by fun_prop) (fun x => by group)
  refine polarConnected (m.comp f) (ce.comp e) (fun g => ?_) h c
  obtain ⟨g',hg⟩ := t _ (hp.fits g)
  refine ⟨g', ?_⟩
  change p * f g' * p⁻¹ = star (p * f g * p⁻¹)
  rw [hg]
  group

end OAI.NumberTheory.Langlands.LAG

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Window

open scoped RoomTopology
open LAG Set _root_.Subgroup

variable {p : ℕ} [Fact p.Prime] [PeriodRings]
    {ι : QpBar p ≃+* ℂ} {w : Window ι} {H : Subgroup w.Room}

attribute [local instance] LAG.compactAPI

private lemma liftConn {G : Subgroup w.Room} (l : H ≤ G)
    (c : IsPreconnected (H : Set w.Room)) :
    IsPreconnected (H.subgroupOf G : Set G) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  change IsPreconnected ((H.subgroupOf G).map G.subtype : Set w.Room)
  rwa [subgroupOf_map_subtype,inf_eq_left.mpr l]

private lemma cx_conn (h : IsCompact (H : Set w.Room)) (c : IsPreconnected (H : Set w.Room)) :
    IsPreconnected (cx H : Set w.Room) := by
  have := (cx_closed H).affine
  exact (isConnected_iff_connectedSpace.mpr
    (stableConnected (A := cx H) (cx_reductive h) (cx_form h) (liftConn (le_cx H) c))).isPreconnected

/-- Identity component (Euclidean **and** algebraic) of the complexification of H. -/
public theorem cx_component (h : IsCompact (H : Set w.Room)) :
    let J := (connectedComponentOfOne H).map H.subtype
    let A := (cx J).subgroupOf (cx H)
    cx J ≤ cx H ∧ H ⊓ cx J = J ∧
    A = connectedComponentOfOne (cx H) ∧
    ZClosed ℂ (A : Set (cx H)) ∧ ZClosed ℂ (A : Set (cx H))ᶜ := by
  intro J A
  let F := connectedComponentOfOne H
  have : CompactSpace H := isCompact_iff_compactSpace.mp h
  have j : IsCompact (J : Set w.Room) :=
    isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have le : cx J ≤ cx H := zClosure_mono (map_subtype_le F)
  have x : J ≤ H ⊓ cx J := le_inf (map_subtype_le F) (le_cx _)
  have cross : H ⊓ cx J = J :=
    x.antisymm' (saturated x j (h.inter_right (cx_closed J).isClosed) inf_le_right)

  -- A is Zariski clopen by finite translated cover.
  have z : ZClosed ℂ (A : Set (cx H)) := (cx_closed J).preimage regular_subtype_val
  have z' : ZClosed ℂ (A : Set (cx H))ᶜ := by
    have := w.isLie
    have := IsLie.isCompactLie H
    have := IsMatrixLie.locallyPathConnectedSpace H
    have : F.FiniteIndex :=
      OpenSubgroup.finiteIndex (K := H) ⟨F,isClopen_connectedComponent.isOpen⟩
    let rep (q : H ⧸ F) : w.Room := q.out
    let cell q := {y | (rep q)⁻¹ * y ∈ cx J}
    have c q : ZClosed ℂ (cell q) := (cx_closed J).preimage (regular_const.mul regular_id)
    have cover : (cx H : Set w.Room) ⊆ ⋃ q, cell q := by
      apply zClosure_minimal _ (zClosed_iUnion c)
      intro y hy
      let q : H ⧸ F := QuotientGroup.mk (⟨y,hy⟩ : H)
      exact mem_iUnion.mpr ⟨q, le_cx J
        ⟨_, QuotientGroup.eq.mp (QuotientGroup.out_eq' q),rfl⟩⟩
    let I := {q // rep q ∉ cx J}
    have eq : (A : Set (cx H))ᶜ = ⋃ i : I, Subtype.val ⁻¹' cell i.val := by
      ext y
      rw [mem_iUnion]
      change y.val ∉ cx J ↔ ∃ i : I, (rep i.val)⁻¹ * y.val ∈ cx J
      constructor
      · intro h
        obtain ⟨q,e⟩ := mem_iUnion.mp (cover y.property)
        exact ⟨⟨q, fun f => h ((cx J).mul_mem_cancel_left ((cx J).inv_mem f) |>.mp e)⟩,e⟩
      · rintro ⟨i,e⟩ hy
        exact i.prop (((cx J).inv_mem_iff).mp (((cx J).mul_mem_cancel_right hy).mp e))
    rw [eq]
    exact zClosed_iUnion fun i => (c _).preimage regular_subtype_val
  have conn := liftConn le (cx_conn j
    (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn))
  have u : IsClopen (A : Set (cx H)) :=
    ⟨z.isClosed,isClosed_compl_iff.mp z'.isClosed⟩
  exact ⟨le,cross,le_antisymm
    (conn.subset_connectedComponent A.one_mem) (u.connectedComponent_subset A.one_mem), z,z'⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Window
