module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.Mahler
public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTate
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LocalZariskiDensity
import OAI.NumberTheory.Transcendence.Groups.Arith.Bounded

/-!
# Zariski density of arithmetic in Q-simple adjoint noncompact type
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp
variable {G : QGrp} {Γ : Subgroup G}

lemma Hom.vle_arithmetic (f : G.Hom G) (h : Arithmetic Γ) :
    VLe Γ (Γ.comap f.hom) :=
  (VLe.map_iff _).mp
    ((h.vle_map G.rational f.regular f.rationalOn_rep).trans h.commensurable.vle')

lemma exists_hull (h : Γ ≤ G.pts ℚ) :
    ∃ S : G.QSub, S.Conn ∧ zClosure (SetLike.coe (zIdentityComponent Γ)) = S.inside := by
  let H := (zIdentityComponent Γ).map G.std
  have r : DefinedOver ℚ (SetLike.coe H) := by
    rintro σ hs _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(mem_subpoints.mp (h (zIdentityComponent_le _ hx)) σ hs).symm⟩
  let S : G.QSub :=
    { sub := zSubgroupClosure (SetLike.coe H)
      closed := zClosed_zSubgroupClosure _
      rational := by rw [coe_zSubgroupClosure]; exact r.zClosure
      le := by
        change SetLike.coe _ ⊆ _
        rw [coe_zSubgroupClosure]
        exact zClosure_minimal (by rintro _ ⟨x,-,rfl⟩; exact x.property) G.closed }
  have e : SetLike.coe S.sub = zClosure (SetLike.coe H) := coe_zSubgroupClosure _
  refine ⟨S,?_,?_⟩
  · change ZConnected (SetLike.coe S.sub)
    rw [e]
    exact ((zConnected_zIdentityComponent Γ).image regular_subtype_val).zClosure
  · change _ = Subtype.val ⁻¹' SetLike.coe S.sub
    rw [e,zInducing_subtype_val.zClosure_eq]; rfl

theorem AdjointReductive.dense (c : G.AdjointReductive) (m : G.Minimal) (k : ¬ G.CompactType)
    (h : Arithmetic Γ) : zClosure (SetLike.coe Γ) = univ := by
  obtain ⟨S,conn,e⟩ := exists_hull h.rational
  have v : VLe Γ S.inside := by
    refine VLe.trans_le (zIdentityComponent_relIndex_ne_zero Γ) ?_
    change SetLike.coe _ ⊆ _
    rw [← e]
    exact subset_zClosure
  have stable (f : G.Hom G) : S.inside ≤ S.inside.comap f.hom := by
    have z := S.closed_inside.preimage f.regular
    change SetLike.coe _ ⊆ _
    rw [← e]
    exact zClosure_minimal
      (ZClosed.zIdentityComponent_le (G := S.inside.comap f.hom) z
        ((f.vle_arithmetic h).trans (v.comap _))) z
  have n : S.Normal := by
    rw [QSub.normal_iff]
    refine ⟨fun x hx g => ?_⟩
    by_contra hg
    have z := S.closed_inside.preimage
      ((regular_id.mul (regular_const (y := x))).mul regular_id.inv)
    obtain ⟨a,r,u⟩ := (freq_rat c.conn (one_mem _) z.compl ⟨g,hg⟩).exists
    exact u (stable (inner r) hx)
  rcases ((minimal_iff G).mp m S conn n) with rfl|rfl
  · exact (k (c.compact_of_finite ((vle_bot _).mp ((h.commensurable.vle'.trans v).trans_le
      (fun x hx => Subgroup.mem_bot.mpr ((QSub.mem_bot _).mp hx)))))).elim
  · refine eq_univ_of_forall fun x =>
      zClosure_mono (show SetLike.coe _ ⊆ _ from zIdentityComponent_le Γ) ?_
    rw [e]
    exact x.property
