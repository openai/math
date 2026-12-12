module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PolarRich
public import OAI.AlgebraicGeometry.ZilberPink.Pink.LieSubquotientFull

/-!
# Stabilizer bounded modulo center on charter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped RealApproximation Matrix.Norms.Operator Pointwise

lemma QGrp.compact_subgroup_of_stdOp {G : QGrp} (P : Subgroup G)
    (h : ∀ v, ∃ K, IsCompact K ∧ ∀ g ∈ P, stdOp g v ∈ K) :
    ∃ K : Set G, IsCompact K ∧ SetLike.coe P ⊆ K := by
  choose k hk hd using fun j => h (Pi.single j 1)
  let f (v : G.n → G.n → ℂ) : G.Mat := of fun i j => v j i
  have c : Continuous f := continuous_matrix fun i j => continuous_apply_apply j i
  have b := (isCompact_univ_pi hk).image c
  have r (g : G) (hg : g ∈ P) : G.mat g ∈ f '' univ.pi k :=
    ⟨(G.mat g).col,fun j _ => by simpa only [stdOp_eq,mulVec_single_one] using hd j g hg,rfl⟩
  exact ⟨_, (Units.isClosedEmbedding_embedProduct.comp G.closedEmbedding_std).isCompact_preimage
    (b.prod (b.image MulOpposite.continuous_op)),
    fun g hg => ⟨r _ hg,_,r _ (P.inv_mem hg),rfl⟩⟩

namespace Hodge
variable {G : QGrp} {U : G.QSub} {h : Hodge G}

structure Guard (h : Hodge G) (U : G.QSub) (g : G) : Prop where
  plus : g ∈ U.plus
  law : g ∈ G.charter.inside
  comm (t) : Commute g (h t)

def ward (h : Hodge G) (U : G.QSub) : Subgroup G where
  carrier := {g | h.Guard U g}
  one_mem' := ⟨one_mem _,one_mem _,fun _ => Commute.one_left _⟩
  mul_mem' := by
    rintro a b ⟨pa,la,ca⟩ ⟨pb,lb,cb⟩
    exact ⟨mul_mem pa pb,mul_mem la lb,fun _ => (ca _).mul_left (cb _)⟩
  inv_mem' := by
    rintro a ⟨p,l,c⟩
    exact ⟨inv_mem p,inv_mem l,fun _ => (c _).inv_left⟩

namespace HodgeLaws
variable (m : h.HodgeLaws U)
include m

private lemma band {T S : G.QSub} {j} (l : Layer U T S j) {X : G.lie}
    (hx : X ∈ h.adj.band j) :
    ∃ K, IsCompact K ∧ ∀ g, h.Guard U g → G.ad g X ∈ K := by
  obtain ⟨p⟩ := l.plate m.varnish.drop
  have s := l.slab m.varnish
  let e : h.adj.band j ≃ₗ[ℂ] p.V :=
    LinearEquiv.ofBijective (p.π.comp (h.adj.band j).subtype) ⟨
      fun x y a => Subtype.ext (s.restrict_inj p x.property y.property a),fun v =>
        let ⟨x,hx,eq⟩ := s.restrict_surj p v; ⟨⟨x,hx⟩,eq⟩⟩
  let f (a : GL p.n ℂ) : G.lie := (e.symm (a.val *ᵥ p.π X)).val
  have c : Continuous f := continuous_subtype_val.comp (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
    (Units.continuous_val.matrix_mulVec continuous_const))
  obtain ⟨B,b,t⟩ := m.polar l p
  refine ⟨_, (PositiveForms.compact b.felt.pos).image c, fun g hg => ⟨(p.rep g).val, ?_, ?_⟩⟩
  · have ker := m.varnish.drop.le.trans (s.kernel p m.varnish)
    have z := Polar.unitary (B := B) (y := p.rep g) (h := h.map p.rep) (QGrp.Hom.real_of_plus ker hg.plus)
      (t _ hg.law) ((hg.comm iDel).map p.rep.hom)
    exact z
  · have hy : G.ad g X ∈ h.adj.band j := by
      refine (h.adj.mem_band ..).mpr fun z => ?_
      have a := (h.adj.mem_band ..).mp hx z
      change G.ad _ (G.ad g X) = _
      change G.ad _ X = _ at a
      rw [← Module.End.mul_apply,← map_mul,← (hg.comm _).eq,map_mul,Module.End.mul_apply,a,map_smul]
    have a : e ⟨_,hy⟩ = (p.rep g).val.val *ᵥ p.π X :=
      (p.π_ad g (s.band_le hx)).trans (stdOp_eq _ _)
    dsimp only [f]
    rw [← a,LinearEquiv.symm_apply_apply]

lemma guard_ad (X) : ∃ K, IsCompact K ∧ ∀ g, h.Guard U g → G.ad g X ∈ K := by
  have z : ∃ K, IsCompact K ∧ ∀ g, h.Guard U g → G.ad g 0 ∈ K :=
    ⟨{0},isCompact_singleton,fun _ _ => map_zero _⟩
  refine h.adj.internal.induction X ?_ z ?_
  · intro i x hx
    by_cases he : x = 0
    · subst x; exact z
    obtain ⟨_,_,hu⟩ := h.types_iff.mp m.varnish.shape.types i x hx he
    obtain ⟨_,_,l⟩ := layer_of_bounds U (by omega) hu
    exact m.band l ((h.adj.mem_part_iff hx he _).mpr rfl)
  · rintro x y ⟨_,k,u⟩ ⟨_,k',v⟩
    exact ⟨_,k.add k',fun g hg => ⟨_,u g hg,_,v g hg,(map_add _ _ _).symm⟩⟩

lemma guard_plate {T S : G.QSub} (p : LieSubquotient T S) :
    ∃ K, IsCompact K ∧ ∀ g, h.Guard U g → p.rep g ∈ K := by
  obtain ⟨K,k,hk⟩ := QGrp.compact_subgroup_of_stdOp ((h.ward U).map p.rep.hom) (fun v => by
    obtain ⟨_,c,a⟩ := m.guard_ad (p.lift v)
    refine ⟨_,c.image p.π.continuous_of_finiteDimensional, ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_,a g hg,(p.stdOp_rep g v).symm⟩)
  exact ⟨K,k,fun g hg => hk ⟨g,hg,rfl⟩⟩
