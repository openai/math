module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AlgebraicAction
public import OAI.AlgebraicGeometry.ZilberPink.Pink.UnipotentRadical

/-!
# The weight and reality portion of the datum axioms

Centrality and MHS follow from the other conditions. The weight
filtration is invariant on conjugating.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H : QGrp}

namespace QGrp

abbrev adTorch (G : QGrp) : G.AlgebraicAction G.lie where
  act := G.ad
  regular := coeffRegular_adjointRep

abbrev tautTorch (G : QGrp) : G.AlgebraicAction G.V where
  act := tautRep _
  regular := coeffRegular_taut _

namespace AlgebraicAction

variable {V : Type} [AddCommGroup V] [Module ℂ V] (r : G.AlgebraicAction V)

lemma bijective (g) : Function.Bijective (r.act g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map r.act)

variable [FiniteDimensional ℂ V] {h k : Hodge G} {g : G}

lemma conj_piece (e : ∀ t, k t = g * h t * g⁻¹) (i) :
    ((r.lit h).piece i).map (r.act g) = (r.lit k).piece i := by
  rw [(r.lit h).internal.strict (r.lit k).internal ((r.lit h).map_piece _ (r.act g) ?_) i,
    LinearMap.range_eq_top.mpr (r.bijective g).2, top_inf_eq]
  intro t v
  change r.act g (r.act (h t) v) = r.act (k t) _
  rw [← Module.End.mul_apply,← Module.End.mul_apply, ← map_mul,← map_mul,e,
    inv_mul_cancel_right]

lemma conj_part (e : ∀ t, k t = g * h t * g⁻¹) (p) :
    (part (r.lit h).piece p).map (r.act g) = part (r.lit k).piece p := by
  rw [map_part,funext (r.conj_piece e)]

lemma conj_W (hc : G.Conn) (ht : h.Types) (e : ∀ t, k t = g * h t * g⁻¹) :
    (r.lit k).W = (r.lit h).W := by
  funext n
  rw [DeligneAction.W, ← r.conj_part e]
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (r.stable_W hc ht n g)) ?_
  intro x hx
  exact ⟨_,r.stable_W hc ht n g⁻¹ hx, by
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl⟩

end AlgebraicAction
end QGrp

namespace Hodge

structure WeightReality (h : Hodge G) (U : G.QSub) : Prop where
  conn : G.Conn
  drop : U.Drop
  shape : h.Shape U.sub
  real (s : SDel) : (G.gal cc (h s))⁻¹ * h (twist cc s.swap) ∈ U.inside

variable {h : Hodge G} {U : G.QSub}

lemma varnish_of_good (hc : G.Conn) (hd : U.Drop) (hg : h.Good U.sub) :
    h.WeightReality U :=
  ⟨hc,hd,(h.shape_iff_weights U.le).mpr ⟨hg.types,hg.weights⟩,hg.real_mod⟩

namespace WeightReality
variable (v : h.WeightReality U)
include v

lemma weights : h.Weights U.sub := ((h.shape_iff_weights U.le).mp v.shape).2

lemma bottom : h.adj.W (-2) = U.skin := v.shape.low

lemma middle : h.adj.W (-1) = G.unipRad.skin := v.shape.mid

lemma mem_plus (s : SDel) (hs : twist cc s.swap = s) : h s ∈ U.plus := by
  rw [v.drop.mem_plus]
  simpa only [hs] using v.real s

lemma conj {g : G} (hg : g ∈ U.plus) {k : Hodge G}
    (e : ∀ t, k t = g * h t * g⁻¹) : k.WeightReality U := by
  have w : k.adj.W = h.adj.W := G.adTorch.conj_W v.conn v.shape.types e
  refine ⟨v.conn,v.drop, ⟨?_, w.symm ▸ v.shape.low, w.symm ▸ v.shape.mid⟩, ?_⟩
  · refine k.types_iff.mpr (fun i X hX hn => ?_)
    have pe : (h.adj.piece i).map (G.ad g) = k.adj.piece i := G.adTorch.conj_piece e i
    rw [← pe] at hX
    obtain ⟨Y,hY,rfl⟩ := hX
    exact h.types_iff.mp v.shape.types i Y hY (fun h => hn (by rw [h,map_zero]))
  · intro s
    obtain ⟨R,q,hq⟩ := v.drop.normal.quotient
    rw [← hq.eq_iff,e,e,G.gal_mul,G.gal_mul,G.gal_inv]
    simp only [map_mul,map_inv,(hq.eq_iff _ _).mpr (v.real s),
      (hq.eq_iff _ _).mpr ((v.drop.mem_plus _).mp hg)]

lemma mirror {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (r : G.AlgebraicAction V) (c : V →ₗ⋆[ℂ] V) (hc : Function.Involutive c) :
    (∀ g x, c (r.act g x) = r.act (G.gal cc g) (c x)) → (r.lit h).Mirror c :=
  r.mirror v.shape v.drop.leW U.closed v.real c hc

lemma mirror_adj : h.adj.Mirror G.lieCc :=
  v.mirror G.adTorch G.lieCc G.lieCc_invol (G.lieGal_ad cc)

lemma central (g : G) (z : ℂˣ) :
    (h (z,z) * g * (h (z,z))⁻¹ * g⁻¹).val ∈ G.W := by
  obtain ⟨R,q,hq⟩ := G.rind_drop.normal.quotient
  suffices hc : q (h (z,z)) ∈ Subgroup.center R by
    apply (hq.2 _).mp
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,← Subgroup.mem_center_iff.mp hc (q g),
      mul_inv_cancel_right, mul_inv_cancel]
  rw [center_iff (q.conn hq.1 v.conn)]
  intro X
  obtain ⟨Y,rfl⟩ := q.surj_d hq.1 X
  refine h.adj.internal.induction Y ?_ (by simp) (fun _ _ h₁ h₂ => by rw [map_add,map_add,h₁,h₂])
  intro i Z hZ
  by_cases hz : q.d Z = 0
  · rw [hz,map_zero]
  rw [hq.d_eq_zero] at hz
  obtain ⟨_,_,hle,_,hm⟩ := v.shape.test hZ
    (fun h => hz (by rw [h]; exact zero_mem _))
  have hnot := _root_.mt hm.mpr hz
  have eq : char i.1 i.2 (z,z) = 1 := by
    simp only [char, ← zpow_add₀ (Units.ne_zero _), show -i.1 + -i.2 = 0 by omega,zpow_zero]
  rw [← q.d_ad,h.adj_mem_piece.mp hZ _,eq,one_smul]

lemma mhs : h.MHS := by
  constructor
  · intro n
    rw [v.weights]
    split_ifs
    · exact definedOver_sub_bot
    · exact U.rational.lieOf
    · exact G.unipRad.rational.lieOf
    · exact G.rational.lieOf
  intro n p
  have tw (q) : Submodule.span ℂ (twist cc '' (h.adjF q : Set G.Mat)) =
      ((h.adj.F q).map G.lieCc).map G.inLie := by
    rw [h.adjF_eq]
    have e : twist cc '' (((h.adj.F q).map G.inLie : Set G.Mat)) =
        (((h.adj.F q).map G.lieCc).map G.inLie : Set G.Mat) :=
      (Set.image_image _ G.inLie _).trans (Set.image_image G.inLie G.lieCc _).symm
    rw [e,Submodule.span_eq]
  have hinj : Function.Injective G.inLie := Subtype.val_injective
  dsimp only
  rw [tw]
  simp only [adjF_eq,adjW_eq, ← Submodule.map_inf _ hinj, ← Submodule.map_sup,
    (Submodule.map_injective_of_injective hinj).eq_iff]
  have t := v.mirror_adj.opposed
  have hw := t.monoW (show n-1 ≤ n by omega)
  have e : p + (n+1-p) = n+1 := by omega
  exact ⟨le_antisymm (sup_le (sup_le hw inf_le_left) (sup_le hw inf_le_left))
      ((t.spanning _ _ _ e).trans (sup_le_sup le_rfl le_sup_right)),
    le_antisymm (t.disjoint _ _ _ e) (le_inf le_sup_left le_sup_left)⟩
