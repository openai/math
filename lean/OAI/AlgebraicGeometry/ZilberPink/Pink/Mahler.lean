module

import Mathlib.Topology.Algebra.Group.Units
import OAI.AlgebraicGeometry.ZilberPink.Boundary.FixedPoints
import OAI.AlgebraicGeometry.ZilberPink.Pink.GroupLimits
public import OAI.AlgebraicGeometry.ZilberPink.Pink.IntegralNilpotents
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedGroup
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CommutatorIndex
public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterBounds
import OAI.NumberTheory.Transcendence.Arith.Geometry.Count

/-!
# Mahler compactness ⇒ integral points infinite

For connected reductive centerless noncompact-type. Compare the similar
Mahler + tensor technique, producing thick compactness,
in `OAI.NumberTheory.Transcendence.Exponential.Flow.BHC.Thickness`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing

lemma vle_bot {α : Type} [Group α] (S : Subgroup α) : VLe S ⊥ ↔ Finite S := by
  simp [VLe, Nat.card_ne_zero]
  exact fun _ => ⟨1,one_mem S⟩

namespace QGrp
open scoped commutatorElement
variable {G H : QGrp}

lemma Hom.finite_image_integral (f : G.Hom H) (inj : Function.Injective f)
    (h : Finite (G.pts ℤ)) : Finite (f.im.group.pts ℤ) := by
  obtain ⟨k,-,hk⟩ := f.toIm.inverse
    ⟨fun _ _ e => inj (congrArg f.im.inc e),f.surj_toIm⟩
  refine (vle_bot _).mp ((k.vle_integral.trans (((vle_bot _).mpr h).comap k.hom)).trans_le ?_)
  intro x hx
  exact show x = 1 from (hk x).symm.trans (by rw [show k x = 1 from hx,map_one])

lemma QSub.finite_range (S : G.QSub) (fin : Finite (S.group.pts ℤ)) {X : Type}
    (a : X → G) (ha : ∀ x, a x ∈ G.pts ℤ) {K} (hc : IsCompact K)
    (hk : ∀ x, ∃ b ∈ ⁅S.inside,S.inside⁆, a x * b ∈ K) :
    (Set.range a).Finite := by
  let q : X → G ⧸ S.inside := fun x => a x
  have := (S.finite_mod a ha hc hk q (fun _ _ => QuotientGroup.eq.mpr)).to_subtype
  let p (y : Set.range q × S.group.pts ℤ) := a y.1.property.choose * S.inc y.2.val
  refine (Set.finite_range p).subset ?_
  rintro _ ⟨x,rfl⟩
  let r : Set.range q := ⟨_,x,rfl⟩
  let z := r.property.choose
  have e : q z = q x := r.property.choose_spec
  have m : (a z)⁻¹ * a x ∈ S.inside := QuotientGroup.eq.mp e
  exact ⟨⟨r,⟨⟨_,m⟩,show _ ∈ G.pts ℤ from mul_mem (inv_mem (ha z)) (ha x)⟩⟩,mul_inv_cancel_left ..⟩

lemma AdjointReductive.perfect (c : G.AdjointReductive) (g : G) : g ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
  change g ∈ commutator G
  rw [← G.inside_der c.conn,c.der_top]
  exact g.property

lemma AdjointReductive.perfect_im (c : G.AdjointReductive) (f : G.Hom H) (g) :
    f g ∈ ⁅f.im.inside,f.im.inside⁆ := by
  rw [show f.im.inside = (⊤ : Subgroup G).map f.hom from Subgroup.ext (by simp [Hom.mem_im]),
    ← Subgroup.map_commutator]
  exact ⟨g,c.perfect g,rfl⟩

lemma AdjointReductive.det (c : G.AdjointReductive) (f : G.Hom H) (g) :
    (f.rep g).val.det = 1 := by
  let χ := GeneralLinearGroup.det.comp f.rep
  have e : χ g = 1 := (Subgroup.commutator_le (H₃ := χ.ker)).mpr (by
    intro x _ y _
    change χ _ = 1
    simp [commutatorElement_def]) (c.perfect g)
  exact congrArg Units.val e

attribute [local instance] Arith.MahlerCompact.assemblyStep

variable {n : Type} [Fintype n] [DecidableEq n]

lemma mahler {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set (gl n), IsCompact K ∧ ∀ g ∈ (gl n).pts ℝ, g.val.val.det = 1 →
      (∀ z : n → ℤ, z ≠ 0 → ε ≤ ‖g.val.val *ᵥ (Int.cast ∘ z)‖) →
      ∃ m ∈ (gl n).pts ℤ, g * m ∈ K := by
  obtain ⟨S,c,h⟩ := Arith.MahlerCompact.compact n 1 hε
  let φ := algebraMap ℝ ℂ
  let j := GeneralLinearGroup.map (n := n) φ
  let inc : GL n ℝ → gl n := fun x => ⟨j x,trivial⟩
  have a : Continuous (Units.val ∘ j) :=
    Units.continuous_val.matrix_map Complex.continuous_ofReal
  have b : Continuous inc :=
    (Units.continuous_iff.mpr ⟨a,
      by simp only [← map_inv]; exact a.comp continuous_inv⟩).subtype_mk _
  refine ⟨_, c.image b, fun g hg d t => ?_⟩
  obtain ⟨x,e⟩ : ∃ x, j x = g.val := hg
  rw [← e] at d t
  have d' : |x.val.det| ≤ 1 := by
    have : x.val.det = 1 := φ.injective (by rw [φ.map_det, map_one]; exact d)
    simp [this]
  obtain ⟨M,hM⟩ := h x d' (fun z hz => (t z hz).trans (by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    have w := φ.map_mulVec x.val (Int.cast ∘ z) i
    rw [show φ ∘ Int.cast ∘ z = Int.cast ∘ z from funext (fun k => map_intCast φ _)] at w
    rw [show (j x).val = x.val.map φ from rfl, ← w,
      show ∀ r, ‖φ r‖ = ‖r‖ from fun _ => Complex.norm_real _]
    exact norm_le_pi_norm _ i))
  let m := GeneralLinearGroup.map (Int.castRingHom ℝ) M
  refine ⟨inc m, ⟨M,?_⟩, x * m,hM,Subtype.ext ((map_mul j ..).trans (by rw [e]; rfl))⟩
  exact Units.ext (Matrix.ext fun i k => (map_intCast φ (M.val i k)).symm)

lemma closed_real (G : QGrp) : IsClosed (SetLike.coe (G.pts ℝ)) := by
  rw [show SetLike.coe (G.pts ℝ) = {x | G.gal cc x = x} from Set.ext fun x => G.real_iff]
  exact isClosed_eq (Boundary.gal_cc_cont G) continuous_id

lemma AdjointReductive.compact_of_finite (c : G.AdjointReductive) (fin : Finite (G.pts ℤ)) : G.CompactType := by
  obtain ⟨p⟩ := G.exists_full
  obtain ⟨ε,hε,t⟩ := p.thick fin
  let f := p.rep
  have i := p.full_inj c.conn c.centerless
  obtain ⟨K,k,h⟩ := mahler (n := p.n) hε
  choose m hm hk using fun x : G.pts ℝ =>
    h (f x.val) (f.mem_pts x.property) (c.det f x.val) (t x.val)
  let a x := (m x)⁻¹
  have s := f.im.finite_range (f.finite_image_integral i fin) a
    (fun x => inv_mem (hm x)) (k.image continuous_inv) (fun x =>
      ⟨_, inv_mem (c.perfect_im f x.val), _, hk x,_root_.mul_inv_rev ..⟩)
  refine ((f.closedEmbedding i).isCompact_preimage
    ((k.prod s.isCompact).image (continuous_fst.mul continuous_snd))).of_isClosed_subset
    G.closed_real ?_
  intro x hx
  let y : G.pts ℝ := ⟨x,hx⟩
  exact ⟨⟨_,_⟩,⟨hk y, y, rfl⟩,mul_inv_cancel_right ..⟩
