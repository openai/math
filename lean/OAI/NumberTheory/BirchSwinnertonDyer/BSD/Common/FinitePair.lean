module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign

/-!
# Finite perfect pairings and archimedean cup
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory

open Function

namespace FinitePair

variable {R : Type} [CommRing R]
variable {A B Y : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
    [Module R A] [Module R B] [Module R Y]

variable (p : A →ₗ[R] B →ₗ[R] Y)

/-- Finite perfect pairing; values in a subgroup of ℚ/ℤ. -/
structure Good : Prop where
  finL : Finite A
  finR : Finite B
  values : ∃ e : QModZ.Dual Y, Injective e
  nd : p.Nondegenerate

/-- Left annihilator. -/
def ann (H : AddSubgroup B) : AddSubgroup A where
  carrier := {a | ∀ b ∈ H, p a b = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a a' ha ha' b hb
    rw [map_add,LinearMap.add_apply,ha b hb,ha' b hb,add_zero]
  neg_mem' := by
    intro a ha b hb
    rw [map_neg,LinearMap.neg_apply,ha b hb,neg_zero]

lemma mem_ann (H : AddSubgroup B) (a : A) :
    a ∈ ann p H ↔ ∀ b ∈ H, p a b = 0 := Iff.rfl

lemma ann_anti : Antitone (ann p) :=
  fun _ _ h _ ha b hb => ha b (h hb)

def map (e : QModZ.Dual Y) : A →+ QModZ.Dual B :=
  AddMonoidHom.mk' (fun a => e.comp (p a).toAddMonoidHom) (by intros; ext; simp)

variable {p}

lemma Good.flip (h : Good p) : Good p.flip :=
  ⟨h.finR,h.finL,h.values,h.nd.2,h.nd.1⟩

lemma Good.inj (h : Good p) {e} (he : Injective ⇑(e : QModZ.Dual Y)) :
    Injective (map p e) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    h.nd.1 x fun y => he ((DFunLike.congr_fun hx y).trans e.map_zero.symm)

lemma Good.le (h : Good p) : Nat.card A ≤ Nat.card B := by
  have := h.finR
  obtain ⟨e,he⟩ := h.values
  simpa only [QModZ.card_dual] using Nat.card_le_card_of_injective _ (h.inj he)

lemma Good.card (h : Good p) : Nat.card A = Nat.card B :=
  h.le.antisymm h.flip.le

lemma Good.index (h : Good p) (H : AddSubgroup B) :
    (ann p H).index = Nat.card H := by
  have := h.finR
  obtain ⟨e,he⟩ := h.values
  have hb := (Nat.bijective_iff_injective_and_card _).mpr ⟨h.inj he,by rw [QModZ.card_dual,h.card]⟩
  let f := (QModZ.dual H.subtype).comp (map p e)
  have k : f.ker = ann p H := by
    ext a
    rw [AddMonoidHom.mem_ker,mem_ann]
    constructor
    · intro ha b hb
      exact he ((DFunLike.congr_fun ha ⟨b,hb⟩).trans e.map_zero.symm)
    · intro ha
      ext ⟨b,hb⟩
      change e (p a b) = 0
      rw [ha b hb,map_zero]
  have sf : Surjective f := (QModZ.dual_surjective H.subtype Subtype.val_injective).comp hb.2
  rw [← k, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr
    sf, AddSubgroup.card_top,QModZ.card_dual]

lemma Good.eq (h : Good p) (L : AddSubgroup A) (H : AddSubgroup B) (hle : L ≤ ann p H)
    (hc : Nat.card L * Nat.card H = Nat.card A) : L = ann p H := by
  have := h.finL
  have := h.finR
  refine AddSubgroup.eq_of_le_of_card_ge hle (le_of_eq (mul_right_cancel₀ (b := Nat.card H)
    Nat.card_pos.ne' ?_))
  rw [hc,← h.index,AddSubgroup.card_mul_index]

lemma Good.bidual (h : Good p) (H : AddSubgroup B) :
    ann p.flip (ann p H) = H :=
  (h.flip.eq H (ann p H) (fun b hb a ha => ha b hb) (by
    rw [← h.index H,AddSubgroup.index_mul_card,h.card])).symm

lemma Good.rel (h : Good p) {H K : AddSubgroup B} (hle : H ≤ K) :
    (ann p K).relIndex (ann p H) = H.relIndex K := by
  have := h.finR
  have e := AddSubgroup.relIndex_mul_index (ann_anti p hle)
  rw [h.index,h.index] at e
  have e' := AddSubgroup.relIndex_mul_relIndex ⊥ H K bot_le hle
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left,mul_comm] at e'
  exact mul_right_cancel₀ Nat.card_pos.ne' (e.trans e'.symm)

end FinitePair

namespace CRep
open Sign

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G]
    {M N T : CRep ℤ G} (p : Pair M N T)

lemma Pair.separating_sign [Finite M] [Finite N]
    {s : G} (hs : Generates s) (ht : ∀ y, T.ρ s y = -y)
    {n : ℕ} (cy : CyclicOf n T) (nd : p.map.Nondegenerate) :
    p.cup.SeparatingLeft := by
  intro x hx
  obtain ⟨a,rfl⟩ := H1.mk_surjective x
  let t := (p.map (a s)).toAddMonoidHom
  have h : (Sign.norm N s).ker ≤ t.ker := by
    intro b hb
    obtain ⟨z,rfl⟩ := exists_eval N hs b hb
    obtain ⟨c,_,hc⟩ := (p.cup_eq_zero_iff a z).mp (hx _)
    have h1 : c 1 = 0 := by simpa using hc 1 1
    have h2 : N.ρ s (z s) = -z s := eq_neg_of_add_eq_zero_left hb
    specialize hc s s
    rw [hs.mul,h1,sub_zero,ht,neg_add_cancel,h2,map_neg] at hc
    exact neg_eq_zero.mp hc.symm
  obtain ⟨g,hg⟩ := cy.factor (cy.killed_right nd) _ _ h
  obtain ⟨m,hm⟩ := cy.exists_left nd g
  apply (H1.mk_eq_zero_iff _).mpr
  refine ⟨-m,eval_injective M hs ?_⟩
  change M.ρ s (-m) - -m = a s
  apply sub_eq_zero.mp
  refine nd.1 _ (fun b => ?_)
  have e := p.comm s (-m) (N.ρ s b)
  have sq : N.ρ s (N.ρ s b) = b := by rw [← Module.End.mul_apply,← map_mul,hs.mul]; simp
  have eg : p.map (a s) b = p.map m (Sign.norm N s b) :=
    (DFunLike.congr_fun hg b).symm.trans (hm _).symm
  rw [sq,ht,map_neg p.map m,LinearMap.neg_apply, neg_neg] at e
  rw [sub_neg_eq_add,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
    eg,norm_apply,map_add,e,sub_self]

lemma Pair.nondegenerate_sign [Finite M] [Finite N]
    {s : G} (hs : Generates s) (ht : ∀ y, T.ρ s y = -y)
    {n : ℕ} (cy : CyclicOf n T) (nd : p.map.Nondegenerate) :
    p.cup.Nondegenerate := by
  refine ⟨p.separating_sign hs ht cy nd, fun y hy =>
    p.flip.separating_sign hs ht cy ⟨nd.2,nd.1⟩ y (fun x => ?_)⟩
  rw [p.cup_flip,hy,neg_zero]

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma Pair.nondegenerate_arch (v : IPlace K)
    {M N : CRep ℤ (GalAbs v.Completion)} [Finite M] [Finite N]
    {n : ℕ} [NeZero n] (p : Pair M N (muRep v.Completion n))
    (nd : p.map.Nondegenerate) : p.cup.Nondegenerate := by
  have := discrete_arch v
  rcases subsingleton_or_nontrivial (GalAbs v.Completion) with h | h
  · have claim (X : CRep ℤ (GalAbs v.Completion)) (x : X.H1) : x = 0 := by
      obtain ⟨z,rfl⟩ := H1.mk_surjective x
      have hz : z = 0 := Z1.ext (fun σ => by rw [Subsingleton.elim σ 1,z.one];rfl)
      rw [hz,map_zero]
    exact ⟨fun _ _ => claim .., fun _ _ => claim ..⟩
  · obtain ⟨s,hs⟩ := exists_ne (1 : GalAbs v.Completion)
    exact p.nondegenerate_sign (generates_arch v hs) (sign_arch v hs)
      ⟨NeZero.ne n, inferInstance, muRep.card _ n⟩ nd

omit [DiscreteTopology G] in
lemma Pair.card_cartier₀ [Finite M] [DiscreteTopology M] [Finite N] [DiscreteTopology T]
    {n : ℕ} (cy : CyclicOf n T) (nd : p.map.Nondegenerate) :
    Nat.card ((M.cartier T).H 0) = Nat.card (N.H 0) := by
  rw [Nat.card_congr (M.cartier T).h0Equiv.toEquiv,
    Nat.card_congr (M.cartierInvariants T).toEquiv,
    Nat.card_congr N.h0Equiv.toEquiv]
  let f (y : N.invariants) : M ⟶ T := {
    hom := p.flip.map y
    comm := fun σ x => by
      change p.map (M.ρ σ x) y = T.ρ σ (p.map x y)
      rw [← p.comm, y.property σ]
    cont := continuous_of_discreteTopology }
  have hin (y z : N) (he : ∀ x, p.map x y = p.map x z) : y = z :=
    sub_eq_zero.mp (nd.2 _ fun x => by rw [map_sub, he, sub_self])
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · exact fun _ _ h => Subtype.ext (hin _ _ fun x => congrArg (·.hom x) h)
  · intro g
    obtain ⟨y,hy⟩ := cy.exists_right nd g.hom.toAddMonoidHom
    refine ⟨⟨y,fun σ => hin _ _ fun x => ?_⟩, hom_ext hy⟩
    have : M.ρ σ (M.ρ σ⁻¹ x) = x := by
      rw [← Module.End.mul_apply,← map_mul]; simp
    change ∀ x, p.map x y = g.hom x at hy
    rw [← this,p.comm,hy,hy,← g.comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
