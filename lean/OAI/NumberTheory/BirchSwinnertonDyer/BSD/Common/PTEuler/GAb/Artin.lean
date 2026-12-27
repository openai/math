module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Character
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Perm
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Modular consequence of Artin induction.

Integral relations among permutation characters also hold for additive
invariants of the associated modular permutation representations. Indeed,
an equivalence of rational representations gives commensurable lattices,
so we can apply the reduction lemma.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Function

abbrev perm (G X A : Type) [Group G] [MulAction G X] [AddCommGroup A] : GAb G where
  V := X → A
  act g := ⟨⟨fun f x ↦ f (g⁻¹ • x),rfl⟩,fun _ _ ↦ rfl⟩
  one_act f := funext fun x ↦ show f (1⁻¹ • x) = _ by simp
  mul_act g h f := funext fun x ↦
    show f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x) by rw [mul_inv_rev,mul_smul]

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
variable {p : ℕ}

@[expose]
def permMap {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) : perm G X A →ₐ₊ perm G X B where
  hom := AddMonoidHom.pi fun x ↦ f.comp (Pi.evalAddMonoidHom _ x)
  comm' _ _ := rfl

lemma redModel_perm_of {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (ht : ∀ x : A, p • x = 0 → x = 0)
    [Finite B] (f : A →+ B) (hf : Surjective f)
    (he : ∀ x, f x = 0 ↔ ∃ y : A, p • y = x)
    [Finite X] :
    RedModel p (perm G X A) (trivial G Unit) (perm G X B) := by
  refine redModel_torsFree (fun x hx ↦ funext fun i ↦ ht _ (congrFun hx i)) (permMap f) ?_ ?_
  · intro x
    choose y hy using fun i ↦ hf (x i)
    exact ⟨y,funext hy⟩
  · intro x
    constructor
    · intro h
      choose y hy using fun i ↦ (he (x i)).mp (congrFun h i)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      exact funext fun i ↦ (he _).mpr ⟨y i,rfl⟩

lemma redModel_perm [NeZero p] [Finite X] :
    RedModel p (perm G X ℤ) (trivial G Unit) (perm G X (ZMod p)) := by
  let f := Int.castRingHom (ZMod p)
  refine redModel_perm_of (by simp [NeZero.ne p]) f.toAddMonoidHom (ZMod.ringHom_surjective f) ?_
  intro x
  rw [show f.toAddMonoidHom x = x from rfl,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact exists_congr fun y ↦ by rw [nsmul_eq_mul,eq_comm]

private lemma redFinite_fg [NeZero p] (W : GAb G) [AddGroup.FG W] : RedFinite p W := by
  have : Module.Finite ℤ W := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Finite ℤ (W.tors p) :=
    Module.Finite.of_injective (W.torsSub p).hom.toIntLinearMap Subtype.val_injective
  have := Module.Finite.iff_addGroup_fg.mp this
  constructor
  · exact _root_.AddCommGroup.finite_of_fg_isAddTorsion _ fun x ↦
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p,NeZero.pos p, W.tors_killed p x⟩
  · exact _root_.AddCommGroup.finite_of_fg_isAddTorsion _ fun x ↦
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p,NeZero.pos p, W.red_killed p x⟩

variable {A : Type} [AddCommGroup A]

private lemma reduce_sub {D : GAb G → A} (h : IsAdditive p D) [NeZero p]
    {U V W : GAb G} [AddGroup.FG U] [AddGroup.FG V]
    (f : U →ₐ₊ V) (j : V →ₐ₊ W) (hj : Injective j)
    (hf : Injective (j ∘ f))
    (hd : ∀ w, ∃ n : ℤ, n ≠ 0 ∧ ∃ u, j (f u) = n • w) :
    reduced p D U = reduced p D V := by
  refine h.reduced_commensurable f hf.of_comp ?_ (redFinite_fg U) (redFinite_fg V)
  apply _root_.AddCommGroup.finite_of_fg_isAddTorsion
  intro x
  obtain ⟨v,rfl⟩ := f.proj_surjective x
  obtain ⟨n,hn,u,hu⟩ := hd (j v)
  refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn,?_⟩
  rw [← map_zsmul, f.exact_proj _]
  exact ⟨u,hj (by rw [map_zsmul,hu])⟩

private lemma reduce_lattice {D : GAb G → A} (h : IsAdditive p D) [NeZero p]
    {U V W : GAb G} [AddGroup.FG U] [AddGroup.FG V]
    (i : U →ₐ₊ W) (j : V →ₐ₊ W)
    (hi : Injective i) (hj : Injective j)
    (hU : ∀ w, ∃ n : ℤ, n ≠ 0 ∧ ∃ u, i u = n • w)
    (hV : ∀ w, ∃ n : ℤ, n ≠ 0 ∧ ∃ v, j v = n • w) :
    reduced p D U = reduced p D V := by
  let f : U.prod V →ₐ₊ W :=
    ⟨i.hom.coprod j.hom, fun g x ↦
      show i (U.act g x.1) + j (V.act g x.2) = W.act g (i x.1 + j x.2) by
        rw [map_add,i.comm,j.comm]⟩
  have h1 (u) : i u ∈ f.hom.range := ⟨(u,0),show i u + j 0 = _ by simp⟩
  have h2 (v) : j v ∈ f.hom.range := ⟨(0,v),show i 0 + j v = _ by simp⟩
  let i' : U →ₐ₊ f.image := ⟨i.hom.codRestrict _ h1,fun _ _ ↦ Subtype.ext (i.comm ..)⟩
  let j' : V →ₐ₊ f.image := ⟨j.hom.codRestrict _ h2,fun _ _ ↦ Subtype.ext (j.comm ..)⟩
  exact (reduce_sub h i' f.inImage Subtype.val_injective hi hU).trans
    (reduce_sub h j' f.inImage Subtype.val_injective hj hV).symm

private def rational : perm G X ℤ →ₐ₊ perm G X ℚ :=
  permMap (Int.castRingHom ℚ).toAddMonoidHom

private lemma rational_inj : Injective (rational (G := G) (X := X)) :=
  fun _ _ h ↦ funext fun x ↦ Int.cast_injective (α := ℚ) (congrFun h x)

open scoped nonZeroDivisors in
private lemma rational_den [Finite X] (w : perm G X ℚ) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x, rational x = n • w := by
  let := Fintype.ofFinite X
  obtain ⟨n,hn⟩ := IsLocalization.exist_integer_multiples ℤ⁰ Finset.univ w
  choose x hx using fun i ↦ hn i (Finset.mem_univ _)
  exact ⟨n,nonZeroDivisors.coe_ne_zero n, x, funext hx⟩

private def fixedCount (G X : Type) [Group G] [MulAction G X] (g : G) : ℤ :=
  Nat.card {x : X // g • x = x}

open _root_.Representation Representation in
private lemma fixedCount_char [Finite X] (g : G) :
    (permFun ℚ G X ℚ).character g = fixedCount G X g := by
  rw [char_iso (permFunEquiv ℚ G X),character,trace_ofMulAction,fixedCount,Int.cast_natCast]

private lemma perm_eq {D : GAb G → A} (h : IsAdditive p D)
    [NeZero p] [Finite G] [Finite X] [Finite Y]
    (he : fixedCount G X = fixedCount G Y) :
    D (perm G X (ZMod p)) = D (perm G Y (ZMod p)) := by
  obtain ⟨e⟩ := Representation.equiv_of_character_eq
    (ρ := Representation.permFun ℚ G X ℚ) (σ := Representation.permFun ℚ G Y ℚ)
    (funext fun g ↦ by rw [fixedCount_char,fixedCount_char,he])
  let f : perm G X ℚ →ₐ₊ perm G Y ℚ := ⟨e.toLinearEquiv.toLinearMap.toAddMonoidHom, e.comm⟩
  suffices eq : reduced p D (perm G X ℤ) = reduced p D (perm G Y ℤ) by
    rw [redModel_perm.reduced_eq h, redModel_perm.reduced_eq h] at eq
    exact sub_left_inj.mp eq
  refine reduce_lattice h (f.comp rational) rational (e.toLinearEquiv.injective.comp rational_inj)
    rational_inj ?_ rational_den
  have : Surjective f := e.toLinearEquiv.surjective
  rintro w
  obtain ⟨v,rfl⟩ := this w
  obtain ⟨n,hn,x,hx⟩ := rational_den v
  exact ⟨n,hn,x,show f (rational x) = _ by rw [hx,map_zsmul]⟩

lemma good_perm [NeZero p] [Finite X] : Good p (perm G X (ZMod p)) :=
  redModel_perm.goodRed

private lemma perm_sum {D : GAb G → A} (h : IsAdditive p D)
    [NeZero p] [Finite X] [Finite Y] :
    D (perm G (X ⊕ Y) (ZMod p)) = D (perm G X (ZMod p)) + D (perm G Y (ZMod p)) := by
  let e := Equiv.sumArrowEquivProdArrow X Y (ZMod p)
  let f : perm G (X ⊕ Y) (ZMod p) →ₐ₊ (perm G X (ZMod p)).prod (perm G Y (ZMod p)) :=
    ⟨⟨⟨e,rfl⟩,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  rw [h.congr f e.bijective good_perm,h.prod good_perm good_perm]

private lemma fixedCount_sum [Finite X] [Finite Y] :
    fixedCount G (X ⊕ Y) = fixedCount G X + fixedCount G Y := by
  funext g
  rw [Pi.add_apply,fixedCount,fixedCount,fixedCount,← Nat.cast_add, ← Nat.card_sum]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeSum.trans ?_
  simp
  exact .refl _

private def graph {D : GAb G → A} (h : IsAdditive p D) [NeZero p] :
    AddSubgroup ((G → ℤ) × A) where
  carrier := {z | ∃ (X Y : Type) (_ : MulAction G X) (_ : MulAction G Y)
    (_ : Finite X) (_ : Finite Y),
    z.1 = fixedCount G X - fixedCount G Y ∧
    z.2 = D (perm G X (ZMod p)) - D (perm G Y (ZMod p))}
  zero_mem' := ⟨Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,
    (sub_self _).symm,(sub_self _).symm⟩
  add_mem' := by
    rintro z w ⟨X,Y,_,_,_,_,e,f⟩ ⟨U,V,_,_,_,_,g,j⟩
    refine ⟨X ⊕ U,Y ⊕ V,inferInstance,inferInstance,inferInstance,inferInstance, ?_,?_⟩
    · rw [Prod.fst_add,e,g,fixedCount_sum,fixedCount_sum]; abel
    · rw [Prod.snd_add,f,j,perm_sum h,perm_sum h]; abel
  neg_mem' := by
    rintro z ⟨X,Y,_,_,_,_,e,f⟩
    refine ⟨Y,X,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_⟩
    · rw [Prod.fst_neg,e,neg_sub]
    · rw [Prod.snd_neg,f,neg_sub]

variable {D : GAb G → A} [NeZero p]

private lemma graph_mem (h : IsAdditive p D) (X : Type) [MulAction G X] [Finite X] :
    (fixedCount G X, D (perm G X (ZMod p))) ∈ graph h := by
  refine ⟨X ⊕ X,X,inferInstance,inferInstance,inferInstance,inferInstance,?_,?_⟩
  · rw [fixedCount_sum,add_sub_cancel_right]
  · rw [perm_sum h,add_sub_cancel_right]

/-- Consequence of Artin induction used for Euler characteristics.
An additive invariant of modular representations, if zero on permutation
modules of cyclic subgroups, vanishes at the trivial module (assuming
the target has no torsion). -/
lemma IsAdditive.zero_trivial [Finite G] [IsAddTorsionFree A] (h : IsAdditive p D)
    (hc : ∀ (H : Subgroup G), IsCyclic H → D (perm G (G ⧸ H) (ZMod p)) = 0) :
    D (trivial G (ZMod p)) = 0 := by
  classical
  let := Fintype.ofFinite (Representation.CyclicSub G)
  obtain ⟨b,hb⟩ := Representation.artin_triangular (fun _ : G ↦ (1 : ℤ))
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hm := show ∑ H, b H •
      (fixedCount G (G ⧸ H.val), D (perm G (G ⧸ H.val) (ZMod p))) ∈ graph h from
    sum_mem fun H _ ↦ zsmul_mem (graph_mem h _) _
  have h0 := sub_mem ((graph h).nsmul_mem (graph_mem h Unit) (Nat.card G)) hm
  obtain ⟨X,Y,_,_,_,_,e,f⟩ := h0
  have he : fixedCount G X = fixedCount G Y := by
    rw [← sub_eq_zero, ← e]
    funext g
    have h1 : fixedCount G Unit g = 1 := by
      let : Nonempty {x : Unit // g • x = x} := ⟨⟨(),Subsingleton.elim ..⟩⟩
      rw [fixedCount,Nat.card_unique, Nat.cast_one]
    simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_sum, Pi.sub_apply, Pi.smul_apply, h1,
      Finset.sum_apply, Pi.zero_apply]
    simpa [sub_eq_zero,fixedCount,Representation.permCount,mul_comm] using hb g
  rw [perm_eq h he,sub_self] at f
  simp [Nat.card_pos (α := G) |>.ne', Prod.snd_sum,show ∀ H : Representation.CyclicSub G,
    D (perm G (G ⧸ H.val) (ZMod p)) = 0 from fun H ↦ hc H.val H.property] at f
  let q : perm G Unit (ZMod p) →ₐ₊ trivial G (ZMod p) := ⟨Pi.evalAddMonoidHom _ (),fun _ _ ↦ rfl⟩
  rw [← h.congr q (Equiv.funUnique Unit (ZMod p)).bijective good_perm]
  exact f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb
