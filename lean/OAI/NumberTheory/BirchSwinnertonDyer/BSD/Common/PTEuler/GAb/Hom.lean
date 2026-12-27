module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb.Artin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Additive invariants obtained from Hom and fixed points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb
open Function

variable {G : Type} [Group G] {p : ℕ}

abbrev internal (X Y : GAb G) : GAb G where
  V := X →+ Y
  act g := {
    toFun := fun f ↦ (Y.act g).comp (f.comp (X.act g⁻¹))
    map_zero' := AddMonoidHom.ext fun _ ↦ map_zero (Y.act g)
    map_add' := fun a b ↦ AddMonoidHom.ext fun x ↦ map_add (Y.act g) (a (X.act g⁻¹ x)) (b (X.act g⁻¹ x))
  }
  one_act f := AddMonoidHom.ext fun x ↦ show Y.act 1 (f (X.act 1⁻¹ x)) = _ by simp [one_act]
  mul_act g h f := by
    refine AddMonoidHom.ext fun x ↦ ?_
    change Y.act (g*h) (f (X.act (g*h)⁻¹ x)) = _
    rw [GAb.mul_act,mul_inv_rev,GAb.mul_act]
    rfl

variable {X Y Z : GAb G}

lemma internal_act (g : G) (f : X →+ Y) (x) :
    (internal X Y).act g f x = Y.act g (f (X.act g⁻¹ x)) := rfl

lemma Good.internal (hx : Good p X) (hy : Good p Y) : Good p (internal X Y) :=
  have := hx.finite
  have := hy.finite
  ⟨Finite.of_injective _ DFunLike.coe_injective,fun _ ↦ AddMonoidHom.ext fun _ ↦ hy.killed _⟩

private lemma retractaux {k U V : Type} [Field k] [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] (f : U →ₗ[k] V) (hf : Injective f) :
    ∃ r : V →+ U, LeftInverse r f := by
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨r.toAddMonoidHom,fun x ↦ DFunLike.congr_fun hr x⟩

private lemma sectionaux {k U V : Type} [Field k] [AddCommGroup U] [AddCommGroup V]
    [Module k U] [Module k V] (f : U →ₗ[k] V) (hf : Surjective f) :
    ∃ r : V →+ U, RightInverse r f := by
  obtain ⟨r,hr⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨r.toAddMonoidHom,fun x ↦ DFunLike.congr_fun hr x⟩

lemma exists_retract [Fact p.Prime] (f : X →ₐ₊ Y) (hf : Injective f) (hx : Good p X) (hy : Good p Y) :
    ∃ r : Y →+ X, LeftInverse r f := by
  let mx : Module (ZMod p) X := AddCommGroup.zmodModule hx.killed
  let my : Module (ZMod p) Y := AddCommGroup.zmodModule hy.killed
  let l : X →ₗ[ZMod p] Y := f.hom.toZModLinearMap p
  exact retractaux l hf

lemma exists_section [Fact p.Prime] (f : X →ₐ₊ Y) (hf : Surjective f) (hx : Good p X) (hy : Good p Y) :
    ∃ s : Y →+ X, RightInverse s f := by
  let mx : Module (ZMod p) X := AddCommGroup.zmodModule hx.killed
  let my : Module (ZMod p) Y := AddCommGroup.zmodModule hy.killed
  let l : X →ₗ[ZMod p] Y := f.hom.toZModLinearMap p
  exact sectionaux l hf

def pre (f : X →ₐ₊ Y) (W : GAb G) : internal Y W →ₐ₊ internal X W where
  hom := ⟨⟨fun a ↦ a.comp f.hom,rfl⟩,fun _ _ ↦ rfl⟩
  comm' g a := AddMonoidHom.ext fun x ↦
    congrArg (fun y ↦ W.act g (a y)) (f.comm g⁻¹ x).symm

def post (f : X →ₐ₊ Y) (W : GAb G) : internal W X →ₐ₊ internal W Y where
  hom := AddMonoidHom.compHom f.hom
  comm' g _ := AddMonoidHom.ext fun _ ↦ f.comm g _

variable {A : Type} [AddCommGroup A]

lemma IsAdditive.internal_left [Fact p.Prime] {D : GAb G → A} (h : IsAdditive p D)
    {W : GAb G} (hw : Good p W) :
    IsAdditive p (fun X ↦ D (internal X W)) := by
  constructor
  intro X Y Z f g hf he hg hx hy hz
  obtain ⟨r,hr⟩ := exists_retract f hf hx hy
  choose s hs using (fun z ↦ hg z)
  rw [add_comm]
  refine h.ses (pre g W) (pre f W) ?_ ?_ ?_ (hz.internal hw) (hy.internal hw) (hx.internal hw)
  · intro a b e
    refine AddMonoidHom.ext fun z ↦ ?_
    obtain ⟨y,rfl⟩ := hg z
    exact DFunLike.congr_fun e y
  · intro a
    constructor
    · intro e
      have hker : g.hom.ker ≤ a.ker := by
        intro y hy'
        obtain ⟨x,rfl⟩ := (he y).mp hy'
        exact DFunLike.congr_fun e x
      exact ⟨_,g.hom.liftOfRightInverse_comp s hs ⟨a,hker⟩⟩
    · rintro ⟨b,rfl⟩
      exact AddMonoidHom.ext fun x ↦ show b (g (f x)) = 0 by rw [(he _).mpr ⟨x,rfl⟩,map_zero]
  · exact fun a ↦ ⟨a.comp r,AddMonoidHom.ext fun x ↦ congrArg a (hr x)⟩

lemma IsAdditive.internal_right [Fact p.Prime] {D : GAb G → A} (h : IsAdditive p D)
    {W : GAb G} (hw : Good p W) :
    IsAdditive p (fun X ↦ D (internal W X)) := by
  constructor
  intro X Y Z f g hf he hg hx hy hz
  obtain ⟨r,hr⟩ := exists_retract f hf hx hy
  obtain ⟨s,hs⟩ := exists_section g hg hy hz
  refine h.ses (post f W) (post g W) ?_ ?_ ?_ (hw.internal hx) (hw.internal hy) (hw.internal hz)
  · exact fun _ _ e ↦ AddMonoidHom.ext fun w ↦ hf (DFunLike.congr_fun e w)
  · intro a
    constructor
    · intro e
      refine ⟨r.comp a,AddMonoidHom.ext fun w ↦ ?_⟩
      obtain ⟨x,hx⟩ := (he (a w)).mp (DFunLike.congr_fun e w)
      show f (r (a w)) = _
      rw [← hx,hr]
    · rintro ⟨b,rfl⟩
      exact AddMonoidHom.ext fun w ↦ (he _).mpr ⟨b w,rfl⟩
  · exact fun a ↦ ⟨s.comp a,AddMonoidHom.ext fun w ↦ hs (a w)⟩

lemma homZMod_bijective {M : Type} [AddCommGroup M] (h : KilledBy p M) :
    Bijective (fun f : ZMod p →+ M ↦ f 1) := by
  constructor
  · intro a b e
    refine AddMonoidHom.ext fun x ↦ ?_
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    rw [← zsmul_one,map_zsmul,map_zsmul,show a 1 = b 1 from e]
  · intro x
    let := AddCommGroup.zmodModule h
    exact ⟨⟨⟨fun a ↦ a • x,zero_smul _ _⟩, fun _ _ ↦ add_smul _ _ _⟩,one_smul _ _⟩

abbrev twist (I : Type) [MulAction G I] (X : GAb G) : GAb G where
  V := I → X
  act g := ⟨⟨fun f i ↦ X.act g (f (g⁻¹ • i)),funext fun _ ↦ map_zero _⟩,fun _ _ ↦
    funext fun _ ↦ map_add _ _ _⟩
  one_act f := funext fun i ↦ show X.act 1 (f (1⁻¹ • i)) = _ by simp [one_act]
  mul_act g h f := funext fun i ↦ show X.act (g*h) (f ((g*h)⁻¹ • i)) = _ by
    rw [mul_act,mul_inv_rev,mul_smul]
    rfl

lemma exists_twist_iso (I : Type) [MulAction G I] [Finite I] (hx : Good p X) :
    ∃ f : internal (perm G I (ZMod p)) X →ₐ₊ twist I X, Bijective f := by
  classical
  let := Fintype.ofFinite I
  let P := perm G I (ZMod p)
  let f : internal P X →ₐ₊ twist I X := {
    hom := ⟨⟨fun a i ↦ a (Pi.single i 1),rfl⟩,fun _ _ ↦ rfl⟩
    comm' g a := funext fun i ↦ by
      have e : P.act g⁻¹ (Pi.single i 1) = Pi.single (g⁻¹ • i) 1 := by
        funext j
        change Pi.single (M := fun _ ↦ ZMod p) i 1 (g⁻¹⁻¹ • j) = _
        simp [Pi.single_apply, eq_inv_smul_iff]
      change X.act g (a (P.act g⁻¹ (Pi.single i 1))) = _
      rw [e]; rfl
  }
  refine ⟨f,?_,?_⟩
  · intro a b h
    refine AddMonoidHom.ext fun x ↦ ?_
    rw [← Finset.univ_sum_single x,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let s := AddMonoidHom.single (fun _ ↦ ZMod p) i
    have e : a.comp s = b.comp s := (homZMod_bijective hx.killed).injective (congrFun h i)
    exact DFunLike.congr_fun e (x i)
  · intro x
    choose a ha using fun i ↦ (homZMod_bijective hx.killed).surjective (x i)
    let b : P →+ X := ∑ i, (a i).comp (Pi.evalAddMonoidHom _ i)
    refine ⟨b,funext fun i ↦ ?_⟩
    show b (Pi.single i 1) = _
    simp [b]
    change ∑ j, a j (Pi.single (M := fun _ ↦ ZMod p) i 1 j) = _
    simp [Pi.single_apply, apply_ite (a _),ha]

/-- Modular Artin induction for additive invariants. It suffices to
show vanishing on twists (permutation module tensor X) by cyclic subgroups. -/
lemma IsAdditive.zero_of_cyclic [Fact p.Prime] [Finite G] [IsAddTorsionFree A]
    {D : GAb G → A} (h : IsAdditive p D) (hx : Good p X)
    (hc : ∀ H : Subgroup G, IsCyclic H → D (twist (G ⧸ H) X) = 0) :
    D X = 0 := by
  let f : internal (trivial G (ZMod p)) X →ₐ₊ X :=
    ⟨⟨⟨fun a ↦ a 1,rfl⟩,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  rw [← h.congr' f (homZMod_bijective hx.killed) hx]
  refine (h.internal_left hx).zero_trivial ?_
  intro H hH
  obtain ⟨g,hg⟩ := exists_twist_iso (G ⧸ H) hx
  exact (h.congr g hg (good_perm.internal hx)).trans (hc H hH)

def fixed (X : GAb G) : AddSubgroup X where
  carrier := {x | ∀ g, X.act g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add,hx g,hy g]
  neg_mem' hx g := by rw [map_neg,hx g]

lemma mem_fixed (x : X) : x ∈ X.fixed ↔ ∀ g, X.act g x = x := Iff.rfl

lemma mem_fixed_internal (a : X →+ Y) :
    a ∈ (internal X Y).fixed ↔ ∀ g x, a (X.act g x) = Y.act g (a x) := by
  constructor
  · intro h g x
    have e := DFunLike.congr_fun (h g) (X.act g x)
    rw [internal_act, ← mul_act,inv_mul_cancel,one_act] at e
    exact e.symm
  · intro h g
    exact AddMonoidHom.ext fun x ↦ by
      rw [internal_act,h, ← mul_act,mul_inv_cancel,one_act]

def Map.fixed (f : X →ₐ₊ Y) : X.fixed →+ Y.fixed :=
  (f.hom.comp X.fixed.subtype).codRestrict _ (fun x g ↦ show Y.act g (f x) = _ by rw [← f.comm,x.prop g]; rfl)

section Average
variable [Fintype G]

def average (p : ℕ) (X : GAb G) : X →+ X :=
  p.gcdB (Nat.card G) • ∑ g : G, X.act g

lemma average_apply (x : X) :
    average p X x = p.gcdB (Nat.card G) • ∑ g : G, X.act g x := by simp [average]

lemma average_mem (p) (x : X) : average p X x ∈ X.fixed := by
  intro g
  simp only [average_apply,map_zsmul,map_sum,← mul_act]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft g) fun h ↦ X.act h x)

lemma average_act (p) (g) (x : X) : average p X (X.act g x) = average p X x := by
  simp only [average_apply,← mul_act]
  exact congrArg _ (Equiv.sum_comp (Equiv.mulRight g) fun h ↦ X.act h x)

lemma Map.average (f : X →ₐ₊ Y) (p) (x) :
    f (GAb.average p X x) = GAb.average p Y (f x) := by
  simp only [average_apply,map_zsmul,map_sum,f.comm]

lemma bezout_avg {n : ℕ} {B : Type} [AddCommGroup B] (h : p.Coprime n)
    (hk : KilledBy p B) (x : B) :
    p.gcdB n • (n • x) = x := by
  have e := congrArg (· • x) (Nat.gcd_eq_gcd_ab p n)
  rw [h.gcd_eq_one,mul_comm (p : ℤ),mul_comm (n : ℤ)] at e
  simpa [add_smul,mul_smul,hk x] using e.symm

lemma average_fixed (h : p.Coprime (Nat.card G)) (hk : KilledBy p X) {x : X}
    (hx : x ∈ X.fixed) : average p X x = x := by
  rw [mem_fixed] at hx
  simp only [average_apply,hx, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact bezout_avg h hk x

end Average

private lemma card_ses {B C D : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (f : B →+ C) (g : C →+ D) (hf : Injective f) (he : Exact f g) (hg : Surjective g) :
    Nat.card C = Nat.card B * Nat.card D := by
  have ek : g.ker = f.range := AddSubgroup.ext he
  rw [g.ker.card_eq_card_quotient_mul_card_addSubgroup,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv, ek,
    Nat.card_congr (Equiv.ofBijective f.rangeRestrict
      ⟨fun _ _ e ↦ hf (congrArg Subtype.val e),f.rangeRestrict_surjective⟩).symm,mul_comm]

lemma fixed_isAdditive [Finite G] (h : p.Coprime (Nat.card G)) :
    IsAdditive p (fun X : GAb G ↦ Real.log (Nat.card X.fixed)) := by
  let := Fintype.ofFinite G
  constructor
  intro X Y Z f g hf he hg hx _ hz
  have := hx.finite
  have := hz.finite
  rw [card_ses f.fixed g.fixed, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := X.fixed)).ne')
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := Z.fixed)).ne')]
  · exact fun _ _ e ↦ Subtype.ext (hf (congrArg Subtype.val e))
  · intro y
    constructor
    · intro e
      obtain ⟨x,ex⟩ := (he y).mp (congrArg Subtype.val e)
      exact ⟨⟨x,fun a ↦ hf (by rw [f.comm,ex,y.prop a])⟩,Subtype.ext ex⟩
    · rintro ⟨x,rfl⟩; exact Subtype.ext ((he _).mpr ⟨x,rfl⟩)
  · intro z
    obtain ⟨y,ey⟩ := hg z
    exact ⟨⟨_,average_mem p y⟩,Subtype.ext
      (show g (average p Y y) = z by rw [g.average,ey,average_fixed h hz.killed z.prop])⟩

lemma homLog_isAdditive [Fact p.Prime] [Finite G] (h : p.Coprime (Nat.card G))
    (hx : Good p X) :
    IsAdditive p (fun Y ↦ Real.log (Nat.card (internal X Y).fixed)) :=
  (fixed_isAdditive h).internal_right hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb
