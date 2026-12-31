module

public import OAI.NumberTheory.Langlands.AG.WP.Cut

import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Split image on pivot chart
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP.Pivot
open QC Space

variable {k : Type} [CommRing k] {X : Space k} {A B : CommAlgCat.{0} k}
variable {I : Type} (w : Weights I) {E : I → QC X}

def degree (l : List (Pivot E)) := (l.map (weight w)).sum

def mon {x : X A} (z : Vec E x) (l : List (Pivot E)) :=
  (l.map (fun d => d.coord z)).prod

lemma degree_append (l m : List (Pivot E)) :
    degree w (l ++ m) = degree w l + degree w m := by simp [degree]

lemma monomial {x : X A} (z : Vec E x) (l : List (Pivot E)) :
    ∃ a n, ∃ s : (QC.word (fun i => block (E i)) a).Sec,
      degree w l = n + w.wt a ∧
      mon z l = z.u ^ n * WordTensor.eval (z.coord w) a (s.eval x) := by
  induction l with
  | nil =>
    refine ⟨[],0,Sec.ofHom (𝟙 _), rfl, ?_⟩
    rw [pow_zero, one_mul]
    rfl
  | cons d l ih =>
    obtain ⟨a,n,s,e,h⟩ := ih
    have e' : degree w (d :: l) = _ := congrArg (d.weight w + ·) e
    have h' : mon z (d :: l) = _ := congrArg (d.coord z * ·) h
    cases d with
    | u =>
      refine ⟨a,n+1,s, by rw [e',weight]; omega, ?_⟩
      rw [h',coord, pow_succ',mul_assoc]
    | v i t =>
      refine ⟨i::a,n,(t.map (inr (unit X) _)).tensor s, ?_, ?_⟩
      · rw [e',weight,add_left_comm]; rfl
      rw [h',mul_left_comm]
      have e : z.coord w i (0,t.eval x) = (v i t).coord z := by rw [z.coord_pair,mul_zero,zero_add,coord]
      rw [← e]; rfl

lemma large (d t : Pivot E) : d.weight w * t.weight w ≤ w.D := by
  cases d <;> cases t
  · simpa [weight] using (show 1 ≤ _ from w.posD)
  · simpa [weight] using w.le _
  · simpa [weight] using w.le _
  · exact w.large _ _

lemma degree_le (d : Pivot E) (l : List (Pivot E)) (h : l.length ≤ d.weight w) :
    degree w l ≤ w.D := by
  apply Nat.le_of_mul_le_mul_left _ (d.pos w)
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  clear h
  induction l with
  | nil => simp [degree]
  | cons t l ih =>
    change d.weight w * (t.weight w + degree w l) ≤ (_+1)*_
    rw [mul_add,add_comm l.length,add_mul,one_mul]
    exact add_le_add (large ..) ih

lemma find_segment (n : ℕ) (pos : 0 < n) (l : List (Pivot E)) (h : n ≤ l.length) :
    ∃ a b c, l = a ++ b ++ c ∧ 0 < b.length ∧ b.length ≤ n ∧ n ∣ degree w b := by
  have : NeZero n := ⟨pos.ne'⟩
  let f (i : Fin (n+1)) : ZMod n := degree w (l.take i.val)
  have : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp at this
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ f i = f j := by
    unfold Function.Injective at this
    push Not at this
    obtain ⟨i,j,e,hne⟩ := this
    exact (lt_or_gt_of_ne hne).elim (fun h => ⟨_,_,h,e⟩) (fun h => ⟨_,_,h,e.symm⟩)
  let a := (l.take j.val).take i.val
  let b := (l.take j.val).drop i.val
  have ab : a ++ b = _ := List.take_append_drop ..
  refine ⟨a,b,l.drop j.val,by rw [ab,List.take_append_drop],?_,?_,?_⟩
  · rw [show b.length = _ from List.length_drop,List.length_take]; omega
  · rw [show b.length = _ from List.length_drop,List.length_take]; omega
  have ea : l.take i.val = a := by dsimp [a]; rw [List.take_take,min_eq_left (show i.val ≤ j.val from lt.le)]
  dsimp [f] at e
  rw [ea,← ab,degree_append,Nat.cast_add] at e
  exact (ZMod.natCast_eq_zero_iff ..).mp (add_left_cancel (e.symm.trans (add_zero _).symm))

variable [Finite I] {w}

lemma mon_of_dvd (d : Pivot E) (z : d.slice.space B)
    {φ : A ⟶ B} {p : (Row.openOf (d.form w)).space A}
    (e : (Row.openOf (d.form w)).space.map φ p = (d.cut w).map.app z)
    (l : List (Pivot E)) (hl : d.weight w ∣ degree w l) :
    mon z.val.2 l ∈ φ.hom.range := by
  have basic (a : List (Pivot E)) (ha : degree w a = w.D) :
      mon z.val.2 a ∈ φ.hom.range := by
    obtain ⟨l,n,s,g,f⟩ := monomial w z.val.2 a
    let t : w.Word := ⟨l, by omega⟩
    have : w.slack t = n := by change w.D - w.wt l = n; omega
    rw [f,← this]
    erw [← Vec.eval_part w z.val.2 t]
    exact Cut.eval_mem e (s.map (part w E t))
  have small (a : List (Pivot E)) (ha : a.length ≤ d.weight w)
      (dvd : d.weight w ∣ degree w a) : mon z.val.2 a ∈ φ.hom.range := by
    have le := degree_le w d a ha
    have dd : d.weight w ∣ w.D := ⟨_, (mul_comm ..).trans (d.mult_mul w) |>.symm⟩
    obtain ⟨n,hn⟩ := Nat.dvd_sub dd dvd
    have := basic (a ++ List.replicate n d) (by
      rw [degree_append]
      simp [degree]
      rw [mul_comm n, ← hn]; exact Nat.add_sub_of_le le)
    simpa [mon,show d.coord z.val.2 = 1 from z.property] using this
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases le : l.length ≤ d.weight w
    · exact small l le hl
    obtain ⟨a,b,c,rfl,bpos,bsmall,bd⟩ := find_segment w _ (d.pos w) l (by omega)
    have ac := ih _ (show (a++c).length < n by simp only [List.length_append] at *; omega)
      (a++c) (by rw [degree_append,degree_append,add_right_comm,← degree_append] at hl
                 exact (Nat.dvd_add_iff_left bd).mpr hl) rfl
    rw [show mon _ _ = mon z.val.2 (a++c) * mon z.val.2 b by simp only [mon,List.map_append,List.prod_append]; ac_rfl]
    exact mul_mem ac (small b bsmall bd)


open AddMonoidAlgebra

private lemma scaled (d : Pivot E) (z : d.slice.space B)
    {φ : A ⟶ B} {p : (Row.openOf (d.form w)).space A}
    (e : (Row.openOf (d.form w)).space.map φ p = (d.cut w).map.app z)
    (hp : Uni p) (hz : Uni z)
    {C} (i : B ⟶ C) (s : C) (hs : s ^ d.weight w = 1) :
    ∃ ρ : B ⟶ C, (∀ a, ρ (φ a) = i (φ a)) ∧
      ∀ t : Pivot E, ρ (t.coord z.val.2) = s ^ t.weight w * i (t.coord z.val.2) := by
  let y := d.slice.space.map i z
  let y' : d.slice.space C :=
    ⟨⟨_,y.val.2.scale w s⟩, (coord_scale ..).trans
      (by rw [hs,one_mul]; exact y.property)⟩
  obtain ⟨ρ,hρ⟩ := hz.bij.2 y'
  dsimp only at hρ
  refine ⟨ρ, ?_, fun t => ?_⟩
  · have eq : (d.cut w).map.app y' = (d.cut w).map.app y := by
      have hu : IsUnit s := (isUnit_pow_iff (d.pos w).ne').mp (hs.symm ▸ isUnit_one)
      have pt : y'.val.2.pt ((d.cut w).regular y') = y.val.2.pt ((d.cut w).regular y) :=
        Vec.pt_scale _ hu
      exact Subtype.ext (congrArg (·.val) pt)
    have sq : φ ≫ ρ = φ ≫ i := by
      refine hp.bij.1 ?_
      dsimp only
      erw [map_comp,map_comp,e, ← Space.Hom.naturality, ← Space.Hom.naturality]
      erw [hρ]
      exact eq
    exact fun a => congrArg (fun f : A ⟶ C => f a) sq
  · let q (y : d.slice.space C) := t.coord y.val.2
    calc
      _ = q (d.slice.space.map ρ z) := (coord_map ..).symm
      _ = q y' := congrArg q hρ
      _ = _ := (coord_scale ..).trans (congrArg _ (coord_map ..))

lemma reynolds {R : CommAlgCat.{0} k} {E : I → QC (Spec R)}
    (d : Pivot E) {z : d.slice.space B}
    {φ : A ⟶ B} {p : (Row.openOf (d.form w)).space A}
    (e : (Row.openOf (d.form w)).space.map φ p = (d.cut w).map.app z)
    (hp : Uni p) (hz : Uni z) :
    ∃ f : B →+ B, (∀ b, f b ∈ φ.hom.range) ∧
      (∀ a, f (φ a) = φ a) ∧ ∀ a b, f (φ a * b) = φ a * f b := by
  let G := ZMod (d.weight w)
  let D := AddMonoidAlgebra B G
  let C := CommAlgCat.of k D
  let i : B ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B D)
  have hi (b) : i b = single (0 : G) b := rfl
  let s : D := single 1 1
  have spow (n : ℕ) : s ^ n = single (n : G) 1 := by rw [single_pow,one_pow,nsmul_one]
  have hs : s ^ d.weight w = 1 := by rw [spow, ZMod.natCast_self]; rfl
  obtain ⟨ρ,hr,hc⟩ := scaled d z e hp hz i s hs
  let f : B →+ B := {
    toFun := fun b => (ρ b : D).coeff 0
    map_add' := by intros; rw [map_add]; rfl
    map_zero' := by rw [map_zero (ConcreteCategory.hom ρ)]; rfl }
  have hf (a b) : f (φ a * b) = φ a * f b := by
    change (ρ _ : D).coeff 0 = _
    rw [map_mul,hr]
    change ((algebraMap B D) _ * _).coeff 0 = _
    rw [← Algebra.smul_def]
    rfl
  refine ⟨f, ?_, fun a => ?_, hf⟩
  swap
  · change (ρ (φ a) : D).coeff 0 = _
    erw [hr,hi,coeff_single,Finsupp.single_eq_same]
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (φ.hom.commutes x).symm)
  let M : Submonoid B := {
    carrier := Set.range (mon z.val.2)
    one_mem' := ⟨[],rfl⟩
    mul_mem' := by rintro _ _ ⟨l,rfl⟩ ⟨m,rfl⟩; exact ⟨l++m,by simp [mon]⟩ }
  intro b
  have gen : b ∈ Submodule.span A (M : Set B) := by
    rw [← Submonoid.closure_eq M, ← Algebra.adjoin_eq_span]
    apply Cut.generates (d := d.cut w) hz ((Algebra.adjoin A _).restrictScalars k)
    · intro r
      obtain ⟨a,ea⟩ := Cut.scalar_mem e r
      exact ea ▸ (show φ a ∈ Algebra.adjoin A (M : Set B) from Subalgebra.algebraMap_mem _ a)
    · intro t
      change _ ∈ Algebra.adjoin A _
      exact Algebra.subset_adjoin ⟨[t],by simp [mon]⟩
  induction gen using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,rfl⟩ := h
    have m : ρ (mon z.val.2 l) = s ^ degree w l * i (mon z.val.2 l) := by
      induction l with
      | nil => change ρ 1 = s^0 * i 1; rw [map_one,map_one,pow_zero,one_mul]
      | cons t l ih =>
        change ρ (_ * mon z.val.2 l) = s ^ (_ + degree w l) * i (_ * mon z.val.2 l)
        rw [map_mul,hc,ih,pow_add,map_mul]
        exact mul_mul_mul_comm ..
    change (ρ _ : D).coeff 0 ∈ _
    erw [m,spow,hi,single_mul_single,add_zero,one_mul,coeff_single]
    by_cases hd : (degree w l : G) = 0
    · rw [hd,Finsupp.single_eq_same]
      exact mon_of_dvd d z e l ((ZMod.natCast_eq_zero_iff ..).mp hd)
    · rw [Finsupp.single_eq_of_ne (Ne.symm hd)]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb =>
    change f (φ a * b) ∈ _
    rw [hf]
    exact mul_mem ⟨_,rfl⟩ hb

end OAI.NumberTheory.Langlands.AG.WP.Pivot

