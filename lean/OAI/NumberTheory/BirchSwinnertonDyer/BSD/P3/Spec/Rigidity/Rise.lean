module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Canonical

/-!
# Pin rises

Pin rise paths and their geometry. We don't need to index a path by
an orthant. We just need:

* Directedness, in the form: can lift to a larger start and larger star.
* Broad cofinality, even if paths are constrained to use only certain
  places (nonempty set).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSDSpec SAC Laurent Chronicle
open _root_.CategoryTheory CategoryTheory Limits

variable {P : Plaza} {w : Weights} {I : Finset ℝ} {S : Finset Nat.Primes}
    {R : Rig P w I} {W : World S} {A B : Chronicle R W}
    {a b : Shape I} {t : Set W.V} {d e : Chart w I} {r : ℝ}
def Broad (a : Shape I) (r : ℝ) (d : Chart w I) : Prop :=
  ∀ i : I, i.val ∈ a.face → r ≤ w.width (d.val i)

lemma Broad.weaken {s} (h : Broad a r d) (hs : s ≤ r) : Broad a s d :=
  fun i hi => hs.trans (h i hi)

inductive Rise (a : Shape I) (t : Set W.V) : Chart w I → Chart w I → Prop
| refl (d : Chart w I) : Rise a t d d
| pin {d e : Chart w I} {i} (hi : i ∈ a.face) {v} (hv : v ∈ t) {k : ℝ} (hk : 0 ≤ k)
    (pin : Shift d e i (k • W.pin v ⊤)) :
    Rise a t d e
| trans {d e g : Chart w I} : Rise a t d e → Rise a t e g → Rise a t d g

variable {v : W.V} {i : ℝ} {k : ℝ}

lemma le_pin {U : Zone (W.ref v)} (hk : 0 ≤ k)
    (h : Shift d e i (k • W.pin v U)) : d ≤ e := by
  intro j
  by_cases hji : j.val = i
  · rw [(h j).1 hji]
    exact le_add_of_nonneg_right (fun l => mul_nonneg hk (W.nonneg v U l))
  rw [(h j).2 hji]

lemma Rise.le (h : Rise a t d e) : d ≤ e := by
  induction h with
  | refl => exact le_rfl
  | pin _ _ hk hp => exact le_pin hk hp
  | trans _ _ h k => exact h.trans k

lemma Rise.subset {u} (h : Rise a t d e) (sub : t ⊆ u) : Rise a u d e := by
  induction h with
  | refl => exact .refl _
  | pin hi hv hk hp => exact .pin hi (sub hv) hk hp
  | trans _ _ h k => exact .trans h k

lemma shift_of (d : Chart w I) (i : ℝ) (δ : Pole)
    (h : ∀ j : I, j.val = i → 0 < w.width (d.val j) + w.width δ) :
    ∃ e, Shift d e i δ := by
  refine ⟨⟨fun j => if j.val = i then d.val j + δ else d.val j, ?_⟩,
    fun j => ⟨fun he => _root_.ite_eq_left he, fun he => _root_.ite_eq_right he⟩⟩
  intro j
  beta_reduce
  split_ifs with he
  · rw [map_add]; exact h j he
  · exact d.prop j

variable (ha : A.Rules)
include ha

lemma pin_width (v : W.V) (k : ℝ) :
    w.width (k • W.pin v ⊤) = k := by
  rw [map_smul, smul_eq_mul, ha.pin_width v, mul_one]

lemma exists_pin (d : Chart w I) (i : ℝ) (v : W.V) (U : Zone (W.ref v)) (hk : 0 ≤ k) :
    ∃ e, Shift d e i (k • W.pin v U) := by
  refine shift_of _ _ _ (fun j _ => add_pos_of_pos_of_nonneg (d.prop j) ?_)
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg hk (ha.pin_nonnegative v U)

lemma exists_lower_pin (e : Chart w I) (i : ℝ) (v : W.V)
    (hw : ∀ j : I, j.val = i → k < w.width (e.val j)) :
    ∃ d, Shift d e i (k • W.pin v ⊤) := by
  obtain ⟨d, hd⟩ := shift_of e i (-(k • W.pin v ⊤)) (by
    intro j he
    rw [map_neg, pin_width ha, ← sub_eq_add_neg]
    exact sub_pos.mpr (hw j he))
  exact ⟨d, fun j =>
    ⟨fun he => by rw [(hd j).1 he, neg_add_cancel_right],
     fun he => ((hd j).2 he).symm⟩⟩

lemma Rise.width (h : Rise a t d e) (j : I) :
    w.width (d.val j) ≤ w.width (e.val j) := by
  induction h with
  | refl => exact le_rfl
  | @pin _ _ i _ _ _ _ hk hp =>
    by_cases he : j.val = i
    · rw [(hp j).1 he, map_add, pin_width ha]
      exact le_add_of_nonneg_right hk
    · rw [(hp j).2 he]
  | trans _ _ h k => exact h.trans k

lemma Rise.broad (h : Rise a t d e) (hd : Broad a r d) : Broad a r e :=
  fun j hj => (hd j hj).trans (h.width ha j)

lemma Rise.lift (h : Rise a t d e) (u : a ≤ b) (d') (hd : d ≤ d') :
    ∃ e', Rise b t d' e' ∧ e ≤ e' := by
  induction h generalizing d' with
  | refl => exact ⟨_,.refl d', hd⟩
  | @pin _ _ i hi v hv _ hk hp =>
    obtain ⟨e', hp'⟩ := exists_pin ha d' i v ⊤ hk
    refine ⟨e',.pin (u.1 hi) hv hk hp', ?_⟩
    intro j
    by_cases he : j.val = i
    · rw [(hp j).1 he, (hp' j).1 he]
      exact add_le_add_left (hd j) _
    · rw [(hp j).2 he, (hp' j).2 he]
      exact hd j
  | trans _ _ h k =>
    obtain ⟨e',he,le⟩ := h d' hd
    obtain ⟨g',hg,lg⟩ := k e' le
    exact ⟨g',.trans he hg, lg⟩

lemma exists_pins (a : Shape I) (hv : v ∈ t)
    (k : ℝ → ℝ) (hk : ∀ i, 0 ≤ k i) (d : Chart w I) :
    ∃ e, Rise a t d e ∧ ∀ j : I, e.val j =
      if j.val ∈ a.face then d.val j + k j • W.pin v ⊤ else d.val j := by
  suffices ∀ s : Finset ℝ, s ⊆ a.face →
      ∃ e, Rise a t d e ∧ ∀ j : I, e.val j =
        if j.val ∈ s then d.val j + k j • W.pin v ⊤ else d.val j from this a.face le_rfl
  intro s sub
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.refl d, fun _ => by simp⟩
  | @insert i s hi' ih =>
    obtain ⟨hi,hs⟩ := Finset.insert_subset_iff.mp sub
    obtain ⟨e,he,h⟩ := ih hs
    obtain ⟨g,hp⟩ := exists_pin ha e i v ⊤ (hk i)
    refine ⟨_,.trans he (.pin hi hv (hk i) hp),fun j => ?_⟩
    by_cases hj : j.val = i
    · rw [(hp j).1 hj, h, hj, _root_.ite_eq_left (Finset.mem_insert_self ..), _root_.ite_eq_right hi']
    · simp only [(hp j).2 hj, h, Finset.mem_insert, hj, false_or]

lemma exists_broad (a : Shape I) {t : Set W.V} (ht : t.Nonempty)
    (r : ℝ) (d : Chart w I) : ∃ e, Rise a t d e ∧ Broad a r e := by
  obtain ⟨v,hv⟩ := ht
  obtain ⟨e,he,h⟩ := exists_pins ha a hv (fun _ => max r 0) (fun _ => le_max_right ..) d
  refine ⟨e,he,fun j hj => ?_⟩
  rw [h, _root_.ite_eq_left hj, map_add, pin_width ha]
  exact (le_max_left _ _).trans (le_add_of_nonneg_left (d.prop j).le)

lemma univ_ne : (Set.univ : Set W.V).Nonempty :=
  let ⟨v,_⟩ := ha.two
  ⟨v, trivial⟩

lemma away_ne (v : W.V) : {u | u ≠ v}.Nonempty := by
  obtain ⟨x,y,h⟩ := ha.two
  by_cases eq : x = v
  · subst v; exact ⟨y,h.symm⟩
  exact ⟨x,eq⟩

/-! ## Consequences of inversion -/

omit ha in
abbrev F (A : Chronicle R W) (d a U) (v : W.V) (k : ℝ) :=
  (A.depth v d a U k).pull (A.expand v d a U)

lemma expand_rise (v : W.V) (h : d ≤ e) (a U) :
    A.expand v d a U ≫ A.rise (.laur v) h a U =
      A.rise .glob h a U ≫ A.expand v e a U := by
  unfold expand rise
  rw [ha.functorial.move_trans, ha.functorial.move_trans]

lemma F_pull (h : d ≤ e) (a U v k l)
    (eqn : pre (A.rise (.laur v) h a U) (A.depth v e a U l) = A.depth v d a U k) :
    (F A e a U v l).pull (A.rise .glob h a U) = F A d a U v k := by
  unfold F
  rw [← Subobject.pull_comp, ← expand_rise ha, Subobject.pull_comp, ← eqn]
  rfl

lemma F_root (hk : 0 ≤ k) (p : Shift d e a.root (k • W.pin v ⊤)) (U l) :
    (F A e a U v (l+k)).pull (A.rise .glob (le_pin hk p) a U) = F A d a U v l :=
  F_pull ha _ _ _ _ _ _
    ((ha.inversion _ _ a.root_mem v _ hk d e p _ U).2.2.2.2 rfl l)

lemma rise_refl (m d a U) :
    A.rise m (le_refl d) a U = 𝟙 _ :=
  ha.functorial.move_refl ..

lemma rise_trans (m) {g} (h : d ≤ e) (k : e ≤ g) (a U) :
    A.rise m (h.trans k) a U = A.rise m h a U ≫ A.rise m k a U :=
  (ha.functorial.move_trans ..).symm

lemma Rise.away (h : Rise a t d e) (not : v ∉ t) (U k) :
    (F A e a U v k).pull (A.rise .glob h.le a U) = F A d a U v k := by
  induction h with
  | refl => rw [rise_refl ha, Subobject.pull_id]
  | pin hi hv hk hp =>
    exact F_pull ha _ _ _ _ _ _
      ((ha.inversion _ _ hi _ _ hk _ _ hp _ U).2.1 v
        (fun eq => not (eq.symm ▸ hv)) k)
  | trans h k ih ik =>
    rw [rise_trans ha _ h.le k.le, Subobject.pull_comp, ik, ih]

lemma Rise.iso (h : Rise a t d e) (U) :
    IsIso (A.rise .glob h.le a U) := by
  induction h with
  | refl => rw [rise_refl ha]; infer_instance
  | pin hi _ hk hp => exact (ha.inversion _ _ hi _ _ hk _ _ hp _ U).1 _
  | trans h k ih ik => rw [rise_trans ha _ h.le k.le]; infer_instance

/-! ## Feeding taps down rises -/

def fed (h : Rise a t d e) (U : FiniteAb) : (R.W e).obj U.obj ⟶ A.M d a U :=
  have := h.iso ha U
  A.tap .glob e a U ≫ inv (A.rise .glob h.le a U)

@[reassoc]
lemma fed_rise (h : Rise a t d e) (U) :
    fed ha h U ≫ A.rise .glob h.le a U = A.tap .glob e a U := by
  have := h.iso ha U
  unfold fed
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

lemma fed_refl (a : Shape I) (t : Set W.V) (d U) :
    fed ha (.refl (a := a) (t := t) d) U = A.tap .glob d a U := by
  simpa only [rise_refl ha, Category.comp_id] using
    fed_rise ha (.refl (a := a) (t := t) d) U

variable {d' e' : Chart w I} {t' : Set W.V}

@[reassoc]
lemma fed_move (h : Rise a t d e) (k : Rise b t' d' e')
    (u : a ≤ b) (v : d ≤ d') (z : e ≤ e') (U) :
    fed ha h U ≫ A.move le_rfl v u U =
      (R.inc z).app U.obj ≫ fed ha k U := by
  have := k.iso ha U
  have sq : A.move le_rfl v u U ≫ A.rise .glob k.le b U =
      A.rise .glob h.le a U ≫ A.move le_rfl z u U := by
    unfold rise
    rw [ha.functorial.move_trans, ha.functorial.move_trans]
  rw [← cancel_mono (A.rise .glob k.le b U), Category.assoc, Category.assoc,
      sq, fed_rise_assoc, fed_rise, ha.functorial.tap_move]

lemma fed_inc (h : Rise a t d e) (k : Rise a t' d e')
    (z : e ≤ e') (U) :
    fed ha h U = (R.inc z).app U.obj ≫ fed ha k U := by
  rw [← fed_move ha h k le_rfl le_rfl, ha.functorial.move_refl, Category.comp_id]

lemma fed_trans (h : Rise a t d d') (k : Rise a t d' e) (U) :
    fed ha (h.trans k) U ≫ A.rise .glob h.le a U = fed ha k U := by
  unfold rise
  rw [fed_move ha _ k _ _ le_rfl, R.inc_refl, NatTrans.id_app, Category.id_comp]

@[reassoc]
lemma fed_map (h : Rise a t d e) (U V f) :
    fed ha h U ≫ A.map .glob d a U V f =
      (R.W e).map f ≫ fed ha h V := by
  have := h.iso ha V
  have sq : A.map .glob d a U V f ≫ A.rise .glob h.le a V =
      A.rise .glob h.le a U ≫ A.map .glob e a U V f := ha.functorial.map_move ..
  rw [← cancel_mono (A.rise .glob h.le a V), Category.assoc, Category.assoc,
      sq, fed_rise_assoc, fed_rise, ha.functorial.tap_map]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Rigidity
