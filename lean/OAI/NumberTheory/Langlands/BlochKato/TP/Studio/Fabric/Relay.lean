module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
# Relay: removing a cut from the fee

* If a slot operator restricts to zero at a further regular cut, it
  uniquely descends in cost by the size of the cut. Uses strict exactness.
* In particular if `c` is regular and the slot further cut at `c` is
  guarded at cost `g`, there is a natural copy of identity operating at
  cost `g−c`.
* The special case in which one can do this with `g=0` amounts to
  transport by `c` being invertible (`Waive`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F G H I : Fabric R D} {K L M : Set D} {a b c d e r s t : D}

open Function

theorem Monic.pay_inj (hc : G.Monic K c) (h : r ≤ s) (h' : s ≤ r+c) :
    Injective (fun f : Op F G K r => f.pay h) := by
  intro f g eq
  apply Op.ext_min
  intro d
  ext x
  have u := add_le_add_right h d
  apply hc.inj_of u ((add_le_add_right h' d).trans (add_assoc ..).symm.le)
  rw [Op.post_apply, Op.post_apply]
  exact congrArg (fun i => (i.map (le_refl (d+s))).f x) eq

private theorem lift_exists {X Y Z : DC R} (i : Y ⟶d Z) (j : X ⟶d Z)
    (hi : Injective i.f) (hj : ∀ x, ∃ y, i.f y = j.f x) :
    ∃ k : X ⟶d Y, ∀ x, i.f (k.f x) = j.f x := by
  choose f hf using hj
  let u : X →ₗ[R] Y := {
    toFun := f
    map_add' := fun _ _ => hi (by rw [hf, map_add, map_add, hf, hf])
    map_smul' := fun _ _ => hi (by simp [hf])
  }
  have hu (x) : i.f (u x) = j.f x := hf x
  exact ⟨⟨u, fun _ => hi (by rw [← i.d_f, hu, hu, j.d_f]),
          fun _ _ => hi (by rw [← i.p_f, hu, hu, j.p_f])⟩, hu⟩

theorem exact_cut_add (F : Fabric R D) (K : Set D) (hc : 0 ≤ c) (d : D) :
    Function.Exact (F.up K (le_add_of_nonneg_right hc : d ≤ d+c)).f
      (F.cut K c (d+c)).f := by
  suffices ∀ a b (h : a ≤ b), a = b-c →
      Function.Exact (F.up K h).f (F.cut K c b).f from
    this d (d+c) _ (add_sub_cancel_right d c).symm
  rintro _ b _ rfl
  exact F.exact_cut K hc b

namespace Monic

theorem discount_exists (hc : G.Monic K c) (f : Op F G K r)
    (hf : f.cut (Set.subset_insert c K) = 0) :
    ∃ j : Op F G K (r-c), j.pay (sub_le_self _ hc.nonneg) = f := by
  let u (e : D) : e ≤ e+c := le_add_of_nonneg_right hc.nonneg
  have shift {d e : D} (h : d+(r-c) ≤ e) : d+r ≤ e+c :=
    sub_le_iff_le_add.mp ((add_sub_assoc ..).le.trans h)
  have step (d e : D) (h : d+(r-c) ≤ e) :=
    lift_exists (G.up K (u e)) (f.map (shift h)) (hc.inj_add e) (by
      intro x
      apply (G.exact_cut_add K hc.nonneg e _).mp
      rw [cut, ← f.cut_res_apply, hf]
      simp)
  choose g hg using step
  have pre {a d e : D} (h : a ≤ d) (k : d+(r-c) ≤ e) :
      (g _ _ k).comp (F.up K h) = g _ _ ((add_le_add_left h _).trans k) := by
    ext x
    apply hc.inj_add e
    rw [Hom.comp_f, LinearMap.comp_apply, hg, hg, f.pre_apply]
  have post {d e b : D} (h : d+(r-c) ≤ e) (k : e ≤ b) :
      (G.up K k).comp (g _ _ h) = g _ _ (h.trans k) := by
    ext x
    apply hc.inj_add b
    rw [Hom.comp_f, LinearMap.comp_apply, up_up,
      ← G.up_up K (u e) (add_le_add_left k c), hg, hg, f.post_apply]
  refine ⟨⟨fun h => g _ _ h, pre, post⟩, ?_⟩
  ext d e k x
  apply hc.inj_add e
  rw [f.post_apply]
  exact hg d e _ x

@[no_expose] def discount (hc : G.Monic K c) (f : Op F G K r)
    (hf : f.cut (Set.subset_insert c K) = 0) :
    Op F G K (r-c) :=
  (hc.discount_exists f hf).choose

theorem discount_pay (hc : G.Monic K c) (f : Op F G K r)
    (hf : f.cut (Set.subset_insert c K) = 0) :
    (hc.discount f hf).pay (sub_le_self _ hc.nonneg) = f :=
  (hc.discount_exists f hf).choose_spec

end Monic

theorem Guard.pay_zero (hg : G.Guard K c) (f : Op F G K r) (h : r+c ≤ s) :
    f.pay ((le_add_of_nonneg_right hg.nonneg).trans h) = 0 := by
  ext d e k x
  have u : d+r+c ≤ e := (add_assoc ..).le.trans ((add_le_add_right h _).trans k)
  have v : d+r ≤ e := (le_add_of_nonneg_right hg.nonneg).trans u
  rw [Op.pay_map, ← f.post_apply le_rfl v]
  exact hg.zero v u _

theorem Guard.op_zero (hg : G.Guard K 0) (f : Op F G K r) : f = 0 :=
  hg.pay_zero f (add_zero r).le

theorem Guard.cut_id (hg : F.Guard (insert c K) a) :
    ((Op.id F K).pay hg.nonneg).cut (Set.subset_insert c K) = 0 := by
  rw [Op.cut, Op.restrict_pay, Op.restrict_id]
  exact hg.pay_zero _ (zero_add a).le

/-- Relay the guard to an operator, by cancelling the regular cut. -/
def Monic.relay (hc : F.Monic K c) (hg : F.Guard (insert c K) a) :
    Op F F K (a-c) :=
  hc.discount _ hg.cut_id

theorem Monic.relay_pay (hc : F.Monic K c) (hg : F.Guard (insert c K) a) :
    (hc.relay hg).pay (sub_le_self _ hc.nonneg) = (Op.id F K).pay hg.nonneg :=
  hc.discount_pay _ hg.cut_id

namespace Op

/-- Operator that agrees with identity upon paying more. -/
structure Relay (f : Op F F K r) (a : D) : Prop where
  nonneg : 0 ≤ a
  cost : r ≤ a
  pay : f.pay cost = (Op.id F K).pay nonneg

namespace Relay

variable {f : Op F F K r}

theorem restrict (hf : f.Relay a) (h : F.Covers K L) : (f.restrict h).Relay a :=
  ⟨hf.nonneg, hf.cost, by rw [← restrict_pay, hf.pay, restrict_pay, restrict_id]⟩

theorem cut (hf : f.Relay a) (h : K ⊆ L) : (f.cut h).Relay a :=
  hf.restrict (F.covers_subset h)

theorem map (hf : f.Relay a) (h : d+r ≤ e) (k : d+a ≤ e) :
    f.map h = F.up K ((le_add_of_nonneg_right hf.nonneg).trans k) :=
  congrArg (fun i => i.map k) hf.pay

theorem pre (hf : f.Relay a) (h : b ≤ d) (k : d+r ≤ e) (u : b+a ≤ e) :
    (f.map k).comp (F.up K h) = F.up K ((le_add_of_nonneg_right hf.nonneg).trans u) :=
  (f.pre h k).trans (hf.map _ u)

theorem post (hf : f.Relay a) (h : d+r ≤ e) (k : e ≤ b) (u : d+a ≤ b) :
    (F.up K k).comp (f.map h) = F.up K ((le_add_of_nonneg_right hf.nonneg).trans u) :=
  (f.post h k).trans (hf.map _ u)

end Relay
end Op

theorem Monic.relay_ok (hc : F.Monic K c) (hg : F.Guard (insert c K) a) :
    (hc.relay hg).Relay a :=
  ⟨hg.nonneg, sub_le_self _ hc.nonneg, hc.relay_pay hg⟩

/-- Waivable cost. -/
structure Waive (F : Fabric R D) (K : Set D) (c : D) : Prop where
  nonneg : 0 ≤ c
  bij (d : D) : Bijective (F.up K (sub_le_self d nonneg)).f

theorem Op.Relay.waive {f : Op F F K r} (hf : f.Relay 0)
    (hc : 0 ≤ c) (hr : r ≤ -c) : F.Waive K c := by
  refine ⟨hc, fun d => ?_⟩
  have k : d+r ≤ d-c := by rw [sub_eq_add_neg]; exact add_le_add_right hr _
  let h := sub_le_self d hc
  let g := (f.map k).f
  constructor
  · have hg : LeftInverse g (F.up K h).f := fun x =>
      (congrArg (fun i => i.f x) (hf.pre h k (add_zero _).le)).trans (F.up_self ..)
    exact hg.injective
  · intro y
    exact ⟨g y, (congrArg (fun i => i.f y) (hf.post k h (add_zero _).le)).trans (F.up_self ..)⟩

theorem Monic.waive (hc : F.Monic K c) (hg : F.Guard (insert c K) 0) :
    F.Waive K c :=
  (hc.relay_ok hg).waive hc.nonneg (zero_sub _).le

theorem CRT.waive (h : F.CRT a b) : F.Waive {b} a := h.monic.waive h.guard

namespace Waive

theorem monic (h : F.Waive K c) : F.Monic K c :=
  ⟨h.nonneg, fun d => (h.bij d).1⟩

theorem guard (h : F.Waive K c) : F.Guard (insert c K) 0 := by
  refine ⟨le_rfl, fun d => ?_⟩
  rw [add_zero]
  intro x hx
  rw [← F.rf_zero _ d ⟨x,hx⟩, ← F.cut_rf]
  exact (F.exact_cut K h.nonneg d _).mpr ((h.bij d).2 _)

theorem restrict (h : F.Waive K c) (k : F.Covers K L) : F.Waive L c :=
  ((h.monic.relay_ok h.guard).restrict k).waive h.nonneg (zero_sub _).le

theorem cut (h : F.Waive K c) (k : K ⊆ L) : F.Waive L c :=
  h.restrict (F.covers_subset k)

theorem bij_of (h : F.Waive K c) (k : d ≤ e) (u : e ≤ d+c) :
    Bijective (F.up K k).f := by
  refine ⟨h.monic.inj_of k u, fun x => ?_⟩
  obtain ⟨y,rfl⟩ := (h.bij e).2 x
  exact ⟨_, F.up_up K (sub_le_iff_le_add.mpr u) k y⟩

theorem of_le (h : F.Waive K c) (ha : 0 ≤ a) (hac : a ≤ c) : F.Waive K a :=
  (h.monic.relay_ok h.guard).waive ha ((zero_sub _).le.trans (neg_le_neg hac))

theorem add (h : F.Waive K a) (k : F.Waive K b) : F.Waive K (a+b) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun d => ?_⟩
  have i : d-(a+b) ≤ d-a := sub_le_sub_left (le_add_of_nonneg_right k.nonneg) _
  have j := sub_le_self d h.nonneg
  have E : ((F.up K (i.trans j)).f : _ → _) =
      (F.up K j).f ∘ (F.up K i).f :=
    (funext (F.up_up K i j)).symm
  rw [E]
  exact (h.bij d).comp (k.bij_of i (sub_le_iff_le_add.mp (sub_sub _ _ _).le))

theorem zero (F : Fabric R D) (K : Set D) : F.Waive K 0 := by
  have : (Op.id F K).Relay 0 := ⟨le_rfl, le_rfl, rfl⟩
  exact this.waive le_rfl neg_zero.symm.le

def unpay (hc : G.Waive K c) (f : Op F G K r) (u : r ≤ s+c) : Op F G K s :=
  (hc.monic.discount f (hc.guard.op_zero _)).pay (sub_le_iff_le_add.mpr u)

theorem unpay_pay (hc : G.Waive K c) (f : Op F G K r)
    (u : r ≤ s+c) (h : s ≤ r) :
    (hc.unpay f u).pay h = f :=
  hc.monic.discount_pay f (hc.guard.op_zero _)

theorem pay_bij (hc : G.Waive K c) (h : r ≤ s) (u : s ≤ r+c) :
    Bijective (fun f : Op F G K r => f.pay h) :=
  ⟨hc.monic.pay_inj h u, fun f => ⟨_, hc.unpay_pay f u h⟩⟩

end Waive
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
