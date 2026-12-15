module

public import OAI.NumberTheory.Beal.Segre.Read

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Cone ProbeCalculus Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {g : Angle} {R S : ι → Type}
variable [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
variable [∀ i, CommRing (S i)] [∀ i, Finite (S i)]

abbrev Base (W : World L) (J : Sector) (x : W.Val R) :=
  W.Has (Probe.tap 0 : Probe L J R) x

abbrev labelAll (W : World L) {n : ℕ} (label : ∀ i, S i → R i)
    (y : Vector W n S) : Vector W n R :=
  fun z w i => label z (y z w i)

structure Twin (n : ℕ) (A : Sides L g R) (B : Sides L g S)
    (P : Probe L g.all R) (Q : Probe L g.all S) (label : ∀ i, S i → R i) : Prop where
  match_cap (b : Bool) : (A b).defect (Probe.tap 0) ≤ (B b).defect (Probe.tap 0)
  recover (W : World L) (b : Bool) (y : W.Val S) :
    Base W (g.side b) y →
    W.Has (A b) (fun z w => label z (y z w)) → W.Has (B b) y
  mul (W : World L) (b : Bool) (x y : W.Val R) :
    W.Has (A b) x → Base W (g.side (!b)) y → W.Has P (x*y)
  descend (W : World L) (y : Vector W n S) (k : Fin (2*n-1)) :
    W.Assigns (envs g n S) y → W.Has Q (prodCoeff W y k) →
    W.Has P (prodCoeff W (labelAll W label y) k)

lemma base_map {W : World L} {J : Sector} {y : W.Val S} (h : Base W J y) (f : ∀ z, S z → R z) :
    Base W J (fun z w => f z (y z w)) := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp h
  exact World.has_tap.mpr ⟨ht.map f, ha.map f⟩

namespace Twin

variable {n : ℕ} {A : Sides L g R} {B : Sides L g S}
  {P : Probe L g.all R} {Q : Probe L g.all S} {label : ∀ i, S i → R i}
  (h : Twin n A B P Q label)
include h

private lemma see_output {W : World L} {x : Vector W n R} {y : Vector W n S}
    (hx : W.Assigns (envs g n R) x) (hy : W.Sees (outputs g n Q) y)
    (he : W.Sees (inputs g n A) (x - labelAll W label y)) :
    W.Sees (outputs g n P) x := by
  let z := labelAll W label y
  have H (i) : W.Has (A i.1) (get W x i - get W z i) := (sees_inputs.mp he).2 i
  refine sees_outputs.mpr ⟨hx, fun k => ?_⟩
  have hm : W.Has P (prodCoeff W z k) :=
    h.descend W y k hy.assigns ((sees_outputs.mp hy).2 k)
  rw [← sub_add_cancel (prodCoeff W x k) (prodCoeff W z k)]
  refine World.Has.add ?_ hm
  refine has_coeff_diff (fun i j => ?_) k
  have hid (a b c d : W.Val R) : a*b-c*d = (a-c)*b+(b-d)*c := by ring
  rw [hid]
  exact (h.mul W false _ _ (H (false,i)) (assigns_iff.mp hx (true,j))).add
    (h.mul W true _ _ (H (true,j)) (base_map (assigns_iff.mp hy.assigns (false,i)) label))

private lemma see_recovery {W : World L} {x : Vector W n R} {y : Vector W n S}
    (hy : W.Assigns (envs g n S) y) (hx : W.Sees (inputs g n A) x)
    (he : W.Sees (inputs g n A) (x - labelAll W label y)) :
    W.Sees (inputs g n B) y := by
  let z := labelAll W label y
  refine sees_inputs.mpr ⟨hy, fun i => h.recover W i.1 _ (assigns_iff.mp hy i) ?_⟩
  change W.Has (A i.1) (get W z i)
  rw [← sub_sub_cancel (get W x i) (get W z i)]
  exact ((sees_inputs.mp hx).2 i).sub ((sees_inputs.mp he).2 i)

theorem compare : (outputs g n P).cost ≤ (outputs g n Q).cost := by
  let X := envs g n R
  let Y := envs g n S
  let XY := fun z => (X z).prod (Y z)
  let f (z : ι) (p : (Bool × Fin n → R z) × (Bool × Fin n → S z)) :=
    fun i => p.1 i - label z (p.2 i)
  have hf : ∀ᶠ z in u, (XY z).Local (X z) (f z) := .of_forall fun z _ _ _ h i hi =>
    congrArg₂ (· - label z ·) (h.1 i hi) (h.2 i hi)
  let D : Read L XY := (inputs g n A).comap f
  let Q' : Read L XY := (outputs g n Q).right X
  have hd : D.UB ⊥ (inputs g n A).cost := by
    have h₁ := (inputs_ub (n := n) A).comap hf
    rw [Read.comap_bot hf] at h₁
    exact h₁
  have hp : (outputs g n P).left Y ≤ D ⊔ Q' := by
    refine Read.le_iff.mpr fun W p hp => World.sees_left.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hy⟩ := World.sees_sup.mp hp
    exact h.see_output (World.assigns_prod.mp hp.assigns).1 (World.sees_right.mp hy).2
      ((World.sees_comap hf).mp he).2
  have hb : (inputs g n B).right X ≤ D ⊔ Q' ⊔ (inputs g n A).left Y := by
    refine Read.le_iff.mpr fun W p hp => World.sees_right.mpr ⟨hp.assigns, ?_⟩
    obtain ⟨he,hx⟩ := World.sees_sup.mp hp
    exact h.see_recovery (World.assigns_prod.mp hp.assigns).2 (World.sees_left.mp hx).2
      ((World.sees_comap hf).mp (World.sees_sup.mp he).1).2
  apply le_of_add_le_add_right
  refine (Read.cost_decouple' hp _ hb).trans ((hd.bound Q').trans ?_)
  rw [bot_sup_eq, show Q'.cost = _ from Read.cost_right ..]
  rw [inputs_cost, inputs_cost]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => h.match_cap _)

end Twin
end OAI.NumberTheory.Beal.Segre
