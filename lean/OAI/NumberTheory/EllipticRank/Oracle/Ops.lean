module
public import OAI.NumberTheory.EllipticRank.Oracle.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

/-!
## Reward arithmetic
-/

variable {G : Scale}

namespace Oracle
variable {S : Site}

variable {r s : Read} {m n : Menu} {x y : G.R}

theorem Safe.add (hr : Safe S G r) (hs : Safe S G s) : Safe S G (r+s) where
  guard l ω hw := by rw [Observer.eval_add]; trop only [hr.guard l ω hw, hs.guard l ω hw]
  const h w := by rw [Observer.eval_add,hr.const h w,hs.const h w,Arr.add_apply]

theorem Safe.smul (hr : Safe S G r) {a : ℝˢ} (nn : 0 ≤ a) (ha : Low G → Guarded a) :
    Safe S G (a • r) where
  guard l ω hw := by rw [Observer.eval_smul]; trop only [hr.guard l ω hw, nn, ha l]
  const h w := by rw [Observer.eval_smul,hr.const h w,Arr.smul_apply]

@[internal] def plus (m n : Menu) : Menu :=
  ★(fun f => ∃ r s, m r ∧ n s ∧ r+s = f)

theorem mem_plus : r ∈ plus m n ↔ ∃ a b, a ∈ m ∧ b ∈ n ∧ a+b = r := by
  standardize; rfl

theorem Offers.plus (om : Offers S m x) (on : Offers S n y) :
    Offers S (plus m n) (x+y) where
  safe _ h :=
    let ⟨a,b,ha,hb,e⟩ := mem_plus.mp h
    e ▸ (om.safe a ha).add (on.safe b hb)
  le _ h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := mem_plus.mp h
    rw [Observer.eval_add]
    exact (om.le a ha).add (on.le b hb)
  attain := by
    obtain ⟨a,ha,ea⟩ := om.attain
    obtain ⟨b,hb,eb⟩ := on.attain
    exact ⟨a+b, mem_plus.mpr ⟨_,_,ha,hb,rfl⟩, by rw [Observer.eval_add]; exact ea.add eb⟩

@[internal] def times (a : ℝˢ) (m : Menu) : Menu :=
  ★(fun f => ∃ r, m r ∧ a • r = f)

theorem mem_times {a : ℝˢ} : r ∈ times a m ↔ ∃ s ∈ m, a • s = r := by
  standardize; rfl

theorem Offers.times (om : Offers S m x) {a : ℝˢ} (ha : 0 ≤ a)
    (e : a =ₐ[G.v] y.val) :
    Offers S (times a m) (y*x) where
  safe _ h :=
    let ⟨s,hs,es⟩ := mem_times.mp h
    es ▸ (om.safe s hs).smul ha (fun l => l.guarded (by trop))
  le _ h := by
    obtain ⟨s,hs,rfl⟩ := mem_times.mp h
    rw [Observer.eval_smul]
    exact ((om.le s hs).mul_left_nonneg ha (by trop)).trans (e.mul_right x.mod).le
  attain := by
    obtain ⟨s,hs,es⟩ := om.attain
    refine ⟨a • s, mem_times.mpr ⟨_,hs,rfl⟩, ?_⟩
    rw [Observer.eval_smul]
    exact e.mul es (by trop) (by trop)

@[internal] def either (m n : Menu) : Menu := ★(fun r => m r ∨ n r)

theorem mem_either : r ∈ either m n ↔ r ∈ m ∨ r ∈ n := by standardize; rfl

theorem Offers.either (om : Offers S m x) (on : Offers S n y) :
    Offers S (either m n) (max x y) where
  safe r h := (mem_either.mp h).elim (om.safe r) (on.safe r)
  le r h := by
    rw [Scale.R.val_max]
    rcases mem_either.mp h with h|h
    · exact (om.le r h).trans (.of_le (le_max_left ..))
    · exact (on.le r h).trans (.of_le (le_max_right ..))
  attain := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      obtain ⟨r,hr,e⟩ := on.attain
      exact ⟨r, mem_either.mpr (.inr hr), e⟩
    · rw [max_eq_left h]
      obtain ⟨r,hr,e⟩ := om.attain
      exact ⟨r, mem_either.mpr (.inl hr), e⟩

end Oracle

namespace Reward
open Oracle

variable {I : Obj} {f g : I → G.R}

theorem add (hf : Reward f) (hg : Reward g) : Reward (fun i => f i + g i) :=
  let ⟨S,m,om⟩ := hf
  let ⟨T,n,on⟩ := hg
  of_menus (S.inter T) (fun i => plus (m i) (n i))
    (fun i => ((om i).left T).plus ((on i).right S))

theorem sub (hf : Reward f) (hg : Global g) : Reward (fun i => f i - g i) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg.reward

theorem mul_left (hf : Reward f) (hg : Global g) (nn : ∀ i, 0 ≤ g i) :
    Reward (fun i => g i * f i) :=
  let ⟨S,m,om⟩ := hf
  let ⟨r,hr,e⟩ := hg.lift_nonneg nn
  of_menus S (fun i => times (r i) (m i))
    (fun i => (om i).times (hr i) (e i))

theorem mul_right (hf : Reward f) (hg : Global g) (nn : ∀ i, 0 ≤ g i) :
    Reward (fun i => f i * g i) :=
  (hf.mul_left hg nn).congr fun _ => mul_comm ..

theorem const_mul (hf : Reward f) {x : G.R} (hx : 0 ≤ x) :
    Reward (fun i => x * f i) :=
  hf.mul_left (.const _) fun _ => hx

theorem mul_const (hf : Reward f) {x : G.R} (hx : 0 ≤ x) :
    Reward (fun i => f i * x) :=
  hf.mul_right (.const _) fun _ => hx

theorem max (hf : Reward f) (hg : Reward g) : Reward (fun i => max (f i) (g i)) :=
  let ⟨S,m,om⟩ := hf
  let ⟨T,n,on⟩ := hg
  of_menus (S.inter T) (fun i => either (m i) (n i))
    (fun i => ((om i).left T).either ((on i).right S))

end Reward

/-! ### Coarsening -/

open Oracle
variable {H : Scale} {I : Obj} {f : I → H.R} {g : I → G.R}

theorem Global.coarsen (hf : Global f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) :
    Global g :=
  let ⟨r,hr⟩ := hf
  ⟨r,fun i => by trop only [le, h i, hr i]⟩

theorem Reward.coarsen (hf : Reward f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) :
    Reward g := by
  by_cases l : Low H
  swap
  · exact ((hf.global_of_high l).coarsen le h).reward
  have l' : Low G := by trop only [le,l]
  obtain ⟨S,m,o⟩ := hf
  refine ⟨S,m,fun i => ⟨fun r hr => ?_,fun r hr => ?_,?_⟩⟩
  · exact ⟨fun _ => ((o i).safe r hr).guard l, fun n => (n l').elim⟩
  · trop only [le, h i, (o i).le r hr]
  · obtain ⟨r,hr,e⟩ := (o i).attain
    exact ⟨r,hr,by trop only [le, h i, e]⟩

end OAI.NumberTheory.RankCircuits.NSA
