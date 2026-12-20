module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Reindex
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Fast
public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Row

/-!
# Estimates using overconvergence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open La Depth Fleet OAI.NumberTheory.Transcendence ModPower HahnSeries LaurentSeries

variable {p : ℕ} [Fact p.Prime] {I : Type}

lemma first_order {x : Fleet p I} {d : I → ℕ} (e : big p d ∣ x) (b : ℕ) :
    ∀ᶠ t : Tick in fast, ∀ i : I, t.j ≤ d i + b →
      HasOrder (rLfn p t.n (out p i x)) ((3*t.j/4:ℕ):ℤ) := by
  obtain ⟨y,rfl⟩ := e
  obtain ⟨C,h⟩ := bound p y
  filter_upwards [fast_enough 4 C b] with t ht i le
  rw [map_mul,map_mul,out_big,rLfn_mon]
  exact ((hasOrder_single ..).mul (h t.n i)).mono (by omega)

lemma second_order {x : Fleet p I} {d : I → ℕ} (e : big p d ^ 2 ∣ x) (b : ℕ) :
    ∀ᶠ t : Tick in fast, ∀ i : I, t.j ≤ d i + b →
      HasOrder (rLfn p t.n (out p i x)) (t.j+1:ℤ) := by
  obtain ⟨y,rfl⟩ := e
  obtain ⟨C,h⟩ := bound p y
  filter_upwards [fast_enough 4 C (b+1)] with t ht i le
  rw [sq,mul_assoc]
  simp only [map_mul,out_big,rLfn_mon]
  exact ((hasOrder_single ..).mul ((hasOrder_single ..).mul (h t.n i))).mono (by omega)

def shine (t : Tick) (x : Lf p) (s : k p) : Prop :=
  HasOrder (rLfn p t.n x) t.j ∧ digit p t.pos ((rLfn p t.n x).coeff t.j) = s

lemma shining (t : Tick) (y : O (W p)) :
    shine t (CP.of p (invU _ (u _ ^ t.j * y)))
      (PowerSeries.constantCoeff (PowerSeries.map (rW p) y)) := by
  rw [shine,map_mul,show invU (W p) (u _ ^ t.j) = single (t.j : ℤ) 1 from ofPowerSeries_X_pow _,
    rLfn_of,map_mul,Lmap_single,map_one]
  refine ⟨((hasOrder_single ..).mul (order_Lmap _ (hasOrder_coe y))).mono (by omega), ?_⟩
  rw [coeff_single_mul,one_mul,sub_self,coeff_Lmap,digit_mk]
  simp [invU, PowerSeries.coeff_coe]
  exact (MvPowerSeries.constantCoeff_map ..).symm

lemma shine.congr {t : Tick} {x y : Lf p} {s} (h : shine t x s)
    (e : HasOrder (rLfn p t.n (y-x)) (t.j+1:ℤ)) : shine t y s := by
  rw [← sub_add_cancel y x,shine,map_add]
  exact ⟨(e.mono (by omega)).add h.1, by
    rw [coeff_add,e.coeff_eq_zero (by omega),zero_add,h.2]⟩

lemma ticket (b : ℕ) (d : I → ℕ) (z : I → O (k p)) :
    ∃ x : Fleet p I,
      (∀ i, Lmap (ev i) (reduction p I x) = invU _ (u _ ^ b * z i)) ∧
      (∀ y, big p d ^ 2 ∣ y - big p d * x →
        ∀ᶠ t : Tick in fast, ∀ i, t.j = d i + b →
          shine t (out p i y) (PowerSeries.constantCoeff (z i))) := by
  choose y e using fun i => PowerSeries.map_surjective _ (reduction_rW p).surjective (z i)
  let x := of p I (invU _ (pack (fun i => u (W p)^b * y i)))
  have hx i : out p i x = CP.of p (invU _ (u _ ^ b * y i)) := by
    unfold x
    rw [out_of,Lmap_invU_apply,map_pack]
  refine ⟨x, fun i => ?_,fun a ha => ?_⟩
  · rw [reduction_out,hx,rLf_of,Lmap_invU_apply]
    simp [u,e]
  · filter_upwards [second_order ha b] with t h i hi
    apply shine.congr (x := out p i (big p d * x)) _ (by rw [← map_sub]; exact h _ hi.le)
    rw [map_mul,out_big,hx,mon,← map_mul,← e]
    have u' : single (d i : ℤ) (1:W p) = invU _ (u _ ^ d i) := (ofPowerSeries_X_pow _).symm
    rw [u',← map_mul,← mul_assoc, ← pow_add, ← hi]
    exact shining t _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
