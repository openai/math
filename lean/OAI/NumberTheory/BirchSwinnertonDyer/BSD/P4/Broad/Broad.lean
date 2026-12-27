module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SwitchCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Narrowing at high wires

At high twists D, we can remove a fringe of short pins leaving small-width A,
with A+E wide for any finite list of requests (E,m) as long as m−width(E)
is small at x.

Also, wideness under rectangular joins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Filter
open Twist

variable {α I : Type} {b : Budget α} {c : α → ℝ}

namespace Broad

section high

variable [Finite I] (hc : Lin b.u c)

lemma cheap :
    Nimble.Cheap I (Ctrl b.u Seam) (Ctrl b.u ℝ) (hc.mult 1) := by
  let k : ℝ := Nat.card I + 1
  have hk : 0 < k := by unfold k; positivity
  let d := hc.mult k⁻¹
  have pos (i) : 0 < d i := mul_pos (inv_pos.mpr hk) (Real.exp_pos _)
  apply Nimble.Cheap.of_allowance d (fun i => (pos i).le)
  · intro i
    change (Nat.card I) • (k⁻¹ * Real.exp (c i)) ≤ 1 * Real.exp _
    rw [nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← div_eq_mul_inv, div_le_one hk]
    exact le_add_of_nonneg_right zero_le_one
  · intro s
    apply Ctrl.exists_allowance_le s pos
    refine (hc.neg.exp.mul (ExpLin.const _ k)).congr fun _ => ?_
    simp [d,Real.exp_neg]

lemma wide_high (m : I → Ctrl b.u ℝ) :
    ∀ᶠ D in (Dial.ord b I).rays.high, D.WideWith m := by
  rw [Dial.ord_rays]
  exact Atlas.wideWith_high ..

lemma width_high (x : I) (w : Ctrl b.u ℝ) :
    ∀ᶠ D in (Dial.ord b I).rays.high, w ≤ D.width x :=
  (wide_high (fun _ => w)).mono fun _ h => h.le_width x

lemma nimble_shift_high (x : I) (E : OTb b I) (m : I → Ctrl b.u ℝ) :
    ∀ᶠ D in (Dial.ord b I).rays.high, (D+E).Nimble x m (hc.mult 1) := by
  rw [Dial.ord_rays, RayData.eventually_high]
  intro D C
  obtain ⟨w,hw,h⟩ := (cheap hc).gain (D+E) x m
  filter_upwards [eventually_ge_atTop w] with w' hw'
  rw [add_right_comm]
  exact h _ (Atlas.null_bump _ _ _)
    (fun _ _ => hw'.trans (Atlas.le_width_bump _ _ (hw.trans hw') _))

lemma nimble_high (x : I) (m : I → Ctrl b.u ℝ) :
    ∀ᶠ D in (Dial.ord b I).rays.high, D.Nimble x m (hc.mult 1) := by
  simpa using nimble_shift_high hc x 0 m

include hc in
lemma fan_many {T : Type*} [Finite T] {x : I}
    (E : T → OTb b I) (m : T → I → Ctrl b.u ℝ)
    (h : ∀ t, Slate c (m t x - (E t).width x)) :
    ∀ᶠ D in (Dial.ord b I).rays.high,
      ∃ f : Fringe b, ∃ A N, f.Fan x A N D ∧
        Slate c (A.width x) ∧ Slate (c ∘ f.drop) (N.width x) ∧
        (∀ t, (A + E t).WideWith (m t)) := by
  choose s _ hs using fun t => (h t).fits hc
  obtain ⟨S,hS⟩ := (Set.finite_range s).bddAbove
  have hw : ∀ᶠ D in (Dial.ord b I).rays.high,
      ∀ t, (D+E t).Nimble x (m t) (hc.mult 1) :=
    eventually_all.mpr fun t => nimble_shift_high hc x (E t) (m t)
  filter_upwards [hw,width_high x (hc.mult S + hc.mult 1)] with D hn hd
  obtain ⟨f,A,N,fan,ha,he⟩ := Fringe.exists_fan hd hc
  have sa : Slate c (A.width x) := ha ▸ (Slate.mult hc S).add (Slate.mult hc 1)
  refine ⟨f,A,N,fan,sa,?_,fun t => ?_⟩
  · rw [fan.widthN]
    exact (sa.add (z := f.depth) ⟨1,by simpa⟩).reindex f.drop f.lin
  · apply ((fan.shift _).nimbleA (hn t)).wide
    rw [width_add, Pi.add_apply, ha, add_right_comm (hc.mult S)]
    exact add_le_add_left (sub_le_iff_le_add.mp ((hs t).trans
      (hc.mult.monotone' (hS (Set.mem_range_self t))))) _

variable {x : I} {m n : I → Ctrl b.u ℝ}

include hc

lemma fan (hm : Slate c (m x)) :
    ∀ᶠ D in (Dial.ord b I).rays.high,
      ∃ f : Fringe b, ∃ A N, f.Fan x A N D ∧
        Slate (c ∘ f.drop) (N.width x) ∧ A.WideWith m := by
  filter_upwards [fan_many hc (x := x) (fun _ : Unit => 0) (fun _ => m) (by simpa)] with D h
  obtain ⟨f,A,N,F,_,hn,hw⟩ := h
  exact ⟨f,A,N,F,hn,by simpa using hw ()⟩

lemma fan_pair (hm : Slate c (m x)) (hn : Slate c (n x)) :
    ∀ᶠ D in (Dial.ord b I).rays.high,
      ∃ f : Fringe b, ∃ A N, f.Fan x A N D ∧
        Slate (c ∘ f.drop) (N.width x) ∧ A.WideWith m ∧ A.WideWith n := by
  filter_upwards [fan hc (x := x) (m := m ⊔ n) (hm.sup hn)] with D h
  obtain ⟨f,A,N,F,hN,ha⟩ := h
  exact ⟨f,A,N,F,hN,ha.mono le_sup_left,ha.mono le_sup_right⟩

lemma fan_mark {T p : OTb b I} (hm : Slate c (m x)) (hn : Slate c (n x))
    (hp : Slate c (p.width x)) (hT : Slate c (-(T.width x))) :
    ∀ᶠ D in (Dial.ord b I).rays.high,
      ∃ f : Fringe b, ∃ A N, f.Fan x A N D ∧
        Slate (c ∘ f.drop) (N.width x) ∧ A.WideWith m ∧
        (N + f.up T).WideWith (f.dup ∘ n) ∧
        (N + f.up T - f.up p).WideWith (f.dup ∘ n) := by
  let E : Option Bool → OTb b I
    | none => 0
    | some true => T
    | some false => T-p
  let k : Option Bool → I → Ctrl b.u ℝ
    | none => m
    | some _ => n
  have se : ∀ t, Slate c (k t x - (E t).width x) := by
    rintro (_|(_|_))
    · simpa [E,k]
    · change Slate c (n x - (T-p).width x)
      rw [width_sub, Pi.sub_apply, sub_sub_eq_add_sub]
      exact (hn.add hp).add hT
    · simpa [E,k,sub_eq_add_neg] using hn.add hT
  filter_upwards [fan_many hc E k se] with D h
  obtain ⟨f,A,N,F,_,hN,hw⟩ := h
  refine ⟨f,A,N,F,hN,by simpa [E,k] using hw none,
    (F.shift _).wideN (hw (some true)), ?_⟩
  rw [add_sub_assoc, ← map_sub]
  exact (F.shift _).wideN (hw (some false))

end high

section widen

variable {k : Letter → ℝ}
  {J K : Type} {w : α → Wrd I} {z : α → Wrd J}
  {D : OTb b I} {E : OTb b J} {r : Ctrl b.u Pole}
  {hw : WrdCtrl b.u w} {hz : WrdCtrl b.u z}

lemma wide_inflate (f : I ↪ K) (hr : 0 ≤ mass r)
    (h : D.WideWith (hw.tab k)) :
    (D.inflate r f).WideWith ((hw.reaxis fun _ => f).tab k) := by
  apply (wideWith_inflate_iff ..).mpr
  exact ⟨h.mono (fun _ => (hw.tab_reaxis ..).le),
    fun _ hx => le_trans (hw.tab_off _ hx).le hr⟩

lemma wide_stack (f : I ↪ K) (g : J ↪ K) (hd : Disjoint (Set.range f) (Set.range g))
    (hr : 0 ≤ mass r) (h : D.WideWith (hw.tab k)) (h' : E.WideWith (hz.tab k)) :
    ((D.inflate r f).boxplus r (E.inflate r g)).WideWith
      (((hw.reaxis fun _ => f).mul (hz.reaxis fun _ => g)).tab k) := by
  obtain ⟨l,r',off⟩ := hw.tab_stack k hz f g hd
  exact WideWith.boxplus_inflate _ _ hd _ (h.mono l.le) (h'.mono r'.le)
    (fun _ hx hy => le_trans (off _ hx hy).le hr)

end widen

end Broad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
