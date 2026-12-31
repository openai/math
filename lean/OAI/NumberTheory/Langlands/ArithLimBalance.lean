module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Recover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Recovery by balancing a degree inequality

Suppose several sequences of degrees have rank-limit upper bounds from
relaxation. If their sum has a lower bound reaching the sum of the upper
bounds and not tending to minus infinity, all terms converge and are eventually
finite. We give binary operations to use this easily.
-/

public section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter Topology

variable {I : Type*}

/-- A nontop upper limit bound. -/
structure Under (U : UFrame I) (f : I → EReal) (x : EReal) : Prop where
  ne_top : x ≠ ⊤
  bound : ∃ y ≤ x, Tendsto f U.f (𝓝 y)

/-- Exact finite limit. -/
structure Balances (U : UFrame I) (f : I → EReal) (x : EReal) : Prop where
  ne_top : x ≠ ⊤
  ne_bot : x ≠ ⊥
  tendsto : Tendsto f U.f (𝓝 x)

variable {U : UFrame I} {f g : I → EReal} {x y : EReal}

private theorem addE (hf : Tendsto f U.f (𝓝 x)) (hg : Tendsto g U.f (𝓝 y))
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    Tendsto (fun i => f i + g i) U.f (𝓝 (x + y)) :=
  (EReal.continuousAt_add (p := (x,y)) (.inl hx) (.inr hy)).tendsto.comp (hf.prodMk_nhds hg)

theorem Balances.under (h : U.Balances f x) : U.Under f x :=
  ⟨h.ne_top, _, le_rfl, h.tendsto⟩

theorem Balances.add (hf : U.Balances f x) (hg : U.Balances g y) :
    U.Balances (fun i => f i + g i) (x + y) :=
  ⟨EReal.add_ne_top hf.ne_top hg.ne_top, EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot,hg.ne_bot⟩,
    addE hf.tendsto hg.tendsto hf.ne_top hg.ne_top⟩

theorem Balances.coe {g : I → ℝ} {a : ℝ} (hg : Tendsto g U.f (𝓝 a)) :
    U.Balances (fun i => g i) a :=
  ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.tendsto_coe.mpr hg⟩

theorem Balances.congr (hf : U.Balances f x) (h : f =ᶠ[U.f] g) :
    U.Balances g x :=
  ⟨hf.ne_top, hf.ne_bot, hf.tendsto.congr' h⟩

theorem Balances.eventually_ne_bot (h : U.Balances f x) :
    ∀ᶠ i in U.f, f i ≠ ⊥ :=
  h.tendsto.eventually (eventually_ne_nhds h.ne_bot)

namespace Under

theorem add (hf : U.Under f x) (hg : U.Under g y) :
    U.Under (fun i => f i + g i) (x + y) := by
  obtain ⟨_, hx, hx'⟩ := hf.bound
  obtain ⟨_, hy, hy'⟩ := hg.bound
  exact ⟨EReal.add_ne_top hf.ne_top hg.ne_top, _, add_le_add hx hy, addE hx' hy'
    (hx.trans_lt hf.ne_top.lt_top).ne (hy.trans_lt hg.ne_top.lt_top).ne⟩

/-- If matched from below then converges. -/
theorem match_lower (hf : U.Under f x) (hg : U.Balances g y)
    (h : ∀ᶠ i in U.f, g i ≤ f i) (hxy : x ≤ y) :
    U.Balances f x := by
  obtain ⟨z,hz,hz'⟩ := hf.bound
  have h' : y ≤ z := le_of_tendsto_of_tendsto hg.tendsto hz' h
  exact ⟨hf.ne_top, ne_bot_of_le_ne_bot hg.ne_bot (h'.trans hz),
    (hz.antisymm (hxy.trans h')) ▸ hz'⟩

/-- Balance of a sum forces balance of each summand. -/
theorem split (hf : U.Under f x) (hg : U.Under g y)
    (h : U.Balances (fun i => f i + g i) (x + y)) :
    U.Balances f x ∧ U.Balances g y := by
  obtain ⟨x',hx,hx'⟩ := hf.bound
  obtain ⟨y',hy,hy'⟩ := hg.bound
  have e := tendsto_nhds_unique (addE hx' hy'
    (hx.trans_lt hf.ne_top.lt_top).ne (hy.trans_lt hg.ne_top.lt_top).ne) h.tendsto
  obtain ⟨hx'',hy''⟩ := EReal.add_ne_bot_iff.mp h.ne_bot
  rcases hx.eq_or_lt with rfl | hx
  · rcases hy.eq_or_lt with rfl | hy
    · exact ⟨⟨hf.ne_top,hx'',hx'⟩,hg.ne_top,hy'',hy'⟩
    · have := EReal.add_lt_add_of_lt_of_le hy le_rfl hx'' hf.ne_top
      rw [add_comm, e, add_comm] at this
      exact this.false.elim
  · exact ((EReal.add_lt_add_of_lt_of_le' hx hy hy''
      (fun ht => (hg.ne_top ht).elim)).ne e).elim

end Under
end OAI.NumberTheory.Langlands.UFrame

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S}
variable {A : ∀ i, (R i).Bundle} {B : S.Bundle}
variable {b : Bridge p A B} {X : ∀ i, (A i).Cut} {Y : B.Cut}

theorem Recover.balances (h : b.Recover X Y) :
    U.Balances (fun i => (A i).d (X i)) (B.d Y) :=
  ⟨Bundle.d_ne_top _ _, Bundle.d_ne_bot.mpr h.rat, h.degree⟩

theorem Cut.recover_of_balances (h : b.Cut X Y)
    (hd : U.Balances (fun i => (A i).d (X i)) (B.d Y)) :
    b.Recover X Y :=
  ⟨h, Bundle.d_ne_bot.mp hd.ne_bot, hd.tendsto⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
