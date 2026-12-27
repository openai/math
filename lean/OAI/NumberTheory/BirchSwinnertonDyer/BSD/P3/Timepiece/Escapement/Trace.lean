module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Wash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Shunt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Reprint

/-!
# Spectator slicing for frozen ideals
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open BSDSpec.Timepiece.Comb Trio Ramp Filter
open scoped Topology

namespace Drama

private theorem push_le_of_limit {C : Type*} [Category* C] [Abelian C] [SharedCat.Length C]
    {X Y : C} {k : ℕ → Subobject X} {K} {l : ℕ → Subobject Y} {L}
    (hk : Tendsto k atTop (𝓝 K)) (hl : Tendsto l atTop (𝓝 L))
    {f : X ⟶ Y} (h : ∀ n, (k n).push f ≤ l n) : K.push f ≤ L :=
  le_of_tendsto_of_tendsto (((SharedCat.continuous_push f).tendsto K).comp hk) hl
    (Eventually.of_forall h)

variable [R.World] [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]
variable (A : Drama R z c p n) (B : Block z I) (D : Block z J)
variable (u : I → Wet R p) (w : J → Wet R p) (e : I ↪ J)

abbrev pageIce (i j : I) (X Y : Fob p) (m : ℕ → Prof p) : (A.album B u).Folio :=
  fun b d => A.ice B i j X Y m (State.canvas u (parcel b d))

section
variable {B D u w e}
variable (h : B.Sub e D) (small : Trio.Small e) (eq : u = w ∘ e)
variable {i j : I} {X Y : Fob p} (ne : i ≠ j) (hi : u i = X.wet R) (hj : u j = Y.wet R)
variable {m : ℕ → Prof p} {r} (hm : Tight m r)

include h small eq ne hi hj hm

theorem reprint_pageIce (b d) :
    A.Reprint B D u w e b d
      (A.pageIce B u i j X Y m (b ∘ e) (d ∘ e))
      (A.pageIce D w (e i) (e j) X Y m b d) := by
  subst u
  have small_limit := A.canvas_limit B (parcel (b ∘ e) (d ∘ e)) ne hi hj hm
  have big_limit := A.canvas_limit D (parcel b d) (e.injective.ne ne)
    (show w (e i) = _ from hi) hj hm
  constructor
  · intro k hk
    obtain ⟨s⟩ := A.shunt w (parcel b d) k h small (fun a ha => (hk a ha).covers)
    exact ⟨s.send, push_le_of_limit small_limit big_limit (fun _ => s.send_sync ..), s.send_read⟩
  · intro k hk
    obtain ⟨s⟩ := A.shunt w (parcel b d) k h small (fun a ha => (hk a ha).covers)
    exact ⟨s.take, push_le_of_limit big_limit small_limit (fun _ => s.take_sync ..), s.take_read⟩

/-- The large ideal is exactly extension using spectator cells, tested on arrays. -/
theorem load_mem_pageIce (v : Series J (W R c n)) (b d) :
    A.load D w b d v ∈ A.pageIce D w (e i) (e j) X Y m b d ↔
    ∀ k, Beside e b d k →
      A.load B u (b ∘ e) (d ∘ e) (Series.slice e k v) ∈
        A.pageIce B u i j X Y m (b ∘ e) (d ∘ e) := by
  have p := A.reprint_pageIce h small eq ne hi hj hm b d
  exact ⟨fun a _ => p.slice a, p.together⟩

end
end Drama

namespace Trio

section
variable {C : Type*} [Category* C] [Abelian C] {W : C}
variable (e : I ↪ J) {b : Cell J} {v : Series J W} (hv : v.Above b)

include hv

theorem above_slice (k) : (Series.slice e k v).Above (b ∘ e) := by
  intro a h i
  have hj := hv (plug e k a) h (e i)
  rwa [plug_apply] at hj

theorem above_act_onAxes {x : LM I (End W)}
    (h : ∀ u, u.Above (b ∘ e) → (x.act u).Above (b ∘ e)) :
    ((onAxes e x).act v).Above b := by
  intro j hj
  have hj' : x.act (Series.slice e j v) (j ∘ e) ≠ 0 := by
    rw [← LM.slice_act_onAxes, Series.slice_apply, plug_self]
    exact hj
  intro a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨i,rfl⟩ := ha
    exact h _ (above_slice e hv j) _ hj' i
  · by_contra hn
    have hz : Series.slice e j v = 0 := by
      ext k
      exact hv.eq_zero (i := plug e j k) fun le =>
        hn ((le a).trans_eq (off_plug e j k a ha))
    rw [hz, map_zero] at hj'
    exact hj' rfl

end
end Trio

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
