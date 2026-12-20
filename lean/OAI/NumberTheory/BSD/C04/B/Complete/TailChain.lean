module

public import OAI.NumberTheory.BSD.C03.LimitComplete.Defs
import OAI.NumberTheory.BSD.C03.Interval

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04.TailData
open AC
open Bundle.Hom (comp_assoc id_comp comp_id)

structure Chain (A : AC) where
  x : ℕ → A.Bundle
  u {n m} (h : n ≤ m) : x n ⟶ᵦ x m
  refl (n) : u (le_refl n) = (x n).id
  trans {n m k} (h : n ≤ m) (k' : m ≤ k) :
    u k' ∘ᵦ u h = u (h.trans k')

namespace Chain

variable {A : AC}

structure Limit (c : Chain A) where
  y : A.Bundle
  j (n) : c.x n ⟶ᵦ y
  compat {n m} (h : n ≤ m) : j m ∘ᵦ c.u h = j n
  bij : ∀ᶠ n in atTop, Bijective (j n).fiber
  tendsto : Tendsto (fun n => (c.x n).mass) atTop (𝓝 y.mass)

theorem exists_limit (c : Chain A) [A.ChainComplete]
    (h : ∀ᶠ n in atTop, ∀ m (h : n ≤ m), Bijective (c.u h).fiber)
    {x : ℝ} (lim : Tendsto (fun n => (c.x n).mass) atTop (𝓝 x)) :
    Nonempty (Limit c) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.and (lim.eventually (ge_mem_nhds (show x < x+1 by linarith))))
  let s (n : ℕ) := max N n
  have hs : Monotone s := fun _ _ h => max_le_max le_rfl h
  obtain ⟨y,g,hg,step,lim'⟩ := ChainComplete.bundle
    (fun n => c.x (s n)) (fun n => c.u (hs (Nat.le_succ n)))
    (fun n => (hN _ (le_max_left N n)).1 ..)
    (by
      refine ⟨x+1, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact (hN _ (le_max_left N n)).2)
  let j (n : ℕ) := g n ∘ᵦ c.u (le_max_right N n)
  have succ (n : ℕ) : j (n+1) ∘ᵦ c.u (Nat.le_succ n) = j n := by
    dsimp only [j]
    rw [← step n, comp_assoc, c.trans, comp_assoc, c.trans]
  refine ⟨⟨y, j, ?_, ?_, ?_⟩⟩
  · intro n m h
    induction m, h using Nat.le_induction with
    | base => rw [c.refl, comp_id]
    | succ m h ih =>
      rw [← c.trans h (Nat.le_succ _), ← comp_assoc, succ, ih]
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact (hg n).comp ((hN n hn).1 _ (le_max_right ..))
  · apply lim'.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    change (c.x (max N n)).mass = _
    rw [max_eq_right hn]

namespace Limit

variable {c : Chain A} (l : Limit c)

theorem ext {Y : A.Bundle} (f g : l.y ⟶ᵦ Y)
    (h : ∀ n, f ∘ᵦ l.j n = g ∘ᵦ l.j n) : f = g := by
  obtain ⟨n, hn⟩ := l.bij.exists
  exact ((l.j n).cancel_right_fiber hn.2).mp (h n)

private theorem price_of_inj {X Y : A.Bundle} (f : X ⟶ᵦ Y) (hi : Injective f.fiber) :
    X.mass ≤ Y.price f.fiber.range := by
  have h := f.mass_le_price
  rwa [Hom.ker_eq_bot.mpr hi, Bundle.price_bot, zero_add] at h

private theorem descent {X Y Z : A.Bundle} (f : X ⟶ᵦ Y) (g : X ⟶ᵦ Z)
    (hf : Bijective f.fiber)
    (hm : Y.mass ≤ (Y ×ᵦ Z).price (f.prod g).fiber.range) :
    ∃ a, a ∘ᵦ f = g := by
  let r := f.prod g
  let S := (Y ×ᵦ Z).sub _ r.good_range
  let i : S ⟶ᵦ Y ×ᵦ Z := (Y ×ᵦ Z).incl _ r.good_range
  let k := r.restrict r.good_range le_rfl
  have hik : i ∘ᵦ k = f.prod g := r.incl_restrict _ _
  let p : S ⟶ᵦ Y := Y.fst Z ∘ᵦ i
  let q : S ⟶ᵦ Z := Y.snd Z ∘ᵦ i
  have hp : p ∘ᵦ k = f := by dsimp only [p]; rw [comp_assoc, hik, Bundle.fst_prod]
  have hq : q ∘ᵦ k = g := by dsimp only [q]; rw [comp_assoc, hik, Bundle.snd_prod]
  have hs : Surjective p.fiber := by
    intro y
    obtain ⟨x,rfl⟩ := hf.2 y
    exact ⟨k.fiber x, congrArg (fun a => a.fiber x) hp⟩
  have hi : Injective p.fiber := by
    refine Hom.rk_eq_src.mp (le_antisymm (Hom.rk_le_src _) ?_)
    rw [Hom.rk_of_surjective hs, ← Hom.rk_of_surjective hf.2, Hom.rk_of_injective hf.1]
    change S.rank ≤ X.fiber.vol
    dsimp only [S]; rw [Bundle.rank_sub]
    exact r.fiber.rk_le_src
  have hb : Bijective p.obj := by
    refine p.bijective_iff.mpr ⟨p.isStrict_iff_le.mpr ?_, hi, hs⟩
    rw [Hom.ker_eq_bot.mpr hi, Hom.range_eq_top.mpr hs, Bundle.price_bot, Bundle.price_top,
        zero_add]
    exact hm
  obtain ⟨a, ha⟩ := p.exists_desc hb.2 q (by rw [Hom.ker_eq_bot.mpr hi]; exact bot_le)
  exact ⟨a, by rw [← hp, ← comp_assoc, ha, hq]⟩

theorem exists_desc {Y : A.Bundle} (g : ∀ n, c.x n ⟶ᵦ Y)
    (comm : ∀ {n m} (h : n ≤ m), g m ∘ᵦ c.u h = g n) :
    ∃ a, ∀ n, a ∘ᵦ l.j n = g n := by
  let S n := (l.j n).prod (g n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp l.bij
  have hu {m} (h : N ≤ m) : Surjective (c.u h).fiber := by
    intro x
    obtain ⟨y,hy⟩ := (hN N le_rfl).2 ((l.j m).fiber x)
    rw [← l.compat h] at hy
    exact ⟨y,(hN m h).1 hy⟩
  have hm : l.y.mass ≤ (l.y ×ᵦ Y).price (S N).fiber.range := by
    apply le_of_tendsto l.tendsto
    filter_upwards [eventually_ge_atTop N] with m h
    have e : S m ∘ᵦ c.u h = S N := by
      dsimp only [S]
      apply Bundle.prod_ext
      · rw [← comp_assoc, Bundle.fst_prod, Bundle.fst_prod, l.compat]
      · rw [← comp_assoc, Bundle.snd_prod, Bundle.snd_prod, comm]
    rw [← e, Bundle.Hom.comp_fiber, Hom.range_comp, Hom.range_eq_top.mpr (hu h), Hom.map_top]
    exact price_of_inj _ (fun _ _ e => (hN m h).1 (congrArg Prod.fst e))
  obtain ⟨a,ha⟩ := descent _ _ (hN N le_rfl) hm
  refine ⟨a, fun n => ?_⟩
  rcases le_total n N with h|h
  · rw [← l.compat h, ← comp_assoc, ha, comm]
  · apply ((c.u h).cancel_right_fiber (hu h)).mp
    rw [comm, comp_assoc, l.compat, ha]

variable {d : Chain A} (r : Limit d)

def map (f : ∀ n, c.x n ⟶ᵦ d.x n) : l.y ⟶ᵦ r.y :=
  Classical.epsilon fun a => ∀ n, a ∘ᵦ l.j n = r.j n ∘ᵦ f n

theorem map_j (f : ∀ n, c.x n ⟶ᵦ d.x n)
    (comm : ∀ {n m} (h : n ≤ m), f m ∘ᵦ c.u h = d.u h ∘ᵦ f n) :
    ∀ n, l.map r f ∘ᵦ l.j n = r.j n ∘ᵦ f n :=
  Classical.epsilon_spec (l.exists_desc (fun n => r.j n ∘ᵦ f n)
    (fun h => by rw [comp_assoc, comm, ← comp_assoc, r.compat]))

end Limit

end Chain

end OAI.NumberTheory.BSD.C04.TailData
