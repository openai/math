module

public import OAI.NumberTheory.EllipticRank.ANG.Raw.Price
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Chart

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits
open Config DeskTheory DeskTheory.Proof
open Flow (Test)
open Filter
open scoped Topology

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {α A B D : Type}

open Wind
variable {ι : Type} [Fintype ι]

variable (a : Chart S ι) (f : α → A)

abbrev tap (a : Chart S ι) (f : α → A) (p : Face ι) : Config S K α :=
  record (here a p) f

section
omit [NumberField K]

lemma scale_tap {s : ℝ} (hs : 0 ≤ s) (p) :
    scale s (tap (K := K) a f p) = tap a f (s • p) := by
  rw [tap,tap,scale_record,here,here,map_smul,a.site_smul hs]

lemma mix_tap {s : ℝ} (p q : Face ι) :
    Mix s (tap (K := K) a f p) (tap a f q) (tap a f ((1-s) • p + s • q)) := by
  simp only [tap,here,map_add,map_smul]
  exact .record _ (.apt ..)

lemma push_tap (p q : Face ι) :
    Push (tap (K := K) a f p) (tap a f q) (tap a f (p+q)) := by
  intro s hs
  have hp := sub_pos.mpr hs.2
  rw [scale_tap _ _ (inv_pos.mpr hp).le, scale_tap _ _ (inv_pos.mpr hs.1).le,
    show p+q = (1-s) • ((1-s)⁻¹ • p) + s • (s⁻¹ • q) by
      rw [smul_inv_smul₀ hp.ne',smul_inv_smul₀ hs.1.ne']]
  exact mix_tap ..

end

def solo (x : Station C α) (a : Chart S ι) (f : α → A) (p : Face ι) :=
  x.reel.price .cold (tap a f p)

variable (x : Station C α)

lemma solo_nonneg (p) : 0 ≤ solo x a f p := x.ready.roll.nonneg good_record

lemma solo_smul {s : ℝ} (hs : 0 ≤ s) (p) :
    solo x a f (s • p) = s * solo x a f p := by
  rw [solo, ← scale_tap _ _ hs,x.ready.scale good_record hs,solo]

lemma solo_zero : solo x a f 0 = 0 := by simpa using solo_smul a f x le_rfl 0

lemma solo_recede {u : Config S K α} (hu : u.Good) (p r : Face ι) :
    x.reel.price .cold (tap a f (p+r) + u) ≤
      x.reel.price .cold (tap a f p + u) + solo x a f r := by
  have h := x.ready.price_push .cold (good_record.add hu)
    (good_record.add (good_collapse u)) ((push_tap a f p r).add (.stationary u))
  rw [x.ready.roll.collapse x.ready.ported good_record] at h
  exact h

lemma Booth.recede (b : Booth C α) {u : Config S K α} (hu : u.Good) (p r : Face ι) :
    b.q (u + tap a f (p+r)) ≤ b.q (u + tap a f p) + solo b.x a f r := by
  obtain ⟨v,hv,h⟩ := b.cold_bound
  let c := b.R.price .cold (tap a f p + (u+v))
  let q := b.q (u + tap a f p)
  have t : Tendsto (fun s : ℝ => (1-s)*q + (s*c + solo b.x a f r)) (𝓝[>] 0)
      (𝓝 (q + solo b.x a f r)) := by
    have j : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((j.const_sub 1).mul_const q).add ((j.mul_const c).add_const (solo b.x a f r))
  apply ge_of_tendsto t
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have m := mix_tap (K := K) (s := s) a f p (p + s⁻¹ • r)
  rw [smul_add,smul_inv_smul₀ hs.1.ne', ← add_assoc, ← add_smul,sub_add_cancel,one_smul] at m
  apply (b.convex (hu.add good_record) (hu.add good_record)
    ⟨hs.1.le,hs.2.le⟩ (.add (.refl _) m)).trans
  refine add_le_add le_rfl ?_
  rw [show s*c + solo b.x a f r = s*(c + s⁻¹ * solo b.x a f r) by
    rw [mul_add, mul_inv_cancel_left₀ hs.1.ne']]
  apply mul_le_mul_of_nonneg_left _ hs.1.le
  apply (h (hu.add good_record)).trans
  rw [add_comm u, add_assoc, ← solo_smul _ _ _ (inv_pos.mpr hs.1).le]
  exact solo_recede _ _ _ (hu.add hv) _ _

end OAI.NumberTheory.EllipticRank.ANG
