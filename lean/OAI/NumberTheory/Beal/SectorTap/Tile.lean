module

public import OAI.NumberTheory.Beal.SectorTap.Basic

import OAI.NumberTheory.Beal.SectorTap.Casting

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Read

open Cone SectorTap NumberField Filter Real

variable {ι : Type} {u : Ultrafilter ι}
variable {K S : Type} [Field K] [NumberField K] [Finite S]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {c : Cut} {d R ℓ : ℝ} {f : X → 𝓞 K}

-- Cost estimate before choosing the slack parameter.
private theorem tile_bound (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f)
    (hb : ∀ x i, |(b.equivFun (f x) i : ℝ)| ≤ exp R)
    (p : ℕ) [NeZero p] {g : X → ModO K p}
    (hg : A.Typed c.J g) :
    (tapMod c d 0 (fun x => f x + ModO.rep b (g x)) :
      Read L (fun _ => A)).UB ⊥ (Asymptotic.const u
        (c.J.mass * d * (Nat.card S * log (p + 2 * exp (R+ℓ+ℓ))) +
          2 * fee (Nat.card (Unit × S)) d (c.I.hi - c.I.lo) R ℓ)) := by
  obtain ⟨Y,_,_,B,e,proj,k,hs⟩ := exists_cast (c := c) (r := fun _ : Unit => R)
    L b le_rfl hd hR hℓ (hf.post (fun x (_ : Unit) => x)) (fun _ => hR)
    (fun _ => le_rfl) (fun x _ => hb x)
  let z (x : X) := ModO.rep b (g x)
  let v (t : Y × Box S (fun _ : Unit => R+ℓ+ℓ)) := t.2.val b () + z (proj t)
  have hz : A.Typed c.J z := hg.post _
  have hv : (B.prod (Env.atom c.J _)).Typed c.J v := by
    intro t t' h
    unfold v
    rw [hz (k.loc h), h.2 le_rfl]
  have hcard : log (Set.range v).ncard ≤ Nat.card S * log (p + 2 * exp (R+ℓ+ℓ)) := by
    let := Fintype.ofFinite S
    refine (log_range_le v b.equivFun b.equivFun.injective
      (fun _ => -exp (R+ℓ+ℓ)) (fun _ => exp (R+ℓ+ℓ) + p - 1) ?_).trans ?_
    · intro t i
      obtain ⟨hz1,hz2⟩ := ModO.rep_bound b (g (proj t)) i
      have hzlo : 0 ≤ (b.equivFun (z (proj t)) i : ℝ) := by exact_mod_cast hz1
      have hzhi : (b.equivFun (z (proj t)) i : ℝ) + 1 ≤ p := by
        exact_mod_cast Int.add_one_le_iff.mpr hz2
      obtain ⟨hl,hh⟩ := abs_le.mp (t.2.val_bound b () i)
      simp only [v, map_add, Pi.add_apply, Int.cast_add]
      exact ⟨by linarith, by linarith⟩
    · simp [Nat.card_eq_fintype_card]
      ring_nf
      exact le_rfl
  rw [map_add]
  refine k.ub ?_
  have hu := tap_ub (L := L) (up d) 0 (.of_forall fun _ => hv)
  simp only [tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hd, Sector.width_const,
    Asymptotic.mk_const] at hu
  refine ((hu.sup_right e).mono ?_ (sup_le_sup_right bot_le _)).weaken
    (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left hcard (mul_nonneg c.J.mass_pos.le hd)))
  refine le_iff.mpr fun W t ht => ?_
  obtain ⟨ht,he⟩ := World.sees_sup.mp ht
  obtain ⟨ha,hat⟩ := World.sees_tap.mp ht
  have htv : W.HasTapMod c d 0 (fun i w => v (t i w)) :=
    World.hasTapMod_of_at (ha.typed (.of_forall fun _ => hv.mono c.le)) (ha.zero.map _)
      hat (by simp)
  have hfz : A.Typed c.I (fun x => f x + z x) := fun _ _ h => by
    simp only [hf h, hz.mono c.le h]
  refine k.sees.mpr ⟨ha, World.sees_tapMod_of hfz (ha.map k.loc_ev) ?_⟩
  refine ((hs W t he ()).add htv).congr (.of_forall fun _ => funext fun _ => ?_)
  simp [v, z, ← add_assoc]

private theorem tile_small (a n d D R : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      a * (n * log (p + 2 * exp (R+ℓ+ℓ))) + 2 * fee n d D R ℓ
        ≤ a * n * log p + ε / log p := by
  let C := a*n*(2*exp R) + 2*(d*n*(R+14+4*D))
  have ht : Tendsto (fun p : ℕ => log p / 9) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have he : Tendsto (fun t : ℝ => (9*C) * (t * exp (-t))) atTop (nhds 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (9*C)
  filter_upwards [eventually_gt_atTop 1, (he.comp ht).eventually (ge_mem_nhds hε)] with p hp he
  let t := log p / 9
  change (9*C) * (t * exp (-t)) ≤ ε at he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := hp1.trans' one_pos
  have hl := log_pos hp1
  have ht : 0 < t := by unfold t; positivity
  refine ⟨4*t, by positivity, ?_⟩
  have hx : log (p + 2 * exp (R+4*t+4*t)) ≤ log p + 2*exp R * exp (-t) := by
    refine log_le_log_add (by positivity) hp0 (le_of_eq ?_)
    rw [show R+4*t+4*t = R + -t + log p by unfold t; ring,
      exp_add, exp_add, exp_log hp0]
    ring
  calc
    _ ≤ a * (n * (log p + 2*exp R * exp (-t))) + 2 * fee n d D R (4*t) := by gcongr
    _ = a*n*log p + C*exp (-t) := by
      unfold C fee
      rw [show -(4*t)/4 = -t by ring]
      ring
    _ ≤ _ := by
      refine add_le_add le_rfl ((le_div_iff₀ hl).mpr ?_)
      rw [show log p = 9*t by unfold t; ring]
      linarith

/-- Add an independent tile to a fixed integral signal and exact-tap the sum on
a subsector. This costs at most the price of tapping the tile alone, plus
`o(1/log p)`; universal bound, uniformly in series. -/
theorem tile_ub (b : Module.Basis S ℤ (𝓞 K))
    (hd : 0 ≤ d) (hf : A.Typed c.I f) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p] {ι : Type} {u : Ultrafilter ι} (L : Series u),
      (tapMod c d 0 (fun x => f x.1 + ModO.rep b x.2) :
        Read L (fun _ => A.prod (Env.atom c.J (ModO K p)))).UB ⊥
        (Asymptotic.const u (c.J.mass * d * Module.finrank ℚ K * log p + ε / log p)) := by
  obtain ⟨R,hR,hb⟩ := exists_bound b f
  let := Fintype.ofFinite S
  have hcard : Module.finrank ℚ K = Nat.card S := by
    rw [← RingOfIntegers.rank, Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]
  have ha := mul_nonneg c.J.mass_pos.le hd
  filter_upwards [tile_small _ (Nat.card S) d (c.I.hi - c.I.lo) R ha
    (by positivity) ε hε] with p hp
  obtain ⟨ℓ,hℓ,h⟩ := hp
  intro _ ι u L
  refine (tile_bound L b hd hR hℓ (hf.comp Env.local_fst) (fun x => hb x.1) p
    (Env.local_atom.mp Env.local_snd)).weaken (Asymptotic.const_le.mpr ?_)
  simpa [Nat.card_prod, hcard] using h

end OAI.NumberTheory.Beal.ProbeCalculus.Read
