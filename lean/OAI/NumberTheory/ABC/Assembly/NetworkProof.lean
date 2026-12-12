module

public import OAI.NumberTheory.ABC.Assembly.Network
import OAI.NumberTheory.ABC.Transport.Shuttle
import OAI.NumberTheory.ABC.Decoder.Group

/-!
# Constructing transport networks (§8)

Use §7 expansion to get shuttles between the starting and hub boxes, and between
the hub and far boxes. We synchronize lengths ahead of time, with a bound polynomial
in the expansion parameter for our fixed plan. For each label/channel pair we compose
three shuttles to get the leg out of the hub: expand to the far box; match to its
central translate; return in the translated frame to hub scale. The shuttle API now
lets us extract the transport matrices with common mask lists.
-/

public section

namespace OAI.NumberTheory.ABC.Assembly

open Decoder Transport Real Filter

variable {σ : Scale} {seed : Seed σ}

-- Output guarantee of expansion from `L` to `L'`.
private abbrev Between (P : PacketSys (G seed.s ℤ)) (q : ℕ) (L L' : ℝ) (D : ℕ) : Prop :=
  Shuttle P (fun g : Box seed.s L => g.val) (fun g : Box seed.s L' => g.val)
    (q * L' * exp L) (exp (-L / (64 * seed.s))) D

-- Simultaneous expansion for any fixed finite set of endpoints; take the product
-- of the individual lengths.
private theorem simultaneous (expansion : Expansion.Spec)
    {ι : Type} [Fintype ι] (L L' : ι → ℝ) (lo : ∀ i, (σ.S ^ 7) ^ 8 ≤ L i)
    (grid : ∀ i, ∃ t : ℕ, L' i = (1 + 1 / (8 * seed.s)) ^ t * L i) :
    ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G seed.s ℤ),
      P.Strong σ.a q → ∃ D ≤ q ^ e, ∀ i, Between P q (L i) (L' i) D := by
  have hs : (seed.s : ℝ) ≤ σ.S ^ 7 :=
    seed.s_hi.trans (le_self_pow₀ σ.S_gt_one.le (by decide))
  choose t ht using grid
  choose e he using fun i => expansion seed.s_lo σ.a_pos σ.a_le
    hs σ.inv_a.le (lo i) (t i) (ht i)
  refine ⟨∑ i, e i, ?_⟩
  filter_upwards [eventually_all.mpr he] with q hq P hp
  choose d le sh using fun i => hq i P hp
  refine ⟨∏ i, d i, ?_, ?_⟩
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ => le i
  · intro i
    exact (sh i).enlarge (Finset.prod_pos fun j _ => (sh j).pos)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

section

variable (box : BoxTheorems) (r : Plan seed) {P : PacketSys (G seed.s ℤ)} {q D : ℕ}

include box

-- The shuttle for a leg out of the hub.
private theorem legShuttle (i : Fin σ.N) (j : Fin σ.n)
    (outward : Between P q r.hub (r.far i) D) :
    let c := q * r.far i * exp r.hub
    Shuttle P (fun g : Box seed.s r.hub => g.val)
      (fun g : Box seed.s r.hub => g.val * central seed.s (r.y i j))
      (c + 0 + c) (exp (-σ.kappa * σ.B)) D := by
  have hs : 1000 ≤ seed.s := le_trans (by decide) seed.s_lo
  have hf := (r.threshold'.trans r.start_le_hub).trans (r.hub_le_far i)
  have hm := box.match_central hs hf (r.y i j) (r.y_small i j)
  have there := (Shuttle.of_match P hm).enlarge outward.pos outward.right
  have back := outward.symm.leftTranslate (central seed.s (r.y i j))
  intro c
  simp_rw [← central_comm]
  exact ((outward.trans_same there).trans_same back).mono le_rfl (r.leak_after i)

-- Realize the two stages on common lists.
private theorem realize (first : Between P q r.start r.hub D)
    (far : ∀ i, Between P q r.hub (r.far i) D) :
    ∃ n : Network r q P, Fintype.card n.D = D := by
  have : NeZero D := ⟨first.pos.ne'⟩
  have hd : D ∣ Fintype.card (Fin D) := by simp
  obtain ⟨minus, hm⟩ := EvenFibers.exists_of_dvd (first.left.trans hd)
  obtain ⟨plus, hp⟩ := EvenFibers.exists_of_dvd (first.right.trans hd)
  obtain ⟨via, hv⟩ := ((first.mono le_rfl r.leak_start).ride hd hm hp).forward
  choose leg hl using fun i j =>
    ((legShuttle box r i j (far i)).ride hd hp hp).forward
  exact ⟨{
      D := Fin D
      minus := minus
      plus := plus
      minus_even := hm
      plus_even := hp
      via := via
      leg := leg
      via_good := hv
      leg_good := hl }, Fintype.card_fin D⟩

end

/-- Construct two-stage networks of polynomial size. -/
theorem networksExist (box : BoxTheorems) (expansion : Expansion.Spec) :
    NetworksExist := by
  intro σ seed r
  -- One common expansion and then one per label.
  let L (i : Option (Fin σ.N)) := i.elim r.start fun _ => r.hub
  let L' (i : Option (Fin σ.N)) := i.elim r.hub r.far
  obtain ⟨e, he⟩ := simultaneous (seed := seed) expansion L L'
    (by
      rintro (_ | i)
      · exact r.threshold
      · exact r.threshold.trans r.start_le_hub)
    (by
      rintro (_ | i)
      · exact r.hub_grid
      · exact r.far_grid i)
  refine ⟨e, ?_⟩
  filter_upwards [he] with q hq P hp
  obtain ⟨D, le, sh⟩ := hq P hp
  obtain ⟨n, hn⟩ := realize box r (sh none) (fun i => sh (some i))
  exact ⟨n, hn.le.trans le⟩

end OAI.NumberTheory.ABC.Assembly
