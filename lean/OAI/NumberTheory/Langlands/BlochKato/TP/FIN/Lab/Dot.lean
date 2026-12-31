module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Spot
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Network

/-!
# Propagation to a later frequency cell via dot restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF
variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]

variable {d : Panel p}

/-- On this tile a root leg of the current cell is covered by
an aligned leg in the preceding leaf interval. -/
structure Spot.Previous (s : Spot p V) (c : Walk d) (i : ℕ) : Prop where
  start : s.x.Fixes (c.n i)
  stop : s.x.Fixes (c.n (i+1))
  low : s.y.Fixes d.l
  mid : s.y.Fixes (c.n i)
  clean : s.T.Clean (d.l s.x.point)
  cover : ∀ j ∈ Finset.Ico (c.n i s.x.point) (c.n (i+1) s.x.point),
    j - s.d ∈ Finset.Ico (d.l s.y.point) (c.n i s.y.point)

lemma Atlas.cover_previous {m : Mesh (Torch p) V} (A : Atlas m) (c : Walk d)
    (i w : ℕ)
    (h : ∀ k, (A.atSpot k).Previous c i) :
    ran (m.y (c.prev i^w)) ≤ ran (m.x (c.piece i^w)) := by
  have dvd : A.x (c.piece i) ∣ A.y (c.prev i) :=
    pi_dvd fun k => leaf_covers (c.mono i _) (c.lower i _) (h k).clean (c.lower i _) (h k).cover
  rw [A.match_x, A.match_y,map_pow,map_pow]
  · exact ran_le _ (pow_dvd_pow_of_dvd dvd _)
  · exact fun k j e => congrArg (· ^ w) (congrArg₂ (Jq p) ((h k).low j e) ((h k).mid j e))
  · exact fun k j e => congrArg (· ^ w) (congrArg₂ (Jq p) ((h k).start j e) ((h k).stop j e))

variable {E U W : Type} [AddCommGroup E] [AddCommGroup U] [AddCommGroup W]
variable {a : Act (Torch p) U} {b : Act (Torch p) W}
variable {m : Mesh (Torch p) E} {n : Mesh (Torch p) V}

lemma propagate {r : U →+ E} {s : W →+ E} {g : E →+ V}
    (rx : Sync a m.x r) (sy : Sync b m.y s)
    (gx : Sync m.x n.x g) (gy : Sync m.y n.y g)
    (iso : Function.Bijective (fun u => g (r u)))
    (c : Walk d) (i w : ℕ)
    (cover : ran (n.y (c.prev i^w)) ≤ ran (n.x (c.piece i^w)))
    {u v u₀ v₀} (edge : r u - s v ∈ m.pair (d.low^w) (d.low^w))
    (eqn : r u₀ = s v₀)
    (seen : v - v₀ ∈ ran (b (c.prev i^w))) :
    u - u₀ ∈ ran (a (c.piece i^w)) := by
  have slim : g (r u - s v) ∈ ran (n.x (c.piece i^w)) := by
    obtain ⟨x,hx,y,hy,e⟩ := AddSubgroup.mem_sup.mp edge
    rw [← e,map_add]
    exact add_mem
      (ran_le _ (pow_dvd_pow_of_dvd (c.piece_dvd _) _) (gx.send hx))
      (cover (ran_le _ (pow_dvd_pow_of_dvd (c.prev_dvd _) _) (gy.send hy)))
  have both := add_mem slim (cover (gy.send (sy.send seen)))
  rw [← map_add,map_sub s,← eqn,← add_sub_assoc,sub_add_cancel,← map_sub] at both
  obtain ⟨x,e⟩ := both
  obtain ⟨y,rfl⟩ := iso.2 x
  exact ⟨y,iso.1 (by dsimp only; rw [rx,gx]; exact e)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
