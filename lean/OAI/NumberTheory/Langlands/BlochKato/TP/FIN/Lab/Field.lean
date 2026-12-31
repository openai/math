module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Rack
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Node.Wizard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam.Vicinal
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel.Placed.Pitch
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Foliage

/-!
# Supplying depth from a gauge at fast speed

At panel speed the wizard gives gaze (depth, isometry) and coverage
after vertical moves. Via power cofinality of depth operators this
supplies the rack properties we shall use on vertices and edges.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab

open Studio CMP Local BKF
open scoped LiftChain

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Channel

open Function

omit [Fact p.Prime] in
lemma isometric_inj
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    {a : Gauge R p X} {b : Gauge R p Y} {f : X →ₗ[R] Y}
    (h : a.IsoBall b f) (s : a.Sep) :
    Injective f := by
  rw [injective_iff_map_eq_zero]
  exact fun x hx => s x fun _ => (h.ball x).mp (hx.symm ▸ Submodule.zero_mem _)

namespace Channel

variable (g : Gleam p U (tack K)) (P : Panel p) (c : Channel U p)

abbrev z := knob g c.sees P.beatZ
abbrev tally := (c.line.cycles 0).Budget p

lemma pow_z (n : ℕ) (v) : (z g P c ^ n) v = c.mono g (P.fast ^ n) v := by
  unfold z
  rw [← map_pow, ← fire, map_pow, P.ignite_beat]

lemma deep_z (n : ℕ) :
    ∃ k : ℕ, ∀ v ∈ ran (c.CurrentDepth g k),
        v ∈ LinearMap.range (z g P c ^ n) := by
  obtain ⟨m, d⟩ := P.fast_hi
  refine ⟨m*n, fun v h => ?_⟩
  obtain ⟨u, e⟩ := ran_le (c.mono g)
    (show P.fast ^ n ∣ _ by rw [pow_mul]; exact pow_dvd_pow_of_dvd d n) h
  exact ⟨u, (pow_z g P c n u).trans e⟩

lemma charged (hc : tally c)
    {f : ℕ → Submodule R c.signal}
    (dep : c.ball.DepthZ f (z g P c)) :
    Charged g P c where
  sep := hc.gauge_sep
  complete := dep.complete
  inj n v w h := by
    obtain ⟨s, d⟩ := pow_dvd_pow_of_dvd P.fast_lo n
    apply isometric_inj (dep.iso.pow n) hc.gauge_sep
    rw [pow_z, pow_z, d, mul_comm, act_mul, act_mul]
    exact congrArg _ h
  clear v hv := by
    refine dep.sep _ (fun n => ?_)
    obtain ⟨k, b⟩ := dep.pow_deep n
    obtain ⟨m, d⟩ := deep_z g P c k
    obtain ⟨u, e⟩ := d v (hv m)
    exact e ▸ b u
  fast := dep.iso

lemma volt (q : Channel U p) (i : c.To q) (x : c.x = q.x)
    (sc : tally c) (sq : tally q)
    (inj : ∀ n, Injective (((chain i).cycles 0).f n))
    (cover : ∃ n : ℕ, LinearMap.range (z g P q ^ n) ≤ LinearMap.range (wire i)) :
    Volt g i := by
  have iso := Tower.Hom.iso_L _ sc sq inj
  refine ⟨⟨?_, isometric_inj iso sc.gauge_sep, ?_⟩, iso⟩
  · rcases c with ⟨_, _, _⟩
    rcases q with ⟨_, _, _⟩
    cases x
    exact sync _ _ _ _
  · obtain ⟨n, l⟩ := cover
    obtain ⟨k, d⟩ := deep_z g P q n
    exact ⟨k, fun v h => l (d v h)⟩

end Channel

variable (g : Gleam p U (tack K)) (P : Panel p)

lemma rack (near : g.Vicinal) {a b : ℝ} (pit : P.tone.Pitch a b)
    (ha : 0 < a) (hb : 0 ≤ b) {T : Finset ℕ} (green : Green U p T)
    {k} (tree : LoomTree (shortRoad K) T k) {x} (hx : x ∈ T) :
    Rack g P x k := by
  let N : Node K R := ⟨U, k, x⟩
  have h : N.Handle p T := ⟨green, tree, hx⟩
  let c (d : Holes) : Channel U p := ⟨x, k, -drip K x d⟩
  have w (d) : N.Wizard p d N.x (amp g (c := c d) (c d).sees) := by
    have pair := near.pair (Nat.ne_of_lt (Nat.lt_succ_self x))
      (e := 0) le_rfl HasCompactSupport.zero
    exact ⟨fun m => ⟨g.lit m x, pair.lxSpeed m, fun _ => rfl⟩⟩
  have money d : (c d).tally := (h.tail_flat d (tuner p) h.axis).budget
  constructor
  · intro d
    exact charged g P (c d) (money d) ((w d).gaze h pit ha hb h.axis zero_lt_one)
  · intro d d' le i
    obtain ⟨n, f⟩ := (w d').cover h pit ha hb le
    refine volt g P (c d) (c d') i rfl (money _) (money _) (h.tail_inj le (tuner p)) ⟨n, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact f v

lemma BandSet.racks (B : BandSet U p ι) (near : B.g.Vicinal)
    (green : ∀ x ∈ B.J, Green U p {x}) {b : Board}
    (placed : (panel p b).Placed b) (hc : 0 < b.C) :
    B.Racks b := by
  have edge (e : Edge B.J) : Green U p {e.x.val, e.y.val} :=
    (green _ e.x.property).mono (by simp)
  have ha : 0 < b.C / p := div_pos hc (by exact_mod_cast (Fact.out : p.Prime).pos)
  exact {
    vertex x := rack _ _ near placed.pitch ha hc.le (green _ x.property)
      (.nil _) (by simp)
    x e := rack _ _ near placed.pitch ha hc.le (edge e) (b.rim_loom K e) (by simp)
    y e := rack _ _ near placed.pitch ha hc.le (edge e) (b.rim_loom K e) (by simp)
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
