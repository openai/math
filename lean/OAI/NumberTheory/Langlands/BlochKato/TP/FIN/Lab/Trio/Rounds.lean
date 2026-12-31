module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Rack
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Rider
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Dot

/-!
# Horizontal consensus from short-cell matching and dotted edges

Starting from joint low agreement on paid edges, `to_pair` sees this
on the fee-zero edge channels as well (root Z coprime to root low).
Assume `Starts`: short-cell detect and match. The network theorem then
just asks us to propagate consensus to higher cells across one-step
edges (`later`). This follows from `Dots`: a more restricted edge channel
is isomorphic via the root wire, and has an atlas exhibiting `Previous`
(i.e., high root cells see only previous leaf cells).

Then `covers` checks geometric coverage at short cells, and `read_cue`
and `played` reduce range predicates in short-cell tests to light actions.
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

namespace Trio
variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)

abbrev BoardLow (p : ℕ) [Fact p.Prime] (b : Board) (w : ℕ) := (panel p b).low ^ w

def Match (e : Edge B.J) (f g : Torch p)
    (u : (B.vertex e.x 0).signal) (v : (B.vertex e.y 0).signal) : Prop :=
  wire (T.lanes e 0).1 u - wire (T.lanes e 0).2 v ∈ (T.bar e).pair f g

abbrev Pair (w e) := T.Match e (BoardLow p b w) (BoardLow p b w)

lemma to_pair (h : B.Racks b) (w e u v)
    (edge : T.mix.Joint (panel p b) w e u v) :
    T.Pair w e u v := by
  have cop : IsCoprime (BoardLow p b w) (Panel.depth p) :=
    (cop_st fun i => Jq_z p ((panel p b).lu i)).pow_left
  apply Mesh.pair_reflect (k := T.mix.paid e) (m := T.bar e)
    (T.paidCoin h e).pays (sync B.g (T.hears e 0) (T.paidEar e) (T.coin e)) cop
  rw [LinearMap.toAddMonoidHom_coe, map_sub, route, route]
  exact edge

abbrev hearCell (B : BandSet U p ι) (x : ↥B.J) (f : Torch p) :=
  ran ((B.vertex x 0).mono B.g f)

variable (r : Rider p b)

abbrev cell (w i : ℕ) := r.walk.piece i ^ w

structure Starts (w : ℕ) : Prop where
  uniq (x : ↥B.J) (i) : i < 2*b.m → ∀ t t',
    micIn U p x t - micIn U p x t' ∈ hearCell B x (cell r w i) → t = t'
  link (e : Edge B.J) (i j) : e.step = 1 → b.Linked i j →
    ∀ u v, T.Match e (cell r w i) (cell r w j) u v →
      ∃ t, u - micIn U p e.x t ∈ hearCell B e.x (cell r w i) ∧
           v - micIn U p e.y t ∈ hearCell B e.y (cell r w j)

variable (B b) in
abbrev dotVenue (e : Edge B.J) := B.view e (b.dot e 0)
variable (B b) in
abbrev box (e : Edge B.J) := row (dotVenue B b e) 0

def Dots (B : BandSet U p ι) :=
  ∀ e : Edge B.J, e.step = 1 →
    ∃ (_ : (B.edge b e 0).To (box B b e))
      (y : (box B b e).Sees e.y),
      Function.Bijective (wire (left (dotVenue B b e) (a := 0) le_rfl)) ∧
      ∀ i, 2*b.m ≤ i → ∃ A : Atlas (stereo B.g y),
        ∀ k, (A.atSpot k).Previous r.walk i

lemma later (D : Dots r B)
    (e : Edge B.J) (he : e.step = 1) (w i) (hi : 2*b.m ≤ i)
    (u v) (edge : T.Pair w e u v) (t)
    (seen : v - micIn U p e.y t ∈ hearCell B e.y (r.walk.prev i ^ w)) :
    u - micIn U p e.x t ∈ hearCell B e.x (cell r w i) := by
  obtain ⟨z, y, j, rest⟩ := D e he
  obtain ⟨A, k⟩ := rest i hi
  refine propagate (m := T.bar e) (n := stereo B.g y)
    (sync B.g (B.vertex e.x 0).sees (B.edge b e 0).sees (T.lanes e 0).1)
    (sync B.g (B.vertex e.y 0).sees (T.hears e 0) (T.lanes e 0).2)
    (sync B.g (B.edge b e 0).sees (box B b e).sees z)
    (sync B.g (T.hears e 0) y z)
    ?_ r.walk i w (A.cover_previous _ _ _ k) edge
    (micIn_agree (T.lanes e 0).1 (T.lanes e 0).2 t) seen
  have efn : (fun u => wire z (wire (T.lanes e 0).1 u)) =
      (wire ((T.lanes e 0).1.trans z)) := funext fun _ => route ..
  exact (congrArg Function.Bijective efn).mpr j

theorem roundtable (hj : B.J.card = 4) (h : B.Racks b)
    (w : ℕ) (D : Dots r B) (s : T.Starts r w) :
    T.mix.Accord (panel p b) w := by
  apply consensus hj r.toReady r.walk w T.mix.normal (fun x => micIn U p x)
    (T.mix.Joint (panel p b) w) s.uniq
  · intro e he u v edge i j hij
    apply s.link e i j he hij u v
    exact (T.bar e).pair_mono
      (pow_dvd_pow_of_dvd (r.walk.piece_dvd i) w)
      (pow_dvd_pow_of_dvd (r.walk.piece_dvd j) w)
      (T.to_pair h w e u v edge)
  · intro e he u v edge i hi
    exact T.later r D e he w i hi u v (T.to_pair h w e u v edge)

lemma dot_wire (r : Rider p b) (hj : B.J.card = 4) (e : Edge B.J) :
    (B.edge b e 0).To (box B b e) := by
  have hd := r.dot_sash hj e K
  have hf := r.sash hj e K
  have le : (dotVenue B b e).e ≤ (B.house b e).e :=
    Seam.flip_mono (Win.run_mono K (r.toReady.dot_le e hj (by norm_num)))
  intro n
  have cover : (U.F n).Covers { (B.house b e).cut } { (dotVenue B b e).cut } := by
    intro d
    have f : 0 ≤ (B.house b e).cut := seam_nonneg hf.nonneg
    have g : 0 ≤ (dotVenue B b e).cut := seam_nonneg hd.nonneg
    rw [Fabric.den_singleton _ f, Fabric.den_singleton _ g]
    exact (U.F n).mono (sub_le_sub_left (seam_mono _ _ le) _)
  exact cover.capTo _ _

open Real

lemma covers (r : Rider p b) (hj : B.J.card = 4)
    {e : Edge B.J} (he : e.step = 1) {i j} (l : b.Linked i j)
    {c} (hc : 0 ≤ c) (th : b.Thick c)
    (x) (hx : x ∈ Set.Ioc (b.q i) (b.q (i+1))) (y)
    (hy : y ∈ Set.Ioc (b.q j) (b.q (j+1)))
    (z : TimeGroup K) (hz : z.1.toAdd = log (y/x)) :
    c*x ≤ (B.house b e).e z := by
  have xx := (r.toReady.q_pos i).trans hx.1
  have yy := (r.toReady.q_pos j).trans hy.1
  change _ ≤ ((b.win e).run K).flip z
  rw [Seam.flip_apply, Win.run_apply]
  change _ ≤ _ * b.win e (-z.1.toAdd)
  rw [hz, Real.exp_neg, exp_log (div_pos yy xx), Real.log_div yy.ne' xx.ne', neg_sub,
    le_inv_mul_iff₀ (div_pos yy xx), mul_left_comm, div_mul_cancel₀ _ xx.ne']
  exact r.toReady.covers hc th hj he l ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩

open ENV

abbrev cue (p : ℕ) [Fact p.Prime] (b : Board) (w i : ℕ) :=
  leg p (b.q i) (b.q (i+1)) ^ w

lemma cell_range (r : Rider p b) (g : Gleam p U (tack K))
    {c : Channel U p} {x : ℕ} (s : c.Sees x) {i} (hi : i < 2*b.m) (w) :
    ran (hz g s (cell r w i)) =
      (LinearMap.range (knob g s (cue p b w i))).toAddSubgroup := by
  rw [cell, Rider.walk, walk_first r.placed r.toReady hi, ← map_pow]
  exact current_range (amp g s) _

lemma read_cue (r : Rider p b) {x : ↥B.J} {i} (hi : i < 2*b.m) (w) (z) :
    z ∈ hearCell B x (cell r w i) ↔
      z ∈ LinearMap.range (knob B.g (B.vertex x 0).sees (cue p b w i)) :=
  (congrArg (z ∈ ·) (cell_range r B.g (B.vertex x 0).sees hi w)).to_iff

lemma played (r : Rider p b) {e : Edge B.J} {i j} (l : b.Linked i j) {w u v}
    (h : T.Match e (cell r w i) (cell r w j) u v) :
    (wire (T.lanes e 0).1 u - wire (T.lanes e 0).2 v) ∈
      LinearMap.range (knob B.g (B.edge b e 0).sees (cue p b w i)) ⊔
      LinearMap.range (knob B.g (T.hears e 0) (cue p b w j)) := by
  change _ ∈ ran (hz B.g (B.edge b e 0).sees _) ⊔ ran (hz B.g (T.hears e 0) _) at h
  rw [cell_range r _ _ l.1, cell_range r _ _ l.2.1] at h
  obtain ⟨x, hx, y, hy, e⟩ := AddSubgroup.mem_sup.mp h
  exact Submodule.mem_sup.mpr ⟨x, hx, y, hy, e⟩

end Trio

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
