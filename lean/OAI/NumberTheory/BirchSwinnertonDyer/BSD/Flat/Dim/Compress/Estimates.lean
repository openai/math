module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress.Stack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
# Structural estimates

The constants of the script (including local counts and both degrees)
are controlled by a fixed parameter τ. As steps are taken we will use
a *growth counter* g, updated by multiplication by a fixed factor
`boost τ` per step. It starts small enough that throughout the
required number of steps it fits within a small power of h.

Here we give estimates for a step:
* header cardinalities and key-support recurrence
* behaviour when maximum width ≤ g times initial width,
  templates efficient, growth rather slow (headroom hypotheses)
* consequences of energy control for volume and template mass.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress

open scoped Classical
open Rows RowAPI

variable {p : Params} {m : Motif} {S : Shape p.rLo} {f : Frame m S} {P Z : Type}
variable {a : ISA S.Slot Z} {k : Book m}
variable {b : Board} {Ω : Type}
variable {τ g : ℕ}

/-- Growth-counter multiplier. -/
def boost (τ : ℕ) := τ^32

structure Constants (τ : ℕ) (f : Frame m S) : Prop where
  big : 16 ≤ τ
  src : S.d ≤ τ
  dst : f.dst.d ≤ τ
  points : Nat.card m.P ≤ τ
  demands : Nat.card m.D ≤ τ
  supplies : Nat.card m.E ≤ τ
  crowd : f.crowd ≤ τ

namespace Constants
variable (c : Constants τ f)
include c

lemma ports : Nat.card (m.Port S) ≤ τ^3 := by
  simp only [Motif.Port, Shape.Slot, Nat.card_sum, Nat.card_prod, Nat.card_fin,
    show Nat.card Bool = 2 by simp]
  trop [c.big,c.src,c.demands,c.supplies]

lemma seats : Nat.card f.Seat ≤ τ^3 := by
  rw [Nat.card_fin, Frame.peers, ←Nat.card_eq_fintype_card, ←Nat.card_eq_fintype_card]
  trop [c.big,c.demands,c.points,c.crowd]

lemma alphabet : Nat.card (Option f.Label) ≤ τ^12 := by
  rw [card_option,Nat.card_prod,Nat.card_prod,card_option,Nat.card_prod,Nat.card_fin,
    show Nat.card Bool = 2 by simp]
  trop [c.big,c.dst,c.seats,c.ports]
end Constants

def panelLimit (τ : ℕ) := (τ^12)^(τ^3)
def smallLimit (τ : ℕ) := (τ^2)^τ
def maskLimit (τ : ℕ) := (2 * ((τ+1) * panelLimit τ)) ^ (τ^3)

/-- Fixed ceiling, also put under the initial g at instantiation. -/
def fixture (τ : ℕ) := boost τ + panelLimit τ + smallLimit τ + maskLimit τ

namespace Constants
variable (c : Constants τ f)
include c

lemma panel : Nat.card f.Panel ≤ panelLimit τ := by
  rw [Nat.card_fun,panelLimit]
  exact (Nat.pow_le_pow_left c.alphabet _).trans
    (Nat.pow_le_pow_right (by trop [c.big]) c.ports)

lemma badge : Nat.card (m.Badge S) ≤ smallLimit τ := by
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fin, show Nat.card Bool = 2 by simp,smallLimit]
  have h : 2 * S.d ≤ τ^2 := by trop [c.big,c.src]
  exact (Nat.pow_le_pow_left h _).trans
    (Nat.pow_le_pow_right (by trop [c.big]) c.demands)

lemma tag (y : Probe S) (hy : y.count ≤ τ) :
    Nat.card y.Tag ≤ smallLimit τ := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,smallLimit]
  have h : S.d ≤ τ^2 := by trop [c.big,c.src]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by trop [c.big]) hy)

lemma mask : Nat.card f.Mask ≤ maskLimit τ := by
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod,card_option,
    show Nat.card Bool = 2 by simp,maskLimit]
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul (Nat.add_le_add_right c.points 1) c.panel)) _).trans
    (Nat.pow_le_pow_right ?_ c.seats)
  have : 0 < τ := by trop [c.big]
  unfold panelLimit
  positivity

end Constants

/-- Local headroom. No board/log-count assumptions. -/
structure Headroom (p : Params) (τ g M : ℕ) : Prop where
  big : 16 ≤ τ
  fixed : fixture τ ≤ g
  width : boost τ * g * p.w ≤ p.h
  keys : p.h ^ (τ^2) ≤ 2 ^ g
  overhead : M ≤ p.w

lemma boost_le_fixture (τ) : boost τ ≤ fixture τ := by unfold fixture; omega

namespace Headroom
variable {M : ℕ} (h : Headroom p τ g M)
include h

lemma growth : τ^32 ≤ g := (boost_le_fixture _).trans h.fixed
lemma width' : τ ^ 32 * g * p.w ≤ p.h := h.width

lemma panel : panelLimit τ ≤ g :=
  le_trans (by unfold fixture; omega) h.fixed
lemma small : smallLimit τ ≤ g :=
  le_trans (by unfold fixture; omega) h.fixed
lemma mask : maskLimit τ ≤ g :=
  le_trans (by unfold fixture; omega) h.fixed

omit h in
lemma word (p : Params) : 1 ≤ p.w := Nat.pow_pos (by decide)

lemma address : g ≤ p.h := by trop [h.big,h.width',word p]

lemma bit : p.h ≤ 2 ^ g :=
  (Nat.le_self_pow (ne_of_gt (show 0 < τ^2 by trop [h.big])) _).trans h.keys

lemma keyCost (c : Constants τ f) : f.keyCost p.h (2^g) ≤ 2 ^ (boost τ * g) := by
  unfold Frame.keyCost
  have big := h.big
  have small : τ ≤ 2^g := by trop [h.growth,h.address,h.bit]
  have col := c.panel.trans (h.panel.trans (h.address.trans h.bit))
  have t : (2^g + Nat.card m.P * 2^g) * Nat.card f.Panel + 1 ≤ (2^g)^4 := by
    trop [c.points]
  have u : p.h+1 ≤ (2^g)^2 := by trop [h.bit]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left t _) u).trans ?_
  rw [← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold boost; trop [c.seats])

omit h in
lemma statCap (p : Params) : p.h ≤ p.statMax := Nat.le_self_pow (by decide) _

lemma probe_value {n : Device S P a} (width : ∀ e, n.w e ≤ g * p.w)
    {y : Probe S} (count : y.count ≤ τ) (i l) :
    y.laneTotal n.w i l ^ 2 ≤ p.statMax := by
  have x : y.laneTotal n.w i l ≤ y.count * (g * p.w) := by
    unfold Probe.laneTotal
    simpa using Finset.sum_le_sum (s:=Finset.univ)
      (fun j _ => width (Rows.shift (y.arcs i j) l))
  unfold Params.statMax
  trop [h.big,h.width',h.address,h.growth]

end Headroom


/-! ## Template estimates and width -/

variable {M D R : ℕ}

private lemma cappedSum {I : Type} [Fintype I] {F : I → ℕ} {n : ℕ}
    (h : ∀ i, F i ≤ n) : ∑ i, F i ≤ Nat.card I * n := by
  simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

structure Tables (τ g : ℕ) (f : Frame m S) (k : Book m) (D R M : ℕ) : Prop where
  counts : Constants τ f
  cost : D ≤ τ
  ok : k.Ok D R M
  room : Headroom p τ g M

namespace Tables
variable (h : Tables τ g f k D R M)
include h

lemma dem {w : m.D → ℕ} (hw : ∀ i, w i ≤ g*p.w) :
    M + ∑ i, w i ≤ τ^2 * g * p.w := by
  trop [h.room.big,h.room.growth,h.room.overhead,h.counts.demands,cappedSum hw]

lemma pieceWidth {x : k.Piece} (hw : ∀ i, x.dem i ≤ g*p.w) (j) :
    x.width j ≤ τ^3 * g * p.w := by
  refine (Finset.single_le_sum (f:=x.width) (by intros; omega) (Finset.mem_univ j)).trans
    (((h.ok _).width_le x.choice).trans ?_)
  trop [h.cost,h.dem hw]

lemma pieceStat {x : k.Piece} (hw : ∀ i, x.dem i ≤ g*p.w) (i) :
    x.stats f i ≤ p.statMax := by
  unfold Params.statMax
  have big := h.room.big
  have slow := h.room.width'
  have ht : τ ≤ p.h := by trop [h.room.growth,h.room.address]
  have dem := h.dem hw
  have power : x.power.natAbs ≤ p.h ^ 10 :=
    ((h.ok _).power_le x.choice).trans (by trop)
  rcases i with i|i|(_|_)
  · simp only [Book.Piece.stats, Book.Piece.charge, Expansion.charge]
    split
    · exact (h.ok _).size_le.trans (by trop [h.cost])
    · exact Nat.zero_le _
  · simp only [Book.Piece.stats]
    refine (cappedSum (n:=p.h ^ 2) (fun e => ?_)).trans (by trop [h.counts.supplies])
    split
    · trop [h.pieceWidth hw e]
    · exact Nat.zero_le _
  · simp only [Book.Piece.stats]; omega
  · simp only [Book.Piece.stats]; omega

lemma pieces : Support {x : k.Piece | ∀ i, x.dem i ≤ g*p.w} (2^g) := by
  let W := m.D → Fin (g*p.w+1)
  let w (u : W) := fun i => (u i).val
  let decode (r : (u : W) × (k.page (w u)).Choice) : k.Piece :=
    ⟨w r.1,r.2⟩
  refine Support.cover decode (fun x hw => ⟨⟨fun i => ⟨x.dem i, Nat.lt_succ_iff.mpr (hw i)⟩,
    x.choice⟩,rfl⟩) ?_
  have big := h.room.big
  have slow := h.room.width'
  have ht : τ ≤ p.h := by trop [h.room.growth,h.room.address]
  have hp : 0 < p.h := by trop
  have nw : Nat.card W ≤ p.h ^ τ := by
    rw [Nat.card_fun,Nat.card_fin]
    exact (Nat.pow_le_pow_left (by trop : g*p.w+1 ≤ p.h) _).trans
      (Nat.pow_le_pow_right hp h.counts.demands)
  rw [Nat.card_sigma]
  have page (u : W) : Nat.card (k.page (w u)).Choice ≤ p.h^τ := by
    rw [Nat.card_eq_fintype_card]
    have hu := h.dem (w:=w u) fun i => Nat.lt_succ_iff.mp (u i).isLt
    have size : M + ∑ i, w u i ≤ p.h := by trop
    exact (h.ok _).card_le.trans
      ((Nat.pow_le_pow_left size _).trans (Nat.pow_le_pow_right hp h.cost))
  refine (cappedSum page).trans ((Nat.mul_le_mul_right _ nw).trans ?_)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right hp (by trop : τ + τ ≤ τ^2)).trans h.room.keys

lemma volume {v : Bid f P a k} (width : ∀ e, v.n.w e ≤ g*p.w)
    (col) : v.shop.volume col ≤ boost τ*g*p.w := by
  have big := h.room.big
  refine (v.volume_cap (M:=τ^3*g*p.w) ?_
    (fun s => h.pieceWidth (x:=v.piece s.2) (fun _ => width _) _) _).trans ?_
  · intro e; trop [width e]
  rw [← Nat.card_eq_fintype_card,Nat.card_prod]
  unfold boost
  trop [h.counts.ports,h.counts.seats]

lemma canMerge {v : Bid f P a k} (width : ∀ e, v.n.w e ≤ g*p.w) :
    v.CanMerge p.h := fun _ => (h.volume width _).trans h.room.width

end Tables


/-! ## Volume versus energy, and mass -/

lemma Device.volume_sq (n : Device S P a) :
    (n.volume : ℝ)^2 ≤ Energy S n.w := by
  simpa [Energy, volume, Shape.a] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ => 1) (fun i => (n.w i : ℝ))

lemma Device.volume_le (n : Device S P a) {u : Checkpoint} {X : ℕ}
    (holds : u.Holds X S n.w) (tp : 1 ≤ τ) (eff : u.y ≤ τ) :
    n.volume ≤ τ * X := by
  have := n.volume_sq.trans holds.energy
  trop [u.yp]

lemma Job.total_dem (j : Job f P a) :
    ∑ o, ∑ d, j.dem o d = 2 * j.n.volume := by
  have h := j.l.which.sum_comp j.endWidth
  rw [Fintype.sum_prod_type_right,Fintype.sum_prod_type j.endWidth,Fintype.sum_bool] at h
  rw [two_mul]
  exact h

lemma Job.mass_le (j : Job f P a) {X : ℕ} (big : 16 ≤ τ) (cost : D ≤ τ)
    (ok : k.Ok D R M) (size : M * S.a ≤ X) (vol : j.n.volume ≤ τ*X) :
    j.mass k ≤ τ^4 * X := by
  refine (Finset.sum_le_sum (fun _ _ => (ok _).size_le)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ,
    smul_eq_mul,total_dem]
  change D * (Fintype.card f.Occ * M + 2 * j.n.volume) ≤ τ^4 * X
  have ho : Fintype.card f.Occ ≤ 2 * S.a := j.l.card_occ_le
  trop

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Compress
