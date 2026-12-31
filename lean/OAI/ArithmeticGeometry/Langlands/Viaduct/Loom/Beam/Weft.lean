module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Moves
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Shannon
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
import OAI.Combinatorics.Langlands.RankUltra
import Mathlib.Tactic.Linarith

/-!
# From anchors to fabric and decoration

These are the conclusions we need
from the abstract anchor arguments:
* `Beam.Cross.fabric`: limiting rank symmetries etc.;
* `Beam.Good.decorate`: witnessing the Shannon identity and pin
  properties on a decoration.

`Beam.Weft`: for each accuracy pick the reserved row (stage m).
Rank ultraproduct with ordinary vertices at stage n.
Fixed pin; panel edges are the edges from the reserved row.
Use edges **after anchoring ordinary row zero**, so we can relate
them to panel edges. But ranks on all edges and panels are unchanged
in the limit (`rk_label`), and we can in fact calculate after
anchoring any ordinary row (`tendsto_digit`). Hence the Shannon
identity at any ordinary edge by anchoring its row (`expansion`).
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

open Grid Topology
open Filter hiding map_sup map_inf map_top map_bot

variable {ι L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Beam

open Combinatorics.Langlands

open Mosaic Function

@[expose] public def Dissociated (B : Beam L) : Prop :=
  ∀ {ι κ : Type} (r c : ι → Seat) (s d : κ → Seat),
    (∀ i j, r i ≠ s j) → (∀ i j, c i ≠ d j) →
      ∀ (p : Expr ι) (q : Expr κ),
      rk (B.thread r c p ⊓ B.thread s d q) =
        rk (B.thread r c p) * rk (B.thread s d q)

variable {B : Beam L} {e : ℝ}

public theorem Cross.fabric {H : Type} [CompleteLattice H] [Ranked H] [CutOK H]
    {C : Beam H} (h : Cross B C e) (hd : B.Dissociated) :
    Fabric B.arrayRank e := by
  let atEdge (i j : ℕ → ℕ) (p : Word) n :=
    B.thread ((seat n ∘ i) ∘ Prod.fst) ((seat n ∘ j) ∘ Prod.snd) p
  have ha {i j} (hi : Injective i) (hj : Injective j) (p) :
      horizon (atEdge i j p) = B.arrayRank p :=
    h.stable p (Casts.seat.comp hi) (Casts.seat.comp hj)
  refine ⟨fun _ => h.row.vertex .., h.pair, ?_, ?_⟩
  · intro i j hi hj p
    simp only [arrayRank, thread, Expr.eval_paint]
    exact ha hi hj p
  · intro i j u v hi hj hu hv hr hc p q
    rw [← ha hi hj p, ← ha hu hv q]
    simp only [arrayRank, thread, Expr.eval, Expr.eval_paint]
    refine tendsto_nhds_unique (horizon_tendsto _) <|
      ((horizon_tendsto (atEdge i j p)).mul (horizon_tendsto (atEdge u v q))).congr (fun n => ?_)
    refine (hd _ _ _ _ ?_ ?_ p q).symm
    · intro a b heq
      exact Set.disjoint_left.mp hr ⟨a.1, Casts.seat.inj n heq⟩ ⟨b.1, rfl⟩
    · intro a b heq
      exact Set.disjoint_left.mp hc ⟨a.2, Casts.seat.inj n heq⟩ ⟨b.2, rfl⟩

namespace Weft

variable {M : Type} [CompleteLattice M] [Ranked M]
  (f : RankLimit (⟨hyperfilter ℕ⟩) (fun _ => L) (fun _ => 1) M)

omit [CutOK L] in
theorem lim_eval (p : Expr ι) (x : ℕ → ι → L) :
    p.eval (fun i => f (fun n => x n i)) = f (fun n => p.eval (x n)) := by
  induction p with
  | top => exact (map_top f).symm
  | bot => exact (map_bot f).symm
  | var => rfl
  | sup p q ih₁ ih₂ => rw [Expr.eval, ih₁, ih₂, ← map_sup]; rfl
  | inf p q ih₁ ih₂ => rw [Expr.eval, ih₁, ih₂, ← map_inf]; rfl

omit [CutOK L] in
theorem lim_rk (x : ℕ → L) :
    Tendsto (fun n => rk (x n)) route (𝓝 (rk (f x))) := by
  simpa only [one_mul] using f.tendsto_rk x

def row : Tile → Option ℕ := Sum.elim (some ∘ Prod.fst) (fun _ => none)

def rowAt (m n : ℕ) := reserve m (seat n) ∘ row

def colAt (n : ℕ) : Tile → Seat := seat n ∘ Sum.elim Prod.snd id

variable (B) (m : ℕ)

def digit (a n : ℕ) (t : Tile) : L :=
  B.drop (seat n a) (rowAt m n t) (colAt n t)

/-- Labels after anchoring row zero. -/
def label (t : Tile) : M := f (fun n => digit B m 0 n t)

def edge (z : Edge) : M := label B f m (.inl z)
def panel (j : ℕ) : M := label B f m (.inr j)
def pin : M := f (fun _ => B.pin (m, none))

omit [CompleteLattice L] [Ranked L] [CutOK L] in
theorem digit_panel (n j) :
    digit B m 0 n (.inr j) = B.edge (m, none) (seat n j) :=
  B.drop_ne (show (m, none) ≠ seat n 0 by simp [seat]) _

variable {B}

theorem rk_label (h : B.Good e) (p : Expr ι) (s : ι → Tile) :
    rk (p.eval (label B f m ∘ s)) =
      horizon (fun n => B.thread (rowAt m n ∘ s) (colAt n ∘ s) p) := by
  rw [h.fixrow (fun n => seat n 0) _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)]
  change rk (p.eval (fun i => f (fun n => digit B m 0 n (s i)))) = _
  rw [lim_eval f p (fun n i => digit B m 0 n (s i))]
  exact tendsto_nhds_unique (lim_rk f _) (horizon_tendsto _)

theorem tendsto_digit (h : B.Good e) (p : Term) (a : ℕ) :
    Tendsto (fun n => rk (p.eval (digit B m a n))) route (𝓝 (rk (p.eval (label B f m)))) := by
  rw [show rk (p.eval (label B f m)) = _ from rk_label f m h p id,
    h.fixrow (fun n => seat n a) _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)]
  exact horizon_tendsto _

theorem exchange (h : B.Good e) (i : Equiv.Perm ℕ) (p : Term) :
    rk (p.eval (Sum.elim (edge B f m ∘ Prod.map i id) (panel B f m))) =
      rk (p.eval (label B f m)) := by
  let s : Tile → Tile := Sum.map (Prod.map i id) id
  have he : Sum.elim (edge B f m ∘ Prod.map i id) (panel B f m) =
      label B f m ∘ s := by funext t; cases t <;> rfl
  rw [he, rk_label f m h, show rk (p.eval (label B f m)) = _ from rk_label f m h p id]
  refine Eq.trans ?_
    (h.move p row colAt (fun _ _ => le_rfl) m (.comp .seat i.injective) .seat)
  refine congrArg horizon (funext fun n => ?_)
  have hr : rowAt m n ∘ s = reserve m (fun a => seat n (i a)) ∘ row := by
    funext t
    cases t <;> rfl
  have hc : colAt n ∘ s = colAt n := by funext t; cases t <;> rfl
  rw [hr, hc]

theorem expansion (h : B.Good e) (hs : B.Shimmers) (z : Edge) (p q : Term) :
    let w := p.inf q
    let u b := (p.inlay (patch z b)).inf q
    let v b := (u b).inf (.var (.inl z))
    let x := label B f m
    rk (w.eval x) = rk ((u false).eval x) - rk ((v false).eval x) + rk ((v true).eval x) := by
  intro w u v x
  have t := fun s => tendsto_digit f m h s z.1
  have t₂ := ((t (u false)).sub (t (v false))).add (t (v true))
  let c := 2 + 6 * (leaves p + leaves q)
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply le_of_tendsto_of_tendsto' (((t w).sub t₂).abs)
    (show Tendsto (fun n => c * rate n) route (𝓝 0) by
      simpa only [mul_zero] using rate_route.const_mul c)
  intro n
  let y := digit B m z.1 n
  have hz : y (.inl z) = B.bead (seat n z.2) := B.drop_eq _ _
  have hh := hs.expansion p q y _ (fun _ => ⟨_, _, rfl⟩) hz
  have hy (b) :
      (p.inlay (patch z b)).eval y =
        p.eval (fun t => if t = .inl z then (if b then ⊤ else ⊥) else y t) := by
    rw [Expr.eval_inlay]
    refine congrArg p.eval (funext fun t => ?_)
    by_cases ht : t = .inl z
    · cases b <;> simp [patch, ht]
    · simp [patch, ht]
  simp only [w, u, v, Expr.eval, show digit B m z.1 n = y from rfl, hy]
  exact hh

theorem rk_edge (h : B.Good e) (p : Word) :
    rk (p.eval (edge B f m)) = B.arrayRank p :=
  rk_label f m h p Sum.inl

omit [CutOK L] in
theorem pin_rank (B : Beam L) :
    rk (pin B f m) = rk (B.pin (m, none)) :=
  tendsto_nhds_unique (lim_rk f (fun _ => B.pin (m, none))) tendsto_const_nhds

theorem pin_edge (h : B.Good e) (p : Word) :
    rk (pin B f m ⊓ p.eval (edge B f m)) = rk (pin B f m) * B.arrayRank p := by
  let d n z := digit B m 0 n (.inl z)
  let x n := p.eval (d n)
  rw [← rk_edge f m h p, show p.eval (edge B f m) = f x from lim_eval f p d]
  rw [pin, ← map_inf]
  refine tendsto_nhds_unique (lim_rk f _) <|
    ((lim_rk f _).mul (lim_rk f x)).congr (fun n => Eq.symm ?_)
  refine h.fresh _ (fun z => erase (seat n 0) (seat n z.1)) (fun z => seat n z.2) p ?_
  intro z
  unfold erase
  split <;> simp [seat]

theorem rk_panel (h : B.Good e) {η} (ht : Good.Tight B (m, none) η) (j) :
    rk (panel B f m j) ≤ e + η := by
  refine le_of_tendsto (tendsto_digit f m h (.var (.inr j)) 0) ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop m)] with n hn
  rw [Expr.eval, digit_panel]
  linarith only [(abs_le.mp (h.edge_rank (m, none) (seat n j))).2, ht.small,
    rate_anti (show (m, (none : Option (Bool × ℕ))).1 ≤ (seat n j).1 from hn)]

omit [CutOK L] in
theorem panel_def (B : Beam L) (j) :
    panel B f m j = f (fun n => B.edge (m, none) (seat n j)) :=
  congrArg f (funext fun n => digit_panel B m n j)

omit [CutOK L] in
theorem pin_panel {η} (ht : Good.Tight B (m, none) η) (p : Expr ℕ) :
    rk (pin B f m ⊓ p.eval (panel B f m)) ≤
      rk (pin B f m) * ((1 + η) * rk (p.eval (panel B f m))) := by
  rw [funext (panel_def f m B),
    lim_eval f p (fun n j => B.edge (m, none) (seat n j)), pin, ← map_inf]
  exact le_of_tendsto_of_tendsto' (lim_rk f _)
    ((lim_rk f _).mul ((lim_rk f _).const_mul _))
    (fun n => ht.relative (fun _ => (m, none)) (seat n) p)

omit [CutOK L] in
theorem close {η} (ht : Good.Tight B (m, none) η) (j) :
    rdist (pin B f m ⊓ edge B f m (0, j)) (pin B f m ⊓ panel B f m j) ≤
      rk (pin B f m) * η := by
  have he : edge B f m (0, j) = f (fun n => B.bead (seat n j)) :=
    congrArg f (funext fun _ => B.drop_eq ..)
  rw [he, panel_def, pin_rank, pin, ← map_inf, ← map_inf]
  refine le_of_tendsto (f.tendsto_rdist _ _) ?_
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop m)] with n hn
  rw [one_mul]
  exact ht.close (seat n j) hn

include f in
theorem decorate [CutOK M] (h : B.Good e) (hs : B.Shimmers) :
    Decorated B.arrayRank e := by
  intro η hy he
  obtain ⟨m, ht⟩ := h.find_tight hy he
  let d : Decoration := {
    L := M
    edge := edge B f m
    panel := panel B f m
    pin := pin B f m
  }
  have hlabel : d.label = label B f m := by funext t; cases t <;> rfl
  refine ⟨d, ?_, rk_edge f m h, rk_panel f m h ht, ?_, ?_, ?_,
    pin_edge f m h, pin_panel f m ht, close f m ht⟩
  · change rk (⊤ : M) = _
    rw [← h.top, ← map_top f]
    exact tendsto_nhds_unique (lim_rk f (fun _ => ⊤)) tendsto_const_nhds
  · intro i p
    rw [hlabel]
    exact exchange f m h i p
  · intro z p q
    rw [hlabel]
    exact expansion f m h hs z p q
  · change 0 < rk (pin B f m)
    rw [pin_rank]
    exact ht.positive

end Weft

public theorem Good.decorate (h : B.Good e) (hs : B.Shimmers) :
    Decorated B.arrayRank e := by
  let U : UFrame ℕ := ⟨hyperfilter ℕ⟩
  let : RankUltraBound U (fun _ => L) (fun _ => 1) :=
    .of_top (.of_forall fun _ => zero_le_one) ⟨_, .of_forall fun _ => le_rfl⟩
  exact Weft.decorate (RankUltra.lim U (fun _ => L) (fun _ => 1)) h hs

end Beam
end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
