module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Partition
public import OAI.NumberTheory.HeckeWeil.T.Volume.Mean

/-!
# Rectangular wires
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

namespace Mosaic

variable {S X : Type}

/-- Site alphabet. -/
abbrev Digit (V : View S X) (a : S) := Quotient (V.setoid a)

/-- Site letter. -/
def digit (V : View S X) (a : S) (x : X) : Digit V a := Quotient.mk _ x

/-- Rectangle. -/
structure Rect (V : View S X) : Prop where
  sep : V.Separates
  mix : ∀ x : S → X, ∃ y, ∀ a, V.rel a y (x a)

variable {V : View S X} {s : Finset S}

lemma rel_iff (hv : V.supp ⊆ s) (a : S) (x y : X) :
    V.rel a x y ↔ ∀ i : s, a = i.val → digit V i x = digit V i y := by
  constructor
  · rintro e i rfl; exact Quotient.sound e
  intro h
  by_contra n
  exact n (Quotient.exact (h ⟨a, hv ⟨_, _, n⟩⟩ rfl))

/-- Factorize rectangle. -/
def Rect.chart [Nonempty X] (hr : Rect V) (hv : V.supp ⊆ s) :
    X ≃ (∀ i : s, Digit V i) :=
  Equiv.ofBijective (fun x i => digit V i x)
    ⟨fun x y e => hr.sep (fun a => (rel_iff hv ..).mpr (fun i _ => congrFun e i)), by
      intro d
      let x (a : S) := if h : a ∈ s then (d ⟨a, h⟩).out else Classical.ofNonempty
      obtain ⟨y, hy⟩ := hr.mix x
      exact ⟨y, funext fun i => (show digit V i y = digit V i (x i) from
        Quotient.sound (hy i)).trans (by simp [x, digit])⟩⟩

end Mosaic

variable {K R D : Type} [Field K] [Finite R]

open Gen

variable {C : Tariff K} {r : ℝ} {s : Finset Plane} {g : Gen K R}

namespace Gen

/-- Matrix given by injection. -/
structure Frame (g : Gen K R) (f : R → g.X) : Prop where
  inj : Function.Injective f
  eq : ∀ i x, g.T i x = if x = f i then 1 else 0

variable {f : R → g.X}

lemma Frame.full (hf : Frame g f) : g.Full := by
  let := Fintype.ofFinite R
  rw [full_iff_injective]
  intro x y e
  ext i
  have h := congrFun e (f i)
  simpa [Matrix.vecMul, dotProduct, hf.eq, hf.inj.eq_iff] using h

omit [Finite R]

lemma Frame.row (hf : Frame g f) {k : D → R} (hk : Function.Injective k) :
    Frame (g.rows k) (f ∘ k) :=
  ⟨hf.inj.comp hk, fun _ _ => hf.eq ..⟩

lemma Frame.sees (hf : Frame g f) {I : Type} {l : g.X → I}
    (hl : g.view.Has 0 l) : g.Sees (l ∘ f) := by
  intro i j x y h k e
  replace h : x = f i := by simpa [hf.eq] using h
  replace k : y = f j := by simpa [hf.eq] using k
  subst x y
  exact hl e

end Gen

open Mosaic

namespace Price
variable (P : Price Site C) (r)

lemma sc_pair_wire (X : Type) [Finite X] [Nonempty X] (x y : Site) :
    P.score (ghzView {x, y} X) (fun _ => 0) (fun _ => 1) =
      ↑((dist x y + C.c) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [P.ghz_score (Finset.insert_nonempty ..)]
  simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, width_pair, Nat.card_eq_fintype_card]

variable {f : R → g.X}

lemma rect_wire [Nonempty R] {V : View Plane R} (hr : Rect V)
    (hv : V.supp ⊆ s) (a : Site) :
    P.score (View.atom a R ⊔ V.map (cloud r)) (fun _ => 0) (fun _ => 1) =
      ↑(∑ i : s, (dist a (cloud r i) + C.c) * Real.log (Nat.card (Digit V i))) := by
  have hem (i) : Nonempty (Digit V i) := ⟨digit V i Classical.ofNonempty⟩
  rw [WithBot.coe_sum]
  simp_rw [← P.sc_pair_wire]
  rw [← P.sc_pi (fun _ => View.Score.const _)]
  refine P.sc_iso (hr.chart hv) ?_ (by simp) (by simp [tpi])
  intro b x y
  simp only [View.rel_sup, View.rel_atom, View.rel_map, View.rel_pi, ghzView,
    View.rel_copies, Finset.mem_insert, Finset.mem_singleton, id_eq]
  constructor
  · rintro ⟨e, k⟩ i (rfl | rfl)
    · rw [e rfl]
    · exact Quotient.sound (k _ rfl)
  · intro h
    refine ⟨fun e => (hr.chart hv).injective (funext fun i => h i (.inl e)),
      fun c k => (rel_iff hv ..).mpr ?_⟩
    rintro i rfl
    exact h i (.inr k.symm)

lemma frame_band (hf : Frame g f) (a : Site) :
    P.band r g a (fun i => -g.s (f i)) =
      P.score (View.atom a R ⊔ (g.view.comap f).map (cloud r)) (fun _ => 0) (fun _ => 1) := by
  symm
  refine P.sc_embed (fun i => (i, f i)) (fun _ _ h => (Prod.mk.inj h).1)
    (fun _ _ _ => Iff.rfl) (by simp [pairScore]) (by simp [tensor, hf.eq]) ?_
  rintro ⟨i, x⟩ h
  replace h : x = f i := by simpa [tensor, hf.eq] using h
  exact ⟨i, Prod.ext rfl h.symm⟩

lemma rect_lim [Nonempty R] (hf : Frame g f) (hr : Rect (g.view.comap f)) :
    Tendsto (fun J => P.feeReal r g J (fun i => -g.s (f i)) - rent C R J)
      atTop (𝓝 0) := by
  let V := g.view.comap f
  let s := V.fin.toFinset
  have hv : V.supp ⊆ s := by
    rw [show (s : Set Plane) = _ from V.fin.coe_toFinset]; exact Set.Subset.rfl
  have hem (i) : Nonempty (Digit V i) := ⟨digit V i Classical.ofNonempty⟩
  have lim := tendsto_finsetSum Finset.univ fun (i : s) _ =>
    (dist_cloud_lim r i).mul_const (Real.log (Nat.card (Digit V i)))
  simp only [zero_mul, Finset.sum_const_zero] at lim
  refine lim.congr fun J => ?_
  rw [fee_band, P.frame_band r hf, P.rect_wire r hr hv, WithBot.unbotD_coe,
    rent, Nat.card_congr (hr.chart hv), Nat.card_pi, Nat.cast_prod,
    Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold V; ring

lemma rect_total [Fintype R] (hf : Frame g f) (hr : Rect (g.view.comap f)) :
    P.total r g = ∑ i, g.s (f i) := by
  cases isEmpty_or_nonempty R
  · simp [total]
  have e := tendsto_nhds_unique (P.fee_lim r hf.full _) (P.rect_lim r hf hr)
  simp only [Gibbs.uniform, ← Finset.mul_sum, Finset.sum_neg_distrib,
    mul_neg, ← sub_eq_add_neg] at e
  rw [total, sub_eq_zero.mp e, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

open Shares

omit [Field K] [Finite R] in
lemma tile_rect {k} {l : g.X → Fin k} (tile : g.TilesBy l) (e : R ≃ g.X) (i) :
    Rect (g.view.comap (e ∘ (Subtype.val : Fib (l ∘ e) i → R))) where
  sep := fun _ _ h => Subtype.ext (e.injective (g.sep h))
  mix x := by
    obtain ⟨y, hy, m⟩ := tile.tiles i (fun a => e (x a)) (fun a => (x a).property)
    obtain ⟨z, rfl⟩ := e.surjective y
    exact ⟨⟨z, hy⟩, m⟩

lemma frame_total (ig : g.In s) {k} (tile : g.Tiled k)
    (e : R ≃ g.X) (hf : Frame g e) :
    |P.total r g - ∑ᶠ i, g.s (e i)| ≤ Nat.card R * (C.unit r s * Real.log k) := by
  let := Fintype.ofFinite R
  obtain ⟨l, tile⟩ := tile
  have eq : ∑ᶠ i, g.s (e i) = ∑ i, P.total r (branch g (l ∘ e) i) := by
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp (Equiv.sigmaFiberEquiv (l ∘ e)),
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => (P.rect_total r (g := branch g (l ∘ e) i)
      (hf.row Subtype.val_injective) (tile_rect tile e i)).symm
  rw [eq]
  simpa using P.t_split r hf.full ig (hf.sees tile.tag)

end Price

lemma Law.frame_total (L : Law Site C) (r : ℝ) (ig : g.In s)
    {k} (tile : g.Tiled k) (e : R ≃ g.X)
    (h : ∀ i x, g.T i x = if x = e i then 1 else 0) :
    |L.total r g - ∑ᶠ i, g.s (e i)| ≤ Nat.card R * (10 * C.unit r s * Real.log k) := by
  have hf : Frame g e := ⟨e.injective, h⟩
  rw [← avg_total, ← L.const (∑ᶠ i, _), ← avg_sub]
  exact L.abs_avg_le ((Price.total_bnd r hf.full).sub (.const _)) fun P _ =>
    (P.frame_total r ig tile e hf).trans
      (mul_le_mul_of_nonneg_left (Price.log_factor ..) (Nat.cast_nonneg _))

end OAI.NumberTheory.HeckeWeil.T
