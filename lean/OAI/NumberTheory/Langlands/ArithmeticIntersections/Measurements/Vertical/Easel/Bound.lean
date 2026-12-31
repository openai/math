module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Net
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Reel.Lower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Purchase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate

/-!
# A mask paying its way

Record-only at zero, with nonpositive truncated profiles. Thus the net price
is essentially just that of the ledger.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Easel

open Assembly Oscillator Filter Literal Mask Capture

variable {p : ℕ} [Fact p.Prime] {I J W N L M : Type}

variable [Fintype I] [Fintype J] [Fintype W] [Finite M]
variable {r : Config I J W} {t : Tape I M (QpBar p)} {a : Apt N}

def PriceOK (δ : ℝ) {c : LocalScene p N} {m n} (x : Run r t a c m n) : Prop :=
  Bounded c 1 (ledger c 0 id) x.kit (x.fare - δ/2) (x.fare - δ/2 + δ)

variable [Engine]

private lemma of_net {c : LocalScene p N} {m n} {x : Run r t a c m n} {δ : ℝ}
    (lo : 1 ≤ x.net.shift ↑(δ/2))
    (hi : x.net ≤ (c.D.record (0,0) id).val.shift ↑(δ/2)) :
    PriceOK δ x := by
  obtain ⟨i,hi'⟩ := x.hr.zero_mem
  have h := Config.slate_scroll (a := a) (p := p) (s := c.s) (L := M) (r := r) i
  rw [hi',Apt.site_zero] at h
  have hs : (ledger c 0 id).Sub x.kit :=
    ⟨Kit.empty_sub.osc, Set.union_subset Kit.empty_sub.stock
      (h.trans (x.stock.ge.trans ((x.core_station 0).trans x.station_kit).stock))⟩
  have hd : Disjoint (ledger c 0 (id : M → M)).osc.dom x.kit.osc.dom := by simp [ledger]

  suffices e : Bounded c 1 (ledger c 0 id) ((ledger c 0 id).union x.kit)
      (x.fare - δ/2) (x.fare - δ/2 + δ) by rwa [hs.union_left] at e
  refine bounded_union good_ledger x.kit_good hd ?_ ?_
  · rw [Run.net,Probe.shift_shift,← EReal.coe_add,show -x.fare + δ / 2 = -(x.fare - δ/2) by ring] at lo
    rwa [Probe.shift_le_iff,← EReal.coe_neg]
  · have h : Through c 1 (ledger c 0 id) (c.D.record (0,0) (id : M → M)).val 0 :=
      through_record Kit.control_add_slate
    rw [Run.net,Probe.shift_le_iff,Probe.shift_shift,← EReal.coe_neg,← EReal.coe_add] at hi
    exact (h.shift _).mono hi (by linarith)

variable [Nontrivial N] [ProfileAPI] [Nonempty J]

private lemma upper {c : ℕ → LocalScene p N} {rte} (X : Reel r t a rte c)
    (hz : ∀ i, r.w i = 0) (hp : ∀ i q, r.trunc i q ≤ 0) :
    Probe.WeakLE Wind.mix X.net (fun k => ((c k).D.record (0,0) id).val) := by
  let w : World (Reel.plain M c) := {
    k := fun k => ledger (c k) 0 id
    good := .of_forall fun _ => good_ledger
  }
  have hw : w.Ledger 0 id := .of_forall fun _ => .refl _
  have hf : Filed r a w := fun i e => by rw [hz,Apt.site_zero]; exact hw.holds e
  let : Nonempty W := X.hr.zero_mem.nonempty
  have hg : Goal r t a w :=
    ⟨hf,fun i => .of_forall fun q => (hf.roof X.hr i q).mono (by simpa [Config.g,hz] using hp i q)⟩
  intro ε hε
  filter_upwards [X.absorb rfl hg ε hε] with k hk
  change total (c k) 1 (ledger (c k) 0 id) .one * X.net k ≤
    (total (c k) 1 (ledger (c k) 0 id) .one * (r.index a (c k) M).val).shift _ at hk
  rw [total_one_bg,bill_ledger,
    show r.index a (c k) M = (c k).D.record (0,0) id by simp [Config.index,hz]; rfl] at hk
  exact (le_mul_of_one_le_left' (State.one_le _)).trans
    (hk.trans (Probe.shift_mono (State.val_mono (sup_le le_rfl le_rfl)) le_rfl))

lemma price (hz : ∀ i, r.w i = 0) (hp : ∀ i q, r.trunc i q ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, ∀ c (x : Run r t a c m n), PriceOK δ x := by
  suffices h : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ x : Σ c, Run r t a c m n, PriceOK δ x.2 by exact h.mono fun _ g => g.mono fun _ k c x => k ⟨c,x⟩
  refine Wind.run (X := fun m n => Σ c, Run r t a c m n) (P := fun x => PriceOK δ x.2) ?_
  intro rte x
  let X : Reel r t a rte (fun k => (x k).1) := ⟨fun k => (x k).2⟩
  filter_upwards [X.net_lower _ (half_pos hδ),upper X hz hp _ (half_pos hδ)]
    with k lo hi using of_net lo hi

end Easel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
