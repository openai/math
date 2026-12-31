module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Permit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Purchase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldCost

/-!
# Permit tests by merging a trial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

variable [Process] [Helpers] [Finite L] [∀ n, Finite (Ls n)] [Finite M]
variable {D : Stage p N κ} {w v : World D}
variable {x : ∀ n, State (D.c n).D.data (Ls n)}
variable {t b d : ℝ} {f : L → M}

namespace World

lemma Permit.reflect (h : v.Permit x d) (hv : w.Free v) : w.Permit x d := by
  intro r hr
  obtain ⟨e,he,her⟩ := exists_between hr
  rw [← sub_add_cancel r e]
  filter_upwards [h e he,hv (r-e) (by linarith)] with n hn hk using hn.reflect hk

lemma exists_ledger (hh : ∀ B, w.Holds (0,t) (f ⁻¹' B)) :
    ∃ v, w.Free v ∧ v.Ledger t f := by
  refine ⟨⟨fun n => (w.k n).add (slate (0,t) (f ∘ κ n)),
      w.good.mono fun _ hg => hg.add Kit.legal_slate⟩,?_,?_⟩
  · intro r hr
    filter_upwards [allows_record.mpr hh r hr,w.good] with n hn hg
    exact (charge_slate hg hn).bounded.spend (by linarith)
  · exact .of_forall fun _ => Kit.empty_sub.add_sub Set.subset_union_right

end World

omit [Finite M] in
lemma Ticket.Fits.through {c : LocalScene p N} {m} {z : Ticket c t f m}
    {H : Kit c.s p N L} {P : Probe c.D.data L}
    (h : z.Fits H)
    (hq : Charge c P (H.union z.kit) (full c.frame (0,t) z.signal b) d) :
    Through c P H (z.price b) (tolerance m + d) := by
  have k := h.bounded.trans hq.bounded
  rw [← Kit.union_add] at k
  have r := (k.through_union (z.good_final b) h.disjoint).shift (-z.offset)
  exact r.mono le_rfl (by linarith)

namespace Stack.Fits

variable {s : Stack D t f}

omit [Finite M] in
lemma permit (h : s.Fits w)
    (hq : h.install.Afford (D.full (0,t) s.signal b) d)
    (hp : Probe.WeakLE D.U (fun n => (x n).val) (s.price b)) :
    w.Permit x d := by
  intro r hr
  have he : 0 < (r-d)/3 := by linarith
  filter_upwards [h,hq (d+(r-d)/3) (by linarith),hp _ he,s.small he] with n hn hq hp hs
  exact ((hn.through hq).shift _).mono hp (by linarith)

lemma merge (h : s.Fits w) (hq : w.Allows x)
    (hp : Probe.WeakLE D.U (s.price b) (fun n => (x n).val)) :
    ∃ v, w.Free v ∧ s.buy b ≤ v := by
  have hc (n) (hn : (s.z n).Fits (w.k n)) :
      (w.k n).Compat ((s.buy b).k n) :=
    (Kit.empty_apart.mpr hn.disjoint).compat Kit.empty_sub Kit.empty_sub
  refine ⟨⟨fun n => (w.k n).union ((s.buy b).k n),
      h.mono fun n hn => hn.good.union ((s.z n).good_final _) (hc n hn)⟩,
    ?_,h.mono fun n hn => (hc n hn).sub_union_right⟩
  intro r hr
  filter_upwards [h,hq _ (half_pos hr),hp _ (half_pos hr)] with n hn hq hp
  exact spend_union hn.good ((s.z n).good_final _) hn.disjoint
    ((s.z n).one_le_price b) ((hq.shift _).mono hp (by linarith))

end Stack.Fits

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
