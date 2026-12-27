module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.ProjectAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.GlobalTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Admission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank

/-!
# Arithmetic comparison

Over a clopen cell: when an algebraic center reads constantly c on the cell
and rewrite there is admissible (integral, unit if writing away from index
zero), the global marker applies with fee zero on the cell, and induces
exactly the local operator from Reed at c.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed
namespace Primed.Cell

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P2 P3 Marker Jets
open FM hiding R

variable {p : Nat.Primes} {R : Realization} [R.World] (B : Cell R p)

private lemma arith {w : ℝ} (hw : 0 < w) (t : ℝ) :
    max 0 (1 - max t 0 / w) = (w - clip w t) / w := by
  apply (eq_div_iff hw.ne').mpr
  rw [max_mul_of_nonneg _ _ hw.le, sub_mul, div_mul_cancel₀ _ hw.ne', zero_mul, one_mul]
  unfold clip
  grind

/-- Projected global Laurent jet = local jet. -/
lemma jet (i : Idx) (u : Ori) {a} {c : Cp p} (hc : ‖c‖ ≤ 1)
    (ha : ∀ w ∈ B.U, w.read a = c) (t : ℝ) :
    (B.screen i.m).jet i.D u a t = B.stack.keys.jet i u.marker u.rev c t := by
  apply eq_of_le_of_size_eq
  · refine ge_of_tendsto (B.tuned.laws.van_limit i _ ⟨u.rev,c,hc⟩ t) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact jet_le_film (B.screen i.m) _ u hc ha t (lt_of_lt_of_le hr (le_max_left ..))
  · rw [B.tuned.laws.jet_size i _ _ _ t hc, Screen.size_jet, arith u.aperture_pos, mul_comm]
    rfl

section Global

variable (R) (x : ℝ) (m : ℕ) [NeZero m] {u : Ori} {a : Qbar} {J : Band}

private lemma endBand (hJ : J ≤ u.span) {y}
    (hy : R.perform x m ((R.ops x).proj u J) y = y) :
    y ∈ (R.stage x m).van (u.index 0) J.fst := by
  refine ((R.tay_factors x u 0 J.fst m).zero y).mp ?_
  have e : (u.head J.fst).snd ≤ J.fst :=
    (u.clip_eq hJ.1 (J.fst_le_snd.trans hJ.2)).le
  rw [← hy, ← Module.End.mul_apply, ← map_mul, (R.estimates.laws x).tay_zero,
    (R.estimates.laws x).proj_mul_zero u e, map_zero]
  rfl

private lemma global (hJ : J ≤ u.span) (ha : J.fst = 0 ∨ a ≠ 0) (y z)
    (e : R.perform x m ((R.ops x).repl u a J) y = z) :
    z ∈ (R.stage x m).van (u.index 0) J.fst ∧
    z ∈ (R.stage x m).van (u.flip.index 0) (u.aperture - J.snd) ∧
    y - z ∈ (R.stage x m).van (u.index a) J.length := by
  have hz : R.perform x m ((R.ops x).proj u J) z = z := by
    rw [← e, ← Module.End.mul_apply, ← map_mul, (R.estimates.laws x).proj_repl hJ ha]
  refine ⟨endBand R x m hJ hz, endBand R x m (u := u.flip) ((u.flipI_le J).mpr hJ)
    (by rw [(R.estimates.laws x).proj_flip]; exact hz), ?_⟩
  refine ((R.tay_factors x u a J.length m).zero _).mp ?_
  rw [map_sub, ← e, ← Module.End.mul_apply, ← map_mul,
    (R.estimates.laws x).tay_repl hJ ha, sub_self]

end Global

private lemma apply_of {C : Type 1} [SmallCategory C] [Abelian C] {X : C} {f : End X}
    {onto away} (h : Projects f onto away) {x y : El X} (hy : y ∈ onto)
    (hd : x-y ∈ away) : ap f x = y := by
  obtain ⟨h,rfl,rfl⟩ := h
  rw [mem_kernelSubobject, map_sub, sub_eq_zero] at hd
  rw [hd]
  obtain ⟨z,rfl⟩ := (mem_imageSubobject ..).mp hy
  rw [← ap_comp, show f ≫ f = f from h]

variable (i : Idx) {u : Ori} {J : Band} {c : Cp p} {a : Qbar}

abbrev screenPane := (B.screen i.m).sheet i.D

omit [R.World] in
lemma point : ∃ w, w ∈ B.U := Set.nonempty_iff_ne_empty.mpr
  (fun h => B.nonempty (SetLike.coe_injective h))

omit [R.World] in
private lemma nonzero (ha : ∀ w ∈ B.U, w.read a = c) (hc : ‖c‖ = 1) : a ≠ 0 := by
  obtain ⟨w,hw⟩ := B.point
  intro e
  simp [← ha w hw, e] at hc

lemma admits (hc : Taylor u.aperture J c) (ha : ∀ w ∈ B.U, w.read a = c) :
    ∃ d : Pole, 0 ≤ d ∧ (∀ w ∈ B.U, d (.inl w.val) = 0) ∧
      ((R.ops B.x).repl u a J).Admits d :=
  R.admits_repl_on B.x hc.1
    (fun w hw => by rw [← w.norm_read, ha w hw]; exact hc.2.1)
    (hc.2.2.imp_right fun h => ⟨nonzero B ha h, fun w hw =>
      by rw [← w.norm_read, ha w hw, h]⟩)

private lemma van {q} (hq : (B.screen i.m).sect.At q B.h) (u : Ori)
    (hc : ‖c‖ ≤ 1) (ha : ∀ w ∈ B.U, w.read a = c) (t)
    {y} (hy : (B.screen i.m).T.W.emb q y ∈ (B.screen i.m).T.van (u.index a) t) :
    ap ((B.screen i.m).read i.D q) y ∈ B.stack.keys.jet i u.marker u.rev c t := by
  rw [← B.jet i u hc ha]
  rw [Stage.emb_mem_van] at hy
  exact FM.le_iff.mp (((B.screen i.m).regular u a).read_jet hq.below t _)
    ((mem_push ..).mpr ⟨y,hy,rfl⟩)

/-- Global rewrite with zero fee on the cell realizes the local Taylor operation.
See also `admits` (which by definition supplies such a shift f). -/
theorem compare (hc : Taylor u.aperture J c) (ha : ∀ w ∈ B.U, w.read a = c)
    {d : Pole} (hd : 0 ≤ d) (hz : ∀ w ∈ B.U, d (.inl w.val) = 0)
    (f : Sat (R.sWire B.x) (R.sWire B.x) d)
    (hf : f.motion = (R.ops B.x).repl u a J) :
    (B.screen i.m).test.map (f.onPane (B.screenPane i) (B.screenPane i)) =
      B.stack.keys.op i u.marker u.rev (.taylor J c) := by
  let S := B.screen i.m
  let t := (B.screenPane i).τ
  let q := t + d
  have h : t ≤ q := le_add_of_nonneg_right hd
  have ht : S.sect.At t S.h := S.sect.pane_τ _ _
  have hq : S.sect.At q S.h := by
    intro w hw
    rw [Pole.add_apply, ht w hw, show d w.lab = 0 from hz w hw, add_zero]
  rw [Sat.onPane, CategoryTheory.Functor.map_comp, S.map_read hq i.D]
  apply ap_ext; intro x
  let y := ap (S.T.W.incl h) x
  let z : El (S.T.W.obj q) := ap (S.test.map (f.app t q le_rfl)) x
  have e : R.perform B.x S.m ((R.ops B.x).repl u a J) (S.T.W.emb q y) =
      S.T.W.emb q z := by
    rw [← hf, S.T.W.emb_incl h]
    exact R.perform_emb _ _ f le_rfl x
  obtain ⟨hz₁,hz₂,hd⟩ := global R B.x S.m hc.1
    (hc.2.2.imp_right (nonzero B ha)) _ _ e
  have hy : ap (S.read i.D q) y = x := by
    rw [← ap_comp, S.T.incl_read h hq.below, S.T.read_τ]
    exact ap_id ..
  rw [ap_comp]
  symm
  refine apply_of (B.tuned.laws.elementary.taylor _ _ _ _ _ hc) ?_ ?_
  · rw [Keys.H, mem_inf]
    exact ⟨van B i hq u (by simp) (fun _ _ => map_zero _) _ hz₁,
      van B i hq u.flip (by simp) (fun _ _ => map_zero _) _ hz₂⟩
  · have hv := van B i hq u hc.2.1 ha J.length (y := y-z) (by rw [map_sub]; exact hd)
    rw [map_sub, hy] at hv
    exact hv

/-- In particular, projection to a subcell and change of coefficients
intertwine the full local operators. -/
lemma natural {B' : Cell R p} (n : ℕ)
    {f : ∀ D, (B.screen i.m).V D ⟶ (B'.screen n).V D}
    (h : (B.screen i.m).Along (T := B'.screen n) f) (μ b t) :
    wire (f i.D) (B.stack.keys.op i μ b t)
      (B'.stack.keys.op ⟨n,trivial,i.D⟩ μ b t) := by
  refine B.tuned.laws.elementary.wire_of_jet (i := i) (i' := (⟨n,trivial,i.D⟩ : Idx))
    (μ := μ) (ν := μ) B'.tuned.laws.elementary (f i.D) rfl ?_ b t
  intro b a s ha _ _
  let z : Center (Cp p) := ⟨b,a,ha⟩
  exact le_of_tendsto_of_tendsto'
    (((continuous_push (f i.D)).tendsto _).comp (B.tuned.laws.van_limit i μ z s))
    (B'.tuned.laws.van_limit ⟨n,trivial,i.D⟩ μ z s)
    (fun r => h.cut ori (stamp (Stack.steep μ z r s)) i.D)

end Primed.Cell
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
