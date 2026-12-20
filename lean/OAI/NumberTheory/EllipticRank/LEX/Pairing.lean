module

public import OAI.NumberTheory.EllipticRank.LEX.Parquet

/-! Dual price bound with spectator. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trace
open Config
variable {τ : E.Trace} {c d : E.Chart} {X : Exact E.Ω} {α : Type} {f : E.Ω → α}

namespace Mount
variable (h : τ.Mount c d X f)
variable {z : Ctx E.flow} (r : E.Roster z) (l : Disjoint τ.roots r.roots)
include h l

lemma dis : Disjoint c r.chart :=
  h.holds.sound.disjoint (Chart.sound_roots _) h.within (Chart.within_roots _)
    (Finset.disjoint_coe.mpr l)

lemma joint_le [DecidableEq E.Spot]
    (T : Exact (α × z.Ω)) {s} (hs : 0 ≤ s) :
    E.tariff (h.basis.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).bill (c ∪ r.chart) none
        ((X + tap f).stamp 0 + tap r.vec + T.pull (fun ω => (f ω, r.vec ω))) s := by
  let Y := τ.prolog c s + (X + tap f).stamp 0
  have b : Scoped c Y :=
    ((h.holds.sound.lead _ _).add (h.holds.frozen _)).add h.small
  rw [bill_cold]
  let T' := T.pull (fun ω => (f ω, r.vec ω))
  have ineq : tap r.vec + (Y + T') ≤ (τ.enlarge r.roots).prolog (c ∪ r.chart) s +
      ((X + tap f).stamp 0 + tap r.vec + T') := by
    unfold Y
    rw [add_assoc, add_left_comm, ← add_assoc (tap r.vec),add_comm (tap r.vec)]
    exact Test.add_le.mpr ⟨(prolog_union r (h.dis r l) _).trans Test.fst_le, Test.snd_le⟩

  refine le_trans ?_ (sub_le_sub (Chart.mono _ _ _ ineq) le_rfl)
  rw [Chart.right_price r (h.dis r l) _ b h.uses T, tariff,div_le_iff₀ E.Z_pos,sub_mul,
    div_mul_cancel₀ _ E.Z_pos.ne',fare_offset r l (h.dis r l)]
  have g : (manifest E.S E.K (T.dil E.D)).Good := good_manifest _ _ _
  have u := h.book.duet (Kit.rig_ready z) hs .cold g
  rw [h.echo.joint (Kit.rig_ready z).roll (good_send.add ((h.book.playable hs).good_aug _ g))] at u
  exact u

lemma basis_joint (T : Exact (α × z.Ω)) :
    E.tariff (h.basis.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0 + tap r.vec + T.pull (fun ω => (f ω, r.vec ω))) := by
  classical
  let Y := T.pull (fun ω => (f ω, r.vec ω))
  have lf : (τ.enlarge r.roots).Live (X + tap r.vec) f :=
    (h.live.persist (τ.extends_left _)).trans (.le Test.fst_le)
  have j := aug_p (h.frame.enlarge (r.good_vec _) l) lf
    ((lf.pair (.le Test.snd_le)).pull T)
  rw [add_right_comm X,Test.add_stamp,Test.add_stamp (T := X) (U := tap r.vec)] at j
  obtain ⟨a,e⟩ := j
  have rt : Scoped (c ∪ r.chart : E.Chart) (tap r.vec) :=
    Scoped.exact_iff.mpr (r.uses_vec.mono Finset.subset_union_right)
  have yy : Scoped (c ∪ r.chart : E.Chart) Y :=
    Scoped.pull ((h.uses.mono Finset.subset_union_left).map₂
      (r.uses_vec.mono Finset.subset_union_right) Prod.mk) _
  have holds : (τ.enlarge r.roots).Holds (c ∪ r.chart) :=
    ⟨h.holds.sound.union (Chart.sound_roots _),
      fun _ m => (h.holds.rows _ m).mono Finset.subset_union_left⟩
  refine le_trans ?_ e.le
  refine ge_of_tendsto ((a.cold.tendsto holds
    (((h.small.mono Finset.subset_union_left).add rt).add yy)).mono_left (fast.horizon_le _)) ?_
  exact (Clock.eventually_ge 0).mono (fun _ hs => h.joint_le r l T hs)

lemma joint (T : Exact (α × z.Ω)) :
    E.tariff (h.medal.reel.prod (Kit.rig z 0)) T ≤
      (τ.enlarge r.roots).p (X.stamp 0 + tap r.vec + T.pull (fun ω => (f ω, r.vec ω))) := by
  refine le_trans (div_le_div_of_nonneg_right ?_ E.Z_pos.le) (h.basis_joint r l T)
  have b := (Reel.flight_scripted h.basis id good_zero).cold h.stock
    h.stock.promote.toStock (Kit.rig_ready z).toStock (good_manifest _ _ (T.dil E.D))
  rw [show Prod.map id id = @id (α × z.Ω) from rfl,pull_id] at b
  exact b

omit l

lemma coin : τ.Coin X f h.medal where
  frame := h.frame
  live := h.live
  bound := h.bound
  rate := h.rate
  height := h.height
  joint _ := h.joint

end Mount

end Trace
end Env
end OAI.NumberTheory.EllipticRank.LEX
