module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Schedule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft.Resembles.Tips
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoftAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Scroll.Gen
import OAI.NumberTheory.Langlands.RankedLimit

/-! Building an Atelier from Studio with column generator. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Loft

open Spindle Var Entangle
open scoped Ac Matrix.Norms.Elementwise

noncomputable section

variable {C : Ac.{0}} {M : ModeAlg} {w : Tree} {X : C}
variable [Abel C] [Tensor C] [Measured C] [LengthComplete C]
  {s : Studio M X} (hs : s.Valid)
variable {G : Ac.{0}} [Abel G] [Measured G] {Z : G} {g : AF G C}
  {i : Lens g Z (w.eval X)}
  {S : Atelier G (Ticket M w)} {x : S.M Z}

include hs in
theorem illustration (hi : Shell i (s.reg w)) :
    ∃ (S : Atelier G (Ticket M w)) (x : S.M Z), S.Illustration x s i := by
  obtain ⟨xs,hx⟩ := exists_rich w.channel
  let a (t : Ticket M w) c U := t.degree s c ((i.col c).cut U)
  have h c U : Currency.Legal (fun t => a t c U) := cash hs _ _ (reg_cut hi _ _)
  have : Scroll a ⟨1,xs⟩ := by
    refine ⟨fun t => schedule_cut _ _ hs hi (test_mem t), ?_⟩
    intro c A B d K L _ hp he t
    exact ((((h c A).sub (h c B)).sub ((h d K).sub (h d L))).dies hp hx
      (he.antisymm (hp _)) t).le
  obtain ⟨S,x,-,ha,hg⟩ := this.existence
  refine ⟨S,x,⟨hg, ?_, ?_, ?_⟩, hi, ha⟩
  · intro t
    change S.d t (S.col .one x) ⊤ = _
    rw [ha]
    unfold a Ticket.degree
    rw [Lens.cut_top, hs.top]
    rfl
  · intro t c U
    rw [ha]
    exact hs.nonpos _ _ _ (reg_cut hi c U) _ (test_mem t)
  · intro Y y U
    obtain ⟨c,q,hq⟩ := hg y
    change Currency.Legal _
    convert ((h c (q.pull U)).sub (h c q.lo)) using 1
    ext t
    simp only [Pi.sub_apply]
    rw [← ha, ← ha, Atelier.Part.pull t hq]
    abel

variable (hi : S.Illustration x s i)
include hi

theorem tame : S.Tame := by
  constructor
  intro t Y y
  obtain ⟨c,q,hq⟩ := hi.generate y
  refine ⟨-S.d t (S.col c x) q.lo, fun U => ?_⟩
  have h := hi.nonpos t c (q.pull U)
  rw [Atelier.Part.pull t hq] at h
  linarith

include hs

theorem range (p c K) :
    (s.d w c p).reg K ↔ ∃ U, (i.col c).cut U = K := by
  rw [hs.common, hi.shell.iff_range]

theorem regular (p c U) : (s.d w c p).reg ((i.col c).cut U) :=
  (range hs hi ..).mpr ⟨U,rfl⟩

theorem model (t : Ticket M w) (ht : Rich t.probes) (c) :
    ∃ D, Resembles (i.col c).cut (S.d t (S.col c x)) D := by
  obtain ⟨Y,hY,e⟩ := bundle_pad ht
  obtain ⟨D,hD⟩ := hs.closed w c t.p _ hY
  refine ⟨D, fun {_ _} => (i.col c).cut_le hi.shell.toTightAF.faithful,
    hi.shell.toTightAF.cut_rk _, ?_, ?_⟩
  · intro U
    rw [hi.charge, hD.on (regular hs hi ..)]
    exact congrArg Real.toEReal (hs.only _ _ _ (reg_cut hi.shell _ _) _ _ e)
  · intro K h
    exact (range hs hi t.p ..).mp (not_not.mp fun h' => h (hD.off h'))

theorem tight (t : Ticket M w) (ht : Rich t.probes) : S.Tight t := by
  intro Y y r
  obtain ⟨c,q,hq⟩ := hi.generate y
  obtain ⟨D,hD⟩ := model hs hi t ht c
  let π := (i.col c).cut
  have h : Isometry (π ∘ q.pull) := by
    refine Isometry.of_dist_eq fun U V => ?_
    simp only [RankMetric.dist_eq_rdist, rdist, gap, Function.comp_apply, π,
      ← (i.col c).cut_inf hi.shell.exact, ← Sq.pull_inf, hD.rank, Atelier.rk_pull]
    ring
  apply h.isUniformInducing.isComplete_iff.mp
  have eq : π ∘ q.pull '' {U | r ≤ S.d t y U} =
      Set.Icc (π q.lo) (π q.hi) ∩
      (D.toFun ⁻¹' Set.Ici (↑(S.d t (S.col c x) q.lo + r))) := by
    ext K
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_Ici, Set.mem_image,
      Function.comp_apply, π, Set.mem_ofPred]
    constructor
    · rintro ⟨U,hU,rfl⟩
      rw [hD.le, hD.le, hD.on, Atelier.Part.pull t hq]
      exact ⟨⟨q.lo_le_pull U, q.pull_le_hi U⟩, by exact_mod_cast add_le_add le_rfl hU⟩
    · rintro ⟨⟨l,r'⟩,e⟩
      obtain ⟨V,rfl⟩ := hD.cover K (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) e)
      have g := q.pull_push_of_mem (hD.le.mp l) (hD.le.mp r')
      refine ⟨_,?_, congrArg π g⟩
      rwa [hD.on, ← g, Atelier.Part.pull t hq, EReal.coe_le_coe_iff,
        add_le_add_iff_left] at e
  rw [eq]
  let : OrderClosedTopology (Sb (c.eval (w.eval X))) := RankMetric.orderClosedTopology _
  exact (isClosed_Icc.inter (D.usc.isClosed_preimage _)).isComplete

theorem spans : S.Spans := by
  constructor
  rintro ⟨p,xs⟩
  obtain ⟨ys,hy⟩ := exists_rich w.channel
  refine ⟨⟨p,xs++ys⟩,⟨p,ys⟩, tight hs hi ⟨p,xs++ys⟩ (hy.right xs),
    tight hs hi ⟨p,ys⟩ hy, ?_⟩
  intro Y y U
  have h : Currency.Legal (fun t => S.d t y U) := hi.currency y U
  exact eq_sub_of_add_eq (h.append p xs ys).symm
