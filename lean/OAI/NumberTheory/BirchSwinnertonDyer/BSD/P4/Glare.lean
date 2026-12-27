module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Routes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireBatch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Bias
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightWeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot

variable {R : Realization} [R.World] {α I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I}
    {M : ModelPlan} {D E : OTb b I}

open P3 in
private def measure (s : Sonde R b B) :
    GeoMap (Ctrl b.u Pole) (Ctrl b.u Seam) (RefinedPole s.p) Seam :=
  (GeoMap.eval Pole Seam b.u s.i).trans (.changePole Seam (ordinary _) (by simp))

private lemma lo (M : ModelPlan) (a : Letter) : -a.lo ≤ M.cost a :=
  (neg_le.mpr a.neg_poleHeight_le_lo).trans (M.paysCost a).le

private lemma hi (M : ModelPlan) (a : Letter) : a.hi ≤ M.cost a :=
  a.hi_le_poleHeight.trans (M.paysCost a).le


open P3 in
lemma wire_sheen (s : Sonde R b B) (h : WrdCtrl b.u w) (M : ModelPlan) :
    IsFrame (h.tab M.cost) (h.tab M.cost) FrameRule
      (RΓ ((s.tw (.ord b I)).functor ⋙ s.sense.X (w s.i))) := by
  let m := measure s
  let cost := m.scale ∘ h.tab M.cost
  have ha : m.PreservesApart :=
    fun _ _ t => RefinesPole.apart_ordinary (t _)
  have hg := m.preservesFrameRule (I := I)
    ((PreservesSite.eval Pole b.u s.i).trans (PreservesSite.ordinary _))
  refine ((s.sense.frame (w s.i) 0).weaken (lo' := cost) (hi' := cost) ?_ ?_).precomp m ha hg rfl rfl
  · rw [WW.bias_zero]
    exact fun i => (w s.i).margin_mono i (fun a _ _ => hi M a)
  · rw [WW.bias_zero]
    intro i
    rw [Pi.neg_apply, ← WW.margin_neg]
    exact (w s.i).margin_mono i (fun a _ _ => lo M a)

namespace Factor.Job

variable {n : ℕ∞} {S : Drapery R} (C : Catalog R M n)
variable (j : Job R M n b I S)

abbrev flare (s : Sonde R b j.B) := s.sense.X (j.P s.i)

abbrev onTw (s : Sonde R b j.B) :=
  (s.tw (.ord b I)).functor ⋙ j.flare s

lemma sheen (s : Sonde R b j.B) : IsFrame j.margin j.margin FrameRule (RΓ (j.onTw s)) :=
  (wire_sheen s j.ctrl M).weaken j.tab_le j.tab_le

lemma flare_pm (k : Sonde R b j.B) : IsPMat k.sense.rays (j.flare k) :=
  k.sense.isPMat _

variable {j}

lemma Wide.lit (h : j.Wide D) : Lit R j.B j.P D .nil :=
  fun k => (j.sheen k).toInertia.inZero h.wideWith

lemma dark_wire {A : Type*} [Category* A] [Abelian A]
    {X : Sh I (OTb b I) A} {mu : Profile b.u I}
    (f : IsFrame mu mu FrameRule (RΓ X)) {x : I} (h : D.width x ≤ -(mu x)) :
    IsZero ((Γ X).obj D) :=
  ((CochainComplex.isGE_iff ..).mp (f.toInertia.ge_one_of_width h) 0
    (by decide)).isZero_homology.of_iso (Γzero X D).symm

lemma p_zero (h : D.width j.x ≤ -(j.margin j.x)) :
    IsZero (j.p (wire D)) :=
  Pi.isZero_iff.mpr (fun k => dark_wire (j.sheen k) h)

variable {s t : Span b.u}

/-- A detector length. -/
def Detect (j : Job R M n b I S) (D : OTb b I) (s : Span b.u) : Prop :=
  j.margin j.x + D.width j.x ≤ s.val

omit [Finite I] [LinearOrder I] in
lemma Detect.mono (d : j.Detect D s) (le : s ≤ t) : j.Detect D t :=
  d.trans le

omit [LinearOrder I] in
lemma Detect.dark (d : j.Detect D s) :
    (j.before D s).width j.x ≤ -(j.margin j.x) := by
  unfold Detect at d
  rw [show (j.before D s).width j.x = D.width j.x - s.val by
    simp [before, iarch_eq, sub_eq_add_neg]]
  exact sub_le_iff_le_add.mpr (le_neg_add_iff_add_le.mpr d)

namespace Wide
variable (h : j.Wide D)
include h

lemma p_ses (eq : D + (iarch j.x s).val = E) :
    IsSES (j.p.hop (bar_cut eq).first) (j.p.hop (bar_cut eq).last) :=
  (bar_cut eq).ses R j.B j.P ((j.safe s).regular R j.B) h.lit

lemma pq_ses (eq : D + (iarch j.x s).val = E) :
    IsSES (j.pq.hop (bar_cut eq).first) (j.pq.hop (bar_cut eq).last) :=
  (h.p_ses eq).map (S.mist b j.B)

lemma p_split (d : j.Detect D s) : IsSplitMono (j.p.hop (rd j.x D s)) := by
  have m : Mono (j.p.hop (rd j.x D s)) :=
    ((Stripe.flag (.nil) D j.x s).exact ((j.safe s).regular R j.B) j.P).mono_iff.mpr
      ((p_zero d.dark).eq_of_src ..)
  have (k : Sonde R b j.B) : IsSplitMono (j.p.hop (rd j.x D s) k) := by
    have := (Pi.mono_iff _).mp m k
    exact @IsPMat.splitMono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((j.flare_pm k).qslot ((j.safe s).regular R j.B k (j.P k.i)))
      _ _ _ ((j.flare_pm k).repr (h.lit k)) (j.p.hop (rd j.x D s) k) this
  exact IsSplitMono.mk' ⟨fun k => retraction (j.p.hop (rd j.x D s) k),
    funext fun k => IsSplitMono.id (j.p.hop (rd j.x D s) k)⟩

end Wide

lemma Early.om_detect (h : j.Early D) (d : j.Detect D s) :
    (j.ow C D).LSM (j.om C D s) (j.o.hop (rd ..)) := by
  let m : (j.original C).Warm .nil (j.half D) := h.old_wire C
  refine m.read Panel.safe_nil (j.safe s) (Stripe.flag (.nil) (j.half D) j.x s)
    (dark_wire (j.old_frame C) (x := j.x) ?_)
  rw [Job.half, add_sub_right_comm, Twist.width_add, Pi.add_apply]
  refine (add_le_add_left d.dark _).trans ?_
  rw [margin_apply, ite_eq_left rfl, Δ, iarch_eq, val_archMark, width_heft_self,
    neg_add, add_right_comm, neg_add_cancel, zero_add]

lemma pq_tail_zero {u} (eq : D + (iarch j.x t).val = E) (add : s+t=u) :
    j.pq.hop (bar_tail eq add).first ≫ j.pq.hop (bar_tail eq add).last = 0 := by
  have z : j.p.hop (bar_tail eq add).first ≫ j.p.hop (bar_tail eq add).last = 0 :=
    ((bar_tail eq add).stripe.exact ((j.safe t).regular R j.B) j.P).zero
  change (S.mist b j.B).map _ ≫ (S.mist b j.B).map _ = 0
  rw [← Functor.map_comp,z,Functor.map_zero]

end Factor.Job
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
