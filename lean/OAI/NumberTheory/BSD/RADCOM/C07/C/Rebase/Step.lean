module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Stencil
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointOps
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product

/-!
# Effect on calibration cross-entries

* On the active axis, read the swapped coupon after reset.
  This gives precisely the patched limit (when the latter exists).
* On a passive axis, the same method works by an elementary spectator
  calculation: the unary action on this axis did not change except for
  adding a spectator.

All instances simultaneously.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}

open HMat

namespace Coupon
variable [T.Laws] [Laws] {c : Coupon T W.G} {F Q : Pen T W.G}

omit [T.Laws] [Laws] in
lemma Stage.add_spect (st : c.Stage F) (N) : (c.spect N).Stage (F.tensR N) :=
  (st.spect N).change (st.right.tensR (Ob.flat _)) rfl rfl

lemma Exhibits.add_spect (e : c.Exhibits F Q) (st : c.Stage F) (N) :
    (c.spect N).Exhibits (F.tensR N) (Q.tensR N) := by
  have st' := st.add_spect N
  have eq := st'.product.toJoint.eqOn (st.product.tensR N).toJoint
    st'.prod.act (st.prod.tensR N.flat).act st'.left.toWidths st'.right.toWidths
  have eq' : ((c.spect N).pair (F.tensR N)).EqOn ((c.pair F).tensR N) c.D :=
    ⟨fun hd => eq.obj (st.subset hd),
      fun hd hd' hs => eq.map (st.subset hd) (st.subset hd') hs⟩
  obtain ⟨a,ha⟩ := e.presents
  refine ⟨e.fine.tensR N.flat,e.supp,e.subset,_,
    (ha.toHomOn.tensR (show N.id :ₒ N ⟶ N by wt)).of_eqOn eq' (.refl ..),
    fun hd => (ha.epi hd).mul N.epi_id, ?_⟩
  intro d hd
  rw [Arr.ker_mul_id, ha.ker hd]
  rfl

lemma spect_gram (st : c.Stage F) (hf : c.Flat F) {Y : Tests T W.G} (hy : Y.Good)
    {N : W.G.Ob} (hn : N.rk = 1) (d) :
    (c.spect N).gram Y (F.tensR N) d = c.gram Y F d := by
  have e := st.exhibits_image hf
  rw [(e.add_spect st N).gram (st.add_spect N) hy.valid,
    hy.gram_tensR e.fine, hn, one_smul, e.gram st hy.valid]

end Coupon

namespace Drill
open Panel Topology

variable (p : Drill T W P G) {U : W.N.Ob} {R : RStep T W P p.r U}
  {l : Filter (RStep T W P p.r U)} {Y : Tests T W.N}

lemma Sound.ready (s : p.Sound R) (good : ∀ q ∈ P, T.E.Good q) :
    Panel.Ready (p.after R) p.y p.K :=
  ⟨s.valid,s.masks,good⟩

lemma match_left (s : p.Sound R) (g : Panel T p.y p.x) :
    g.Matches (p.after R) (p.leftG R g.b g.B g.w) where
  supp := p.left_supp ..
  dom := p.left_dom ..
  fine := (s.fine g.passive).pushT _
  eqOn := s.toAction.gv_left g.passive ..

variable (good : ∀ q ∈ P, T.E.Good q)
include good

lemma match_right (s : p.Sound R) {i} (hne : i ≠ p.x) (g : Panel T p.y i) :
    g.Matches (p.after R) ((g.arm p.v).tensR (W.νη.ob U)) where
  supp := rfl
  dom := rfl
  fine := (g.arm_ok (p.ready good)).fine.tensR (Ob.flat _)
  eqOn := by
    constructor
    · intro u hu
      exact (congrArg (W.gv P _).ob (s.toAction.twin (g.vert hu))).trans (W.ob_gv_star ..)
    · intro u u' t (hu : u.DP _) (hu' : u'.DP _) ht
      have hx : p.x ∉ ({i} : Finset ℕ) := by simp [Ne.symm hne]
      refine (s.toAction.gv_right (g.vert hu) (g.vert hu')
        (by simp [hu.on.diagonal_eq_zero hx,hu'.on.diagonal_eq_zero hx])
        (left_mem _ ht) g.B g.w).trans ?_
      change (W.gv P _).arr (_ ⋆[W.ract P] U.id) = _
      rw [W.arr_gv_star, Ob.widen_id, Map.arr_idT]
      rfl

omit good

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete]

/-- Calibrated step claim: sound, calibration unchanged along passive
axes, active calibration entries given by the patched limit when it exists. -/
structure Step (Y : Tests T W.N) (R : RStep T W P p.r U) : Prop extends p.Sound R where
  active (g : Panel T p.y p.x) {m} (hm : MeasurableSet m) {a} :
    Tendsto (p.patch g Y m) atTop (𝓝 a) → g.cross Y (p.after R) m = a
  other {i} (hne : i ≠ p.x) (g : Panel T p.y i) {m} (hm : MeasurableSet m) :
    g.cross Y (p.after R) m = g.cross Y p.v m

variable [Laws] [Eul.GramTheory] [PhaseV.MaskTheory] [PhaseV.SpectatorTheory]
  [VMark.JointTheory] [Coh.MarkerAPI] (hy : Y.g.Good)
include good hy

lemma reading (s : p.Sound R) {i} (g : Panel T p.y i) {F} (hf : g.Matches (p.after R) F)
    {m} (hm : MeasurableSet m) :
    g.cross Y (p.after R) m =
      ((g.ticket p.v m).spect (W.νη.ob U)).gram Y.g F g.point i g.z :=
  (g.read (s.ready p good) hy hf hm (p.swapped_spect good g s hm)).symm

lemma other (s : p.Sound R) {i} (hne : i ≠ p.x) (g : Panel T p.y i) {m} (hm : MeasurableSet m) :
    g.cross Y (p.after R) m = g.cross Y p.v m := by
  have h := p.ready good
  have f := g.arm_ok h
  have st : (g.ticket p.v m).Stage (g.arm p.v) := g.stage f _
  have rank : (W.νη.ob U).rk = 1 := by rw [W.νη.rk_ob (by wt), s.rank]
  rw [p.reading good hy s g (p.match_right good s hne g) hm,
    Coupon.spect_gram st ((g.exhibits h f hm g.swapped).flat st) hy rank]
  exact g.read h hy f hm g.swapped

lemma active (h : Series Y.g p.r U l) (sp : p.Spare)
    (g : Panel T p.y p.x) {m} (hm : MeasurableSet m) :
    ∀ᶠ R in l, p.Sound R → ∀ a, Tendsto (p.patch g Y m) atTop (𝓝 a) →
      g.cross Y (p.after R) m = a := by
  filter_upwards [h.coupon (p.voter_valid g.passive) (p.valid_ticket good g sp hm)]
    with R hr
  intro s a ha
  rw [p.reading good hy s g (p.match_left s g) hm]
  have hz : g.z ∈ (g.hor W).supp := by simp [g.hor_supp]
  rw [← p.ticket_patch good g hm hy] at ha
  exact hr.2 _ g.point_mem g.z hz a ha

lemma step [VMark.VerticalTheory] [PhaseV.OperationTheory]
    (h : Series Y.g p.r U l) (sp : p.Spare) :
    ∀ᶠ R in l, p.Step Y R := by
  have ha : ∀ᶠ R in l, ∀ (g : Panel T p.y p.x) m, MeasurableSet m → p.Sound R →
      ∀ a, Tendsto (p.patch g Y m) atTop (𝓝 a) → g.cross Y (p.after R) m = a :=
    h.all fun g => h.all fun _ => h.imp fun hm => p.active good hy h sp g hm
  filter_upwards [p.sound h good, ha] with R s a
  exact ⟨s,fun g _ hm => a g _ hm s _, p.other good hy s⟩

end Drill
end OAI.NumberTheory.BSD.RADCOM.Rot
