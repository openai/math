module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Score
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ChartFocus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PlayAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Moderate rendering

Preparing the ingredients of trial plays and their first properties.
See `Score`. Here:

* jet agreements on the slab;
* bounds for microphones (inputs);
* slates and kits of solutions and guests;
* given just the pose prescription (`Intro`), rendering and basic
  poly estimates;
* with remaining slots (`Riff`), outflow barriers;
* channel support on a standard patch, with margins on trials;
* recording the path.

Uses only the slot and pose part of the prescription, not the cusp
estimates; thus also supporting the proofs of the prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

/-! ## Auxiliary estimates -/

section
namespace Scale.PolyAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Scale} {m n : ℕ∞} {d e h : ℕ}

theorem jac_right {f : ℋ (E × X d → X e)} {x : ℋ (E × X d)}
    (hf : K.PolyAt n f x) (hle : m+1 ≤ n) :
    K.PolyAt m (fun y => jac (fun z => f (y.1, z)) y.2) x :=
  .pi fun i => .pi fun j => (hf.pd_right j hle).apply i

variable {x : ℋ E}

theorem mm {A : ℋ (E → Mat d e)} {B : ℋ (E → Mat e h)}
    (hA : K.PolyAt n A x) (hB : K.PolyAt n B x) :
    K.PolyAt n (fun y => (A y).mm (B y)) x :=
  .pi fun i => .pi fun j => .sum _ fun k _ =>
    ((hA.apply i).apply k).mul ((hB.apply k).apply j)

theorem pull {A : ℋ (E → Mat d)} {B : ℋ (E → Mat d e)}
    (hA : K.PolyAt n A x) (hB : K.PolyAt n B x) :
    K.PolyAt n (fun y => (A y).pull (B y)) x :=
  mm (.pi fun i => .pi fun j => (hB.apply j).apply i) (hA.mm hB)

theorem unpack {A : ℋ (E → ER.Ten ℝ)} (hA : K.PolyAt n A x) :
    K.PolyAt n (fun y => (ER.unpack (A y) : Mat 4)) x :=
  .pi fun _ => .pi fun _ => hA.apply _

end Scale.PolyAt
end

namespace Aug

open Source (Config)
open Filter Topology Set Scale

variable {c : Config} {K : Scale} {s : Stage}

theorem negl_lt {x r : ℋ ℝ} (hx : K.Negl x) (hr : K.Modt r⁻¹) (hpos : Ev (0 < r)) :
    Ev (x < r) := by
  evt [hpos, (hx.mul_modt hr).cv.ev (gt_mem_nhds one_pos)] with h g
  exact (div_lt_one h).mp (by rwa [div_eq_mul_inv])

theorem ev_words {ι : Type} [Fintype ι] {P : ℋ (List ι → Prop)} {k : ℕ}
    (h : ∀ w : List ι, w.length ≤ k → Ev (P w)) :
    Ev (∀ w : List ι, w.length ≤ k → P w) := by
  have : Ev (∀ w : TapeIdx ι k, P w.val) :=
    Filter.eventually_all.mpr fun w => h _ w.property
  exact this.mono fun h w hw => h ⟨w, hw⟩

/-- Lift via point jet evaluations; no boundary issues for the
parameter differentiations. -/
theorem poly_depicts {U E F ι : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : ℋ (Set E)} {k m n : ℕ} {x : ℋ U}
    {v : ℋ (U → CKSpace k s F)} {f : ℋ (U → E → F)}
    (hd : ∀ y : ℋ U, K.Negl (y-x) → Ev (Depicts (v y) (f y)))
    (hf : ∀ z : ℋ E, Ev (z ∈ s) → K.PolyAt n (fun q => f q.1 q.2) (x, z))
    (hm : m+1+k ≤ n) :
    K.PolyAt m v x := by
  refine poly_ck fun w hw z hz => ?_
  have hz : Ev (z ∈ s) := hz.mono fun h => interior_subset h
  refine ((hf z hz).pds_right w
    (by norm_cast; omega)).fix_right.congr fun y hy => ?_
  evt [hz, hd y hy] with hz hv
  exact (hv.jet w hw hz).symm

private def consCLM := (X.consEquiv 3).toLinearIsometry.toContinuousLinearMap

theorem negl_cons {t r : ℋ ℝ} (hr : K.Negl (r-t)) (x : ℋ (X 3)) :
    K.Negl (X.cons r x - X.cons t x) :=
  (hr.prodMk (Negl.refl (x := x))).fixL consCLM
    |>.congr (Ev.all (map_sub consCLM (r, x) (t, x)))

theorem Play.ray_small {p : Play c} {t : ℝ} (hv : (p.pose t).Valid) : p.ray t ∈ Cyl.tube 1 :=
  (hv.rad_event_lt t).le.trans (by norm_num)

theorem Stage.Valid.jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : s.Valid) {a : ℝ} {f g : X 4 → E} {x : X 4} {j : ℕ∞}
    (hx : x ∈ s.slab (Icc a (a+s.L)))
    (hf : CAt j f x) (hg : CAt j g x)
    (e : EqOn f g (s.slab (Icc a (a+s.L)))) : JEq x j f g := by
  apply JEq.of_closure hf hg
  apply closure_mono (interior_mono (show s.slab (Icc a (a+s.L)) ⊆ {y | f y = g y} from e))
  rw [(hs.lip_Icc (lt_add_of_pos_right a hs.pos)).closure_interior]
  exact subset_closure hx

/-! ## Agreement toolkit for one slab -/

namespace Play

/-- Agreement on a watch period. -/
structure Chime (s : Stage) (I : Set ℝ) (p q : Play c) : Prop where
  left : p.toStage = s
  right : q.toStage = s
  feed : p.feed = q.feed
  slots : EqOn p.slots q.slots I
  G : EqOn p.G q.G (s.slab I)

/-- Conditions on the slab needed for deriving further agreements
and applying barriers and uniqueness. -/
structure Clear (s : Stage) (a : ℝ) (j : ℕ) (p : Play c) : Prop where
  stage : p.toStage = s
  valid : s.Valid
  ok : p.Ok (Icc a (a+s.L))
  reg : p.Reg (Icc a (a+s.L)) j p.path

variable {I : Set ℝ} {p q : Play c} {a : ℝ} {j : ℕ}
local notation "J" => Icc a (a+s.L)
local notation "D'" => s.slab J

theorem phi_eq {x : X 4} (he : p.pose (x 0) = q.pose (x 0)) : p.phi x = q.phi x := by
  unfold Play.phi Source.chart
  rw [he]

theorem lab_eqOn (hp : p.toStage = s) (hz : EqOn p.pose q.pose I)
    (he : EqOn p.G q.G (s.slab I)) : EqOn p.g q.g (p.lab I) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [hp] at hx
  exact (he hx).trans (congrArg q.g (phi_eq (hz hx.2)).symm)

namespace Chime

variable (h : Chime s I p q)
include h

theorem symm : Chime s I q p := ⟨h.right, h.left, h.feed.symm, h.slots.symm, h.G.symm⟩

theorem pose : EqOn p.pose q.pose I :=
  fun _ ht => congrArg Source.Slots.pose (h.slots ht)

theorem phi : EqOn p.phi q.phi {x | x 0 ∈ I} := fun _ hx => phi_eq (h.pose hx)

theorem lab : p.lab I = q.lab I := by
  unfold Play.lab
  rw [h.left, h.right]
  exact (h.phi.mono fun _ hx => hx.2).image_eq

theorem metric : EqOn p.g q.g (p.lab I) := lab_eqOn h.left h.pose h.G

theorem same : p.Same I p.path q.path := ⟨h.slots, h.metric⟩

end Chime

theorem Chime.of_same (hl : p.toStage = s) (hr : q.toStage = s) (hf : p.feed = q.feed)
    (h : p.Same I p.path q.path) : Chime s I p q := by
  refine ⟨hl, hr, hf, h.slots, fun x hx => ?_⟩
  have he : p.pose (x 0) = q.pose (x 0) := congrArg Source.Slots.pose (h.slots hx.2)
  exact (h.g ⟨x, hl.symm ▸ hx, rfl⟩).trans (congrArg q.g (phi_eq he))

theorem Buffer.of_chime {d : ℝ} (hp : p.Buffer d)
    (h : Chime s s.block p q) : q.Buffer d := by
  have hinside : p.inside = q.inside := by
    unfold inside
    rw [h.left, h.right, h.lab]
    have e : EqOn p.ray q.ray s.block := fun _ ht => h.phi ht
    rw [e.image_eq]
  unfold Play.Buffer at *
  rwa [h.left, hinside, ← h.right] at hp

/-! ### Regularity; agreement through jets -/

theorem Solves.clear (h : p.Solves) (he : p.toStage = s) (hs : s.Valid) (a : ℝ) :
    Clear s a (mid c) p :=
  ⟨he, hs, h.sol.ok.mono (subset_univ _), h.reg.mono (subset_univ _)⟩

namespace Clear

variable (h : Clear s a j p)
include h

theorem lower {l : ℕ} (hl : l ≤ j) : Clear s a l p :=
  ⟨h.stage, h.valid, h.ok, h.reg.lower hl⟩

theorem lt : a < a + s.L := lt_add_of_pos_right _ h.valid.pos

theorem pose : COn j p.pose J := fun x hx => (h.reg.slots x hx).fst.fst

theorem phi : COn j p.phi D' :=
  fun _ hx => Source.chart_reg (h.pose _ hx.2) (h.ok.pose _ hx.2)

theorem mem_lab {x : X 4} (hx : x ∈ D') : p.phi x ∈ p.lab J :=
  ⟨_, by rw [h.stage]; exact hx, rfl⟩

theorem G : COn j p.G D' :=
  fun x hx => (h.reg.g _ (h.mem_lab hx)).comp x (h.phi x hx)

theorem psi_phi {x : X 4} (hx : x 0 ∈ J) : p.psi (p.phi x) = x :=
  Source.unchart_chart (h.ok.pose _ hx)

theorem psi {x : X 4} (hx : x 0 ∈ J) : CAt j p.psi x :=
  Source.unchart_reg (h.pose _ hx) (h.ok.pose _ hx)

theorem lab_interior {x : X 4} (hx : x ∈ interior D') :
    p.phi x ∈ interior (p.lab J) := by
  have ht := (interior_subset hx).2
  apply lab_interior_of_psi h.ok.pose (h.psi (x := p.phi x) ht).continuousAt
  rwa [h.psi_phi ht, h.stage]

theorem lab_closure : p.lab J ⊆ closure (interior (p.lab J)) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [h.stage] at hx
  have hx' : x ∈ closure (interior D') := by
    rw [(h.valid.lip_Icc h.lt).closure_interior]; exact subset_closure hx
  refine closure_mono ?_ (mem_closure_image (h.phi _ hx).continuousAt hx')
  exact image_subset_iff.mpr (fun _ hy => h.lab_interior hy)

theorem lab_jet (he : EqOn p.g q.g (p.lab J))
    {x : X 4} (hx : x ∈ p.lab J) (hq : CAt j q.g x) : JEq x j p.g q.g :=
  JEq.of_closure (h.reg.g x hx) hq
    (closure_mono (interior_mono he) (h.lab_closure hx))

theorem aligned {l : ℕ} (hl : l+1 ≤ j) : COn l p.aligned D' := by
  intro x hx
  have hj := jac_reg ((h.phi x hx).lower (show (l:ℕ∞)+1 ≤ j by exact_mod_cast hl))
  have hg := (h.G x hx).lower (Nat.cast_le.mpr (show l ≤ j by omega))
  have hc : ContDiff ℝ l (fun z : ER.Ten ℝ × Mat 4 => Mat.pull (ER.unpack z.1) z.2) := by
    unfold ER.unpack Mat.pull Mat.tp Mat.mm
    fun_prop
  exact hc.contDiffAt.comp x (hg.prodMk hj)

theorem trace : Reports (p.trace s J j) p.G p.slots :=
  Record.reports_icc h.valid h.lt h.G h.reg.slots

end Clear

namespace Chime

variable (h : Chime s (Icc a (a+s.L)) p q) (hp : Clear s a j p) (hq : Clear s a j q)
include h hp hq

theorem G_jet {x : X 4} (hx : x ∈ D') : JEq x j p.G q.G :=
  hp.valid.jet hx (hp.G x hx) (hq.G x hx) h.G

theorem phi_jet {x : X 4} (hx : x ∈ D') : JEq x j p.phi q.phi :=
  hp.valid.jet hx (hp.phi x hx) (hq.phi x hx) (fun _ hy => h.phi hy.2)

theorem g_jet {x : X 4} (hx : x ∈ p.lab J) : JEq x j p.g q.g :=
  hp.lab_jet h.metric hx (hq.reg.g x (h.lab ▸ hx))

theorem slots_jet {t : ℝ} (ht : t ∈ J) : JEq t j p.slots q.slots := by
  apply JEq.of_closure (hp.reg.slots _ ht) (hq.reg.slots _ ht)
  apply closure_mono (interior_mono h.slots)
  rw [interior_Icc, closure_Ioo hp.lt.ne]
  exact ht

theorem jac_eq (hj : 1 ≤ j) {x : X 4} (hx : x ∈ D') :
    jac p.phi x = jac q.phi x := by
  ext i d
  exact congrFun ((h.phi_jet hp hq hx).jets [d] (by simpa using hj)) i

theorem aligned_eq (hj : 1 ≤ j) : EqOn p.aligned q.aligned D' := by
  intro x hx
  change Mat.pull (ER.unpack (p.G x)) _ = Mat.pull (ER.unpack (q.G x)) _
  rw [h.G hx, h.jac_eq hp hq hj hx]

theorem aligned_jet {l : ℕ} (hl : l+1 ≤ j) {x : X 4} (hx : x ∈ D') :
    JEq x l p.aligned q.aligned :=
  hp.valid.jet hx (hp.aligned hl x hx) (hq.aligned hl x hx)
    (h.aligned_eq hp hq (by omega))

theorem trace : p.trace s J j = q.trace s J j :=
  Prod.ext
    (CKSpace.ext (((hp.trace.field.val.trans h.G).trans hq.trace.field.val.symm).mono interior_subset))
    (CKSpace.ext (((hp.trace.slots.val.trans h.slots).trans hq.trace.slots.val.symm).mono interior_subset))

end Play.Chime

/-! ## The basepoint and guests -/

variable {p q : ℋ (Play c)} {g : Game c} {a t : ℋ ℝ} {x : ℋ (X 4)}

namespace PolyBase

variable (h : PolyBase K s p)
include h

theorem solved : Ev p.Solves :=
  h.candidate.mono fun h => h.solves

theorem modt_G (hx : Ev (x ∈ s.D))
    {w : List (Fin 4)} (hw : w.length ≤ watch c) :
    K.Modt (pds w p.G x) := by
  refine h.monitor.mono_left ?_
  evt [h.stage, h.solved, hx] with he hp hx
  rw [← he]
  exact (hp.monitor_le_iff (he.symm ▸ h.valid) (norm_nonneg _) |>.mp le_rfl).1 w hw x (he.symm ▸ hx)

theorem studio : s.par.Studio 0 s.L s.par.patch := by
  apply Ev.const_iff.mp
  evt [h.settings, h.stage, h.solved] with hq he hp
  rw [← he]
  exact hq.studio (he.symm ▸ h.valid) hp.charts

theorem pose_cv (t : ℋ ℝ) :
    ∃ z, Cv (p.pose t) z ∧ z.Valid :=
  let ⟨z, hz, hv⟩ := h.slots t
  ⟨z.pose, hz.post continuousAt_fst.fst, hv⟩

theorem buffer : ∃ d > 0, Ev (p.Buffer d) := by
  obtain ⟨d, hd, hb⟩ := h.channels
  refine ⟨d, hd, ?_⟩
  evt [hb, h.stage] with hb hs
  unfold Play.Buffer
  rwa [hs]

end PolyBase

namespace Guest

variable {m : Bool} (hq : Guest K p m q)
include hq

theorem solved : Ev q.Solves :=
  hq.candidate.mono fun h => h.solves

variable (h : PolyBase K s p)
include h

theorem negl_G (hx : Ev (x ∈ s.D)) {w : List (Fin 4)} (hw : w.length ≤ watch c) :
    K.Negl (pds w q.G x - pds w p.G x) := by
  refine Negl.symm (hq.path.mono_norm ?_)
  evt [h.stage, h.solved, hq.solved, hq.stage, hx] with he hp hq e hx
  exact (hp.delta_le_iff (he.symm ▸ h.valid) hq e dist_nonneg |>.mp le_rfl).1 w hw x (he.symm ▸ hx)

theorem negl_slots (t : ℋ ℝ) {w : List Unit} (hw : w.length ≤ watch c) :
    K.Negl (pds w q.slots t - pds w p.slots t) := by
  refine Negl.symm (hq.path.mono_norm ?_)
  evt [h.stage, h.solved, hq.solved, hq.stage] with he hp hq e
  exact (hp.delta_le_iff (he.symm ▸ h.valid) hq e dist_nonneg |>.mp le_rfl).2 w hw t

end Guest

/-! ## A valid game -/

namespace Game

theorem feed_zero (g : Game c) (p : Play c) : g.feed p 0 = p.feed := by
  unfold feed
  rw [Drive.zero, add_zero]

private theorem pad_reg [c.Ready] {p : Play c} (hp : p.Solves) (he : p.toStage = g.s) (a : ℝ) :
    COn (letters c + depth c : ℕ) p.G (g.s.slab (g.I a)) := fun x hx =>
  (hp.G_reg x (by rw [he]; exact hx.1)).lower (by costs c [])

namespace Valid
open scoped Price

variable (h : g.Valid K p a)
include h

theorem first : Ev (a ∈ g.I a) :=
  Ev.all ⟨le_rfl, le_add_of_nonneg_right h.valid.pos.le⟩

theorem moment_range (ht : Ev (t ∈ g.I a)) : Ev (t ∈ Icc 0 (2*g.s.L)) := by
  evt [ht, h.start] with ht ha
  constructor <;> price only [ht.1, ht.2, ha.1, ha.2]

theorem moment (ht : Ev (t ∈ g.I a)) :
    ∃ r ∈ Icc 0 (2*g.s.L), Cv t r :=
  exists_cv_mem isCompact_Icc (h.moment_range ht)

theorem time_modt (ht : Ev (t ∈ g.I a)) : K.Modt t :=
  Modt.of_cv (h.moment ht).choose_spec.2

theorem event (hx : Ev (x ∈ g.s.slab (g.I a))) :
    ∃ y ∈ g.s.slab (Icc 0 (2*g.s.L)), Cv x y :=
  exists_cv_mem (h.valid.compact_slab isCompact_Icc)
    ((hx.mono fun h => h.1).and (h.moment_range (hx.mono fun h => h.2)))

theorem nearby_event (ht : Ev (t ∈ g.I a)) (hr : K.Negl (x 0 - t))
    {B : Set (X 3)} (hb : IsCompact B) (hx : Ev (X.tail x ∈ B)) :
    ∃ y, X.tail y ∈ B ∧ Cv x y := by
  obtain ⟨r, _, hc⟩ := h.moment ht
  obtain ⟨z, hz, hv⟩ := exists_cv_mem hb hx
  exact ⟨X.cons r z, by simpa, (Cv.post ((cv_transfer hc hr).prodMk_nhds hv)
    X.continuous_cons.continuousAt).congr_ev (Ev.all (X.cons_tail _))⟩

theorem elapsed : Ev (a < a+g.s.L) := Ev.all (lt_add_of_pos_right _ h.valid.pos)

/-! ### Feed -/

theorem feed_reg : Ev (∀ u, (g.feed p u).Reg g.h) :=
  h.feed.mono fun hp u => (hp.toReg.lower h.budget.2).add (u.reg g.move)

theorem feed_bounds :
    ∃ B, ∃ r : ℋ ℝ, Box B ∧ K.Modt r ∧
      Ev (∀ u, (g.feed p u).Bound c B g.h (r+‖u‖)) := by
  obtain ⟨B, r, hB, hr, hb⟩ := h.inputs
  exact ⟨_, _, hB.union h.box, hr, hb.mono fun hb u =>
    ((hb.lower h.budget.2).widen subset_union_left).add
      ((u.bound _).widen subset_union_right)⟩

omit h in
private theorem feeding {E F ι U : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ∞} {k : ℕ} (hn : n+1 ≤ k)
    {f : ℋ (E → F)} {r : ℋ ℝ} (m : K.Modt r) (b : Ev (CBd k f r))
    (L : U →ₗ[ℝ] CKSpace k univ F) (hL : ∀ u, ‖L u‖ ≤ ‖u‖) (x : ℋ E) :
    K.PolyAt n (fun z => f z.2 + (L z.1).val z.2) (0, x) := by
  refine (((poly_cbd b m x).lower (le_self_add.trans hn)).via_snd (x := ((0 : U), x))).add ?_
  have hv : K.PolyAt n (fun z => L z.1) (0, x) :=
    ((PolyAt.id Modt.zero).fixL (L.mkContinuous 1 fun u => (hL u).trans (one_mul _).ge)).via_fst
  exact ((poly_ck_eval (F := F) (K := K) hn x).via_snd (x := ((0 : U), x))).clm_apply hv

theorem feed_rates {n : ℕ∞} :
    K.PolyAt n (fun u => (g.feed p u).rates) 0 := by
  refine (PolyAt.const (Modt.of_cv h.rates.choose_spec.1)).add ?_
  change K.PolyAt n (fun u : g.Mic => if g.move then u.1 else 0) 0
  split_ifs
  · let l : g.Mic →ₗ[ℝ] Speed ℝ := ⟨⟨fun x => x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact (PolyAt.id Modt.zero).fixL (l.mkContinuous 1 fun x => (le_max_left ..).trans (one_mul _).ge)
  · exact .zero

theorem feed_profile {n : ℕ∞} (hn : n+1 ≤ profileReg c) (y : ℋ (X 3)) :
    K.PolyAt n (fun z => (g.feed p z.1).profile z.2) (0, y) := by
  obtain ⟨_, _, _, m, hb⟩ := h.inputs
  let l : g.Mic →ₗ[ℝ] CKSpace (profileReg c) (univ : Set (X 3)) (X 2) :=
    ⟨⟨fun x => x.2.1.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact feeding hn m (hb.mono fun b => b.profile) l
    (fun _ => (le_max_left ..).trans (le_max_right ..)) y

theorem feed_force {n : ℕ∞} (hn : n+1 ≤ g.h) (x : ℋ (X 4)) :
    K.PolyAt n (fun z => (g.feed p z.1).force z.2) (0, x) := by
  obtain ⟨_, _, _, m, hb⟩ := h.inputs
  let l : g.Mic →ₗ[ℝ] Force g.h :=
    ⟨⟨fun x => x.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact feeding hn m (hb.mono fun b => (b.lower h.budget.2).force) l
    (fun _ => (le_max_right ..).trans (le_max_right ..)) x

variable {u : ℋ g.Mic}

theorem negl_rates (hu : K.Negl u) :
    K.Negl ((g.feed p u).rates - p.rates) :=
  (h.feed_rates.negl le_rfl (negl_sub_origin.mpr hu)).congr
    (Ev.all (by intro _; rw [feed_zero]))

theorem cv_rates (hu : K.Negl u) :
    ∃ v, Cv (g.feed p u).rates v ∧ Source.Good c v ∧ |v.s - (c.r + 1/2 : ℝ)| < 1/10 :=
  let ⟨v, hv, b⟩ := h.rates
  ⟨v, cv_transfer hv (h.negl_rates hu), b⟩

theorem good_rates (hu : K.Negl u) : Ev (Source.Good c (g.feed p u).rates) :=
  let ⟨_, hv, b⟩ := h.cv_rates hu
  hv.ev ((Source.isOpen_good c).mem_nhds b.1)

theorem good_feed (hu : K.Negl u) (he : g.h = forceReg c) :
    Ev ((g.feed p u).Good c) := by
  obtain ⟨v, hv, b⟩ := h.cv_rates hu
  have ck : ContinuousAt Cyl.Rates.κ v := continuousAt_apply ..
  have cs : ContinuousAt Cyl.Rates.s v := continuousAt_const.add (continuousAt_const.div ck b.1.pos.ne')
  have near := hv.ev ((cs.sub continuousAt_const).abs.eventually (gt_mem_nhds b.2))
  evt [h.feed_reg, h.good_rates hu, near] with hr hg hnear
  exact ⟨by rw [← he]; exact hr u, hg, hnear⟩

/-! ### Kits for the given solutions -/

theorem match_kit : Ev (g.Match p a (g.kit p a) p) := by
  evt [h.stage, h.candidate] with hs hp
  exact ⟨hs, hp.solves, (feed_zero ..).symm, rfl, rfl⟩

variable [c.Ready]

theorem modt_pad : K.Modt (g.pad a p) :=
  Slate.modt h.valid
    ((h.solved.and h.stage).mono fun h => pad_reg h.1 h.2 _)
    fun _ hx _ hw => h.modt_G (hx.mono fun h => h.1) (by costs c [hw])

theorem modt_kit : K.Modt (g.kit p a) :=
  Modt.zero.prodMk ((Modt.of_cv (h.slots a).choose_spec.1).prodMk h.modt_pad)

variable (hq : Guest K p g.move q)
include hq

theorem negl_pad : K.Negl (g.pad a q - g.pad a p) :=
  Slate.negl h.valid
    ((hq.solved.and (hq.stage_eq h.toVenue)).mono fun h => pad_reg h.1 h.2 _)
    ((h.solved.and h.stage).mono fun h => pad_reg h.1 h.2 _)
    fun _ hx _ hw => hq.negl_G h.toPolyBase (hx.mono fun h => h.1) (by costs c [hw])

theorem negl_kit {u : ℋ g.Mic} (hu : K.Negl u) :
    K.Negl ((u, q.slots a, g.pad a q)-g.kit p a) :=
  (negl_sub_origin.mpr hu).prodMk ((hq.negl_slots h.toPolyBase a
    (w := []) (Nat.zero_le _)).prodMk (h.negl_pad hq))

end Valid

/-! ## Local rendering -/

theorem open_temporal : IsOpen {g : ER.Ten ℝ | Temporal (ER.unpack g)} := by
  refine isOpen_iff_mem_nhds.mpr fun g (hg : Temporal _) => ?_
  exact ((ER.continuous_unpack.tendsto g).eventually hg.eventually).mono
    fun v h => h (ER.unpack_swap v)

theorem trial_G {z : g.Assignment} {p : Play c} {u : g.Kit} {x : X 4}
    (hv : ((g.trial p z u).pose (x 0)).Valid) :
    (g.trial p z u).G x = u.2.2.render x :=
  congrArg u.2.2.render (Source.unchart_chart hv)

local notation "k" => (11*c.W : ℕ)

/-- Local rendering through high orders at a point. Works equally
for trial and matched solution. -/
structure Spot (g : Game c) (p : Play c) (u : g.Kit) (q : Play c) (x : X 4) : Prop where
  stage : q.toStage = g.s
  feed : q.feed = g.feed p u.1
  pose : (q.pose (x 0)).Valid
  pose_reg : CAt k q.pose (x 0)
  temporal : Temporal (ER.unpack (q.G x))
  metric : CAt k q.g (q.phi x)
  render : JEq x k u.2.2.render q.G

variable [c.Ready]

theorem poly_render (g : Game c) {u : ℋ g.Pad} (hu : K.Modt u) (x : ℋ (X 4)) :
    K.PolyAt k (fun z : g.Pad × X 4 => z.1.render z.2) (u, x) :=
  (Slate.poly (by costs c []) hu).spacetime (by costs c [])

theorem reg_render (g : Game c) (u : g.Pad) (x : X 4) : CAt k u.render x :=
  Ev.const_iff.mp ((g.poly_render (Ep.K.const_bd u).modt x).fix_left.reg _ le_rfl)

namespace Match

variable {q p : Play c} {a : ℝ} {u : g.Kit} (h : g.Match p a u q)
    (hs : g.s.Valid)
include h hs

omit hs in
theorem printable : Printable g.s (letters c) (depth c) a q.G :=
  Aug.printable (pad_reg h.2.1 h.1 a)

theorem render : EqOn u.2.2.render q.G (g.s.slab (g.I a)) := by
  rw [← h.2.2.2.2]
  exact Slate.render_write hs (by costs c []) (by costs c []) h.printable

theorem clear : Play.Clear g.s a k q :=
  (h.2.1.clear h.1 hs _).lower (by costs c [])

theorem spot {x : X 4} (hx : x ∈ g.s.slab (g.I a)) :
    g.Spot p u q x :=
  let c' := h.clear hs
  let hq := c'.mem_lab hx
  ⟨h.1, h.2.2.1, c'.ok.pose _ hx.2, c'.pose _ hx.2, c'.ok.temporal _ hq, c'.reg.g _ hq,
   hs.jet hx (g.reg_render _ _) (c'.G _ hx) (h.render hs)⟩

theorem spot_ray {t : ℝ} (ht : t ∈ g.I a) : g.Spot p u q (X.cons t Cyl.focus) :=
  h.spot hs ⟨hs.ray t, ht⟩

end Match

/-! ## Rendering given the pose prescription -/

namespace Intro

variable {Z : ℋ g.Assignment} (h : g.Intro K p a Z) {u : ℋ g.Kit} {r : ℋ ℝ}
local notation "F" => g.trial p Z
local notation "o" => g.kit p a
include h

theorem cv_pose (ht : Ev (t ∈ g.I a)) (hu : K.Negl (u - o)) (hr : K.Negl (r-t)) :
    ∃ z, Cv ((F u).pose r) z ∧ z.Valid := by
  obtain ⟨z, hz, hv⟩ := h.pose_cv t
  refine ⟨z, cv_transfer (hz.congr_ev ?_)
    ((h.poly_pose _ ht).negl (y := (u, r)) (by costs c []) (hu.prodMk hr)), hv⟩
  evt [h.match_kit, h.capturePose o .refl, ht] with hp hc ht
  exact (hc p hp ht).symm

theorem valid_pose (ht : Ev (t ∈ g.I a)) (hu : K.Negl (u - o)) (hr : K.Negl (r-t)) :
    Ev (((F u).pose r).Valid) :=
  let ⟨_, hz, hv⟩ := h.cv_pose ht hu hr
  hz.ev hv.eventually

/-! ### Joint poly estimates -/

variable {y : X 4}

theorem poly_G (ht : Ev (x 0 ∈ g.I a)) :
    K.PolyAt k (fun z => (F z.1).G z.2) (o, x) := by
  let L : g.Kit →L[ℝ] g.Pad := ContinuousLinearMap.snd .. ∘L .snd ..
  refine ((g.poly_render h.modt_pad x).preL (w := (o, x)) (L.prodMap (.id ..))).congr ?_
  intro z hz
  have hr : K.Negl (z.2 0 - x 0) := hz.snd.fixL (ContinuousLinearMap.proj 0)
  exact (h.valid_pose ht hz.fst hr).mono fun hv => (trial_G hv).symm

private theorem both (ht : Ev (x 0 ∈ g.I a)) (hx : Cv x y) :
    K.PolyAt k (fun z => (F z.1).phi z.2) (o, x) ∧
    K.PolyAt k (fun z => (F z.1).psi z.2) (o, x) := by
  have i := PolyAt.id (n := k) (h.modt_kit.prodMk (Modt.of_cv hx))
  have hk : (1:ℕ∞) ≤ k := by costs c []
  have ht' := i.snd.apply 0
  have hz := (i.fst.prodMk ht').thenPost (h.poly_pose _ ht) hk
  have hd := hz.prodMk (i.snd.fixL (X.tailL 3))
  obtain ⟨z, hv, hg⟩ := h.cv_pose ht .refl .refl
  have hc := hv.prodMk_nhds (hx.post X.continuous_tail.continuousAt)
  refine ⟨?_, ?_⟩
  · exact (ht'.prodMk (hd.thenPost (PolyAt.of_cv
      ((hg.smooth_fwd _).lower le_top) hc) hk)).fixL consCLM
  · exact (ht'.prodMk (hd.thenPost (PolyAt.of_cv
      ((hg.smooth_back _).lower le_top) hc) hk)).fixL consCLM

theorem poly_phi (ht : Ev (x 0 ∈ g.I a)) (hx : Cv x y) :
    K.PolyAt k (fun z => (F z.1).phi z.2) (o, x) := (h.both ht hx).1

theorem poly_psi (ht : Ev (x 0 ∈ g.I a)) (hx : Cv x y) :
    K.PolyAt k (fun z => (F z.1).psi z.2) (o, x) := (h.both ht hx).2

theorem poly_g (ht : Ev (x 0 ∈ g.I a)) (hx : Cv x y) :
    K.PolyAt k (fun z => (F z.1).g z.2) (o, x) := by
  have i := PolyAt.id (n := k) (h.modt_kit.prodMk (Modt.of_cv hx))
  exact (i.fst.snd.snd.prodMk (h.poly_psi ht hx)).thenPost
    (g.poly_render h.modt_pad _) (by costs c [])

omit [c.Ready] in
theorem pose_reg (ht : Ev (t ∈ g.I a)) (hu : K.Negl (u-o)) (hr : K.Negl (r-t)) :
    Ev (CAt k (F u).pose r) :=
  ((h.poly_pose _ ht).transfer (y := (u, r)) (hu.prodMk hr)).fix_left.reg _ le_rfl

theorem g_reg (ht : Ev (t ∈ g.I a)) (hu : K.Negl (u-o)) (hr : K.Negl (x 0 - t)) :
    Ev (CAt k (F u).g x) := by
  evt [h.pose_reg ht hu hr, h.valid_pose ht hu hr] with hp hv
  have hw : CAt k (F u).psi x := Source.unchart_reg hp hv
  exact (g.reg_render _ _).comp x hw

theorem pose_ok (hu : K.Negl (u - o)) :
    Ev (∀ t ∈ g.I a, ((F u).pose t).Valid) :=
  Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht => h.valid_pose ht hu .refl

theorem match_G (hu : K.Negl (u-o)) :
    Ev (∀ q, g.Match p a u q → EqOn (F u).G q.G (g.s.slab (g.I a))) :=
  (h.pose_ok hu).mono fun hv _ hm _ hx => (trial_G (hv _ hx.2)).trans (hm.render h.valid hx)

/-- Lab metric jets are already recovered from the first prescription. -/
theorem match_g_jet (hu : K.Negl (u-o)) :
    Ev (∀ q, g.Match p a u q → EqOn (F u).pose q.pose (g.I a) ∧
      ∀ x ∈ q.lab (g.I a), JEq x k (F u).g q.g) := by
  have hr : Ev (COn k (F u).g {x | x 0 ∈ g.I a}) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht => h.g_reg ht hu .refl
  evt [hr, h.capturePose _ hu, h.match_G hu] with hr hp hg
  intro q hm
  have he := Play.lab_eqOn hm.1 (hp _ hm).symm (hg _ hm).symm
  exact ⟨hp _ hm, fun x hx => ((hm.clear h.valid).lab_jet he hx
    (hr x ((Play.Charts.lab _).mp hx).2)).symm⟩

theorem cv_G (hu : K.Negl (u - o)) (hx : Ev (x ∈ g.s.slab (g.I a)))
    {y : ℋ (X 4)} (hy : K.Negl (y-x)) :
    ∃ v, Cv ((F u).G y) v ∧ Temporal (ER.unpack v) := by
  obtain ⟨v, hv, hg⟩ := h.metric x (hx.mono fun h => h.1)
  refine ⟨v, cv_transfer (hv.congr_ev ?_)
    ((h.poly_G (hx.mono fun h => h.2)).negl (y := (u, y))
      (by costs c []) (hu.prodMk hy)), hg⟩
  evt [h.match_kit, h.match_G .refl, hx] with hp he hx
  exact (he p hp hx).symm

theorem spot (hu : K.Negl (u-o)) (hx : Ev (x ∈ g.s.slab (g.I a)))
    {y : ℋ (X 4)} (hy : K.Negl (y-x)) :
    Ev (g.Spot p u (F u) y) := by
  obtain ⟨_, hv, hg⟩ := h.cv_G hu hx hy
  have ht := hx.mono fun h => h.2
  have hr : K.Negl (y 0 - x 0) := hy.fixL (ContinuousLinearMap.proj 0)
  evt [hv.ev (open_temporal.mem_nhds hg), h.valid_pose ht hu hr, h.pose_reg ht hu hr,
    h.g_reg (x := (F u).phi y) ht hu hr] with hg hv hp hm
  refine ⟨rfl, rfl, hv, hp, hg, hm,
    JEq.of_eq (g.reg_render _ _) ?_⟩
  exact ((continuousAt_apply 0 y).eventually (hp.continuousAt.eventually hv.eventually)).mono
    fun _ hz => (trial_G hz).symm

/-! ### On the ray -/

open Cyl

variable (ht : Ev (t ∈ g.I a))
include ht

theorem spot_ray (hu : K.Negl (u-o)) (hr : K.Negl (r-t)) :
    Ev (g.Spot p u (F u) (X.cons r focus)) :=
  h.spot hu ((Ev.all (h.valid.ray t)).and ht) (negl_cons hr _)

theorem cv_G_ray (hu : K.Negl (u-o)) (hr : K.Negl (r-t)) :
    ∃ v, Cv ((F u).g ((F u).ray r)) v ∧ Temporal (ER.unpack v) :=
  h.cv_G hu ((Ev.all (h.valid.ray t)).and ht) (negl_cons hr _)

theorem cv_ray (hu : K.Negl (u-o)) (hr : K.Negl (r-t)) :
    ∃ y ∈ tube 1, Cv ((F u).ray r) y :=
  h.nearby_event ht hr (ball_compact 1)
    ((h.valid_pose ht hu hr).mono fun hv => Play.ray_small hv)

theorem poly_g_ray :
    K.PolyAt k (fun x => (F x.1).g x.2) (o, (F o).ray t) :=
  h.poly_g (x := (F o).ray t) ht (h.cv_ray ht .refl .refl).choose_spec.2

theorem poly_ray :
    K.PolyAt k (fun x => (F x.1).ray x.2) (o, t) := by
  obtain ⟨_, _, hc⟩ := h.event ((Ev.all (h.valid.ray t)).and ht)
  have i := PolyAt.id (n := k) (h.modt_kit.prodMk (h.time_modt ht))
  have j := (i.snd.prodMk (PolyAt.const (K.const_bd focus).modt)).fixL
    consCLM
  exact (i.fst.prodMk j).thenPost (h.poly_phi ht hc) (by costs c [])

theorem poly_G_ray :
    K.PolyAt k (fun x => (F x.1).g ((F x.1).ray x.2)) (o, t) :=
  ((PolyAt.id (h.modt_kit.prodMk (h.time_modt ht))).fst.prodMk (h.poly_ray ht)).thenPost
    (h.poly_g_ray ht) (by costs c [])

end Game.Intro

/-! ## With the remaining slots -/

namespace Game.Riff

variable [c.Ready] {Z : ℋ g.Assignment} (h : g.Riff K p a Z) {u : ℋ g.Kit}
local notation "F" => g.trial p Z
local notation "o" => g.kit p a
include h

theorem chime (hu : K.Negl (u - o)) :
    Ev (∀ q, g.Match p a u q → Play.Chime g.s (g.I a) (F u) q) := by
  evt [h.capture _ hu, h.match_G hu] with hc he
  exact fun q hm => ⟨rfl, hm.1, hm.2.2.1.symm, hc q hm, he q hm⟩

theorem self_chime : Ev (Play.Chime g.s (g.I a) p (F o)) := by
  evt [h.match_kit, h.chime .refl] with hp hc
  exact (hc p hp).symm

omit [c.Ready] in
theorem slots_reg (hu : K.Negl (u - o)) : Ev (COn (9*c.W : ℕ) (F u).slots (g.I a)) :=
  Ev.forall_dep.mpr fun t => Ev.imp_iff.mpr fun ht =>
    ((h.poly_slots _ ht).transfer (y := (u, t)) (hu.prodMk .refl)).fix_left.reg _ le_rfl

theorem clear (hu : K.Negl (u - o)) : Ev (Play.Clear g.s a (9*c.W) (F u)) := by
  have hs : Ev (∀ x ∈ g.s.slab (g.I a), g.Spot p u (F u) x) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hx => h.spot hu hx .refl
  evt [hs, h.pose_ok hu, h.slots_reg hu] with hs hp hz
  exact ⟨rfl, h.valid, ⟨hp, fun _ ⟨x, hx, he⟩ => he ▸ (hs x hx).temporal⟩, hz,
    fun _ ⟨x, hx, he⟩ => he ▸ (hs x hx).metric.lower (by costs c [])⟩

/-! ### Robustness of barriers -/

theorem poly_aligned {x : ℋ (X 4)} {y : X 4} (ht : Ev (x 0 ∈ g.I a)) (hx : Cv x y) :
    K.PolyAt (8*c.W : ℕ) (fun z => (F z.1).aligned z.2) (o, x) :=
  ((h.poly_G ht).lower (by costs c [])).unpack.pull
    ((h.poly_phi ht hx).jac_right (by costs c []))

theorem self_clear : Ev (Play.Clear g.s a (9*c.W) p) :=
  (h.stage.and h.solved).mono fun hp => (hp.2.clear hp.1 h.valid _).lower (by costs c [])

theorem aligned_spatial (hu : K.Negl (u - o)) (ht : Ev (t ∈ g.I a))
    {y : ℋ (X 3)} (hy : Ev (y ∈ g.s.slice t)) {w : List (Fin 3)} (hw : w.length ≤ 7*c.W) :
    K.Negl (pds w ((F u).aligned ∘ X.cons t) y - pds w (p.aligned ∘ X.cons t) y) := by
  have hx : Ev (X.cons t y ∈ g.s.slab (g.I a)) := hy.and ht
  obtain ⟨_, _, hc⟩ := h.event hx
  let L : (ℝ × g.Kit × X 3) →L[ℝ] (g.Kit × X 4) :=
    ((ContinuousLinearMap.fst ..).comp (.snd ..)).prod
      (consCLM.comp ((ContinuousLinearMap.id ..).prodMap (.snd ..)))
  have f := ((h.poly_aligned ht hc).preL (w := (t, o, y)) L).fix_left
  refine ((f.pds_right w (by costs c [hw])).negl (y := (u, y)) le_rfl
    (hu.prodMk Negl.refl)).congr ?_
  evt [h.self_chime, h.self_clear, h.clear .refl, hx] with he hp hq hx
  have hc : CAt w.length (X.cons t) y :=
    (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  exact congrArg (_ - ·)
    (((he.symm.aligned_jet hq hp (by costs c [hw]) hx).pre hc).jets w le_rfl)

theorem aligned_small (hu : K.Negl (u - o)) {r : ℋ ℝ}
    (hr : K.Modt r⁻¹) (hp : Ev (0 < r)) :
    Ev (∀ t ∈ g.I a, ∀ w : List (Fin 3), w.length ≤ c.N + 20 →
      ∀ y ∈ g.s.slice t,
        ‖pds w ((F u).aligned ∘ X.cons t) y - pds w (p.aligned ∘ X.cons t) y‖ < r) :=
  Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht => ev_words fun _ hw =>
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hy =>
      negl_lt (h.aligned_spatial hu ht hy (by costs c [hw])).norm hr hp

theorem barrier (hu : K.Negl (u - o)) :
    Ev (∀ x ∈ frontier g.s.D, x 0 ∈ g.I a →
      Barrier g.s.D ((F u).aligned x) x) := by
  obtain ⟨r, hr, hg⟩ := h.margin
  evt [hg, h.stage, h.init _ hu, h.clear hu,
    h.aligned_small hu hr (hg.mono And.left)] with hg hs hi hc he
  intro x hx ht
  have m : ({x 0} : Set ℝ) ⊆ g.I a := singleton_subset_iff.mpr ht
  rw [← hs]
  exact hg.2 _ (F u) (congrArg Stage.D hs.symm) (u.1.rateOK _ p)
    (hc.ok.mono m) ((hc.lower (by costs c [])).reg.mono m)
    (hi.2 _ ht).fst.fst (by rw [hs]; exact he _ ht) _ (hs.symm ▸ hx) rfl

/-! ### Channel margins

The setup on a period needs a standard recording patch. Use the
smallest set witnessing channel support; this works even though
the `inside` set may move. In particular the same patch works for
nearby trials, with a common buffer.
-/

open Metric

theorem negl_phi (hu : K.Negl (u-o)) (ht : Ev (x 0 ∈ g.I a)) :
    K.Negl ((F u).phi x - p.phi x) := by
  by_cases hx : Ev (0.04 ≤ ‖X.tail x - Cyl.focus‖)
  · refine Negl.zero.congr ?_
    evt [h.solved, h.valid_pose ht hu .refl, hx] with hp hv hx
    rw [hp.charts.phi_far hx, Play.phi, Source.chart_support hv hx, sub_self]
  have hd : Ev (X.tail x ∈ closedBall Cyl.focus 0.04) := by
    evt [Ev.not_iff.mpr hx] with h
    exact mem_closedBall.mpr (le_of_not_ge h)
  obtain ⟨_, _, hc⟩ := h.nearby_event ht .refl (isCompact_closedBall ..) hd
  refine ((h.poly_phi ht hc).negl (y := (u, x))
    (by costs c []) (hu.prodMk Negl.refl)).congr ?_
  evt [ht, h.self_chime] with ht he
  rw [← he.phi ht]

/-- For the case with potentially active channel readings (`a=0`):
perturbed trials inherit channels on a uniform buffer. -/
theorem buffering (ha : Ev (a = 0)) :
    ∃ d > 0, ∀ u : ℋ g.Kit, K.Negl (u-o) → Ev ((F u).Buffer d) := by
  obtain ⟨d, hd, hb⟩ := h.buffer
  refine ⟨d/2, by positivity, fun u hu => ?_⟩
  have hc : Ev (∀ x : X 4, x 0 ∈ g.I a → dist (p.phi x) ((F u).phi x) ≤ d/2) :=
    Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun hx =>
      (h.negl_phi hu hx).symm.norm.cv.ev (ge_mem_nhds (by positivity))
  evt [hc, hb, h.clear hu, h.solved, h.stage, ha] with hc hb cl hp hs ha
  refine hb.transfer hd.le hs.symm hp.charts ?_ ?_ ?_ <;>
    rw [show (F u).block = g.I a from by unfold Game.I; rw [ha, zero_add]; rfl]
  · exact cl.ok.pose
  · exact fun _ hx => (cl.psi hx).continuousAt
  · exact hc

theorem settings_trial (ha : Ev (a = 0)) (hu : K.Negl (u-o)) : Ev (F u).Settings := by
  obtain ⟨d, hd, hb⟩ := h.buffering ha
  evt [hb u hu, h.settings, h.stage] with hb hg hs
  exact hg.of_buffer hs.symm hd.le hb

theorem negl_ray (hu : K.Negl (u-o)) (ht : Ev (t ∈ g.I a)) {r : ℋ ℝ}
    (hr : K.Negl (r-t)) :
    K.Negl ((F u).ray r - p.ray t) := by
  refine ((h.poly_ray ht).negl (y := (u, r)) (by costs c []) (hu.prodMk hr)).congr ?_
  evt [ht, h.self_chime] with ht he
  rw [show p.ray t = (F o).ray t from he.phi ht]

/-- No translated support near the trial ray. -/
theorem ray_off (hu : K.Negl (u-o)) (ht : Ev (t ∈ g.I a)) {r : ℋ ℝ} (hr : K.Negl (r-t)) :
    Ev (∀ᶠ x in 𝓝 ((F u).ray r), ∀ m : ℤ, x + X.cons (m*g.s.L) 0 ∉ g.s.par.patch) := by
  obtain ⟨d, hd, hb⟩ := h.buffer
  evt [hb, h.stage, h.solved, (h.negl_ray hu ht hr).norm.cv.ev (gt_mem_nhds hd)] with hb hs hp e
  rw [← hs]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr (show dist _ (p.ray t) < d from e))]
    with x hx m hm
  have hi := hb.away hm (t+m*p.L)
  rw [hp.charts.ray_shift, dist_add_right, dist_comm] at hi
  exact hi.not_ge (mem_ball.mp hx).le

/-! ### Recording the path -/

theorem trace {k m : ℕ} (hm : m+1+k ≤ 9*c.W) :
    K.PolyAt m (fun u => (F u).trace g.s (g.I a) k) o := by
  have hd (u : ℋ g.Kit) (hu : K.Negl (u-o)) :=
    (h.clear hu).mono fun hc => (hc.lower (by omega : k ≤ _)).trace
  have h1 : K.PolyAt m (fun u => ((F u).trace g.s (g.I a) k).1) o :=
    poly_depicts (f := fun u => (F u).G) (fun u hu => (hd u hu).mono fun h => h.field)
      (fun _ hz => h.poly_G (hz.mono fun h => h.2)) (by omega)
  have h2 : K.PolyAt m (fun u => ((F u).trace g.s (g.I a) k).2) o :=
    poly_depicts (f := fun u => (F u).slots) (fun u hu => (hd u hu).mono fun h => h.slots) h.poly_slots hm
  exact h1.prodMk h2

end Aug.Game.Riff

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
