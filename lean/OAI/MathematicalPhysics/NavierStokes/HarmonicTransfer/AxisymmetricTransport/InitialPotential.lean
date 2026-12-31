module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderReconstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.QuietSolutionOnTimeSlabs
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LowRatesAndSpan
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symb
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MoreOnQuietSolution
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RelativeGratingBoundsInCoreBank
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw

/-!
# The initial potential for standalone emission

On startup regions where macroscopic geometry and velocities coincide
with the bed's, we can use bed data to obtain compatibility with a
potential-plus-impulse representation.

We also record positivity information at startup.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.AxisymmetricTransport

open Analysis.AsymptoticField Packet
open scoped FastPack

@[expose] public noncomputable section

variable [Scale] [Vacuum] [AxisymmetricTransport]

/-- Unreduced potential on the two sides, with compatible gauge on startup slice. -/
def ai : Side → Skt
  | .inner => ExteriorPotential.potOut oY oF - totalV (m * emission.W)
  | .outer => ExteriorPotential.potOut oY oF

/-- Same potential throughout the layer. -/
def phi : Vol := liftV (ai .inner) + mount (m * emission.W)

/-- Axial impulse for standalone emission. -/
def impulse : Vol := fun b i => v0 b i - (U : 𝓒) • (1 : Qpkt)

class Quill [GratingSpectrum] [Capacity] : Prop where
  norm_ai (s) : ‖ai s‖ ≤ Real.exp 10
  inner : Agree {x | x.1 = Time.start} (red (ai .inner)) (ExteriorPotential.pot .inner iY iF)
  outer : red (ai .outer) = ExteriorPotential.pot .outer oY oF
  single_phi (b i) : Single (phi b i)
  norm_phi (b i) : ‖phi b i‖ ≤ Real.exp 10
  single_impulse (b i) : Single (impulse b i)
  dz_phi (b i) :
    Agree {x | Frame.t x = Time.start} (dz (phi b i) + impulse b i)
      (u b i - (U : 𝓒) • (1 : Qpkt) + emission.W b i * dz (Y b i))
  dq_phi (b i) :
    dq (phi b i) = emission.W b i * dq (Y b i)
  far_impulse (b i) : Agree {x | Book.far (Frame.z x)} (impulse b i) 0
  stack_phi : Book.Stacked phi ai
  seam_impulse : Seams (fun a q => a.dip q impulse) qBand.margin
  first_impulse {e} (he : ‖e‖ ≤ qBand.margin) :
    StripGridPoint.first.dip (StripGridPoint.first.start e) impulse = 0
  last_impulse {e} (he : ‖e‖ ≤ qBand.margin) :
    StripGridPoint.last.dip (StripGridPoint.last.stop e) impulse = 0

  pos (b i) {x} : x ∈ qSlab.dom → Frame.t x = Time.start →
    0 < cre (m b i 0 x) ∧ ‖eta‖ ≤ ‖m b i 0 x‖
  collar (b i) {x} : x ∈ qSlab.dom → Frame.t x = Time.start →
    x.2 ∈ qBand.rims → m b i 0 x = eta

  gr_margin {g h} : Attested .narrow g → GrateInjection .narrow g h →
    ∀ x ∈ qSlab.dom, Frame.t x = Time.start → ∀ k,
      ‖h k x‖ ≤ Real.exp (-0.002) * ‖m .core .rc 0 x‖
  gr_collar {w g h} : Grating w g → GrateInjection w g h →
    Agree {x | x.2 ∈ qBand.rims} h 0

end

/-!
## Compatibility

Standalone construction: use the quiet-sheet identities on the startup
slice. In particular the outer-minus-inner potential jump is the through
integral of the radial velocity form. This allows a single potential
across all strips including both wall traces.
-/

noncomputable section

open BedEst

variable [Scale]

-- Internal theorems proved in common assumptions for `quill`.

namespace Writing

variable [Challenge] [NarrowOnly] [AxisymmetricTransport]
  [Vacuum] [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [BedEst] [BedLaw]

open BedLaw

abbrev pen : Vol := m * emission.W

omit [NarrowOnly] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem single_pen (b i) : Single (pen b i) :=
  (law.single_m b i).mul (law.toGood.single_W b i)

omit [Challenge] [NarrowOnly] [Vacuum] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [BedLaw] in
theorem norm_pen (b i) : ‖pen b i‖ ≤ Real.exp 10 := by
  change ‖m b i * emission.W b i‖ ≤ _
  exact (um_mul_left (norm_m b i) (norm_W b i)).trans (by tfast)

omit [NarrowOnly] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem single_total : Single (totalV pen) :=
  vert_totalV.preservesSingle fun j => single_pen j.1 j.2

omit [NarrowOnly] [BedEst] in
theorem single_ai (s) : Single (ai s) := by
  have h : Single (ExteriorPotential.potOut oY oF) :=
    (ExteriorPotential.all_single law.valid_oY law.single_oY law.single_oF).potOut
  cases s
  · exact h.sub single_total
  · exact h

omit [NarrowOnly] [ExteriorPotential.LowQual] in
theorem norm_ai (s) : ‖ai s‖ ≤ Real.exp 10 := by
  have h : ‖ExteriorPotential.potOut oY oF‖ ≤ Real.exp 10 :=
    (ExteriorPotential.all_bound law.valid_oY (norm_oF.trans (by tfast))).potOut
  cases s
  · exact um_sub h (vert_totalV.norm pen fun j => norm_pen j.1 j.2)
  · exact h

omit [NarrowOnly] [BedEst] in
theorem single_phi (b i) : Single (phi b i) :=
  ((vert_liftV b i).preservesSingle (single_ai _)).add
    ((vert_mount b i).preservesSingle fun j => single_pen j.1 j.2)

omit [NarrowOnly] [ExteriorPotential.LowQual] in
theorem norm_phi (b i) : ‖phi b i‖ ≤ Real.exp 10 :=
  um_add (((vert_liftV b i).norm _).trans (norm_ai _))
    ((vert_mount b i).norm pen fun j => norm_pen j.1 j.2)

omit [Challenge] [NarrowOnly] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [BedEst] [BedLaw] in
theorem stacked : Book.Stacked phi ai where
  seam := (seam_liftV _).add (seam_mount _)
  first := by rw [phi, map_add, StripGridPoint.dip_liftV, first_mount, add_zero]
  last := by rw [phi, map_add, StripGridPoint.dip_liftV, last_mount, ai, ai, sub_add_cancel]

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem jump : Sync {Time.start} AxisymmetricTransport.jump (totalV pen) := by
  have h := (start NarrowOnly.eq).jump
  rw [total_narrow NarrowOnly.eq] at h
  exact h

omit [ExteriorPotential.LowQual] [BedEst] in
theorem inner : Sync {Time.start} (red (ai .inner)) (ExteriorPotential.pot .inner iY iF) := by
  have h : red AxisymmetricTransport.jump = ExteriorPotential.pot .outer oY oF -
    ExteriorPotential.pot .inner iY iF := law.red_jump
  rw [show ExteriorPotential.pot .inner iY iF =
    ExteriorPotential.pot .outer oY oF - red AxisymmetricTransport.jump by
        rw [h, sub_sub_cancel], ai, map_sub, ExteriorPotential.red_potOut]
  exact Sync.refl.sub jump.red.symm

omit [BedEst] in
theorem lead (b i) :
    Sync {Time.start} (dz (phi b i))
      (liftV (ExteriorPotential.pot .inner iY iF) b i + dz (mount pen b i)) := by
  change Sync _ (dz (liftV (ai .inner) b i + mount pen b i)) _
  rw [map_add]
  refine Sync.add ?_ .refl
  rw [← (vert_liftV b i).dz, ← (single_ai _).sole.red_eq]
  intro j x hx _ ht
  simp only [liftV_apply, liftQ_apply _ _ hx, liftY_apply _ _ hx.1]
  exact inner j x.1.1 hx.1.1 hx.1.1 ht

omit [BedEst] in
theorem dz_phi (b i) :
    Sync {Time.start} (dz (phi b i) + impulse b i)
      (u b i - (U : 𝓒) • (1 : Qpkt) + emission.W b i * dz (Y b i)) := by
  let ww := emission.W b i * dz (Y b i)
  have h := (start NarrowOnly.eq).impulse b i
  rw [column_narrow NarrowOnly.eq] at h
  have hh : Sync {Time.start} (dz (phi b i) - ww) (u b i - v0 b i) :=
    ((lead b i).sub .refl).left h.symm
  change Sync _ _ (_ + ww)
  rw [← sub_add_cancel (dz (phi b i)) ww]
  refine ((hh.add .refl).add .refl).left (.of_eq ?_)
  unfold impulse
  abel

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem Y_eq : AxisymmetricTransport.Y = liftV iY + mount m := by
  have h := law.Y_eq
  rw [column_narrow NarrowOnly.eq] at h
  exact h

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem dq_phi (b i) : dq (phi b i) = emission.W b i * dq (Y b i) := by
  rw [Y_eq]
  simp only [phi, Pi.add_apply, liftV_apply, map_add]
  rw [dq_liftQ, dq_liftQ, dq_mount, dq_mount, zero_add, zero_add, Pi.mul_apply, Pi.mul_apply,
    mul_smul_comm, mul_comm (m _ _)]

omit [NarrowOnly] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem single_impulse (b i) : Single (impulse b i) := by
  rw [impulse, algebraMap_smul]
  exact (law.single_v0 b i).sub (Single.one.smul U)

variable [Layout] [KPop] [DPop] [PadPop] [LayoutBounds] [BedProfile]

section

omit [LayoutBounds] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst]

theorem impulse_eq (b i k) {x} (hx : x ∈ qSlab.dom) :
    impulse b i k x =
      if k = 0 then (taper (Frame.z x) * (design b i x.2 - U) : 𝓡) else 0 := by
  split
  · subst k
    rw [impulse, Pack.sub_apply, TrigonometricField.sub_apply,
      BedProfile.v0_apply _ _ hx, Pack.smul_apply,
      Pack.one_apply, ite_eq_left rfl, TrigonometricField.smul_apply,
        TrigonometricField.one_apply, smul_eq_mul, mul_one]
    simp [rest, NarrowOnly.eq]
  · rw [(single_impulse b i).sole k ‹_›, map_zero]
    rfl

theorem far_impulse (b i) : Agree {x | Book.far (Frame.z x)} (impulse b i) 0 := by
  intro k x hx hz
  have hh : ‖L0‖ < ‖Frame.z x‖ :=
    lt_trans (by unfold Book.limit; tfast) (show Real.exp Book.limit < _ from hz)
  rw [impulse_eq b i k hx, taper_eq_zero hh, zero_mul, ite_self, map_zero]
  rfl

theorem dip_impulse (p : StripGridPoint) (k) {x q} (hx : x ∈ slab.dom) (hq : q ∈ qBand.dom) :
    p.dip q impulse k x =
      if k = 0 then (taper x.2 * (design p.block p.strip q - U) : 𝓡) else 0 := by
  have hy : (x, p.y) ∈ slab.ySlab.dom := ⟨hx, p.y_mem⟩
  rw [StripGridPoint.dip_apply, dipY_apply _ _ hx p.y_mem, dipQ_apply _ _ hy hq]
  exact impulse_eq _ _ _ ⟨hy, hq⟩

end

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem seam_impulse : Seams (fun a q => a.dip q impulse) qBand.margin := by
  intro p p' h e he
  refine Pack.ext fun k => TrigonometricField.ext fun x hx => ?_
  rw [dip_impulse p k hx (p.stop_mem he), dip_impulse p' k hx (p'.start_mem he)]
  rw [show design p.block p.strip (p.stop e) = design p'.block p'.strip (p'.start e) from
    h.kiss.design_eq he]

omit [LayoutBounds] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem dip_nil (p : StripGridPoint) {q} (hq : q ∈ qBand.dom)
    (hq' : design p.block p.strip q = U) : p.dip q impulse = 0 := by
  refine Pack.ext fun k => TrigonometricField.ext fun x hx => ?_
  rw [dip_impulse p k hx hq, hq', sub_self, mul_zero, ite_self, map_zero]
  rfl

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem first_impulse {e} (he : ‖e‖ ≤ qBand.margin) :
    StripGridPoint.first.dip (StripGridPoint.first.start e) impulse = 0 := by
  apply dip_nil _ (StripGridPoint.first.start_mem he)
  exact LayoutBounds.start .inner (he.trans_lt qBand.margin_lt)

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] in
theorem last_impulse {e} (he : ‖e‖ ≤ qBand.margin) :
    StripGridPoint.last.dip (StripGridPoint.last.stop e) impulse = 0 := by
  apply dip_nil _ (StripGridPoint.last.stop_mem he)
  exact LayoutBounds.stop .outer (he.trans_lt qBand.margin_lt)

/-! On the initial slice mass is the incoming amplitude, since the
axial label has then no displacement. Windows are constant for
standalone emission. -/

variable [FilmPopBounds] [BankPopBounds]

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [BedEst] [LayoutBounds] [FilmPopBounds] [BankPopBounds] in
theorem m_eq (b i) {x} (hx : x ∈ qSlab.dom) (ht : Frame.t x = Time.start) :
    m b i 0 x = (filmPop b i x.1.2 x.2 + eta : 𝓡) := by
  have he : dz (shift b i) 0 x = 0 := by
    have h := ((start NarrowOnly.eq).shift b i).dz
    rw [map_zero] at h
    exact h 0 x hx hx ht
  rw [BedProfile.m_apply b i hx, BedProfile.masked_apply b i hx, he]
  simp [window, sail, NarrowOnly.eq, amplitude, dust]

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] [LayoutBounds] [BankPopBounds] in
theorem pos (b i) {x} (hx : x ∈ qSlab.dom) (ht : Frame.t x = Time.start) :
    0 < cre (m b i 0 x) ∧ ‖eta‖ ≤ ‖m b i 0 x‖ := by
  rw [m_eq _ _ hx ht, cre_ofReal, norm_algebraMap']
  refine ⟨add_pos_of_nonneg_of_pos (FilmPopBounds.nonneg ..) (cpowN_pos _), ?_⟩
  exact norm_mono (cpowN_pos _).le (le_add_of_nonneg_left (FilmPopBounds.nonneg ..))

omit [Challenge] [NarrowOnly] [AxisymmetricTransport] [Vacuum] [ExteriorPotential.Global]
  [ExteriorPotential.LowQual] [BedEst] [BedLaw] [Layout] [KPop] [DPop]
  [PadPop] [LayoutBounds] [BedProfile] [FilmPopBounds] [BankPopBounds] in
theorem collar_hyp {q} (h : q ∈ qBand.rims) : ‖q - 1 / 2‖ < 1 ∨ ‖q - 4‖ < 1 :=
  h.imp (·.trans_lt qBand.margin_lt) (·.trans_lt qBand.margin_lt)

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] [LayoutBounds] [BankPopBounds] in
theorem collar (b i) {x} (hx : x ∈ qSlab.dom) (ht : Frame.t x = Time.start)
    (hq : x.2 ∈ qBand.rims) : m b i 0 x = eta := by
  rw [m_eq _ _ hx ht, FilmPopBounds.seam _ _ _ (collar_hyp hq), zero_add]

variable [GratingSpectrum] [Capacity] [KBands] [KPopBounds] [DPopBounds]

omit [Capacity] [KBands] [Challenge] [NarrowOnly] [AxisymmetricTransport]
  [Vacuum] [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst]
  [BedLaw] [Layout] [PadPop] [LayoutBounds] [BedProfile] [FilmPopBounds] in
theorem gr_collar {w g h} (hg : Grating w g) (hh : GrateInjection w g h) :
    Agree {x | x.2 ∈ qBand.rims} h 0 := by
  intro k x hx hc
  change h k x = 0
  have hb := (hh.pedestal_size_max hg x hx).plain k
  rw [Cost.eval_smul, (BankPopBounds.is_nMax .core).seam (collar_hyp hc)] at hb
  simpa using hb

omit [Challenge] [NarrowOnly] [AxisymmetricTransport] [Vacuum]
  [ExteriorPotential.Global] [ExteriorPotential.LowQual] [BedEst] [BedLaw]
  [Layout] [KPop] [DPop] [PadPop] [LayoutBounds] [BedProfile] [FilmPopBounds]
  [BankPopBounds] [GratingSpectrum] [Capacity] [KBands] [KPopBounds] [DPopBounds] in
theorem strength (k : Label) : GratingSpectrum.rel.eval k ≤ Real.exp (-0.002) := by
  unfold Cost.eval
  split_ifs <;> tfast

omit [ExteriorPotential.Global] [ExteriorPotential.LowQual]
  [BedEst] [LayoutBounds] [FilmPopBounds] [KPopBounds] in
theorem gr_margin {g h} (hg : Attested .narrow g) (hh : GrateInjection .narrow g h)
    (x) (hx : x ∈ qSlab.dom) (ht : Frame.t x = Time.start) (k) :
    ‖h k x‖ ≤ Real.exp (-0.002) * ‖m .core .rc 0 x‖ := by
  refine ((hh.pedestal_size_narrow hg.toGrating hg.toProgrammed x hx).plain k).trans ?_
  rw [Cost.eval_smul, mul_comm]
  refine mul_le_mul (strength k) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [m_eq _ _ hx ht, norm_algebraMap']
  exact norm_mono ((BankPopBounds.is_n0 _).nonneg _)
    ((BankPopBounds.n0_le_nLive _ _).trans (le_add_of_nonneg_right (cpowN_pos _).le))

theorem quill : Quill where
  norm_ai := norm_ai
  inner k x hx := inner k x hx hx
  outer := ExteriorPotential.red_potOut ..
  single_phi := single_phi
  norm_phi := norm_phi
  single_impulse := single_impulse
  dz_phi b i k x hx := dz_phi b i k x hx hx
  dq_phi := dq_phi
  far_impulse := far_impulse
  stack_phi := stacked
  seam_impulse := seam_impulse
  first_impulse := first_impulse
  last_impulse := last_impulse
  pos := pos
  collar := collar
  gr_margin := gr_margin
  gr_collar := gr_collar

end Writing

end

open Filter

public theorem quill_step : WStep
    (NarrowOnly BedLaw ExteriorPotential.Global ExteriorPotential.LowQual BedEst LayoutBounds
    BedProfile FilmPopBounds BankPopBounds GratingSpectrum KBands KPopBounds DPopBounds)
    (: Quill) := by
  filter_upwards
  intros
  exact Writing.quill

end HarmonicTransfer.AxisymmetricTransport

end OAI.MathematicalPhysics.NavierStokes
