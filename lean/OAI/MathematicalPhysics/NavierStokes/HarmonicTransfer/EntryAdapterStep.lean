module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Adapter.AdapterPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.Core
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStressBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Report
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Safety
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.LinearAlgebra.CrossProduct.Adjugate

/-!
# Unrolling the film

Coming from all the virtual cells used in the charging solver, we
print just the actual repeats on the full film. This produces a good
family varying over the charging inputs. We also match with the physical
evolution at entry:
* Identify angular vorticity by the pullback formula.
* Identify spacings with those of the reference solution.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set Filter Topology LayerCharging ThroughLayer
open Meridian (Plane)
open scoped FastPack

/-! ### Physical vorticity -/

namespace SingleStress
open PhysicalLayer
open scoped FastCol Matrix

variable [Scale]

private lemma lon_eq (k) : lon (k + 1) (k + 2) = asymptoticUnitVec 1 k := by
  fin_cases k <;> simp [lon, asymptoticUnitVec]

private lemma factor {J G D : 𝓡} (h : J ≠ 0) (e : J = -(G * D)) (u : 𝓡) :
    J * (-u / D) = G * u := by
  subst J
  rw [neg_mul, mul_assoc, mul_div_cancel₀ _ (right_ne_zero_of_mul (neg_ne_zero.mp h)),
    mul_neg, neg_neg]

variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Engine]

/-- The vorticity of the physical layer during charging. -/
theorem Formula.vort
    {l : Load} {T : Trial} {p : StripGridPoint} {s} {L : Vortex}
    (f : Formula l T p s) (h : Physical T L) (hs : s ∈ T.film) :
    (L s.1).ω (T.Y s) =
      (-slope l p s / level p s (hear l p (·.note.D))) • T.strand s := by
  let A := jacobianWithin univ (fun x => T.Y (s.1, x)) s.2
  have hf := h.filmFull hs
  have hj : A.det ≠ 0 := h.nonsingular _ hf
  have d (i) : Aᵀ i = dirDerivWithin univ (ax i) T.Y s :=
    (show RegularAt T.Y (s.1, s.2) from h.regular.regAt
      (h.fullOpen.mem_nhds hf)).dirDerivWithin_right (asymptoticUnitVec i)
  have c (i) : A *ᵥ asymptoticUnitVec i = dirDerivWithin univ (ax i) T.Y s :=
    (Matrix.mulVec_single_one A i).trans (d i)
  -- Pullback of vorticity as a two-form.
  have e : A.adjugate *ᵥ (L s.1).ω (T.Y s) =
      (MovingLoop.g (foot s) * slope l p s) • asymptoticUnitVec 1 := by
    funext i
    change A.adjugate i ⬝ᵥ _ = _ * asymptoticUnitVec 1 i
    rw [CrossMatrix.adjugate_eq_cross, d, d, h.pull hs, f.curl, lon_eq]
  have e' := congrArg A.mulVec e
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, c] at e'
  apply (smul_right_inj hj).mp
  rw [smul_smul, factor hj f.J, Trial.strand, f.angular]
  exact e'

end SingleStress

namespace FoldingLayer.Entry.Adapter

-- Throughout the construction assume charging has succeeded.

wvariable EngineLaw EngineSpec Finale PlayPrice Choir.Law SkylineLaw MovingLoop.Room
  HarpOK TuneOK PedalLaw

section

/-! ### Virtual fields to wide fields -/

abbrev Plate := Block → Strip → PlainPt → 𝓡

/-- Local point, at entry. -/
abbrev feed (z y q : 𝓡) : PlainPt := (((ChargingGeometry.entry, z), y), q)
abbrev feedPin (p : StripGridPoint) (x : Plane) := feed x.1 p.y (p.localQ x.2)
abbrev stamp (f : Plate) (z : 𝓡) (p : StripGridPoint) (q : 𝓡) := f p.block p.strip (feed z p.y q)

/-- Print on the wide coordinate, with all repetitions. -/
def ink (f : Plate) (x : Plane) := unroll (stamp f x.1) x.2

abbrev alphaMask : Plate := fun b i x => Skyline.thread b i x.2
abbrev genMask : Plate := fun b i x => Skyline.hem b i x.2

/-- The film for an admissible request. -/
def sw (r : Request) : Swatch where
  y := ink (offset r)
  p := ink (momentum r)
  a := ink alphaMask
  g := ink genMask
  j := jump r

/-- Here `δ` will measure relative changes allowed in density. -/
def strip (δ : ℝ) : Band where
  L := wide.hi
  ref := sw 0
  budget := δ

/-- Instructions on virtual strips compatible across actual seams. -/
structure Patch (f : Plate) : Prop where
  reg (b i) : RegularOn (f b i) plain.dom
  periodic (b i) : Function.Periodic (f b i) Frame.ez
  seam (z) : Seams (stamp f z) qBand.margin

abbrev On (p : StripGridPoint) (x : Plane) : Prop := p.localQ x.2 ∈ qBand.dom

variable {p : StripGridPoint} {x : Plane} {f : Plate} {δ : ℝ} {r : Request}

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma On.mem (h : On p x) : feedPin p x ∈ plain.dom :=
  ⟨⟨skin_now _, p.y_mem⟩, h⟩

omit [Params] [FarApart] [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw]
  [MovingLoop.Wind] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma On.eventually (h : On p x) : ∀ᶠ z in 𝓝 x, On p z :=
  ((continuousOn_univ.mp p.regular_localQ.continuousOn).comp
    continuous_snd).continuousAt.eventually (qBand.isOpen_dom.mem_nhds h)

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma Patch.eq (hf : Patch f) (h : On p x) :
    ink f x = f p.block p.strip (feedPin p x) :=
  (hf.seam _).unroll_eq h

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma Patch.germ (hf : Patch f) (h : On p x) :
    ink f =ᶠ[𝓝 x] fun z => f p.block p.strip (feedPin p z) :=
  h.eventually.mono (fun _ => hf.eq)

omit [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [HarpOK] [TuneOK] [Score] [PedalLaw] in
lemma Patch.per (hf : Patch f) : (strip δ).periodic (ink f) := by
  intro x _
  have e : stamp f (x.1 + 1) = stamp f x.1 := by
    funext p q
    apply Eq.trans _ (hf.periodic _ _ (feed x.1 p.y q))
    rw [show feed x.1 p.y q + Frame.ez = feed (x.1 + 1) p.y q by
      exact Prod.ext (Prod.ext (Prod.ext (add_zero _) rfl) (add_zero _)) (add_zero _)]
  rw [ink, Prod.fst_add, Prod.snd_add, add_zero, e]; rfl

omit [Params] [FarApart] [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw]
  [MovingLoop.Wind] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma seam_of_kiss (z) (h : ∀ {F G : Face} {e}, Kiss F G → ‖e‖ ≤ qBand.margin →
    f F.block F.strip (F.pt (ChargingGeometry.entry, z) e) =
      f G.block G.strip (G.pt (ChargingGeometry.entry, z) e)) :
    Seams (stamp f z) qBand.margin :=
  fun _ _ hk _ he => h hk.kiss he

omit [Choir.Law] [SkylineLaw] in
lemma Live.patch_y (hr : Live r) : Patch (offset r) where
  reg b i := reg_glimpse r b i _
  periodic b i := hr.periodic_glimpse (hr.clear_Y b i)
  seam z := seam_of_kiss z (fun h => hr.kiss_offset h (skin_now z))

omit [Choir.Law] [SkylineLaw] in
lemma Live.patch_p (hr : Live r) : Patch (momentum r) where
  reg b i := reg_glimpse r b i _
  periodic b i := hr.periodic_glimpse (hr.clear_U b i)
  seam z := seam_of_kiss z (fun h => hr.kiss_momentum h (skin_now z))

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Choir]
  [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma patch_a : Patch alphaMask where
  reg b i := (SkylineLaw.thread_mask b i).reg.after RegularOn.id.snd
  periodic b i _ := congrArg (Skyline.thread b i) (add_zero _)
  seam _ _ _ h _ he := h.kiss.thread_eq he

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Choir]
  [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma patch_g : Patch genMask where
  reg b i := (SkylineLaw.hem_mask b i).reg.after RegularOn.id.snd
  periodic b i _ := congrArg (Skyline.hem b i) (add_zero _)
  seam _ _ _ h _ he := h.kiss.hem_eq he

/-! ### Length, collars -/

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma margin : ‖toll‖ < wide.margin := by
  rw [StripGridPoint.margin_eq]
  change ‖toll‖ < ‖eta‖ * Real.exp (-1e26)
  trop

section

omit [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [HarpOK] [TuneOK] [Score] [PedalLaw]

private lemma wide_dom (hx : x ∈ (strip δ).dom) : x.2 ∈ wide.dom := by
  obtain ⟨y, hy, l⟩ := Band.collar (b := strip δ) wide.lo_le hx.2
  exact ⟨y, hy, l.trans margin.le⟩

private lemma on (hx : x ∈ (strip δ).dom) : On (readPin x.2) x :=
  (readPin_covers x.2).mem (wide_dom hx)

lemma Patch.smooth (hf : Patch f) : RegularOn (ink f) (strip δ).dom := by
  let g b i (z : 𝓡 × 𝓡 × 𝓡) := f b i (feed z.1 z.2.1 z.2.2)
  have r (b i) : RegularOn (g b i) (univ ×ˢ yBand.dom ×ˢ qBand.dom) :=
    (hf.reg b i).comp ((((RegularOn.const ChargingGeometry.entry).prod RegularOn.id.fst).prod
      RegularOn.id.snd.fst).prod RegularOn.id.snd.snd)
      (fun _ h => ⟨⟨skin_now _, h.2.1⟩, h.2.2⟩)
  exact (regularOn_unroll isOpen_univ r qBand.margin_pos (fun z _ => hf.seam z)).mono
    (fun _ h => ⟨trivial, wide_dom h⟩)

end

private structure Edge (x : Plane) (p : StripGridPoint) (s : Bool) (e : 𝓡) : Prop where
  free : (p.face s).free
  margin : ‖e‖ ≤ qBand.margin
  near : p.localQ x.2 = (p.face s).atQ e

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma Patch.edge (hf : Patch f) {s e} (h : Edge x p s e) :
    ink f x = f p.block p.strip ((p.face s).pt (ChargingGeometry.entry, x.1) e) := by
  have hon : On p x := by
    rw [On, h.near]
    exact (p.face s).atQ_mem h.margin
  rw [hf.eq hon, feedPin, h.near]
  rfl

omit [Params] [FarApart] [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw]
  [MovingLoop.Wind] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma near {w : 𝓡} (h : ‖w‖ ≤ wide.margin) : ‖w / eta‖ ≤ qBand.margin := by
  rw [norm_div, div_le_iff₀' (norm_pos_iff.mpr StripGridPoint.eta_pos.ne')]
  exact h

omit [Params] [FarApart] [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw]
  [MovingLoop.Wind] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma first_edge (x : Plane) (h : ‖x.2‖ ≤ wide.margin) :
    Edge x .first false (x.2 / eta) :=
  ⟨rfl, near h, by rw [StripGridPoint.face_start, StripGridPoint.localQ, StripGridPoint.first_offset, sub_zero]⟩

omit [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [HarpOK] [TuneOK] [Score] [PedalLaw] in
private lemma left_edge (hx : x ∈ (strip δ).dom) (h : x.2 ≤ 0) :
    Edge x .first false (x.2 / eta) :=
  first_edge x ((Band.left hx.2 h).trans margin.le)

omit [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Play] [Riff]
  [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [HarpOK] [TuneOK] [Score] [PedalLaw] in
private lemma right_edge (hx : x ∈ (strip δ).dom) (h : wide.hi ≤ x.2) :
    Edge x .last true ((x.2 - wide.hi) / eta) := by
  refine ⟨rfl, near ((Band.right hx.2 h).trans margin.le), ?_⟩
  rw [StripGridPoint.face_stop, StripGridPoint.localQ_stop, StripGridPoint.last_offset]

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Choir]
  [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma Edge.zero {s e} (h : Edge x p s e) :
    ink alphaMask x = 0 ∧ ink genMask x = 0 := by
  rw [patch_a.edge h, patch_g.edge h]
  exact ⟨((p.face s).thread_eq h.margin).trans (ite_eq_left h.free),
    ((p.face s).hem_eq h.margin).trans (ite_eq_left h.free)⟩

omit [Choir.Law] [SkylineLaw] in
lemma strip_center (δ) : (strip δ).center = coreY := by
  funext z
  have h := first_edge (z, 0) (norm_zero.trans_le wide.margin_pos.le)
  rw [zero_div] at h
  exact (live_zero.patch_y.edge h).trans (first_center z)

/-! ### Derivative changes -/

omit [Params] [FarApart] [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw]
  [MovingLoop.Wind] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma pin_cd (p : StripGridPoint) (x v : Plane) :
    HasRegularDerivAlongAt x v (feedPin p) (((0, v.1), 0), (InteriorSeam.pitch p.strip)⁻¹ * v.2) :=
  (((HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id.fst).prod
    (HasRegularDerivAlongAt.const _)).prod
    ((p.localQ_cd _ _).comp HasRegularDerivAlongAt.id.snd)

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma Patch.dq (hf : Patch f) (h : On p x) :
    dq (ink f) x = dirDerivWithin univ qv (f p.block p.strip)
      (feedPin p x) / InteriorSeam.pitch p.strip := by
  have d := (hf.reg p.block p.strip).regAt (plain.isOpen.mem_nhds h.mem)
  rw [Entry.dq, dirDerivWithin_congr_near (hf.germ h),
    ((d.cdat _).comp (pin_cd p x (0, 1))).eqn, mul_one,
    show (((0, 0), 0), (InteriorSeam.pitch p.strip)⁻¹) =
      (InteriorSeam.pitch p.strip)⁻¹ • qv by simp [qv],
    dirDerivWithin_smul_dir, smul_eq_mul, div_eq_inv_mul]

omit [Choir.Law] [SkylineLaw] in
lemma Live.sw_D (hr : Live r) (h : On p x) :
    (sw r).D x = density r p.block p.strip (feedPin p x) := by
  refine (hr.patch_y.dq h).trans ?_
  rw [hr.dirDerivWithin_offset _ _ h.mem, ← InteriorSeam.pitch,
    mul_div_cancel_left₀ _ (InteriorSeam.pitch_ne_zero _)]

omit [Engine] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Choir]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma pin_map (p) (x : Plane) :
    PositiveOrderJetBound (filmCap x.1) (feedPin p) x (lanes (feedPin p x)) := by
  refine .of_dirDerivWithin_const (pin_cd p x 0).reg (.inr (zero_lanes _)) ?_
  intro v hv
  refine ⟨_, ?_, funext (fun y => (pin_cd p y v).eqn)⟩
  refine ⟨⟨⟨rfl, hv.1⟩, rfl⟩, ?_⟩
  have : ‖v.2‖ ≤ ‖toll‖ := hv.2
  change ‖(InteriorSeam.pitch _)⁻¹ * v.2‖ ≤ _
  rw [norm_mul, norm_inv, InteriorSeam.norm_pitch]
  trop [this]

omit [Engine] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Choir]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma Patch.jet (hf : Patch f) (h : On p x)
    {a} (c : JetBound (lanes (feedPin p x)) (f p.block p.strip) (feedPin p x) a) :
    Fine x (ink f) a :=
  (c.comp (pin_map _ _)).congr (hf.germ h)

private lemma Live.jet_D (hr : Live r) (h : On p x) :
    Fine x (sw r).D ‖(sw r).D x‖ := by
  rw [hr.sw_D h]
  exact ((hr.jet_density _ _ h.mem rfl).comp (pin_map _ _)).congr
    (h.eventually.mono (fun _ => hr.sw_D))

private lemma Live.jet_y (hr : Live r) (h : On p x) :
    Fine x (fun z => ink (offset r) z - (strip δ).center z.1)
      (readout x.1 (-2.9)) := by
  rw [strip_center]
  exact ((hr.jet_offset _ _ h.mem rfl).comp (pin_map _ _)).congr
    ((hr.patch_y.germ h).sub (EventuallyEq.refl ..))

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter] [Choir]
  [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [PlayPrice] [Choir.Law]
  [MovingLoop.Room] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
private lemma full (h : On p x) : ink alphaMask x ≠ 0 → ink genMask x = 1 := by
  rw [patch_a.eq h, patch_g.eq h]
  exact SkylineLaw.thread_hem h

/-! ### Band law up to the physical input -/

/-- Gathering smoothness, jet and edge results for the film. -/
theorem Live.ok (hr : Live r) (hd : Budget δ) : (strip δ).OK (sw r) where
  reg_y := hr.patch_y.smooth
  reg_p := hr.patch_p.smooth
  reg_a := patch_a.smooth
  reg_g := patch_g.smooth
  per_y := hr.patch_y.per
  per_p := hr.patch_p.per
  per_a := patch_a.per
  per_g := patch_g.per
  D_pos _ hx := (hr.sw_D (on hx)).symm ▸ hr.density_pos _ _ (on hx).mem
  D_low _ hx := (hr.sw_D (on hx)).symm ▸ hr.density_lower _ _ (on hx).mem
  D_diff x hx := by
    change ‖(sw r).D x - (sw 0).D x‖ ≤ δ * ‖(sw 0).D x‖
    rw [hr.sw_D (on hx), live_zero.sw_D (on hx)]
    exact hr.density_diff hd _ _ (on hx).mem
  jet_y _ hx := hr.jet_y (on hx)
  jet_D _ hx := hr.jet_D (on hx)
  jet_p _ hx := hr.patch_p.jet (on hx) (hr.jet_momentum _ _ (on hx).mem rfl)
  jet_a _ hx := patch_a.jet (on hx) (jet_mask _ (SkylineLaw.thread_mask ..))
  jet_g _ hx := patch_g.jet (on hx) (jet_mask _ (SkylineLaw.hem_mask ..))
  full _ hx := full (on hx)
  edge_ag x hx h := by
    rcases not_and_or.mp h with h | h
    · exact (left_edge hx (lt_of_not_ge h).le).zero
    · exact (right_edge hx (lt_of_not_ge h).le).zero
  edge_p0 x hx l := by
    have h := left_edge hx l
    exact (hr.patch_p.edge h).trans (hr.first_zero (skin_now _) h.margin)
  edge_p1 x hx l := by
    have h := right_edge hx l
    exact (hr.patch_p.edge h).trans (hr.last_jump _ h.margin)
  jet_j := hr.jump_jet
  potential := hr.potential

omit [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] in
lemma plot {r : 𝓡 → Request} (hr : Disc r) (h : ∀ z, ‖z‖ < 1 → Live (r z)) :
    (strip δ).Plot (fun z => sw (r z)) where
  y x _ := disc_glimpse hr h _ _ (((disc_take hr h).reel _ _).y) (feedPin (readPin x.2) x)
  p x _ := disc_glimpse hr h _ _ (((disc_take hr h).reel _ _).note.u) (feedPin (readPin x.2) x)
  a _ _ := Disc.const _
  g _ _ := Disc.const _

end

wvariable SingleStress.CurlLaw SingleStress.PreludeLaw ChamberSolution.ReportLaw

open ChamberSolution ChamberSolution.Report

/-! ### Identification on the film -/

abbrev span := Icc 0 wide.hi
abbrev mark (σ : 𝓡) := (ChargingGeometry.entry, σ)
abbrev point (σ : 𝓡) (x : Plane) (θ : 𝓡) : Spot := (mark σ, ![x.1, θ, x.2])
abbrev reader (x : Plane) := readPin x.2
abbrev leaf (q : Prompt) (σ) := sw (q.request σ)

structure Here (q : Prompt) (σ : 𝓡) (x : Plane) : Prop where
  ok : q.OK
  stress : σ ∈ disk
  mem : x.2 ∈ span

variable {q : Prompt} {σ : 𝓡} {x : Plane}

omit [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal]
  [Score] [PedalLaw] [Cavity.Reference] [SingleStress.CurlLaw] [SingleStress.PreludeLaw] in
lemma mark_base (h : q.OK) (hs : σ ∈ disk) : mark σ ∈ (left q).base := by
  rw [(ReportLaw.news h).leftHead.base]
  exact ⟨entry_first, hs⟩

namespace Here

variable (h : Here q σ x)
include h

omit [FarApart] [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal]
  [Score] [PedalLaw] [Cavity.Reference] [SingleStress.CurlLaw] [SingleStress.PreludeLaw] in
lemma news : News q := ReportLaw.news h.ok

omit [FarApart] [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal]
  [Score] [PedalLaw] [Cavity.Reference] [SingleStress.CurlLaw] [SingleStress.PreludeLaw] in
lemma phy : PhysicalLayer.Physical (left q) (Annals.layer q) := h.news.leftHead.toPhysical

omit [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind] [Meter]
  [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [LayerCharging.Finale] [PlayPrice] [Choir.Law] [SkylineLaw]
  [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw]
  [Cavity.Reference] [SingleStress.CurlLaw] [Prelude] [SingleStress.PreludeLaw]
  [EmissionCurve] [ChamberSolution.Finale] [Annals] [ChamberSolution.Report] [ReportLaw] in
lemma live : Live (q.request σ) := h.ok.request (disk_loose h.stress)

omit [FarApart] [Engine] [MovingLoop] [Protocol] [BankJump] [EngineLaw] [MovingLoop.Wind]
  [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale] [PlayPrice]
  [Choir.Law] [SkylineLaw] [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score]
  [PedalLaw] [Cavity.Reference] [SingleStress.CurlLaw] [Prelude] [SingleStress.PreludeLaw]
  [EmissionCurve] [ChamberSolution.Finale] [Annals] [ChamberSolution.Report] [ReportLaw] in
lemma on : On (reader x) x := (readPin_covers x.2).mem (wide.Icc_dom h.mem)

omit [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal]
  [Score] [PedalLaw] [Cavity.Reference] [SingleStress.CurlLaw] [SingleStress.PreludeLaw] in
lemma film (θ) : point σ x θ ∈ (left q).film := by
  refine ⟨mark_base h.ok h.stress, ?_⟩
  rw [h.news.firstEra.top]
  exact h.mem

omit [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale]
  [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal]
  [Score] [PedalLaw] [Cavity.Reference] [SingleStress.CurlLaw] [SingleStress.PreludeLaw] in
lemma full (θ) : point σ x θ ∈ (left q).full := h.phy.filmFull (h.film θ)

section

omit [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [LayerCharging.Finale] [PlayPrice] [Choir.Law] [SkylineLaw] [MovingLoop.Room] [HarpOK] [TuneOK] [Score] [PedalLaw]

lemma formula (θ) :
    SingleStress.Formula (load (q.request σ)) (left q) (reader x) (point σ x θ) :=
  h.news.charging h.ok (h.full θ) (readPin_covers _)

lemma pos (θ) : (left q).Y (point σ x θ) = (leaf q σ).pos x θ := (h.formula θ).Y

lemma strand (θ) :
    (left q).strand (point σ x θ) = O2.spin ((leaf q σ).pos x θ) := by
  rw [PhysicalLayer.Trial.strand, (h.formula θ).angular, ← h.pos]
  exact (h.formula θ).spin

end

omit [Cavity.Reference] [SingleStress.CurlLaw] [Prelude] [SingleStress.PreludeLaw] [EmissionCurve]
  [ChamberSolution.Finale] [Annals] [ChamberSolution.Report] [ReportLaw] [Choir.Law] [SkylineLaw] in
lemma level (θ) :
    SingleStress.level (reader x) (point σ x θ)
      (SingleStress.hear (load (q.request σ)) (reader x) (·.note.D)) = (leaf q σ).D x :=
  (h.live.sw_D h.on).symm

omit [Cavity.Reference] [SingleStress.CurlLaw] [Prelude] [SingleStress.PreludeLaw] [EmissionCurve]
  [ChamberSolution.Finale] [Annals] [ChamberSolution.Report] [ReportLaw] [Choir.Law] [SkylineLaw] in
lemma slope (θ) :
    SingleStress.slope (load (q.request σ)) (reader x) (point σ x θ) = dq (leaf q σ).p x := by
  change _ = dq (ink (momentum _)) _
  rw [h.live.patch_p.dq h.on]
  unfold momentum glimpse
  rw [dirDerivWithin_audio h.on.mem]
  rfl

end Here

omit [Choir.Law] [SkylineLaw] in
/-- Reading the physical fields on the film, for the actual charged solution. -/
theorem represents (δ) (hq : q.OK) (hs : σ ∈ disk) :
    (strip δ).Represents (leaf q σ) (Annals.layer q (mark σ)) where
  cover z hz := by
    have n := ReportLaw.news hq
    obtain ⟨⟨a, u⟩, hu, e⟩ : (mark σ, z) ∈ (left q).place '' (left q).inside := by
      by_contra h
      exact hz (n.leftHead.zero _ ⟨⟨mark_base hq hs, trivial⟩, h⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have m : Here q σ (u 0, u 2) := ⟨hq, hs, by
      rw [span, ← n.firstEra.top]
      exact (PhysicalLayer.Slab.interiorFilm hu).2⟩
    refine ⟨_, m.mem, u 1, (m.pos _).symm.trans (congrArg (left q).Y (Prod.ext rfl ?_))⟩
    funext i
    fin_cases i <;> rfl
  vort x hx θ := by
    have h : Here q σ x := ⟨hq, hs, hx⟩
    have e := (h.formula θ).vort h.phy (h.film θ)
    rw [h.slope, h.level, h.pos, h.strand] at e
    exact e
  tangent x hx θ := by
    have h : Here q σ x := ⟨hq, hs, hx⟩
    have e := h.phy.w _ (h.film θ)
    rw [h.pos, h.strand, h.news.firstEra.cut] at e
    exact e
  weight x hx θ := by
    have h : Here q σ x := ⟨hq, hs, hx⟩
    have e := h.phy.a _ (h.film θ)
    rw [h.pos, h.news.firstEra.a] at e
    exact e

/-! ### Preservation of spacings

Apply the restoration theorem on the reference solution, after
identifying our movement with that of the inner rim. -/

variable [SingleStress.EulerLaw]

omit [SingleStress.CurlLaw] [EmissionCurve] [ChamberSolution.Finale]
  [Annals] [ChamberSolution.Report] [ReportLaw] [Choir.Law] [SkylineLaw] in
lemma disp (δ x) : (strip δ).disp x =
    (Prelude.reel 0).offset (mark 0, x) • MovingLoop.nu (ChargingGeometry.entry, x) := by
  have v : LayerCharging.Valid false false (SingleStress.load 0 0) := live_zero.lit.valid
  rw [Band.disp, strip_center, Reel.offset, SingleStress.PreludeLaw.reel,
    (SingleStress.EulerLaw.exact v).rim_height _ (skin_now x).1]
  exact add_sub_cancel_left _ _

variable [PreludeSafety]

omit [SingleStress.CurlLaw] [EmissionCurve] [ChamberSolution.Finale]
  [Annals] [ChamberSolution.Report] [ReportLaw] in
theorem good {δ} (hd : Budget δ) : (strip δ).Good where
  L_nonneg := wide.lo_le
  budget := ⟨hd.pos.le, hd.hi⟩
  ok := live_zero.ok hd
  jet x := by rw [strip_center]; exact core_jet x
  lip x y := by
    rw [disp, disp]
    obtain ⟨_, -, r, -⟩ := PreludeSafety.good prompt_zero
    have p : mark 0 ∈ ChamberSolution.base first := ⟨entry_first, zero_mem_disk⟩
    exact (r.lip p ChargingGeometry.entry_lt_join.le x y).trans (mul_le_mul_of_nonneg_right
      (le_trans (by trop) hd.lo) (norm_nonneg _))

/-! ### Providing the band -/

theorem provide : ∃ _ : BandCore, BandLaw := by
  obtain ⟨δ, hd⟩ := exists_budget
  let core : BandCore := ⟨strip δ, sw⟩
  exact ⟨core, good hd, fun h => Live.ok h hd, plot, represents δ⟩

end FoldingLayer.Entry.Adapter
namespace FoldingLayer.Entry.Adapter

theorem realize :
    WStep (EngineLaw EngineSpec Finale PlayPrice
      Choir.Law SkylineLaw MovingLoop.Room
      HarpOK TuneOK PedalLaw
      SingleStress.CurlLaw SingleStress.EulerLaw SingleStress.PreludeLaw
        ChamberSolution.ReportLaw ChamberSolution.PreludeSafety)
      (BandCore : BandLaw) := by
  apply Eventually.of_forall
  intros
  exact provide

end FoldingLayer.Entry.Adapter
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
