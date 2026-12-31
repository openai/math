module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureColumns.Stages
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.LocalPressureScripts
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Placard
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Linger

/-!
# Pressure film assembly on aperture lots

See `Booking` for application. On entry we need trim masks and
a chart lift to aperture pricing. On exit assemble, with taper
and reverse lifting. We always use global films in pressure
labels; with the assembled film, one can reason as if working
patch by patch (`interchange`), after relabeling.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open Analysis.AsymptoticField Set Cadence PressureLaw LocalProgram
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## Lifting pressure fees

Transfer grade-zero bills through a spatial chart.
Image of a direction may have to be split (horizontal + vertical).
-/

section

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {ι : Type} [Index ι] {K : ℝ}

lemma paid {b : Box X} (hg : b.grade = 0) {f : ι → X → Y} (hs : Store b.U f)
    (hn : 0 ≤ K) (h : ∀ i, ∀ x ∈ b.U, x ∈ b.test → JetBound (b.thin x) (f i) x K) :
    Bill b f K :=
  ⟨hs, fun i => .of_cjet hg (hs.slice i) hn (h i)⟩

variable [ModelVectorSpace Y Y₀]

abbrev Splits {E : Type} [Add E] (P Q : Set E) :=
  ∀ v ∈ Q, ∃ a ∈ P, ∃ b ∈ P, v = a + b

namespace Lift

variable {P Q : Set AsymptoticVector3} {T : Set 𝓡}
abbrev both (P : Set AsymptoticVector3) (T : Set 𝓡) := ({0} ×ˢ P) ∪ (T ×ˢ {0})

lemma cross : Splits (insert 0 (both P T)) ((insert 0 T) ×ˢ P) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine ⟨(0, x), .inr (.inl ⟨rfl, hx⟩), (t, 0), ?_, (Prod.ext (zero_add _) (add_zero _)).symm⟩
  exact ht.elim (fun h => .inl (Prod.ext h rfl)) fun h => .inr (.inr ⟨h, rfl⟩)

lemma expand (h : Splits P Q) : Splits ((insert 0 T) ×ˢ P) ((insert 0 T) ×ˢ Q) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨a, ha, b, hb, e⟩ := h x hx
  exact ⟨(t, a), ⟨ht, ha⟩, (0, b), ⟨Or.inl rfl, hb⟩, Prod.ext (add_zero _).symm e⟩

end Lift

structure Lift (d : Drum) (U : Set AsymptoticVector3) (R : AsymptoticVector3 → AsymptoticVector3)
    (e : Drum) (V : Set AsymptoticVector3) : Prop where
  span : d.span = e.span
  pace : d.pace = e.pace
  grade : d.grade = 0
  reg : RegularOn R U
  sends : MapsTo R U V
  zero : ∀ x ∈ U, 0 ∈ d.thin x
  axes : ∀ x ∈ U, ∃ Q,
    PositiveOrderJetBound (d.thin x) R x Q ∧ Splits (e.thin (R x)) Q

namespace Lift
variable {d e : Drum} {U V : Set AsymptoticVector3}
  {R : AsymptoticVector3 → AsymptoticVector3} {I : Set 𝓡}

lemma spatial (h : Lift d U R e V) {f : ι → AsymptoticVector3 → Y}
    (fee : Bill (e.spatial V) f K) :
    Bill (d.spatial U) (fun i x => f i (R x)) K := by
  refine paid h.grade (fee.store.comp (.const h.reg) (fun _ => h.sends))
    fee.nonneg fun i x hx _ => ?_
  obtain ⟨_, map, s⟩ := h.axes x hx
  exact (((fee.tab i).cjet (h.sends hx) trivial).minkowski s).comp map

abbrev update (R : AsymptoticVector3 → AsymptoticVector3) (p : Event) := (p.1, R p.2)

lemma full (h : Lift d U R e V) {f : ι → FieldOn Y}
    (fee : Bill (e.box ⟨I, V⟩) f K) :
    Bill (d.box ⟨I, U⟩) (fun i p => f i (update R p)) K := by
  have reg : RegularOn (update R) (I ×ˢ U) :=
    RegularOn.id.fst.prod (h.reg.comp RegularOn.id.snd (fun _ => And.right))
  refine paid h.grade (fee.store.comp (.const reg) (fun _ _ hp => ⟨hp.1, h.sends hp.2⟩))
    fee.nonneg fun i p hp ht => ?_
  have hx := h.sends hp.2
  have j := ((fee.tab i).pass (update R p) ⟨hp.1, hx⟩
    (show p.1 ∈ e.span by rwa [← h.span])).insert_zero.cjet
  obtain ⟨_, map, s⟩ := h.axes _ hp.2
  refine ((j.minkowski cross).minkowski (expand s)).comp ?_
  refine (positiveOrderJetBound_fst (.inl rfl) ?_).prod (map.comp_snd ?_)
  · rw [← h.pace]
    exact fun _ hq => hq.elim (fun l => Or.inl l.1) fun r => Or.inr r.1
  · intro q hq
    exact hq.elim (fun l => l.2) fun r => (show q.2 = 0 from r.2) ▸ h.zero _ hp.2

end Lift

lemma Axes.splits {A : Axes} {P : Set AsymptoticVector3}
    (hx : ∀ v, Horizontal v → ‖v‖ ≤ A.x → v ∈ P)
    (hz : ∀ v, ‖v‖ ≤ A.z → v ∈ P) :
    Splits P A.cap := by
  intro v hv
  let b : AsymptoticVector3 := Pi.single 2 (v 2)
  have eq : ‖b‖ = ‖v 2‖ := Pi.norm_single ..
  refine ⟨v - b, hx _ (by simp [Horizontal, b]) ?_, b, hz _ (eq.trans_le hv.2),
    (sub_add_cancel ..).symm⟩
  exact um_sub hv.1 (eq.trans_le ((norm_le_pi_norm ..).trans hv.1))

lemma pooled {b : Box X} {α : Type} [Fintype α] [Nonempty α]
    {f : α → ι → X → Y} (h : ∀ i, Bill b (f i) K) :
    Bill b (fun j x => ∑ i, f i j x) K :=
  ⟨.sum fun i _ => (h i).store,
    fun j => .sum (h Classical.ofNonempty).nonneg fun i _ => (h i).tab j⟩

end


namespace Booking
open Stages
open Shade

variable [Scale] [p : Params]
-- As in the rest of this directory, grouping lemmas at common levels
-- of wiring prerequisites for simplicity (not minimizing dependencies).

variable {i : Station} {x y : AsymptoticVector3} {t : 𝓡}

wvariable HarmonicTransfer.FarApart GridOK FinalInsertion.CollarLaw FinalInsertion.StationLaw

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK]
    [FinalInsertion.Collars] [FinalInsertion.CollarLaw] in
lemma litOf (hx : x ∈ lot i) : x ∈ lit :=
  ⟨hx.1, (FinalInsertion.Station.red hx).2⟩

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK]
    [FinalInsertion.Collars] [FinalInsertion.CollarLaw] in
lemma openLot (i : Station) : OpenRep (lot i) := FinalInsertion.StationLaw.openU _

def request : Axes := ⟨(KernelSynthesis.high 0.012)⁻¹, (cost 800.49)⁻¹⟩

open ShearAmplifier Loom

def trim (i : Station) (x : AsymptoticVector3) := Loom.shade 0.9 ((port i).collar x)

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Cadence.Act] [GridOK] [LaunchLabels.Address] [HarmonicTransfer.Material.Farm]
    [FinalInsertion.Collars] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] in
lemma requestSub : KernelSynthesis.steps 0.012 800.49 ⊆ Taper.width :=
  KernelSynthesis.steps_subset (by tfast) (by tfast)

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Cadence.Act] [GridOK] [LaunchLabels.Address] [HarmonicTransfer.Material.Farm]
    [FinalInsertion.Collars] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] in
lemma printedSub : Loom.roads ⊆ Taper.width :=
  KernelSynthesis.steps_subset (by tfast) (by tfast)

omit [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK] in
lemma patch {c : KernelSynthesis.Chart} (u : c.U = lot i) (m : c.collar = (port i).collar) :
    c.Patch := by
  constructor
  · rw [u]; exact openLot i
  · rw [u]
    exact fun _ hx _ hv => FinalInsertion.Station.step hx
      (hv.1.trans (by tfast)) (hv.2.trans_lt (by tfast))
  · rw [m]; exact (Taper.collar _).restrict (.jet (subset_univ _) Subset.rfl)

omit [FinalInsertion.StationLaw] in
lemma tone (i) : Tab (Box.jet univ Taper.width) (mask i) 1 := by
  have loop := VorticityClearance.Layer.port (port i)
  refine .of_jet (loop.reg.after WindingPlacement.cue_regular) zero_le_one fun x _ =>
    (loop.jet _).comp (WindingPlacement.cue_jet ?_ x)
  intro v hv
  rw [norm_mul, GridOK.norm_kappa]
  exact (mul_le_mul_of_nonneg_left hv.2 (Real.exp_pos _).le).trans (by tfast)

omit [FinalInsertion.StationLaw] in
lemma priced (i) : Tab (Box.jet univ Taper.width) (fun x => trim i x * mask i x) 1 :=
  ((tab_shade (Taper.collar _) _).mul (tone i)).mono (one_mul _).le

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK] in
lemma locates (hx : x ∈ yard 7.1) (h : mask i x ≠ 0) :
    x ∈ lot i ∧ trim i x = 1 := by
  have hz : x ∈ (port i).patch 0.001 :=
    FinalInsertion.CollarLaw.chirp_arc _ (fun e => h (by rw [mask, e]; exact zero_pow (by decide)))
  have m := FinalInsertion.Station.on_patch hx hz
  exact ⟨FinalInsertion.Station.of_collar (m.trans_ne one_ne_zero), shade_ge (by rw [m]; norm_num)⟩

/-!
## Spatial fees on apertures

Between island charts and late labels. In both directions the
`Lift` condition gives for free a transfer both of spacetime profile
fees and of spatial fees (for pins). The full-panel-pose rate is
available on islands because they lie in active A lanes.
-/

section
wvariable Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
  Plots YardLaws VorticityClearance.Across Atlas.Premium WindingPlacement.ArcOK

omit [FinalInsertion.CollarLaw] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across]

omit [FinalInsertion.Collars] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
    [Plots] in
lemma here (hx : x ∈ lot i) : push x ∈ lit := push_lit (litOf hx)

omit [HarmonicTransfer.FarApart] [GridOK] [FinalInsertion.StationLaw] [Calendar] [Routes]
    [HarmonicTransfer.BufferedCylinder.Dates] [Plots] [YardLaws] [WindingPlacement.ArcOK] in
lemma masked (hx : x ∈ ward) (i) : mask i (push x) = mask i x := by
  unfold mask
  rw [push_near.axial _ (ward_field hx)]

def panelAxes : Axes := ⟨(cost 697)⁻¹, (cost 800.4)⁻¹⟩

omit [FinalInsertion.Collars] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma requestLift (i) :
    Lift KernelSynthesis.Source.spec (lot i) push (Panel.spec site) ward := by
  refine ⟨rfl, rfl, rfl, push_near.reg.mono (fun _ h => ward_field h.1),
    fun _ h => (here h).1, fun _ _ => Axes.zero (A := request) (by tfast) (by tfast),
    fun x hx =>
    ⟨panelAxes.cap, ?_, Axes.splits (fun v h g => Or.inl ⟨h, g⟩)
      (fun v h => Or.inr ⟨(here hx).2, h⟩)⟩⟩
  exact ((brightChart push_near (ward_field hx.1)).preserves le_rfl
    (Axes.seats_cap (by tfast) (by tfast)) (by tfast)).mono_set
      (Axes.mono (A := request) (by tfast) (by tfast))

abbrev printed := Drum.space later Loom.roads ∅ 0
abbrev played := final.pose final.late

def patchAxes : Axes := ⟨(KernelSynthesis.high 0.991)⁻¹, (cost 801.8)⁻¹⟩

omit [FinalInsertion.Collars] [FinalInsertion.StationLaw] [WindingPlacement.ArcOK] in
lemma playPull (hx : x ∈ ward) :
    PositiveOrderJetBound (played.thin x) pull x patchAxes.cap := by
  have u : played.thin x ⊆ thin ∪ ball Stage.budget :=
    fun _ hv => hv.elim Or.inl fun hz => Or.inr hz.2
  exact ((brightChart pull_near (ward_field hx)).preserves slack_one
    (Axes.seats_cap (by tfast) (by tfast)) (by tfast)).mono_set
      (u.trans (((Axes.seats_hor (by tfast) (by tfast)).union
        (Axes.seats_ball (by tfast) (by tfast))).sub le_rfl))

omit [FinalInsertion.Collars] [FinalInsertion.StationLaw] [WindingPlacement.ArcOK] in
lemma playLift : Lift played ward pull printed ward :=
  ⟨rfl, rfl, rfl, pull_near.reg.mono ward_field, pull_ward,
   fun _ _ => Or.inl ⟨rfl, norm_zero.trans_le (by tfast)⟩,
   fun _ hx => ⟨_, playPull hx,
     fun _ hv => ⟨_, hv, _, KernelSynthesis.steps_zero, (add_zero _).symm⟩⟩⟩

end

/-!
## The pressure film

Assemble per-lot local data in a global film. Multiply by a
second taper, sum over lots and move to pressure labels. On a
lot the local and global versions **interchange** at the level
of stress: for each branch and through the season, where either
actor is nonzero the two sets of profiles agree. Thus marked
stresses as well as unmarked kernels pass through the recharting.
The branch marks, being axial only, need no change.
-/

open Taper (taper)
wvariable HarmonicTransfer.BufferedCylinder.Hall Encore Atlas.Charts
variable {α σ : Type}

def mix {E : Type} [AddCommMonoid E] [SMul 𝓡 E] (x : AsymptoticVector3) (f : Station → E) :=
  ∑ i, taper (port i) x • f i

variable (P : Poster α σ)

def film : Film α σ where
  actor j q := mix (pull q.2) fun i => (P.booth i).actor j (q.1, pull q.2)
  sensor j q := mix (pull q.2) fun i => (P.booth i).sensor j (q.1, pull q.2)
  pin j k y := mix (pull y) fun i => (P.booth i).pin j k (pull y)
  mark j y := P.mark j (y 2)

abbrev Away (y : AsymptoticVector3) := ¬∃ i, pull y ∈ lot i

section

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [GridOK]

section
variable {E : Type} [AddCommMonoid E] [Module 𝓡 E]

omit [Atlas.Charts] in
lemma onMix (hx : x ∈ lot i) (f : Station → E) :
    mix x f = taper (port i) x • f i :=
  Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ h => by
    rw [Taper.off (fun hj => h (FinalInsertion.Station.port_unique hj hx)), zero_smul]

lemma awayMix (h : Away y) (f : Station → E) : mix (pull y) f = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [Taper.off (fun hi => h ⟨i, hi⟩), zero_smul]
end

section

lemma live (hx : pull y ∈ lot i) (j t) :
    (film P).actor j (t, y) = taper (port i) (pull y) • (P.booth i).actor j (t, pull y) :=
  onMix hx fun a => (P.booth a).actor j (t, pull y)

lemma read (hx : pull y ∈ lot i) (j t) :
    (film P).sensor j (t, y) = taper (port i) (pull y) • (P.booth i).sensor j (t, pull y) :=
  onMix hx fun a => (P.booth a).sensor j (t, pull y)

lemma write (hx : pull y ∈ lot i) (j k) :
    (film P).pin j k y = taper (port i) (pull y) • (P.booth i).pin j k (pull y) :=
  onMix hx fun a => (P.booth a).pin j k (pull y)

lemma away (h : Away y) (j t) : (film P).actor j (t, y) = 0 :=
  awayMix h fun a => (P.booth a).actor j (t, pull y)

end

end

variable [Index α] [Index σ] {j : α}

structure Ready : Prop where
  marked : P.Marked
  booth (i : Station) : (P.booth i).OK season entry onset i

variable {P}

namespace Ready

omit [HarmonicTransfer.FarApart] [GridOK] in
lemma support (h : Ready P) (ht : t ∈ season) (ha : (film P).actor j (t, y) ≠ 0) :
    ∃ i, pull y ∈ lot i ∧ pull y ∈ yard 7.2 ∧ (P.booth i).actor j (t, pull y) ≠ 0 := by
  obtain ⟨i, hx⟩ := not_not.mp (mt (fun g => away P g j t) ha)
  have ne := right_ne_zero_of_smul (live P hx j t ▸ ha)
  have c := (h.booth i).holds j _ ht _ hx ne
  exact ⟨i, hx, (FinalInsertion.CollarLaw.support _ (lt_of_lt_of_le (by norm_num) c).ne').1, ne⟩

omit [HarmonicTransfer.FarApart] [GridOK] in
lemma interchange (h : Ready P) (ht : t ∈ season) (hx : pull y ∈ lot i) (j : α)
    (G : AsymptoticMatrix3 → (𝓡 → AsymptoticMatrix3) → (σ → 𝓡) → AsymptoticMatrix3)
    (z : ∀ s r, G 0 s r = 0) :
    G ((film P).actor j (t, y))
      (fun s => (film P).sensor j (s, y)) (fun k => (film P).pin j k y) =
    G ((P.booth i).actor j (t, pull y))
      (fun s => (P.booth i).sensor j (s, pull y)) (fun k => (P.booth i).pin j k (pull y)) := by
  rw [live P hx]
  by_cases e : (P.booth i).actor j (t, pull y) = 0
  · rw [e, smul_zero, z, z]
  simp_rw [read P hx, write P hx, Taper.keep ((h.booth i).holds j _ ht _ hx e), one_smul]

omit [GridOK] in
lemma early (h : Ready P) (ht : t ∈ full) : ‖(film P).sensor j (t, y)‖ ≤ cost 812.5 := by
  by_cases hx : ∃ i, pull y ∈ lot i
  · obtain ⟨i, hx⟩ := hx
    rw [read P hx, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((Taper.tab _).jet_norm trivial)).trans
      ((h.booth i).early j _ ht _ hx)
  have z : (film P).sensor j (t, y) = 0 :=
    awayMix hx fun i => (P.booth i).sensor j (t, pull y)
  rw [z, norm_zero]
  exact (Real.exp_pos _).le

wvariable Calendar Routes HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
  Plots YardLaws VorticityClearance.Across Atlas.Premium WindingPlacement.ArcOK

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂]
    [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] in
lemma holds (h : Ready P) (ht : t ∈ season) (hy : y ∈ ward) (ha : (film P).actor j (t, y) ≠ 0) :
    y ∈ site.W ∩ activeA :=
  let ⟨_, hx, b, _⟩ := h.support ht ha
  inverse.right (ward_field hy) ▸
    ⟨Plots.border_range.inside (yard_mono (by norm_num) (push_yard (by norm_num) b)),
      (here hx).2⟩

omit [HarmonicTransfer.FarApart] [Depth₁] [WindingPlacement.Interlude] [Depth₂] [Plots]
    [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
    [ReferenceMotion.Plate] [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma order (h : Ready P) (ht : t ∈ full) (ha : (film P).actor j (t, y) ≠ 0) :
    tailI < t ∧ ∀ s ∈ full, (film P).sensor j (s, y) ≠ 0 → s < t :=
  let ⟨i, hx, _, e⟩ := h.support (full_season ht) ha
  ((h.booth i).order j _ ht _ hx e).imp_right fun g _ hs ne =>
    g _ hs (right_ne_zero_of_smul (read P hx j _ ▸ ne))

/-! ### Pricing the print -/

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [Encore]
    [Cadence.Act] [GridOK] [LaunchLabels.Address] [HarmonicTransfer.Material.Farm]
    [FinalInsertion.Collars] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw]
    [Atlas.Charts] [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁]
    [WindingPlacement.Interlude] [Depth₂] [Plots] [YardLaws]
    [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [VorticityClearance.Across] [ReferenceMotion.Plate]
    [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma budget : cost 802 ≤ Stage.budget := by tfast

omit [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Across] [WindingPlacement.ArcOK] in
lemma fullFee (f : Station → α → FieldOn AsymptoticMatrix3)
    (h : ∀ i, Bill (cut season onset i) (f i) (cost 802)) :
    Bill (played.box final.b)
      (fun j q => mix (pull q.2) (fun i => f i j (q.1, pull q.2))) Stage.budget :=
  (playLift.full (pooled fun i => Taper.full printedSub season_board.openU (h i))).mono budget

omit [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Across] [WindingPlacement.ArcOK] in
lemma pin (h : Ready P) :
    Bill (played.spatial ward) (Function.uncurry (film P).pin) Stage.budget :=
  (playLift.spatial (pooled fun i => Taper.spatial printedSub (h.booth i).pin)).mono budget

omit p [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
    [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [Cadence.Act] [GridOK]
    [LaunchLabels.Address] [HarmonicTransfer.Material.Farm] [FinalInsertion.Collars]
    [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Atlas.Charts] [Calendar] [Routes]
    [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
    [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
    [ReferenceMotion.Plate] [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma slope {f : 𝓡 → 𝓡} (h : Analysis.AsymptoticField.Regular f) (v x : AsymptoticVector3) :
    dirDerivWithin univ v (fun y => f (y 2)) x = dirDerivWithin univ 1 f (x 2) * v 2 := by
  let z : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  have e := (h.cdr uniqueDiffOn_univ (mem_univ (z x))).cds_comp_clm z [v]
  exact e.trans ((dirDerivWithin_as_smul_deriv ..).trans
    (by rw [deriv_as_dirDerivWithin]; exact mul_comm ..))

omit [GridOK] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Calendar] [Routes]
    [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
    [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
    [ReferenceMotion.Plate] [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma mark (h : Ready P) : Bill (Box.jet ward thin) (film P).mark Stage.budget := by
  let z : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  refine (h.marked.bill.jet_comp_linear z (mapsTo_univ ..) ?_).mono budget
  exact fun v hv => show ‖v 2‖ ≤ _ from (congrArg norm hv.1).trans_le (by tfast)

omit [GridOK] [FinalInsertion.CollarLaw] [FinalInsertion.StationLaw] [Calendar] [Routes]
    [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
    [Plots] [YardLaws] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Cleared] [VorticityClearance.Rough] [VorticityClearance.Across]
    [ReferenceMotion.Plate] [Atlas.Premium] [WindingPlacement.ArcOK] in
lemma wisp (h : Ready P) (j) : Wisp ward ((film P).mark j - 1) (cost 803.8)⁻¹ := by
  obtain ⟨f, r, b, e⟩ := h.marked.primitive j
  refine ⟨(h.mark.tab j).reg.sub (.const _), by tfast,
    (fun x => f (x 2)), r.comp (by fun_prop) (mapsTo_univ ..), fun _ _ => b _, fun _ _ v => ?_⟩
  rw [Ready.slope r, e]
  rfl

omit [Depth₁] [Depth₂] in
lemma ok (h : Ready P)
    (kill : ∀ M, Film.Test play M → ∀ y ∈ ward, ∀ t ∈ PressureLaw.span,
      (total fun j => intervalIntegral onset tailI
        (fun s => contract ((film P).sensor j (s, y)) (M s))
        • (film P).actor j (t, y)) = 0) :
    (film P).OK final where
  size := h.marked.size.trans budget
  sensor := fullFee _ (fun i => (h.booth i).sensor)
  actor := fullFee _ (fun i => (h.booth i).actor)
  pin := h.pin
  early _ _ hq := h.early hq.1
  holds _ _ ht _ hy := h.holds ht hy
  vacuum _ _ hq e _ hs := latch (season_pad ⟨full_season hs, hq.2⟩)
    (h.holds (full_season hq.1) hq.2 e).2
  order _ _ hq := h.order hq.1
  mark := h.mark
  apart _ _ _ _ := h.marked.apart _ _ _
  wisp := h.wisp
  kill := kill

/-! ### Marked law -/

def term (P : Poster α σ) (L : σ → 𝓡) (M : FieldOn AsymptoticMatrix3)
    (t : 𝓡) (y : AsymptoticVector3) (j : α) :=
  ((film P).mark j y *
    ((film P).read final (final.pull M) j y + (film P).input L j y)) • (film P).actor j (t, y)

variable {L : σ → 𝓡} {M S : FieldOn AsymptoticMatrix3}

omit [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base]
    [VorticityClearance.Across] [WindingPlacement.ArcOK]

omit [HarmonicTransfer.FarApart] [GridOK] [FinalInsertion.CollarLaw]
    [FinalInsertion.StationLaw] [Index α] [Index σ] [Calendar] [Routes]
    [HarmonicTransfer.BufferedCylinder.Dates] [Plots] [YardLaws] in
lemma mark_eq (hy : y ∈ ward) (j : α) : (film P).mark j y = P.mark j (pull y 2) :=
  congrArg (P.mark j) (pull_near.axial _ (ward_field hy)).symm

omit [YardLaws] in
lemma wave (h : Ready P) (hy : y ∈ ward) (hx : pull y ∈ lot i) (ht : t ∈ full) (j : α) :
    term P L M t y j =
      (P.booth i).wave entry finish L j (pull y) (P.mark j (pull y 2)) M t := by
  rw [term, mark_eq hy]
  exact h.interchange (full_season ht) hx j
    (fun a s r => (P.mark j (pull y 2) *
      (intervalIntegral entry finish (fun u => contract (s u) (M (u, pull y))) +
        total fun k => r k * L k)) • a)
    (fun _ _ => smul_zero _)

lemma law (h : Ready P) (native : P.law entry L M S) : (film P).law final L M S := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  change S (t, pull y) = total (term P L M t y)
  have mute (j) (z : P.mark j (pull y 2) = 0) : term P L M t y j = 0 := by
    rw [term, mark_eq hy, z, zero_mul, zero_smul]
  by_cases b : ∃ i j, pull y ∈ lot i ∧ P.mark j (pull y 2) ≠ 0
  · obtain ⟨i, j, hx, ne⟩ := b
    rw [total_single j, h.wave hy hx ht, native.1 _ _ hx _ ht _ ne]
    exact fun k e => mute k (not_ne_iff.mp fun k' => e (h.marked.apart _ _ _ k' ne))
  have left := not_ne_iff.mp (mt (native.2 _ (pull_ward hy) _ ht) b)
  have right : term P L M t y = fun _ => 0 := by
    funext j
    by_cases z : P.mark j (pull y 2) = 0
    · exact mute j z
    have out : Away y := fun ⟨i, hx⟩ => b ⟨i, j, hx, z⟩
    rw [term, away P out, smul_zero]
  rw [left, right, total_zero]

end Ready

end Booking

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
