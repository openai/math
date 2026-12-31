module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Commission
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriDisk
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Closing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes

/-!
# The long and short films: common suffix, sharper widths

Full play needs estimates through the long reel; for prices on
the hearing suffix use the short reel via the suffix agreement.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise
open Filter Topology
open scoped Estimates FastMatrix

/-!
## Analytic continuation through a chain of flashes

The chord estimates will keep the wave normal length and two terminal
shape coordinates at fixed norm along a unit plot.
Thus projector division, Gram coordinates and axial length
remain analytic there (on the open disc). This suffices for spatial
plots of the hypothetical script and of stress passage, since all
the time primitives can then be taken discwise.
-/

section
open Matrix
variable [Scale]

private lemma outer {u v : 𝓡 → AsymptoticVector3} (hu : Disc u) (hv : Disc v) :
    Disc fun z => vecMulVec (u z) (v z) :=
  .of_entry fun i j => (hu.apply i).mul (hv.apply j)

/-- Across one analytic disc, the data to continue propagation and passage. -/
structure ArcFlash (s : 𝓡 → Stroke) (T : Set 𝓡) : Prop where
  good : ∀ z, ‖z‖ < 1 → (s z).Good T
  F {t} : t ∈ T → Disc fun z => (s z).F t
  k : Disc fun z => (s z).k
  n {t} : t ∈ T → Disc fun z => (s z).n t
  K {t} : t ∈ T → Disc fun z => (s z).K t
  L {t} : t ∈ T → Disc fun z => (s z).L t

namespace ArcFlash
variable {T : Set 𝓡} {s : 𝓡 → Stroke} (h : ArcFlash s T) {a t : 𝓡}

lemma of_flash {F : 𝓡 → Sharp.Path} {k g : 𝓡 → AsymptoticVector3}
    (G : ∀ z, ‖z‖ < 1 → (Stroke.flash (F z) (k z) (g z)).Good T)
    (hF : ∀ t ∈ T, Disc fun z => F z t) (hk : Disc k) (hg : Disc g)
    (level : ∀ z, ‖z‖ < 1 → ∀ t ∈ T, ‖(F z t)⁻¹ᵀ *ᵥ k z‖ ≤ ‖(F 0 t)⁻¹ᵀ *ᵥ k 0‖) :
    ArcFlash (fun z => Stroke.flash (F z) (k z) (g z)) T := by
  let f z := Stroke.flash (F z) (k z) (g z)
  have inv (t) (ht : t ∈ T) : Disc fun z => (F z t)⁻¹ :=
    (hF t ht).matInv_of_norm_le fun z hz => by
      have d (w) (hw : ‖w‖ < 1) : (F w t).det = 1 := (G w hw).det t ht
      rw [d z hz, d 0 (by simp)]
  have K (t) (ht : t ∈ T) : Disc fun z => (f z).K t :=
    (inv t ht).transpose.mulVec hk
  have L (t) (ht : t ∈ T) : Disc fun z => (f z).L t := by
    have k := K t ht
    have A := inv t ht
    have d := (k.dot k).inv_of_norm_le fun z hz => by
      rw [norm_dotProduct_self, norm_dotProduct_self]
      exact pow_le_pow_left₀ (norm_nonneg _) (level z hz t ht) _
    exact (A.matMul ((Disc.const _).sub (d.smul (outer k k)))).matMul A.transpose
  exact ⟨G, hF _, hk, fun ht => (L _ ht).mulVec hg, K _, L _⟩

include h

lemma child (ha : a ∈ T) (ht : t ∈ T) : Disc fun z => (s z).child a t := by
  have sub := (h.good 0 (by simp)).ord.uIcc_subset ha ht
  have l : Disc fun z => (s z).l a t :=
    Disc.ci (fun _ hu => h.n (sub hu)) fun z hz => (h.good z hz).nreg.ni.mono sub
  exact (h.F ht).matMul ((Disc.const _).add (outer l h.k))

/-- Analytic stroke passage, also after restricting to a suffix.
Only need the incoming stress between the evaluation time and
the endpoint of the primitive. -/
lemma pass {S : 𝓡 → Sharp.Path} (ha : a ∈ T) (ht : t ∈ T)
    (ni : ∀ z, ‖z‖ < 1 → NearlyInternalOn (S z) (uIcc a t))
    (disc : ∀ u ∈ uIcc a t, Disc fun z => S z u) :
    Disc fun z => (s z).pass a (S z) t := by
  have sub := (h.good 0 (by simp)).ord.uIcc_subset ha ht
  have feed : Disc fun z => (s z).feed a (S z) t := by
    apply Disc.ci
    · exact fun u hu =>
        (h.F (sub hu)).transpose.mulVec ((disc u hu).mulVec (h.K (sub hu)))
    · intro z hz
      have g := h.good z hz
      exact (g.reg.ni.mono sub).transpose.mulVec ((ni z hz).mulVec (g.K_reg.ni.mono sub))
  have f := (h.F ht).mulVec ((h.L ht).mulVec feed)
  have n := (h.F ht).mulVec (h.n ht)
  exact (disc _ right_mem_uIcc).add ((outer n f).add (outer f n))

end ArcFlash

variable [Params]

/-- Analytic disc in entrance frames and the first 14 KH shots,
with the normal lengths there controlled. -/
structure Fan (e : AsymptoticVector2) (a : 𝓡) (T : Set 𝓡)
    (F : 𝓡 → Sharp.Path) (q : 𝓡 → Address) : Prop where
  mem : a ∈ T
  frames : ∀ t ∈ T, Disc fun z => F z t
  shots : Disc fun z => (q z).1
  good : ∀ z, ‖z‖ < 1 → ∀ i, ((q z).stroke e a (F z) i).Good T
  level (i : Fin 14) : ∀ z, ‖z‖ < 1 → ∀ t ∈ T,
    ‖((q z).stroke e a (F z) i.castSucc).K t‖ ≤
      ‖((q 0).stroke e a (F 0) i.castSucc).K t‖

namespace Fan
variable {e : AsymptoticVector2} {a : 𝓡} {T : Set 𝓡} {F : 𝓡 → Sharp.Path} {q : 𝓡 → Address}
variable (h : Fan e a T F q)
include h

private lemma step (i : Fin 14)
    (d : ∀ t ∈ T, Disc fun z => (q z).film e a (F z) i.castSucc.castSucc t) :
    ArcFlash (fun z => (q z).stroke e a (F z) i.castSucc) T := by
  refine ArcFlash.of_flash (fun z hz => h.good z hz _) d ?_ ?_ (h.level i)
  · simp only [Address.k_cast]
    apply Disc.pi
    intro k
    fin_cases k
    · exact Disc.const (e 0)
    · exact Disc.const (e 1)
    · exact (h.shots.apply i).fst
  · simp only [Address.g_cast]
    exact (h.shots.apply i).snd.neg.smul (.const _)

lemma film (i : Sharp.I) : ∀ t ∈ T, Disc fun z => (q z).film e a (F z) i.castSucc t := by
  induction i using Fin.induction with
  | zero =>
    simpa only [Fin.castSucc_zero, Address.film_zero] using h.frames
  | succ i ih =>
    simp only [← Fin.succ_castSucc, Address.film_succ]
    exact fun _ ht => (h.step i ih).child h.mem ht

lemma arc (i : Fin 14) : ArcFlash (fun z => (q z).stroke e a (F z) i.castSucc) T :=
  h.step i (h.film i.castSucc)

lemma focus (mount : (GramTriple.mount e α₂).Valid)
    (level : ∀ z, ‖z‖ < 1 → ∀ t ∈ T,
      let s w := (q w).focus e a (F w) t
      ‖(s z).D‖ = ‖(s 0).D‖ ∧ ‖(s z).Q‖ = ‖(s 0).Q‖)
    {t} (ht : t ∈ T) : Disc fun z => (q z).focus e a (F z) t := by
  let r z u := (GramTriple.mount e α₂).push ((q z).film e a (F z) 14 u)
  have v z hz u (hu : u ∈ T) : (r z u).Valid := mount.push ((h.good z hz 14).det u hu)
  have shape u (hu : u ∈ T) : Disc fun z => (r z u).shape := by
    refine GramTriple.disc_shape ?_ (v 0 (by simp) u hu) (fun z hz => (level z hz u hu).1)
      fun z hz => (level z hz u hu).2
    have d := h.film 14 u hu
    exact GramTriple.disc_push (.const _) d
  have sub := (h.good 0 (by simp) 14).ord.uIcc_subset h.mem ht
  have ni z (hz : ‖z‖ < 1) : NearlyInternalOn (fun u => (r z u).shape) T := by
    have d := (h.good z hz 14).reg
    have reg : RegularOn (r z) T :=
      GramTriple.reg_push (.const _) d
    exact (GramTriple.reg_shape.comp reg (fun u hu => v z hz u hu)).ni
  exact (shape t ht).prodMk (Disc.ci (fun u hu => (shape u (sub hu)).fst.fst)
    fun z hz => (ni z hz).fst.fst.mono sub)

end Fan
end

/-!
## Regularity through the hypothetical chain

Use one playback on the long path to maintain storage even when
the apertures are inactive. The short path is for sharper prices.
Only through-stage joint regularity is needed here; disc bounds
are separate.
-/

-- Fixed play settings are grouped even when only partially used.
variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [FinalInsertion.InsertionBounds]

namespace Foundation
open FinalInsertion NonlinearStack

variable [Room] [Opened] [Location] [StationLaw]

private abbrev plant (p : Event) : SymbolAlgebra.Pt (Fin 19) := (p.1, p.2, 0)

omit [FinalInsertion.InsertionBounds] [Opened] [StationLaw] in
private lemma stage_eq : Room.world.U = stage :=
  Location.U

omit [FinalInsertion.InsertionBounds] [Opened] in
private lemma planted {i} {p} (hp : p ∈ hall i) : plant p ∈ Room.world.S :=
  Room.world.mem_S.mpr ⟨stage_eq.symm.subset hp.1,
    Location.W.symm.subset (Station.red hp.2)⟩

omit [StationLaw] in
lemma open_stage : IsOpen stage :=
  stage_eq ▸ Opened.ok.open_U

private lemma reg (i) : RegularOn (fun p => rootPath p.2 p.1) (hall i) :=
  have r : RegularOn plant (hall i) := RegularOn.id.fst.prod (RegularOn.id.snd.prod (.const _))
  ((Opened.ok.reg_mat root.1).comp r fun _ hp => planted hp).congr fun _ hp =>
    (Opened.root_eq _ (planted hp)).symm

/-- Uniform (not necessarily cheap) spatial discs on the long path. -/
lemma disc (i) : ∀ᶠ v in 𝓝 (0 : AsymptoticVector3), ∀ x,
    (∀ z : 𝓡, ‖z‖ < 1 → x + z • v ∈ U i) → ∀ t ∈ stage,
      Disc fun z => rootPath (x + z • v) t := by
  have g := Opened.ok
  have r : Tendsto (fun v => Room.world.aim (plant (0, v))) (𝓝 0) (𝓝 0) :=
    (Room.world.aim.continuous.comp
      (show Continuous (fun v => plant (0, v)) by unfold plant; fun_prop)).tendsto'
      _ _ (map_zero Room.world.aim)
  filter_upwards [r.eventually Room.world.box.dirs_nhds] with v hv
  intro x stays t ht
  have add (z : 𝓡) : plant (t, x + z • v) = plant (t, x) + z • plant (0, v) := by simp [plant]
  have row z hz := planted (p := (t, x + z • v)) (i := i) ⟨ht, stays z hz⟩
  refine (BDisc.of_cjet_line (x := plant (t, x)) g.open_S (g.reg_mat root.1)
    (fun _ => g.jet_mat root.1)
    ((g.aim_mem _).mp hv) (fun z hz => add z ▸ row z hz)).disc.congr fun z hz => ?_
  rw [← add]
  exact Opened.root_eq _ (row z hz)

end Foundation

/-! ## Long-path film -/

variable [WindingPlacement.Interlude] [Screen]
variable [Switch] [Kit] [Releases]

/-- Store for one item at each frame. -/
abbrev Archive {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    (i : Port) (f : CueNo → AsymptoticVector3 → 𝓡 → Y) :=
  Store (hall i) (fun j p => f j p.2 p.1)

omit [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude] [Screen] [Releases] in
lemma Archive.static {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {i}
    {f : CueNo → AsymptoticVector3 → Y} (h : Store (U i) f) :
    Archive i (fun j x _ => f j x) :=
  h.comp (.const RegularOn.id.snd) fun _ _ p => p.2

abbrev Slot := Fin 14

variable [Lights]

section

omit [Switch] [Kit] [Releases]

lemma ready (i) : (scene i).Ready := Lights.ready _
lemma mount (i a) : (GramTriple.mount (e i) a).Valid := mount_valid (ready i).unit a
lemma onset_mem : onset ∈ stage := (ready 0).ok.mem
lemma stage_ord : stage.OrdConnected := (ready 0).ok.ord

end

namespace Long

abbrev clip (i : Port) (j : CueNo) (x : AsymptoticVector3) : I → Stroke := flashAt i x (run i j x)

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen] [Lights] in
lemma zero (i j x) : (clip i j x 0).F = rootPath x := Address.film_zero ..

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen] [Lights] in
lemma more (i j x) (k : Slot) :
    (clip i j x k.succ).F = (clip i j x k.castSucc).child onset :=
  Address.film_succ (run i j x) (e i) onset (rootPath x) k.castSucc

variable [Commissioned]

omit [Lights] in
lemma ordinary {i x} (j) (hx : x ∈ U i) : (run i j x).Ordinary :=
  Commissioned.ordinary i j x hx

variable [HarmonicTransfer.FarApart] [FinalInsertion.Haul.Shipper] [FinalInsertion.StationLaw]

lemma trace {i x} (j) (hx : x ∈ U i) : TraceOK i x (run i j x) :=
  trace_ok i x hx _ (ordinary j hx)

lemma good {i x} (j) (hx : x ∈ U i) (k) : (clip i j x k).Good stage :=
  (trace j hx).stroke k

variable [FinalInsertion.Room] [FinalInsertion.Opened] [FinalInsertion.Location]
open Index

omit [Commissioned] [FarApart] [FinalInsertion.Haul.Shipper] [Releases] in
private lemma prim {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {i} {f : CueNo → AsymptoticVector3 → 𝓡 → Y} {a} (ha : a ∈ stage) (h : Archive i f) :
    Archive i (fun j x t => intervalIntegral a t (f j x)) := by
  have hs := Foundation.open_stage
  have o := Index.isOpen_tube (ι := CueNo) |>.prod
    (hs.prod (FinalInsertion.StationLaw.openU (station i)).isOpen)
  exact RegularOn.ci
    (h.joint.comp (RegularOn.id.fst.fst.prod (RegularOn.id.snd.prod RegularOn.id.fst.snd.snd))
      fun _ p => ⟨p.1.1, stage_ord.uIcc_subset ha p.1.2.1 p.2, p.1.2.2⟩)
    (.const _) (.fst (.snd .id)) (.of_isOpen o) o.uniqueDiffOn

variable (i : Port)

section

omit [Lights] [FarApart] [FinalInsertion.Haul.Shipper] [FinalInsertion.StationLaw] [FinalInsertion.Room] [FinalInsertion.Opened] [FinalInsertion.Location]

private lemma shot : Archive i (fun j x _ => (run i j x).1) :=
  by simpa only [run] using (Archive.static (i := i) (Commissioned.store i))

private lemma k_store (k : Slot) : Archive i (fun j x _ => (clip i j x k.castSucc).k) := by
  change Archive i (fun j x _ => (run i j x).k (e i) k.castSucc)
  simp only [Address.k_cast]
  apply RegularOn.pi
  intro n
  fin_cases n
  · exact RegularOn.const (e i 0)
  · exact RegularOn.const (e i 1)
  · exact ((shot i).joint.apply k).fst

private lemma drive (k : Slot) : Archive i (fun j x _ => (run i j x).g k.castSucc) := by
  simp only [Address.g_cast]
  exact ((shot i).joint.apply k).snd.neg.smul (.const _)

end

omit [FinalInsertion.Room] [FinalInsertion.Opened] [FinalInsertion.Location] in
private lemma data (k : Slot)
    (h : Archive i (fun j x => (clip i j x k.castSucc).F)) :
    Archive i (fun j x => (clip i j x k.castSucc).K) ∧
    Archive i (fun j x => (clip i j x k.castSucc).L) ∧
    Archive i (fun j x => (clip i j x k.castSucc).n) := by
  let s j x := clip i j x k.castSucc
  have d := h.joint.matInv fun _ p => ne_zero_of_eq_one ((good _ p.2.2 _).det _ p.2.1)
  have K : Archive i (fun j x => (s j x).K) :=
    d.transpose.mulVec (k_store i k).joint
  have nz j x (hx : x ∈ U i) t (ht : t ∈ stage) : (s j x).K t ≠ 0 :=
    co_nonzero ((good j hx k.castSucc).det t ht) ((trace j hx).normal k.castSucc)
  have b := (K.joint.dot K.joint).inv fun _ p =>
    (asymptoticVector_dot_self_pos (nz _ _ p.2.2 _ p.2.1)).ne'
  have L : Archive i (fun j x => (s j x).L) :=
    (d.matMul ((RegularOn.const _).sub (b.smul (K.joint.vecMulVec K.joint)))).matMul d.transpose
  exact ⟨K, L, L.joint.mulVec (drive i k).joint⟩

lemma film (k) : Archive i (fun j x => (clip i j x k).F) := by
  induction k using Fin.induction with
  | zero =>
    simp only [zero]
    exact (Foundation.reg i).comp RegularOn.id.snd fun _ p => p.2
  | succ k h =>
    simp only [more]
    have l := prim onset_mem (data i k h).2.2
    exact h.joint.matMul ((RegularOn.const _).add (l.joint.vecMulVec (k_store i k).joint))

lemma tri : Archive i (tipTri i) :=
  let d := (film i 14).joint
  ((d.mulVec (.const _)).prod (d.mulVec (.const _))).prod (d.mulVec (.const _))

lemma store_tip : Archive i (tip i) := by
  have g : Archive i (fun j x t => (tipTri i j x t).shape) :=
    GramTriple.reg_shape.comp (tri i).joint fun _ p =>
      (mount i α₂).push ((good _ p.2.2 14).det _ p.2.1)
  let q j x t := (tipTri i j x t).shape.Q
  exact g.joint.prod (prim (f := q) onset_mem g.joint.fst.fst).joint

lemma pass {a} (k : Slot) {S : CueNo → AsymptoticVector3 → Sharp.Path}
    (ha : a ∈ stage) (h : Archive i S) :
    Archive i (fun j x => (clip i j x k.castSucc).pass a (S j x)) := by
  have F := film i k.castSucc
  obtain ⟨K, L, n⟩ := data i k F
  have column : Archive i (fun j x => (clip i j x k.castSucc).column (S j x)) :=
    F.joint.transpose.mulVec (h.joint.mulVec K.joint)
  have f := F.joint.mulVec (L.joint.mulVec (prim ha column).joint)
  have v := F.joint.mulVec n.joint
  exact h.joint.add ((v.vecMulVec f).add (f.vecMulVec v))

end Long

/-!
## Short playback and the late agreement

Synchronize both reels on the suffix from gate B. The short
reel gives the billed spatial widths. Chord control on the
short film will let us continue the long film tensor there.
-/

variable [HarmonicTransfer.FarApart] [GridOK] [BufferedCylinder.Dates]

omit [Material.Farm] [LaunchLabels.Address] [FinalInsertion.InsertionBounds]
  [WindingPlacement.Interlude] [Screen] [Switch] [Kit] [Releases] [Lights] [FarApart] in
lemma gate_lt : afterAt < finish :=
  gateB_reset.trans (hand_lt_finish (by simp))

omit [Switch] [Kit] [Releases] [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma hear_play : hearing ⊆ playing :=
  Icc_subset_Icc_left Lights.turn

omit [Switch] [Kit] [Releases] [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma hear_late : hearing ⊆ late :=
  fun _ ht => ⟨Lights.watch (hear_play ht), ht.1⟩

omit [Material.Farm] [LaunchLabels.Address] [FinalInsertion.InsertionBounds]
  [WindingPlacement.Interlude] [Screen] [Switch] [Kit] [Releases] [Lights] [FarApart] in
lemma hear_after : afterAt ∈ hearing := left_mem_Icc.mpr gate_lt.le
omit [Material.Farm] [LaunchLabels.Address] [FinalInsertion.InsertionBounds]
  [WindingPlacement.Interlude] [Screen] [Switch] [Kit] [Releases] [Lights] [FarApart] in
lemma hear_finish : finish ∈ hearing := right_mem_Icc.mpr gate_lt.le

omit [Switch] [Kit] [Releases] [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma hear_shared (i) : hearing ⊆ (scene i).c.S :=
  hear_late.trans (ready i).late

namespace Short

abbrev launch := t2.start t2.m
abbrev screenTime := LaunchDepth.Track.screen t2 t2.m

omit [FarApart] [GridOK] [BufferedCylinder.Dates] [Switch] [Kit] [Releases] in
lemma starts : launch ∈ screenTime := (ready 0).ok.mem'
omit [Switch] [Kit] [Releases] [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma suffix_play : hearing ⊆ screenTime :=
  (hear_shared 0).trans (ready 0).ok.sub'

abbrev clip (i j x) := (run i j x).stroke (e i) launch ((scene i).N x)
abbrev pose (i j x) := (scene i).shortState x (run i j x)

omit [Lights] [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma zero (i j x) : (clip i j x 0).F = (scene i).N x := Address.film_zero ..

omit [Lights] [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma more (i j x) (k : Slot) :
    (clip i j x k.succ).F = (clip i j x k.castSucc).child launch :=
  Address.film_succ (run i j x) (e i) launch ((scene i).N x) k.castSucc

variable {i : Port} {x : AsymptoticVector3}

omit [FarApart] [GridOK] [BufferedCylinder.Dates] in
lemma good (j) (hx : x ∈ U i) (k) : (clip i j x k).Good screenTime :=
  ((ready i).short_ok hx).stroke _ _ _

variable [Commissioned]

section

omit [GridOK] [BufferedCylinder.Dates]

lemma sync (j) (hx : x ∈ U i) : (scene i).Match x (run i j x) :=
  (ready i).matched hx (Long.ordinary j hx)

lemma sync_F (j) (hx : x ∈ U i) (k) :
    EqOn (Long.clip i j x k).F (clip i j x k).F hearing :=
  ((sync j hx).film k.castSucc).mono (hear_shared i)

lemma sync_tip (j) (hx : x ∈ U i) :
    EqOn (tip i j x) (pose i j x) hearing :=
  (sync j hx).shape.mono (hear_shared i)

lemma cost (j) (hx : x ∈ U i) (k) (t) (ht : t ∈ screenTime) :
    ‖(clip i j x k).F t‖ ≤ cap 800.01 :=
  (ready i).short_cost hx (Long.ordinary j hx) k.castSucc ht

end

end Short

/-! ## Billed plots -/

variable [Commissioned]
variable [Audience] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice]

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude] [Screen]
  [Switch] [Kit] [Releases] [Lights] [GridOK] [BufferedCylinder.Dates] [Commissioned]
  [Audience] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] in
lemma roads_show : roads ⊆ showWidth :=
  steps_subset (by tfast) (by tfast)

omit [Hall] [Encore] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude]
  [Screen] [Switch] [Kit] [Releases] [Lights] [GridOK] [BufferedCylinder.Dates]
  [Commissioned] [Audience] [FinalInsertion.Collars] [Notice] in
lemma roads_stay {i} {x v} (hx : x ∈ U i) (hv : v ∈ roads)
    {z : 𝓡} (hz : ‖z‖ ≤ 1) : x + z • v ∈ U i :=
  showStay hx (roads_show (steps_smul hz hv))

namespace Plot

/-! Along one spatial test (through all hearing times). -/

structure Line where
  i : Port
  j : CueNo
  x : AsymptoticVector3
  mem : x ∈ U i
  v : AsymptoticVector3
  width : v ∈ roads

variable (l : Line)

abbrev y (z : 𝓡) := l.x + z • l.v
abbrev q z := run l.i l.j (y l z)
abbrev clip z := Short.clip l.i l.j (y l z)

omit [Hall] [Encore] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude] [Screen]
  [Releases] [Lights] [FarApart] [GridOK] [BufferedCylinder.Dates] [Commissioned]
  [Audience] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] in
lemma center : y l 0 = l.x := by simp [y]

variable {z : 𝓡}

omit [Hall] [Encore] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude] [Screen] [Releases] [Lights]
  [GridOK] [BufferedCylinder.Dates] [Commissioned] [Audience] [FinalInsertion.Collars] [Notice] in
lemma stays (hz : ‖z‖ ≤ 1) : y l z ∈ U l.i :=
  roads_stay l.mem l.width hz

omit [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Collars] [Notice] in
lemma chord (hz : ‖z‖ ≤ 1) : (scene l.i).Chord (y l 0) (q l 0) (y l z) (q l z) := by
  have hx := stays l (show ‖(0 : 𝓡)‖ ≤ 1 by simp)
  have hy := stays l hz
  have diff : y l z - y l 0 ∈ roads := by
    simpa [y] using steps_smul hz l.width
  have g := Commissioned.good l.i l.j
  exact Arena.Full.chord (ready l.i)
    ⟨hx, g, Long.ordinary _ hx, run_plate ..⟩ (Audience.access _)
    ⟨hy, g, Long.ordinary _ hy, run_plate ..⟩
    ⟨(norm_hor_le _).trans (diff.1.trans (by tfast)), diff.2⟩

abbrev boost : 𝓡 := cpowN (Expo.κ * (-0.94))

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
  [LaunchLabels.Address] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude] [Screen]
  [Switch] [Kit] [Releases] [Lights] [GridOK] [BufferedCylinder.Dates] [Commissioned]
  [Audience] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] in
lemma boost_lt : ‖boost‖ < 1 := by tfast

omit [Hall] [Encore] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude]
  [Screen] [Releases] [Lights] [GridOK] [BufferedCylinder.Dates] [Commissioned]
  [Audience] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] in
lemma inflate (hz : ‖z‖ ≤ 1) : boost⁻¹ • (z • l.v) ∈ showWidth := by
  have h := steps_smul hz l.width
  exact ⟨by trop [h.1], by rw [Pi.smul_apply]; trop [h.2]⟩

omit [Hall] [Encore] [FinalInsertion.InsertionBounds] [WindingPlacement.Interlude] [Screen] [Releases] [Lights]
  [GridOK] [BufferedCylinder.Dates] [Commissioned] [Audience] [FinalInsertion.Collars] [Notice] in
lemma move {f : CueNo → AsymptoticVector3 → 𝓡} {A}
    (h : Bill (stand l.i) f A) (hz : ‖z‖ ≤ 1) :
    ‖f l.j (y l z) - f l.j (y l 0)‖ ≤ ‖boost‖ * A := by
  rw [center]
  exact (h.tab l.j).jet_diff (showRegion l.i) l.mem _ boost (cpowN_pos _).ne' boost_lt
    (by simpa [y] using inflate l hz)

omit [Lights] [GridOK] [BufferedCylinder.Dates] [Audience] in
lemma slope_mv (k : Slot) (hz : ‖z‖ ≤ 1) :
    ‖((q l z).1 k).slope - ((q l 0).1 k).slope‖ ≤ ‖boost‖ * kp 0.87 := by
  let v := boost⁻¹ • (z • l.v)
  have hv := inflate l hz
  have d := ((Commissioned.wide l.i l.j l.x l.mem v hv).apply k).fst
  have ub := d.norm_sub_center (fun w hw => Notice.swing k l.i l.j _
    (showStay l.mem (steps_smul hw.le hv)) _
    (showStay l.mem (steps_smul (show ‖(0 : 𝓡)‖ ≤ 1 by simp) hv))) boost_lt
  change ‖(shots l.i l.j (y l z) k).1 - (shots l.i l.j (y l 0) k).1‖ ≤ _
  have ne : boost ≠ 0 := (cpowN_pos _).ne'
  simpa [y, v, ne] using ub

omit [GridOK] [BufferedCylinder.Dates] in
lemma level (k : Slot) (hz : ‖z‖ ≤ 1) {t} (ht : t ∈ Short.screenTime) :
    ‖(clip l z k.castSucc).K t‖ = ‖(clip l 0 k.castSucc).K t‖ := by
  refine (chord l hz).K k.castSucc ?_ t ht
  rw [Address.k_cast, Address.k_cast, ← mk3_sub, sub_self, norm_mk3]
  exact max_le (by rw [norm_zero]; exact (Real.exp_pos _).le) ((slope_mv l k hz).trans (by tfast))

omit [Releases] [Lights] [GridOK] [BufferedCylinder.Dates] [Commissioned]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] in
private lemma entry (t) (ht : t ∈ Short.screenTime) :
    Disc (fun z => (scene l.i).N (y l z) t) := by
  have v : l.v ∈ Arena.wide :=
    ⟨(norm_hor_le _).trans (l.width.1.trans (by tfast)), l.width.2.trans (by tfast)⟩
  exact (Audience.access l.i).base.disc l.x l.mem t ht l.v v

omit [Lights] [GridOK] [BufferedCylinder.Dates] [Audience]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] in
lemma spray : Disc (fun z => (q l z).1) :=
  Commissioned.wide l.i l.j l.x l.mem l.v (roads_show l.width)

omit [GridOK] [BufferedCylinder.Dates] in
lemma fan :
    Fan (e l.i) Short.launch Short.screenTime (fun z => (scene l.i).N (y l z)) (q l) :=
  ⟨Short.starts, entry l, spray l, fun _ hz => Short.good _ (stays l hz.le),
    fun _ _ hz _ ht => (level l _ hz.le ht).le⟩

end Plot

omit [Lights] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [Commissioned] [Audience] [FinalInsertion.StationLaw] in
lemma schedule {i x} (j) (hx : x ∈ U i) : (aim i j x).time ∈ focusRange :=
  (Notice.exact_time i j x hx) ▸ Notice.timing i j

namespace Plot

variable (l : Line)
variable {z : 𝓡}

abbrev here z := tip l.i l.j (y l z)
abbrev focus z := aim l.i l.j (y l z)

omit [Lights] [GridOK] [BufferedCylinder.Dates] [Commissioned] [Audience] in
lemma time (hz : ‖z‖ ≤ 1) : (focus l z).time = whenDue l.i l.j :=
  (Notice.exact_time l.i l.j _ (stays l hz)).symm

omit [Lights] [GridOK] [BufferedCylinder.Dates] [Commissioned] [Audience] in
lemma discFocus : Disc (focus l) :=
  ((Notice.panel _).tab _).jet_disc (showRegion _) l.mem (roads_show l.width)

end Plot

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes
