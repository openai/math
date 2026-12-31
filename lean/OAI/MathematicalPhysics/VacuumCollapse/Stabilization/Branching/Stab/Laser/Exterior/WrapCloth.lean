module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.ApertureClear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.MoldStencil
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Extending the exterior solutions

This is the last step in our making of exterior candidates. We pull to
the reference wedge, mask out the holes, then dress twice: the first
dressing lets us push back to the current wedge; the second imposes
spatial periodicity (as needed to represent the candidate in the field
algebra).

We do this *separately* on the acceleration defect and the remainder
after subtracting playback. This file is the common procedure. We need
good estimates even on joint jets, which is why both extension operators
work on fixed domains. Echo, including twists, passes exactly.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra Branching.Wedge SmoothBranching.Wedge Set Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Board

variable {θ : Turf}

/-! ## A fixed mask -/

structure MaskSpec (B : Board θ) (m : Sp → ℝ) : Prop where
  one {x} (hx : x ∈ B.fleet.clear) : m x = 1
  zero {x} (hx : x ∉ B.fleet.exterior) : m =ᶠ[𝓝 x] 0
  per : Function.Periodic m (tx B.P 0)
  cd : ContDiff ℝ ∞ m

def mask (B : Board θ) : Sp → ℝ := Classical.epsilon B.MaskSpec

variable {B : Board θ}

lemma Axle.mask_ok (h : B.Axle) : B.MaskSpec B.mask := by
  let f := B.fleet
  have H : f.LocalOK := h.fleet_core.toLocalOK
  obtain ⟨χ, hχ, -, χ₁, χ₀⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    isClosed_closure H.exterior_open.isClosed_compl
    (disjoint_compl_right.mono_left H.clear_exterior)
  let piece (x) (i) (k) := x - f.step k ∈ f.diamond i f.maxT
  have cover (x) : x ∈ f.clear ∨ ∃ i k, piece x i k :=
    (H.clear_cover x).imp_right fun ⟨i, k, hx⟩ =>
      ⟨i, k, f.diamond_mono _ H.seven_lt_maxT.le hx⟩
  have node (x) : ∃ a : ℝ, (x ∈ f.clear → a = 1) ∧
      ∀ i k, piece x i k → a = χ (x - f.step k) := by
    by_cases hx : x ∈ f.clear
    · refine ⟨1, fun _ => rfl, fun i k _ => Eq.symm ?_⟩
      have hx' := (f.add_step_mem_clear (x - f.step k) k).mp
        (by rw [sub_add_cancel]; exact hx)
      exact (χ₁.filter_mono (nhds_le_nhdsSet (subset_closure hx'))).self_of_nhds
    · obtain ⟨j, l, hx'⟩ := (cover x).resolve_left hx
      exact ⟨_, fun hx' => (hx hx').elim, fun _ _ hg =>
        congrArg (fun k => χ (x - f.step k)) (H.diamond_unique hx' hg).2⟩
  choose m one read using node
  have near {x i k} (hx : piece x i k) :
      m =ᶠ[𝓝 x] fun y => χ (y - f.step k) :=
    ((continuousAt_id.sub continuousAt_const).eventually
      ((H.diamond_open i le_rfl).eventually_mem hx)).mono fun _ => read _ i k
  apply Classical.epsilon_spec
  refine ⟨m, fun {x} => one x, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, k, hq⟩ := (cover x).resolve_left fun he => hx (H.clear_subset he)
    have he : x - f.step k ∈ f.exteriorᶜ := fun h' =>
      hx (by simpa only [sub_add_cancel] using f.add_mem_exterior h' k)
    exact (near hq).trans ((continuousAt_id.sub continuousAt_const).eventually
      (χ₀.filter_mono (nhds_le_nhdsSet he)))
  · rw [← h.step_one]
    intro x
    change m (x + f.step 1) = _
    rcases cover x with hx | ⟨i, k, hx⟩
    · rw [one _ ((f.add_step_mem_clear _ _).mpr hx), one _ hx]
    · have eq : x + f.step 1 - f.step (k + 1) = x - f.step k := by
        rw [f.step_add, add_sub_add_right_eq_sub]
      rw [read x i k hx, read _ i (k+1) (by unfold piece; rw [eq]; exact hx), eq]
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases cover x with hx | ⟨i, k, hx⟩
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((H.clear_open.eventually_mem hx).mono one)
    · exact (hχ.comp_contDiffAt x (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
        (near hx)

/-! ## Domains -/

/-- Clear part of the fixed wedge. -/
def face (B : Board θ) := B.D ∩ B.fleet.clear

/-- Clear part of the current wedge. -/
def front (B : Board θ) (l : Lilt θ) := B.M.D (B.tagNow l) 1 1 ∩ B.fleet.clear

variable {l : Lilt θ}

namespace Axle

variable (h : B.Axle)
include h

lemma face_open : IsOpen B.face := h.isOpen_D.inter h.fleet_core.clear_open

lemma face_sub : B.face ⊆ B.E := inter_subset_inter_right _ h.fleet_core.clear_subset

lemma chip_add (x) (k) : x + B.fleet.step k ∈ B.chip ↔ x ∈ B.chip := by
  have hc : Function.Periodic (· ∈ B.chip) (tx B.P 0) := fun _ => propext (h.chip_per _)
  rw [Ray.Fleet.step, h.period,
    show tx (↑k * B.P) 0 = k • tx B.P 0 from by rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]]
  exact iff_of_eq ((hc.zsmul k) x)

lemma chip_isClear : B.chip ⊆ B.fleet.clear := by
  intro x hx i k hk
  have hxc : x - B.fleet.step k ∈ B.chip :=
    (h.chip_add _ k).mp (by rw [sub_add_cancel]; exact hx)
  have hs : 6 * B.fleet.L ≤ 16 * B.fleet.L :=
    mul_le_mul_of_nonneg_right (by norm_num) h.fleet_core.L_pos.le
  exact disjoint_left.mp (h.chip_clear i) hxc (closure_mono (B.fleet.diamond_mono i hs) hk)

variable (hf : B.Fitted l)
include hf

lemma Y_clear (x) : l.Y x ∈ B.fleet.clear ↔ x ∈ B.fleet.clear :=
  h.Y_iff_of_chip_subset hf h.chip_isClear

lemma Y_face (x) : l.Y x ∈ B.front l ↔ x ∈ B.face :=
  and_congr (h.Y_D hf (by norm_num)) (h.Y_clear hf x)

lemma front_mem (x) : x ∈ B.front l ↔ l.Z x ∈ B.face := by
  rw [← h.Y_face hf, hf.right]

lemma front_open : IsOpen (B.front l) := by
  rw [show B.front l = l.Z ⁻¹' B.face from Set.ext (h.front_mem hf)]
  exact h.face_open.preimage hf.Z_cd.continuous

lemma front_sub : B.front l ⊆ B.now l := by
  rw [h.now_eq hf]
  exact inter_subset_inter_right _ h.fleet_core.clear_subset

end Axle

/-! ## The extension -/

structure SpaceSpec (B : Board θ) (ε : ℝ) : Prop where
  pos : 0 < ε
  roomD : Roomy ε B.D
  roomCap : Roomy ε (B.M.cap 1)

def seam (B : Board θ) : ℝ := Classical.epsilon B.SpaceSpec

lemma Axle.space [MoldAPI] (h : B.Axle) : B.SpaceSpec B.seam := by
  obtain ⟨_, _, _, b⟩ := h.ref
  obtain ⟨_, hp, hw⟩ := MoldAPI.fit b
  exact Classical.epsilon_spec
    ⟨_, hp, hw.roomy_D (by norm_num) (by norm_num), hw.roomy_cap (by norm_num)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extend at the fixed position. -/
def hem (B : Board θ) (u : Sp → E) : Sp → E :=
  dress B.seam B.P B.D fun x => B.mask x • u x

/-- Extend from the moving exterior. -/
def cloth (B : Board θ) (l : Lilt θ) (u : Sp → E) : Sp → E :=
  dress B.seam B.P (B.M.cap 1) (B.hem (u ∘ l.Y) ∘ l.Z)

variable [MoldAPI] [MoldStencilAPI]

namespace Axle

variable (h : B.Axle)
include h

private lemma statsD : dresser.Stats B.seam B.P B.D E :=
  h.space.roomD.dress_stats h.space.pos h.P_pos

private lemma statsCap : dresser.Stats B.seam B.P (B.M.cap 1) E :=
  h.space.roomCap.dress_stats h.space.pos h.P_pos

lemma hem_face (u : Sp → E) : EqOn (B.hem u) u B.face := by
  intro x hx
  rw [hem, h.statsD.eqOn _ hx.1, h.mask_ok.one hx.2, one_smul]

lemma cloth_front (hf : B.Fitted l) (u : Sp → E) : EqOn (B.cloth l u) u (B.front l) := by
  intro x hx
  rw [cloth, h.statsCap.eqOn _ hx.1.1, Function.comp_apply,
    h.hem_face _ ((h.front_mem hf _).mp hx), Function.comp_apply, hf.right]

lemma cloth_zero {u : Sp → E} (hu : EqOn u 0 (B.now l)) : B.cloth l u = 0 := by
  have e : B.hem (u ∘ l.Y) = 0 := by
    funext x
    rw [hem, ← map_zero (dress B.seam B.P B.D : _ →ₗ[ℝ] (Sp → E))]
    refine h.statsD.localize fun y hy _ => ?_
    by_cases he : y ∈ B.fleet.exterior
    · exact smul_eq_zero_of_right _ (hu ⟨_, ⟨hy, he⟩, rfl⟩)
    · rw [(h.mask_ok.zero he).eq_of_nhds, Pi.zero_apply, zero_smul, Pi.zero_apply]
  rw [cloth, e]
  exact map_zero _

lemma cloth_per (l) (u : Sp → E) : (Ground.curry (B.cloth l u)).Per univ :=
  fun t _ => h.statsCap.per _ t

/-! ## Echo -/

omit h [MoldAPI] [MoldStencilAPI] in
private lemma repeats_dress {D : Set Sp} {P ε} (hd : dresser.Stats ε P D E)
    (he : Function.Periodic (· ∈ D) (tx P 0))
    {z : ℂ} {u} (hu : Repeats (R := E) z (tx P 0) D u) :
    Repeats z (tx P 0) univ (fun i => dress ε P D (u i)) := by
  intro x _ i
  dsimp only
  rw [hd.echo he, zMix_def]
  have hh := hd.localize (f := fun y => u i (y + tx P 0)) (g := zMix z i u) (x := x)
    fun _ hy _ => hu _ hy i
  rw [hh, zMix_def, map_sub, map_smul, map_smul]; rfl

variable {z : ℂ}

lemma repeats_hem {u : Duo (Sp → E)} (hu : Repeats z (tx B.P 0) B.E u) :
    Repeats z (tx B.P 0) univ (fun i => B.hem (u i)) := by
  refine repeats_dress h.statsD (fun x => propext (h.D_per x)) (fun x hx => ?_)
  rw [h.mask_ok.per]
  by_cases he : x ∈ B.fleet.exterior
  · exact (hu _ ⟨hx, he⟩).smul _
  · simp only [(h.mask_ok.zero he).eq_of_nhds, Pi.zero_apply, zero_smul]
    exact Turns.zero

lemma repeats_cloth (hf : B.LiltProper l)
    {u : Duo (Sp → E)} (hu : Repeats z (tx B.P 0) (B.now l) u) :
    Repeats z (tx B.P 0) univ (fun i => B.cloth l (u i)) := by
  have he : Function.Periodic (· ∈ B.M.cap 1) (tx B.P 0) :=
    let ⟨_, _, _, b⟩ := h.ref
    fun x => congrArg (· < 1) (b.periodic x)
  have r : Repeats z (tx B.P 0) B.E (fun i => u i ∘ l.Y) := by
    intro x hx
    simp only [Function.comp_apply, hf.Y_add]
    exact hu _ ⟨_, hx, rfl⟩
  refine repeats_dress h.statsCap he (fun x _ => ?_)
  simp only [Function.comp_apply, hf.Z_add]
  exact h.repeats_hem r _ trivial

lemma cloth_echo (hf : B.LiltProper l) {u : Sp → E}
    (hu : ∀ x ∈ B.now l, u (x + tx B.P 0) = u x) :
    Function.Periodic (B.cloth l u) (tx B.P 0) :=
  have t : Repeats 1 (tx B.P 0) (B.now l) (fun _ => u) :=
    fun x hx => turns_one.mpr fun _ => hu x hx
  fun _ => turns_one.mp (h.repeats_cloth hf t _ trivial) false

end Axle

end Board

/-! ## Estimates -/

open Function (uncurry)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {U : Set P} {A : Hy (ℝ → ℝ)} {k : ℕ}

/-- Joint jets at a fixed order, with charge given by a time amplitude.
`V` is a (possibly moving) spacetime set. -/
def Grain (β : Budget) (U : Set P) (V : Hy (P → Set Sp)) (A : Hy (ℝ → ℝ)) (k : ℕ)
    (f : Hy (P → Sp → E)) : Prop :=
  ∀ (p : Hy P), Ev (p ∈ U) → ∀ (x : Hy Sp), Ev (x ∈ V p) →
    JetAt β k (A (x 0)) (uncurry f) (p, x)

variable {V : Hy (P → Set Sp)} {f : Hy (P → Sp → E)}

namespace Grain

lemma everywhere (h : Grain β U (fun _ => univ) A k f)
    {p : Hy P} (hp : Ev (p ∈ U)) (x : Hy Sp) :
    JetAt β k (A (x 0)) (uncurry f) (p, x) :=
  h p hp x (.of_forall trivial)

lemma of_everywhere (h : Grain β U (fun _ => univ) A k f) : Grain β U V A k f :=
  fun _ hp _ _ => h.everywhere hp _

lemma of_le {j : ℕ} (h : Grain β U V A k f) (hj : j ≤ k) : Grain β U V A j f :=
  fun p hp x hx => (h p hp x hx).of_le (.of_forall hj)

/-- From strict bounds we can first choose a smaller amplitude, then
do the extension at that amplitude. -/
lemma smaller
    (h : ∀ (p : Hy P), Ev (p ∈ U) → ∀ (x : Hy Sp), Ev (x ∈ V p) →
      Ev (ContDiffAt ℝ k (uncurry f) (p, x)) ∧ jnorm k (uncurry f) (p, x) ≺₀[β] A (x 0)) :
    ∃ C : Hy ℝ, C ≺[β] 1 ∧ Ev (0 < C) ∧ Grain β U V (fun t => C * A t) k f := by
  obtain ⟨C, hc, hpos, hu⟩ := β.uniform_little (fun z => z.1 ∈ U ∧ z.2 ∈ V z.1)
    (jnorm k (uncurry f)) (fun z => A (z.2 0)) (fun z hz => (h z.1 hz.left z.2 hz.right).2)
  refine ⟨C, hc, hpos, fun p hp x hx => ⟨(h p hp x hx).1, .of_abs_le ?_⟩⟩
  filter_upwards [hp, hx, hpos, hu] with i hp hx hpos hu
  rw [abs_mul, abs_of_pos hpos]
  exact hu (p, x) ⟨hp, hx⟩

lemma extend [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [MoldStencilAPI]
    {ε T : ℝ} {D : Set Sp}
    (h : Grain β U (fun _ => D) A (k+8) f) (hU : IsOpen U) (hs : Steady A)
    (hε : 0 < ε) (hT : 0 < T) (hD : Roomy ε D) :
    Grain β U (fun _ => univ) A k (fun p => dress ε T D (f p)) := by
  intro p hp x _
  refine (jet_dress_param hε hT (.of_forall le_rfl) (.of_forall hD)
    (hp.mono fun hp => hU.mem_nhds hp) ?_).1
  intro q y hy
  refine (h _ hy.left _ hy.right.left).mono (β.of_bound (hs.ratio _ _ (.of_abs_le ?_)))
  exact hy.right.right.mono fun he => by rw [abs_one]; exact he.le

lemma comp {W : Hy (P → Set Sp)} (h : Grain β U V A k f)
    {g : Hy (P → Sp → Sp)}
    (hg : ∀ (p : Hy P), Ev (p ∈ U) → ∀ (x : Hy Sp), Ev (x ∈ W p) →
      Ev (g p x ∈ V p ∧ g p x 0 = x 0) ∧
      JetAt β k 1 (fun z => (z.1, g z.1 z.2) - (p, g p x)) (p, x)) :
    Grain β U W A k (fun p => f p ∘ g p) := by
  intro p hp x hx
  obtain ⟨he, hj⟩ := hg p hp x hx
  have hf := h _ hp _ he.left
  exact (hf.comp_centered (x := (p, x)) (f := fun z : P × Sp => (z.1, g z.1 z.2)) hj (.const k)).mono
    (.of_ev_eq (he.right.mono fun e => congrArg A e))

end Grain

namespace Board

variable {θ : Turf} {B : Board θ} {l : Hy (P → Lilt θ)}

lemma Motion.fixed (hm : B.Motion β U l)
    (h : Grain β U (fun p => B.now (l p)) A k f) :
    Grain β U (fun _ => B.E) A k (fun p => f p ∘ (l p).Y) :=
  h.comp fun p hp x hx =>
    ⟨filter_all _ => ⟨⟨_, ¡hx, rfl⟩, ((¡hm.fit) p ¡hp).Y_time x⟩,
      Motion.centered_Y (f := fun p => (l p).ξ) (hm.jet_ξ hp x) k⟩

lemma Motion.current (hm : B.Motion β U l)
    (h : Grain β U (fun _ => B.E) A k (fun p => f p ∘ (l p).Y)) :
    Grain β U (fun p => B.now (l p)) A k f := by
  intro p hp x hx
  have e : Ev ((l p).Z x ∈ B.E ∧ (l p).Y ((l p).Z x) = x) :=
    filter_all _ =>
      let hf := (¡hm.fit) p ¡hp
      ⟨hf.mem_now.mp ¡hx, hf.right x⟩
  have hA : Ev (A ((l p).Z x 0) = A (x 0)) :=
    filter_all _ => congrArg A (((¡hm.fit) p ¡hp).Z_time x)
  exact (hm.euler hp ((h p hp _ e.left).mono (.of_ev_eq hA))).congr_point
    (e.right.mono fun eq => congrArg (Prod.mk p) eq)

namespace Axle

lemma grain_mask (h : B.Axle) (hf : Grain β U (fun _ => B.E) A k f) :
    Grain β U (fun _ => B.D) A k (fun p x => B.mask x • f p x) := by
  intro p hp x hx
  by_cases he : Ev (x ∈ B.fleet.exterior)
  · have he' : Ev (x ∈ B.E) := hx.and he
    have jm := periodic_jet β h.mask_ok.cd h.mask_ok.per h.P_pos
      (he'.mono fun hx => h.E_sp hx)
    have jc : AllJetAt β 1 (fun z => z - (p, x)) (p, x) := Ride.centered_id
    exact (((jm.comp_centered (f := Prod.snd) jc.snd) k).smul (hf p hp x he') (.const k)).mono
      (.of_ev_eq (.of_forall (one_mul _)))
  · refine JetAt.zero.congr ((ev_not.mpr he).mono fun hn => ?_)
    exact (continuousAt_snd.eventually (h.mask_ok.zero hn)).mono fun _ hm =>
      smul_eq_zero_of_left hm _

variable [MoldAPI] [MoldStencilAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

lemma grain_hem (h : B.Axle) (hU : IsOpen U) (hs : Steady A)
    (hf : Grain β U (fun _ => B.E) A (k+8) f) :
    Grain β U (fun _ => univ) A k (fun p => B.hem (f p)) :=
  (h.grain_mask hf).extend hU hs h.space.pos h.P_pos h.space.roomD

lemma grain_cloth (h : B.Axle) (hm : B.Motion β U l) (hs : Steady A)
    (hf : Grain β U (fun p => B.now (l p)) A (k+16) f) :
    Grain β U (fun _ => univ) A k (fun p => B.cloth (l p) (f p)) :=
  have hd := h.grain_hem hm.isOpen hs (k := k+8) (hm.fixed hf)
  (hd.comp (g := fun p => (l p).Z) fun p hp x _ =>
    ⟨filter_all _ => ⟨trivial, ((¡hm.fit) p ¡hp).Z_time x⟩,
      Motion.centered_Y (f := fun p => (l p).ζ) (hm.jet_ζ hp x) _⟩).extend
    hm.isOpen hs h.space.pos h.P_pos h.space.roomCap

end Axle
end Board

/-! ## Openness in the parameters -/

section sheet

/-- Jointly open spacetime sets. -/
def Sheet (U : Set P) (V : Hy (P → Set Sp)) : Prop :=
  Ev (IsOpen {z : P × Sp | z.1 ∈ U ∧ z.2 ∈ V z.1})

omit [NormedSpace ℝ P] in
lemma Sheet.persists (h : Sheet U V) {p : Hy P} (hp : Ev (p ∈ U)) :
    Ev (∀ x ∈ V p, ∀ᶠ q in 𝓝 p, x ∈ V q) :=
  filter_all _ => fun _ hx => ((continuousAt_id.prodMk_nhds continuousAt_const).eventually
    ((¡h).eventually_mem ⟨¡hp, hx⟩)).mono fun _ hy => hy.2

/-- Equality over a sheet. -/
def Same (U : Set P) (V : Hy (P → Set Sp)) (f g : Hy (P → Sp → E)) : Prop :=
  Ev (∀ p ∈ U, EqOn (f p) (g p) (V p))

variable {g : Hy (P → Sp → E)}

omit [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma Same.germ (h : Same U V f g) (hv : Sheet U V) {p : Hy P} (hp : Ev (p ∈ U))
    {x : Hy Sp} (hx : Ev (x ∈ V p)) :
    Ev (uncurry f =ᶠ[𝓝 (p, x)] uncurry g) :=
  filter_all _ => ((¡hv).eventually_mem ⟨¡hp, ¡hx⟩).mono fun _ hz => (¡h) _ hz.1 hz.2

lemma Grain.congr (h : Grain β U V A k f) (hv : Sheet U V) (he : Same U V g f) :
    Grain β U V A k g :=
  fun p hp x hx => (h p hp x hx).congr (he.germ hv hp hx)

namespace Board.Motion

variable {θ : Turf} {B : Board θ} {l : Hy (P → Lilt θ)}

lemma sheet (h : B.Motion β U l) {D : Set Sp} (ho : IsOpen D)
    (he : Ev (∀ p ∈ U, ∀ x, x ∈ V p ↔ (l p).Z x ∈ D)) :
    Sheet U V := by
  suffices ev : Ev (∀ p ∈ U, ∀ x, ContinuousAt (fun z => (l z.1).Z z.2) (p, x)) by
    filter_upwards [ev, he] with i hc he
    refine isOpen_iff_mem_nhds.mpr fun ⟨p, x⟩ ⟨hp, hx⟩ => ?_
    filter_upwards [continuousAt_fst.eventually (h.isOpen.eventually_mem hp),
      (hc _ hp x).eventually (ho.eventually_mem ((he _ hp x).mp hx))] with z hp hx
    exact ⟨hp, (he _ hp _).mpr hx⟩
  exact ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun x =>
    (h.jet_ζ hp x 0).cd.mono fun hc => continuousAt_snd.add hc.continuousAt

lemma sheet_now (h : B.Motion β U l) (a : B.Axle) :
    Sheet U (fun p => B.now (l p)) :=
  h.sheet a.isOpen_E (h.fit.mono fun hf _ hp _ => (hf _ hp).mem_now)

lemma sheet_front (h : B.Motion β U l) (a : B.Axle) :
    Sheet U (fun p => B.front (l p)) :=
  h.sheet a.face_open (h.fit.mono fun hf _ hp => a.front_mem (hf _ hp))

end Board.Motion
end sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
