module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Trims.AlignmentTrimming
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Perturb
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AssemblyCost
import OAI.Analysis.AsymptoticField.VectorIdentities
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Delay

open Set hiding center
open Analysis.AsymptoticField Metric TwoRegionControl Program Return Relay Transfer Slot
open scoped FastCol

@[expose] public section

variable [Scale] [Params]

abbrev fare := fee 370
abbrev labels := Trims.labels
abbrev start : 𝓡 := 0.013
abbrev issue := Slot.phi start
abbrev parentSpan := Icc tPlace issue
abbrev childSpan := Icc start 0.021

abbrev deck := closedBall (0 : AsymptoticVector3) ‖rSide‖
abbrev Here (I : Set 𝓡) (F : Wind) := ∀ t ∈ I, MapsTo (F t) labels deck

/-- Chart for one of the slots. -/
structure Segment (times : Set 𝓡) (v map : Wind) : Prop where
  rides : Rides times labels fare v map
  det : ∀ s ∈ times, ∀ x ∈ labels, fare⁻¹ ≤ ‖(jacobianWithin univ (map s) x).det‖
  loc : Here times map

/-- Parent and child charts fitting together and achieving approximate inverse
alignment, through jets on a fixed scale. -/
structure Aligned (v w : Wind) (c : Chart) : Prop where
  parent : Segment parentSpan v c.parent
  child : Segment childSpan w c.child
  joined : ∀ x ∈ labels, c.parent issue x = center issue + Nscl⁻¹ • c.child start x
  arrival : ∀ x ∈ labels, c.child 0.021 x = rSide • x
  near : ∀ x ∈ labels, JetBound (closedBall 0 fare⁻¹)
    (fun y => toSide (c.parent tPlace y) - Trims.goal y) x ((fee 1025)⁻¹)

end

/-! ## Times and aperture -/

section

variable [Scale]

abbrev early := Icc (0 : 𝓡) 0.021
abbrev middle := Icc 1 issue

public lemma early_last : (0.021 : 𝓡) ≤ last :=
  (by norm_num : (0.021 : 𝓡) ≤ 1).trans one_lt_last.le
lemma early_sub : early ⊆ Icc 0 last := Icc_subset_Icc_right early_last
lemma start_mem : start ∈ early := by constructor <;> norm_num [start]
lemma child_early : childSpan ⊆ early := Icc_subset_Icc_left start_mem.1
lemma one_issue : 1 ≤ issue := phi_zero ▸ phi_mono start_mem.1
public lemma start_before : start ≤ 0.021 := start_mem.2
public lemma issue_last : issue ≤ last := (phi_mono (early_sub start_mem).2).trans_eq phi_last
lemma middle_sub : middle ⊆ Icc 0 last := Icc_subset_Icc zero_le_one issue_last
lemma cross : MapsTo psi middle early := fun _ ht =>
  ⟨psi_one ▸ psi_mono ht.1, (psi_le.mpr ht.2).trans start_mem.2⟩

variable [p : Params]

lemma before : tPlace ≤ 1 := place_lt_back.le.trans watch.back_one.le
lemma nonneg : 0 ≤ tPlace :=
  (by norm_num [tReset] : 0 ≤ tReset).trans
    (reset_lt_depart.trans (depart_lt_pack.trans pack_lt_place)).le

abbrev first := Icc tPlace 1
lemma first_sub : first ⊆ Icc 0 last := Icc_subset_Icc nonneg one_lt_last.le

public lemma place_before : tPlace ≤ issue := before.trans one_issue

public lemma labels_open : IsOpen labels :=
  IsUltrametricDist.isOpen_closedBall _ (inv_pos.mpr (Real.exp_pos _)).ne'

/-! ## Determinants from data at arrival -/

abbrev Volume (I : Set 𝓡) (F : Wind) (d : 𝓡) :=
  ∀ t ∈ I, ∀ x ∈ labels, (jacobianWithin univ (F t) x).det = d

abbrev smallVol := (rSide / Nscl)^3
abbrev largeVol := rSide^3

lemma volumes {F G v w : Wind} {t u : 𝓡} {k : ℚ}
    (h : Rides (Icc tPlace t) labels (fee k) v F)
    (g : Rides (Icc u 0.021) labels (fee k) w G)
    (hu : u ≤ 0.021)
    (join : ∀ x ∈ labels, F t x = center t + Nscl⁻¹ • G u x)
    (final : ∀ x ∈ labels, G 0.021 x = rSide • x) :
    Volume (Icc tPlace t) F smallVol ∧ Volume (Icc u 0.021) G largeVol :=
  det_pair labels_open (h.preserved (Real.exp_pos _) labels_open)
    (g.preserved (Real.exp_pos _) labels_open) hu join final

/-! ## Set up perturbation -/

variable [FarApart]

lemma thick {a} (ha : a ≤ 1) : Thick a deck :=
  Thick.closedBall (ha.trans (by trop []))

abbrev budget : Relay.Budget where
  L := labels
  A := fee 330
  b := (fee 330)⁻¹
  ε := (fee 1029)⁻¹
  r := fare⁻¹
  thick := Thick.closedBall (by trop [])
  one_le := by trop []
  nonneg := by trop []
  error := by trop []
  buffer := le_rfl
  pos := by trop []
  rad := by trop []
  compose := by trop []
  small := by trop []

abbrev buffer (F : Wind) (t : 𝓡) := tube labels budget.b (F t)

abbrev Good (I : Set 𝓡) (F v : Wind) :=
  Sound I (buffer F) budget.b budget.ε v

/-- Cluster hypotheses to run a perturbation. -/
structure Ready (a b : 𝓡) (w F : Wind) : Prop where
  le : a ≤ b
  times : Icc a b ⊆ Icc 0 last
  reference : ∃ v, Rides (Icc a b) labels budget.A v F ∧ Good (Icc a b) F (w - v)
  det : Volume (Icc a b) F smallVol ∨ Volume (Icc a b) F largeVol
  here : Here (Icc a b) F

/-- Starting with a slide on the labels at right,
get paths back through the stretch arriving with another slide. -/
lemma Ready.run {a b} {w F} (h : Ready a b w F) {f}
    (k : Slide budget f) :
    ∃ G g, Rides (Icc a b) labels fare w G ∧ Slide budget g ∧ Here (Icc a b) G ∧
      EqOn (G b) (F b ∘ f) labels ∧ EqOn (G a) (F a ∘ g) labels := by
  obtain ⟨v, rv, admits⟩ := h.reference
  let s : Stretch budget := ⟨a, b, v, F⟩
  have ha := left_mem_Icc.mpr h.le
  have hs : s.Valid := by
    refine .of_rides h.le h.times rv ?_
    rcases h.det with l | l <;> exact ⟨_, by trop [], l⟩
  have hw : s.Admits w := admits
  exact ⟨_, _, hs.rerouted rv.sound hw k (by trop []) le_rfl, (hs.slide hw ha).comp k,
    fun t ht _ hx => h.here t ht ((hs.slide hw ht).maps (k.maps hx)),
    fun x hx => congrArg (F b) (hs.endpoint hw (k.maps hx)), fun _ _ => rfl⟩

abbrev Light (v : Wind) :=
  Sound (Icc 0 last) (fun _ => deck) budget.b budget.ε v

lemma Light.localize {I v} {F : Wind} (h : Light v) (sub : I ⊆ Icc 0 last)
    (loc : Here I F) : Good I F v :=
  h.mono sub (by
    rintro t ht _ ⟨x, hx, near⟩
    exact thick (by trop []) _ (loc t ht hx) near) le_rfl le_rfl

/-! ## Reframe the old child paths in parent coordinates -/

def unframe (t : 𝓡) (x : AsymptoticVector3) :=
  (-(Nscl • center t)) + Nscl • x

def move (F : Wind) (t : 𝓡) (x : AsymptoticVector3) :=
  center t + Nscl⁻¹ • F (psi t) x

def scaleUp (v : Wind) (t : 𝓡) (x : AsymptoticVector3) :=
  Nscl • v (psi t) (unframe t x)

def labVelocity (v : Wind) (t : 𝓡) (x : AsymptoticVector3) :=
  -boost + scaleUp v t x

variable {F : Wind}

omit [FarApart] in
lemma unframe_move (t) (x) : unframe t (move F t x) = F (psi t) x := by
  rw [unframe, move, smul_add, smul_inv_smul₀ Nscl_pos.ne', neg_add_cancel_left]

lemma unframe_maps (t) :
    MapsTo (unframe t) (buffer (move F) t) (tube labels (fee 316)⁻¹ (F (psi t))) := by
  rintro x ⟨y, hy, hx⟩
  refine ⟨y, hy, ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hx ⊢
  rw [← unframe_move (F := F) t y, unframe, unframe, add_sub_add_left_eq_sub, ← smul_sub]
  trop [hx]

lemma center_le {t} (ht : t ∈ middle) : ‖center t‖ ≤ ‖rSide‖ := by
  have h := norm_mono (sub_nonneg.mpr ht.1) (sub_le_sub_right (middle_sub ht).2 1)
  rw [norm_center]
  trop [h, norm_last_sub_one]

lemma here_move (h : Here early F) : Here middle (move F) := by
  intro t ht x hx
  rw [mem_closedBall_zero_iff, move]
  exact um_add (center_le ht) (by trop [mem_closedBall_zero_iff.mp (h _ (cross ht) hx)])

omit [FarApart] in
lemma volume_move (h : Volume early F largeVol) :
    Volume middle (move F) smallVol := by
  intro t ht x hx
  unfold move
  rw [jacobianWithin_const_add, det_jacobianWithin_smul_left, h _ (cross ht) _ hx, largeVol,
      ← mul_pow, mul_comm, ← div_eq_mul_inv]

/-- Velocity change in the old child slot, controlled on a moving domain.
Reframe this control for the tube chosen for parent perturbation. -/
lemma scale_sound {d : 𝓡 → Set AsymptoticVector3} {r A M} {v} (h : Sound early d r A v)
    (maps : ∀ t ∈ middle, MapsTo (unframe t) (buffer (move F) t) (d (psi t)))
    (width : ‖Nscl‖ * budget.b ≤ r) (cost : ‖Nscl‖ * A ≤ M) :
    Sound middle (buffer (move F)) budget.b M (scaleUp v) :=
  h.reframe (by unfold psi; fun_prop) cross (p := fun t => -(Nscl • center t))
    (by unfold center; fun_prop) Nscl Nscl maps width cost

/-- Reframe the base trajectories: paths stay in motion for the
transformed velocity (hence also translating with the boost). -/
lemma move_rides {v} (h : Rides early labels (fee 316) v F) :
    Rides middle labels budget.A (labVelocity v) (move F) where
  ni := by
    refine NearlyInternalOn.add (f := fun p : 𝓡 × AsymptoticVector3 => center p.1) ?_
      ((NearlyInternalOn.const Nscl⁻¹).smul
      (h.ni.comp (S := middle ×ˢ labels)
        (f := fun p : 𝓡 × AsymptoticVector3 => (psi p.1, p.2)) ?_ (fun _ hh => ⟨cross hh.1, hh.2⟩)))
    · unfold center; fun_prop
    · unfold psi; fun_prop
  reg _ ht := (RegularOn.const _).add ((RegularOn.const _).smul (h.reg _ (cross ht)))
  jet t ht x hx := by
    have j := (h.jet _ (cross ht) _ hx).mono_set
      (closedBall_subset_closedBall (show budget.A⁻¹ ≤ _ by trop []))
    exact ((JetBound.const (center t)).add ((JetBound.const Nscl⁻¹).smul j)).mono
      (by trop [center_le ht])
  sound := by
    have b : Sound middle (buffer (move F)) budget.b budget.A (fun _ _ => -boost) :=
      ⟨NearlyInternalOn.const _, fun _ _ => RegularOn.const _, fun _ _ _ _ => cdiv_const ..,
        fun _ _ _ _ => JetBound.const_of (by rw [norm_neg, norm_boost]; trop [])⟩
    have k := b.add (scale_sound h.sound (fun t _ => unframe_maps t) (by trop [])
      (M := budget.A) (by trop []))
    rw [max_self] at k
    exact k
  traj x hx := by
    have k := h.traj x hx
    refine ⟨?_, fun t ht => ?_⟩
    · exact NearlyInternalOn.add (f := center) (by unfold center; fun_prop)
        ((NearlyInternalOn.const Nscl⁻¹).smul (k.ni.comp (by unfold psi; fun_prop) cross))
    rw [labVelocity, scaleUp, unframe_move]
    have d := hasDerivWithinAt_id t middle
    have e : HasDerivWithinAt center (-boost) middle t := by
      simpa using! (d.const_sub 1).smul_const boost
    have g : HasDerivWithinAt psi (Nscl ^ 2) middle t := by
      simpa using! (d.sub_const 1).mul_const (Nscl ^ 2)
    have a := e.add (((k.deriv _ (cross ht)).scomp t g cross).const_smul Nscl⁻¹)
    rw [smul_smul, sq, inv_mul_cancel_left₀ Nscl_pos.ne'] at a
    exact a

/-! ## Error in the middle stretch -/

section

variable [Capacity] [Stress] [Event]

omit [FarApart] in
lemma swap :
    (combo + regular) - labVelocity regular = scaleUp (plate - regular) := by
  funext t x
  have a : center t + Nscl⁻¹ • unframe t x = x := by
    rw [unframe, smul_add, smul_neg, inv_smul_smul₀ Nscl_pos.ne',
      inv_smul_smul₀ Nscl_pos.ne', add_neg_cancel_left]
  simp only [Pi.sub_apply, Pi.add_apply, labVelocity, scaleUp, plate, phi_psi, a]
  rw [smul_sub, smul_inv_smul₀ Nscl_pos.ne', ← sub_sub, sub_neg_eq_add]

variable [Nominal] [NearField]

lemma neighbor_light : Light (plate - regular) :=
  NearField.sound.mono subset_rfl (fun _ _ => subset_rfl) (by trop []) (by trop [])

/-- Through the middle stretch, the old child paths, if moved
by plate instead of regular, would see exactly the combined
parent field (plus regular) after reframing. -/
lemma middle_base (h : Here early F) :
    Good middle (move F) (combo + regular - labVelocity regular) := by
  rw [swap]
  refine scale_sound
    (NearField.sound.mono early_sub (fun _ _ => subset_rfl) le_rfl le_rfl)
    ?_ (by trop []) (by trop [])
  intro t ht x hx
  obtain ⟨y, hy, near⟩ := unframe_maps t hx
  exact thick (by trop []) _ (h _ (cross ht) hy) near

lemma middle_good {w : Wind} (h : Here early F) (err : Light (w - regular)) :
    Good middle (move F) (combo + w - labVelocity regular) := by
  have k := (middle_base h).add (err.localize middle_sub (here_move h))
  rwa [max_self, sub_add_eq_add_sub, add_assoc, add_sub_cancel] at k

/-! ## Perturb the three stretches -/

/-- With or without switching to plate: perturbation requirements
met in all three stretches. -/
lemma prepared {c : Chart} (h : Trims.Passage (combo + regular) regular c)
    {w : Wind} (err : Light (w - regular)) :
    Ready tPlace 1 (combo + w) c.parent ∧
    Ready 1 issue (combo + w) (move c.child) ∧
    Ready start 0.021 w c.child := by
  obtain ⟨pv, cv⟩ := volumes h.parent h.child (by norm_num)
    (fun x hx => by rw [center_one, zero_add]; exact h.issue x hx)
    h.arrival
  have hp : Here first c.parent := fun _ ht _ hx =>
    mem_closedBall_zero_iff.mpr (h.parent_loc _ ht _ hx)
  have hc : Here early c.child := fun _ ht _ hx =>
    mem_closedBall_zero_iff.mpr (h.child_loc _ ht _ hx)
  have hc' : Here childSpan c.child := fun _ ht => hc _ (child_early ht)
  have price : fee 316 ≤ budget.A := by trop []
  refine ⟨⟨before, first_sub, ⟨_, h.parent.mono subset_rfl subset_rfl
    (Real.exp_pos _) price, ?_⟩, .inl pv, hp⟩,
    ⟨one_issue, middle_sub,
     ⟨_, move_rides h.child, middle_good hc err⟩, .inl (volume_move cv), here_move hc⟩,
    ⟨start_mem.2, child_early.trans early_sub,
      ⟨_, h.child.mono child_early subset_rfl (Real.exp_pos _) price,
        err.localize (child_early.trans early_sub) hc'⟩,
      .inr (fun _ ht => cv _ (child_early ht)), hc'⟩⟩
  rw [add_sub_add_left_eq_sub]
  exact err.localize first_sub hp

end

omit [FarApart] in
lemma goal_diff (x y : AsymptoticVector3) : Trims.goal x - Trims.goal y = Trims.goal (x - y) := by
  funext i
  fin_cases i <;> exact (mul_sub ..).symm

lemma goal_jet {g : AsymptoticVector3 → AsymptoticVector3} {P x A} (h : JetBound P g x A) :
    JetBound P (Trims.goal ∘ g) x A := by
  have := (norm_nonneg _).trans h.norm
  refine JetBound.pi this fun i => ?_
  fin_cases i <;> exact (JetBound.const_of (by trop [])).mul_one_left (h.apply _)

lemma align {F G v w}
    (h : Rides parentSpan labels fare v F) (g : Rides childSpan labels fare w G)
    (lf : Here parentSpan F) (lg : Here childSpan G)
    (join : ∀ x ∈ labels, F issue x = center issue + Nscl⁻¹ • G start x)
    (final : ∀ x ∈ labels, G 0.021 x = rSide • x)
    {f} (k : Slide budget f)
    (inverse : ∀ x ∈ labels, toSide (F tPlace x) = Trims.goal (f x)) :
    Aligned v w ⟨F, G⟩ := by
  obtain ⟨pv, cv⟩ := volumes h g start_before join final
  refine ⟨⟨h, ?_, lf⟩, ⟨g, ?_, lg⟩, join, final, fun x hx => ?_⟩
  · exact fun t ht x hx => (pv t ht x hx).symm ▸ (by trop [])
  · exact fun t ht x hx => (cv t ht x hx).symm ▸ (by trop [])
  -- The goal is linear with unit cost. We're applying it to the change in labels.
  · refine ((goal_jet (k.diff x hx)).mono (by trop [])).congr ?_
    filter_upwards [labels_open.mem_nhds hx] with y hy
    rw [inverse y hy, goal_diff]; rfl

theorem returns [Capacity] [Stress] [Event] [Trims.Aligned]
    [Nominal] [NearField] {w : Wind} (err : Light (w - regular)) :
    ∃ c, Aligned (combo + w) w c := by
  obtain ⟨c, h⟩ := Trims.Aligned.passage
  obtain ⟨hp, hm, hc⟩ := prepared h err
  -- Run backwards; at each seam continue at the labels
  -- inherited from the stretch just traversed.
  obtain ⟨C, fc, hC, kc, lc, cr, cl⟩ := hc.run id_slide
  obtain ⟨M, fm, hM, km, lm, mr, ml⟩ := hm.run kc
  obtain ⟨P, fp, hP, kp, lp, pr, pl⟩ := hp.run km
  have join : EqOn (P 1) (M 1) labels := by
    intro x hx
    rw [pr hx, ml hx]
    simpa [move, center_one] using h.issue _ (km.maps hx)
  obtain ⟨F, hF, l, r⟩ := hP.glue hM labels_open join
  have lf : Here parentSpan F := by
    intro t ht x hx
    rcases le_total t 1 with h | h
    · rw [l _ h hx]; exact lp t ⟨ht.1, h⟩ hx
    · rw [r _ h hx]; exact lm t ⟨h, ht.2⟩ hx
  refine ⟨⟨F, C⟩, align hF hC lf lc (fun x hx => ?_) (fun x hx => ?_) kp (fun x hx => ?_)⟩
  · rw [r _ one_issue hx, mr hx, cl hx]
    simp [move, issue]
  · exact (cr hx).trans (h.arrival x hx)
  · rw [l _ before hx, pl hx]
    exact h.inverse _ (kp.maps hx)

end

/-- Both the actual and neighbor diagnosis charts. -/
public theorem paired [Scale] [Params] [FarApart] [Capacity] [Stress] [Event]
    [Trims.Aligned] [Nominal] [NearField] :
    (∃ c, Aligned (combo + regular) regular c) ∧
    (∃ c, Aligned (combo + plate) plate c) :=
  ⟨returns (by rw [sub_self]; exact Sound.zero budget.nonneg), returns neighbor_light⟩

end HarmonicTransfer.PhysicalTransfer.Delay

end

end OAI.MathematicalPhysics.NavierStokes
