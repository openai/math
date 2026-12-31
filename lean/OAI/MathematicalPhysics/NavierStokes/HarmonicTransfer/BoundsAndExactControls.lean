module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Flight
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.EngineSolutionFromWakeExtension
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Delivery
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Packet Set
open scoped Pointwise FastPack

namespace ElasticDrive
open BoreBounds

section

variable [Scale]

/-! ### Coarse bounds -/

theorem box_elastic (w) : IsBox (elasticBox w) :=
  isBox_good_wOver w (Real.exp_pos _).le

/-- Large box for a coarse estimate and Schwarz. -/
def region (w : Width) : Set State :=
  {i : Input | i.OK w} ×ˢ {r : Rows | r.Box true w} ×ˢ elasticBox w

theorem box_region (w) : IsBox (region w) :=
  (Input.box w).prod ((Rows.isBox_box true w).prod (box_elastic w))

variable [Vacuum] [BoreLaw]

theorem region_bore {w} {s : State} (hs : s ∈ region w) :
    Edge w s ∧ ∀ b, Small w (s.dY b) ∧ Small w (s.p b) :=
  BoreLaw.coarse (direct_mask w) hs.1 hs.2.1 ⟨hs.2.2.1, hs.2.2.2⟩

theorem region_valid (w) : ∀ s ∈ region w, ExteriorPotential.Valid s.iY :=
  fun _ hs => (region_bore hs).1.valid

end

/-! ### Distance to the reference -/

section

variable [Scale] [Challenge] [Reference]

/-- Near-reference estimate in region boxes and across the pair. -/
structure Within (s : Duo State) (δ : 𝓡) : Prop where
  radius : ‖δ‖ < 1
  seed : ∀ w : World, origin ∈ region w.width
  diff : (fun w => s w - origin) ∈ δ • duoSet region

theorem Within.region {s : Duo State} {δ} (h : Within s δ) (w) :
    s w ∈ region w.width := by
  have b := box_region w.width
  simpa using b.add (b.smul_subset h.radius.le (duo_delta h.diff w)) (h.seed w)

variable [Capacity] [DirectMap] [Rectification.Solver] [Demand] [Elastic] [ReferenceLaw]
  [ElasticOp] [ElasticOpLaw]

theorem form_region {i} (hi : i ∈ nearbyInput) {r} (hr : r ∈ nearbyRows) (w) :
    form i r w ∈ region w.width :=
  ⟨(nearbyInput.subset hi).1 w, (nearbyRows.subset hr).1 w,
    (ElasticOpLaw.maps (nearbyRows.sub_elasticDomain hr)).1 w⟩

theorem seed_region (w : World) : origin ∈ region w.width := by
  exact form_seed w ▸ form_region nearby_seed_input nearby_seed_rows w

theorem Solved.region [FullOp] {s} (hs : Solved s) (w) : s w ∈ region w.width := by
  rw [← hs.form]
  exact form_region hs.near_input hs.near_rows w

theorem within_form {d δ : 𝓡} (hd : ‖d / elasticReach‖ < ‖δ‖)
    (ht : ‖δ‖ < 1) {i} (hi : i - seedInput ∈ d • inputBox)
    {r} (hr : r - seedRows ∈ d • rowBox) :
    Within (form i r) δ := by
  have h : ElasticOp.elastic r - (fun _ => origin.elastic) ∈ δ • duoSet elasticBox := by
    rw [← funext ElasticOpLaw.seed]
    exact centered_schwarz ElasticOpLaw.rig box_row (isBox_duoSet box_elastic)
      ElasticOpLaw.maps (cpowN_pos _).ne' (fun h => h) (hd.trans ht) hd hr
  have le : ‖d‖ ≤ ‖δ‖ := by
    apply le_trans _ hd.le
    rw [norm_div]
    exact le_div_self (norm_nonneg _) (by cost_le) (by cost_le)

  obtain ⟨x, hx, ex⟩ := box_input.smul_mono le hi
  obtain ⟨y, hy, ey⟩ := box_row.smul_mono le hr
  obtain ⟨z, hz, ez⟩ := h
  refine ⟨ht, seed_region, _, duoSet_prod hx (duoSet_prod hy hz), ?_⟩
  funext w
  exact Prod.ext (congrFun ex w) (Prod.ext (congrFun ey w) (congrFun ez w))

end

/-! ### Field estimates -/

section

variable [Scale] [Challenge] [Reference] {s : Duo State} {δ : 𝓡}
variable {θ : 𝓡} (hs : Within s δ) (hθ : ‖δ‖ < ‖θ‖) (hle : ‖θ‖ ≤ 1)
include hs hθ hle

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {a : Tile X} [Panel a] {f : State → Packet a}

private theorem cover {c} (hc : 0 ≤ c) (hu : c ≤ 1)
    (hf : ∀ w, RigOn f (region w))
    (hm : ∀ w, ∀ t ∈ region w, Good w (f t) ∧ WOver (f t) tWeight univ (.const c)) :
    Covered f s c ‖θ‖ := by
  let v := fun w => f (s w)
  let y : Duo (Packet a) := fun _ => f origin
  have hy : Fits y c :=
    .const (hm _ _ (hs.seed .dry)).1 (hm _ _ (hs.seed .dry)).2
  have d : Fits (v - y) (‖θ‖ * c) := by
    have h := duo_schwarz (x := s)
      (b := fun w => {z | Good w z ∧ WOver z tWeight univ (.const c)})
      (fun _ => box_region _)
      (fun _ => isBox_good_wOver _ hc) (fun _ => hf _) (fun _ _ ht => hm _ _ ht)
      hs.radius hθ hs.seed hs.diff
    obtain ⟨x, hx, ex⟩ := h
    rw [← show θ • x = v - y from ex]
    exact (fits_iff_duo.mpr hx).smul θ

  refine ⟨?_, d.mono (mul_le_of_le_one_right (norm_nonneg _) hu)⟩
  simpa using (d.add hy).mono (max_le (mul_le_of_le_one_left hc hle) (le_refl _))

private theorem cover_small (hf : ∀ w, RigOn f (region w))
    (hm : ∀ w, ∀ t ∈ region w, Small w (f t)) :
    Covered f s (Real.exp (-0.30)) ‖θ‖ :=
  cover hs hθ hle (by cost_le) (by cost_le) hf fun w t ht =>
    ⟨(hm w t ht).good, (hm w t ht).bound.mono (by cost_le)⟩

end

variable [Vacuum] [ExteriorPotential.API] [BoreLaw]

theorem bounds_within : Bounds s ‖θ‖ where
  valid w := region_valid _ _ (hs.region w)
  diY := cover_small hs hθ hle (fun _ => State.rig_diY)
    fun _ _ h => (region_bore h).1.diY
  iF := cover_small hs hθ hle (fun _ => State.rig_iF)
    fun _ _ h => (region_bore h).1.iF
  bore := cover_small hs hθ hle (fun _ => State.rig_bore (region_valid _))
    fun _ _ h => (region_bore h).1.bore
  dip := cover_small hs hθ hle (fun _ => State.rig_dip (region_valid _))
    fun _ _ h => (region_bore h).1.dip
  dY b := cover_small hs hθ hle (fun _ => State.rig_dY b)
    fun _ _ h => ((region_bore h).2 b).1
  p b := cover_small hs hθ hle (fun _ => State.rig_p (region_valid _) b)
    fun _ _ h => ((region_bore h).2 b).2
  elastic := cover_small hs hθ hle (fun w => (RigOn.id (s := region w)).snd.snd)
    fun _ _ h => ⟨h.2.2.1, h.2.2.2⟩
  gr := cover hs hθ hle zero_le_one le_rfl
    (fun w => (RigOn.id (s := region w)).fst.snd.snd)
    fun _ _ h => ⟨⟨h.1.gr.macro, h.1.gr.silent, h.1.gr_real⟩, h.1.gr.over_one⟩

end

theorem formLaw :
    WStep (ReferenceLaw ElasticOpLaw ExteriorPotential.API BoreLaw) (: FormLaw) := by
  filter_upwards
  intros
  refine ⟨fun {_} hi {_} hr => ?_⟩
  rw [← norm_cpowN]
  exact bounds_within (δ := cpowN (-5e3))
    (within_form (by cost_le) (by cost_le) hi hr) (by cost_le) (by cost_le)

theorem fullBounds :
    WStep (ReferenceLaw ElasticOpLaw ExteriorPotential.API BoreLaw SolvedLaw)
      (: FullBounds) := by
  filter_upwards
  intros
  refine ⟨fun {_} hs => ?_⟩
  have h := SolvedLaw.solved hs
  rw [← norm_cpowN, ← h.form]
  exact bounds_within (δ := cpowN (-5e6))
    (within_form (by cost_le) (by cost_le) h.input h.rows) (by cost_le) (by cost_le)

end ElasticDrive

/-!
## Persistence of control

We tuned the pressure and jets for the masked solution. We show
that mismatch and jet controls persist upon extension through the
wake, by localization. Thus even for the full solution we have the
exact cancellation `ResonanceTuning.Tuned.vanish` (and, when narrow, exact
zero mismatch as packet) and exact readings `Rectification.StateReads`.
-/

section

variable [Scale]

theorem Packet.Agree.readProbe [Meters] [MetersLaw] {f g : Skt}
    (h : Agree (Column front) f g) {d} (l : ObsKey d) :
    readProbe l f = readProbe l g := by
  rw [← sub_eq_zero, ← map_sub]
  apply TrigonometricField.ext
  intro t ht
  rw [readProbe_apply, TrigonometricField.zero_apply, ← norm_le_zero_iff]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg le_rfl
  intro i
  apply probe_local _ _ ht
  intro z hz
  have a : z ∈ front := fun hw => not_lt_of_ge (hz.trans (by cost_le)) hw.1
  rw [Pack.sub_apply, TrigonometricField.sub_apply, h i _ ⟨ht, trivial⟩ a, sub_self, norm_zero]

end

namespace ElasticDrive
open BoreBounds

section

variable [Scale] [Vacuum] [ExteriorPotential.Join]

theorem State.Match.same {s t : State} (h : s.Match front t)
    {w} (hs : Edge w s) (ht : Edge w t) : s.mismatch = t.mismatch := by
  have g := h.mismatch stable_front hs.valid ht.valid
  rw [← hs.kp, ← ht.kp, ← sub_eq_zero, ← map_sub]
  apply wake_kp (hs.mismatch.good.sub ht.mismatch.good).macro
  simpa only [sub_self] using g.sub (.refl _ t.mismatch)

variable [Capacity] [Meters] [MetersLaw] [Shade]

theorem State.Match.reads {s t : State} (h : s.Match front t)
    (hs : ExteriorPotential.Valid s.iY) (ht : ExteriorPotential.Valid t.iY)
    {g} (hg : Rectification.StateReads t g) : Rectification.StateReads s g := by
  intro l z hz he
  rw [(h.cvt stable_front hs ht).readProbe]
  exact hg l z hz he

end

theorem exactLaw :
    WStep (ReferenceLaw Rectification.TunedLaw CoreLaw
      CoreLocality BoreLaw ElasticLaw ExteriorPotential.Join)
      (: ExactLaw) := by
  filter_upwards
  intros
  have h := ReferenceLaw.core
  obtain ⟨he, hm⟩ := CoreLaw.solve (direct_mask _) h.trial.input
  constructor
  rw [(CoreLocality.front h hm he.symm).same h.trial.bore.edge hm.trial.bore.edge,
    ReferenceLaw.input]
  exact (Rectification.TunedLaw.tuned (nominal_mem_box .narrow)).exact rfl

theorem flight :
    WStep (Dispatched SolvedLaw ReferenceLaw Rectification.TunedLaw Rectification.ReadLaw CoreLaw
      BoreLaw ElasticLaw ElasticOpLaw ExteriorPotential.Join MetersLaw) (Flight : ReadFlight) := by
  filter_upwards
  intros
  have reg {s} (hs : Full s) := (SolvedLaw.solved hs).region
  have agree {s} (hs : Full s) := (SolvedLaw.solved hs).masked
  have edge {s} (hs : Full s) (w) := (region_bore (reg hs w)).1
  have directEdge {s} (hs : Full s) (w) :=
    (CoreLaw.solve (direct_mask _) (reg hs w).1).2.trial.bore.edge
  refine ⟨?_, ?_⟩
  · refine {
      tuned := ?_
      same := fun hs w => (agree hs w).same (edge hs w) (directEdge hs w)
      good := fun hs w => (edge hs w).mismatch.good
      kp := fun hs w => (edge hs w).kp }
    rintro _ ⟨q, hq, rfl⟩ w
    rw [Dispatched.input hq]
    exact Rectification.TunedLaw.tuned (Request.OK.arg hq w)
  · constructor
    intro q hq w
    have hs : Full (run q) := ⟨_, hq, rfl⟩
    apply (agree hs w).reads (edge hs w).valid (directEdge hs w).valid
    rw [Dispatched.input hq]
    exact Rectification.ReadLaw.reads (Request.OK.arg hq w)

end ElasticDrive
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
