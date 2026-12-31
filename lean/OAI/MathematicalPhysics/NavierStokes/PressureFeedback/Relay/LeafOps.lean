module

public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Thicken
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Symbol calculus on deck

Watch extrapolation (slice at one cap); workspace speed limits.
A bound on the span propagates to the collar, and controls jets there too.
Monotonicity API, products, projection and spatial and angle derivatives.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace PressureFeedback.Relay

open AsymptoticField Set Filter MovingDomain
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

open Real (exp)

variable [Scale]

/-! ## Time extrapolation -/

namespace Watch

variable (w : Watch)

theorem span_subset_sea (b : ℝ) : w.span ⊆ w.sea b :=
  subset_thicken (Real.exp_pos _)

theorem sea_subset {w' : Watch} (h : w.span ⊆ w'.span) {b c : ℝ} (hc : c ≤ b) :
    w.sea b ⊆ w'.sea c :=
  thicken_mono (Real.exp_le_exp.mpr (neg_le_neg hc)) h

theorem sea_anti : Antitone w.sea :=
  fun _ _ => w.sea_subset subset_rfl

theorem ball_subset_sea {b : ℝ} {t} (ht : t ∈ w.sea b) :
    Metric.ball t (Real.exp (-b)) ⊆ w.sea b :=
  ball_subset_thicken ht

theorem isOpen_sea (b : ℝ) : IsOpen (w.sea b) :=
  isOpen_thicken

theorem ordConnected_sea (b : ℝ) : OrdConnected (w.sea b) :=
  ordConnected_thicken ordConnected_Icc

/-- Collar scale smaller than the length of the span. -/
@[expose] def full (b : ℝ) : Prop :=
  w.start < w.stop ∧ Real.exp (-b) < ‖w.stop - w.start‖

theorem eventually_full (h : w.start < w.stop) : ∀ᶠ b in atTop, w.full b := by
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually
    (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr h.ne')))] with b hb
  exact ⟨h, hb⟩

namespace full

variable {w} {b : ℝ}

theorem mono {c} (h : w.full b) (hbc : b ≤ c) : w.full c :=
  ⟨h.1, (Real.exp_le_exp.mpr (neg_le_neg hbc)).trans_lt h.2⟩

/-- Derivative steps may be taken on the closed span too. -/
theorem step (h : w.full b) : JetStep w.span (Metric.closedBall 0 (Real.exp (-b))) :=
  JetStep.of_ordConnected ordConnected_Icc fun _ hv =>
    ⟨_, left_mem_Icc.mpr h.1.le, _, right_mem_Icc.mpr h.1.le,
      (mem_closedBall_zero_iff.mp hv).trans h.2.le⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [ModelVectorSpace E E₀] {f : 𝓡 → E} {A C : ℝ}

/-- Extend a bound from the span to the open collar, at one cap only.
Thus also extends identities (take differences). -/
theorem extrapolate (h : w.full b) (hf : RegularOn f (w.sea b))
    (hj : ∀ x ∈ w.sea b, JetBound (Metric.closedBall 0 (Real.exp (-b))) f x C)
    {x} (hx : x ∈ w.span)
    (hA : ∀ y ∈ w.span, ‖y - x‖ < Real.exp (-b) → ‖f y‖ ≤ A)
    (y) (hy : ‖y - x‖ < Real.exp (-b)) : ‖f y‖ ≤ A := by
  let R := Real.exp (-b)
  let U := Metric.ball x R
  have stepU : JetStep (w.span ∩ U) (Metric.closedBall 0 R) := by
    intro z hz v hv r hr hlt
    obtain ⟨t, ht, H⟩ := h.step z hz.1 v hv r hr hlt
    have : ‖v‖ ≤ R := by simpa using hv
    exact ⟨t, ht, fun s hs => ⟨H s hs,
      JetThick.ball x R z hz.2 v this s ((dc_norm_step hs).trans_lt (ht.trans_lt hlt))⟩⟩
  have sub := inter_subset_left (t := U) |>.trans (w.span_subset_sea b)
  have j := hf.interp (w.isOpen_sea b) sub stepU (fun z hz => hj z (sub hz))
    (fun z hz => hA z hz.1 (by rw [← dist_eq_norm]; exact hz.2))
    x ⟨hx, Metric.mem_ball_self (Real.exp_pos _)⟩
  let v := cpowN (-b)
  let t := (y - x) / v
  have hv : ‖v‖ = R := norm_cpowN _
  have hv' : v ∈ Metric.closedBall 0 R := by simp [hv]
  have ht : ‖t‖ < 1 := by
    unfold t
    rw [norm_div, hv]
    exact (div_lt_one (Real.exp_pos _)).mpr hy
  have seg : ∀ s ∈ uIcc 0 t, x + s • v ∈ w.sea b := by
    intro s hs
    refine ⟨x, hx, ?_⟩
    rw [add_sub_cancel_left, norm_smul, hv]
    exact mul_lt_of_lt_one_left (Real.exp_pos _) ((dc_norm_step hs).trans_lt ht)
  have e : y = x + t • v := by
    rw [smul_eq_mul, div_mul_cancel₀ _ (cpowN_pos _).ne', add_sub_cancel]
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have lim := hf.tendsto_taylor_open' (w.isOpen_sea b) e ht seg (fun s hs _ =>
    (hj _ (seg s hs)).bound _ (fun _ hw =>
      (List.mem_replicate.mp hw).2.symm ▸ hv'))
  refine le_of_tendsto lim.norm (Eventually.of_forall fun n =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg j.nonneg (fun k _ => ?_))
  rw [norm_smul, norm_inv, norm_natCast_col k.factorial_ne_zero, inv_one, one_mul]
  exact j.bound _ (fun _ hw => (List.mem_replicate.mp hw).2.symm ▸
    mem_closedBall_zero_iff.mpr hy.le)

end full

end Watch

theorem Desk.zone_subset_area (r : Desk) (b : ℝ) : r.zone ⊆ r.area b :=
  prod_mono (r.span_subset_sea b) subset_rfl

theorem Desk.isOpen_area (r : Desk) (h : IsOpen r.W) (b : ℝ) : IsOpen (r.area b) :=
  (r.isOpen_sea b).prod h

section

variable {b h b' h' : ℝ}

namespace Deck

theorem labels_anti (g : Deck) : Antitone g.labels :=
  fun _ _ hb => prod_mono (g.sea_anti hb) subset_rfl

theorem isOpen_labels (g : Deck) (ho : IsOpen g.W) (b : ℝ) : IsOpen (g.labels b) :=
  (g.isOpen_sea b).prod (ho.prod isOpen_univ)

theorem add_angle_mem_labels (g : Deck) {z} (hz : z ∈ g.labels b) (θ : Ang) :
    z + (0, 0, θ) ∈ g.labels b :=
  ⟨by simpa using hz.1, by simpa using hz.2.1, trivial⟩

end Deck

section Geometry

/-! ## Directions and symbols -/

variable [Params]

theorem dirs_nhds : dirs b h ∈ 𝓝 (0 : Tx) := by
  have h₁ : ∀ᶠ z : Tx in 𝓝 0, ‖z.1‖ ≤ exp (-b) :=
    (continuous_fst.norm.continuousAt.eventually
      (ge_mem_nhds (by simpa using Real.exp_pos _)))
  have h₂ (j : Fin 3) : ∀ᶠ z : Tx in 𝓝 0,
      ‖z.2 j‖ ≤ exp (-(if j = 2 then h else horiz)) :=
    (show Continuous (fun z : Tx => ‖z.2 j‖) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using Real.exp_pos _))
  exact h₁.and (eventually_all.mpr h₂)

theorem Deck.cap_nhds : cap b h ∈ 𝓝 (0 : Pt) := by
  have h₁ : ∀ᶠ z : Pt in 𝓝 0, (z.1, z.2.1) ∈ dirs b h :=
    (show Continuous (fun z : Pt => (z.1, z.2.1)) by fun_prop).continuousAt.eventually
      (show ∀ᶠ z in 𝓝 _, z ∈ dirs b h from dirs_nhds)
  have h₂ (j : Index) : ∀ᶠ z : Pt in 𝓝 0, ‖z.2.2 j‖ ≤ exp (-angleRate j) :=
    (show Continuous (fun z : Pt => ‖z.2.2 j‖) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using Real.exp_pos _))
  exact h₁.and (eventually_all.mpr h₂)

theorem dirs_mono (hb : b ≤ b') (hh : h ≤ h') :
    dirs b' h' ⊆ dirs b h := by
  intro v hv
  refine ⟨hv.1.trans (Real.exp_le_exp.mpr (neg_le_neg hb)), fun j =>
    (hv.2 j).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))⟩
  split
  · exact hh
  · exact le_rfl

section

variable {v w : Tx}

theorem dirs_add (hv : v ∈ dirs b h) (hw : w ∈ dirs b h) : v + w ∈ dirs b h :=
  ⟨um_add hv.1 hw.1, fun i => um_add (hv.2 i) (hw.2 i)⟩

theorem dirs_smul (hv : v ∈ dirs b h) {a : 𝓡} (ha : ‖a‖ ≤ 1) : a • v ∈ dirs b h :=
  ⟨um_smul_left ha hv.1, fun i => um_smul_left ha (hv.2 i)⟩

theorem dirs_neg (hv : v ∈ dirs b h) : -v ∈ dirs b h :=
  ⟨(norm_neg _).trans_le hv.1, fun i => (norm_neg _).trans_le (hv.2 i)⟩

theorem dirs_space {x : AsymptoticVector3} {a : ℝ} (hx : ‖x‖ ≤ Real.exp (-a))
    (hh : h ≤ a) (hz : horiz ≤ a) : (0, x) ∈ dirs b h := by
  refine ⟨norm_zero.trans_le (Real.exp_pos _).le, fun i =>
    ((norm_le_pi_norm x i).trans hx).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))⟩
  split
  · exact hh
  · exact hz

end

theorem zero_mem_dirs : (0 : Tx) ∈ dirs b h :=
  ⟨norm_zero.trans_le (Real.exp_pos _).le, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩

namespace Deck

theorem zero_mem_cap : (0 : Pt) ∈ cap b h :=
  ⟨zero_mem_dirs, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩

theorem cap_mono (hb : b ≤ b') (hh : h ≤ h') :
    cap b' h' ⊆ cap b h :=
  fun _ hv => ⟨dirs_mono hb hh hv.1, hv.2⟩

variable {g : Deck}

namespace Symbol

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

variable {f k : Pt → E}

theorem bound (hf : g.Symbol b h f) : ∃ C, ∀ z ∈ g.labels b, ‖f z‖ ≤ C := by
  obtain ⟨_, j⟩ := hf.jet
  exact ⟨_, fun z hz => (j z hz).norm⟩

theorem mono (hf : g.Symbol b h f) (hb : b ≤ b') (hh : h ≤ h') :
    g.Symbol b' h' f where
  reg := hf.reg.mono (g.labels_anti hb)
  jet := hf.jet.imp fun _ j z hz => (j z (g.labels_anti hb hz)).mono_set (cap_mono hb hh)
  periodic i z hz := hf.periodic i z (g.labels_anti hb hz)
  quiet t ht := hf.quiet t (g.sea_anti hb ht)

theorem congr (hf : g.Symbol b h f) (ho : IsOpen g.W) (he : EqOn k f (g.labels b)) :
    g.Symbol b h k where
  reg := hf.reg.congr he
  jet := hf.jet.imp fun _ j z hz =>
    (j z hz).congr (mem_of_superset ((g.isOpen_labels ho b).mem_nhds hz) he)
  periodic _ _ hz := by rw [he hz, he (g.add_angle_mem_labels hz _)]; exact hf.periodic _ _ hz
  quiet _ ht _ hx _ _ := (he ⟨ht, hx.1, trivial⟩).trans
    ((hf.quiet _ ht _ hx _ _).trans (he ⟨ht, hx.1, trivial⟩).symm)

theorem const (c : E) : g.Symbol b h (fun _ => c) where
  reg := .const _
  jet := ⟨_, fun _ _ => .const _⟩
  periodic _ _ _ := rfl
  quiet _ _ _ _ _ _ := rfl

theorem prod {k : Pt → F} (hf : g.Symbol b h f) (hk : g.Symbol b h k) :
    g.Symbol b h (fun z => (f z, k z)) where
  reg := hf.reg.prod hk.reg
  jet := by
    obtain ⟨_, j⟩ := hf.jet
    obtain ⟨_, j'⟩ := hk.jet
    exact ⟨_, fun z hz => (j z hz).prod (j' z hz)⟩
  periodic i z hz := Prod.ext (hf.periodic i z hz) (hk.periodic i z hz)
  quiet _ ht _ hx _ _ := Prod.ext (hf.quiet _ ht _ hx _ _) (hk.quiet _ ht _ hx _ _)

/-- Postcompose a symbol with any operation, checking jets and
regularity but not periodicity and blankness. -/
theorem post (hf : g.Symbol b h f) (r : E → F)
    (hr : RegularOn (fun z => r (f z)) (g.labels b))
    (hj : ∃ C, ∀ z ∈ g.labels b, JetBound (cap b h) (fun u => r (f u)) z C) :
    g.Symbol b h (fun z => r (f z)) where
  reg := hr
  jet := hj
  periodic i z hz := congrArg r (hf.periodic i z hz)
  quiet _ ht _ hx _ _ := congrArg r (hf.quiet _ ht _ hx _ _)

variable [ModelVectorSpace E E₀]

theorem add (hf : g.Symbol b h f) (hk : g.Symbol b h k) :
    g.Symbol b h (fun z => f z + k z) := by
  obtain ⟨_, j⟩ := hf.jet
  obtain ⟨_, j'⟩ := hk.jet
  exact (hf.prod hk).post (fun x => x.1 + x.2) (hf.reg.add hk.reg)
    ⟨_, fun z hz => (j z hz).add (j' z hz)⟩

theorem neg (hf : g.Symbol b h f) : g.Symbol b h (fun z => -f z) :=
  hf.post _ hf.reg.neg (hf.jet.imp fun _ j z hz => (j z hz).neg)

theorem sub (hf : g.Symbol b h f) (hk : g.Symbol b h k) :
    g.Symbol b h (fun z => f z - k z) := by
  simpa only [sub_eq_add_neg] using hf.add hk.neg

theorem smul {r : Pt → 𝓡} (hr : g.Symbol b h r) (hf : g.Symbol b h f) :
    g.Symbol b h (fun z => r z • f z) := by
  obtain ⟨_, j⟩ := hr.jet
  obtain ⟨_, j'⟩ := hf.jet
  exact (hr.prod hf).post (fun x => x.1 • x.2) (hr.reg.smul hf.reg)
    ⟨_, fun z hz => (j z hz).smul (j' z hz)⟩

end Symbol

variable {f k : Pt → AsymptoticVector3}

theorem Vector.mono (hf : g.Vector b h f) (hb : b ≤ b') (hh : h ≤ h') :
    g.Vector b' h' f where
  toSymbol := hf.toSymbol.mono hb hh
  tame z hz := hf.tame z (g.labels_anti hb hz)

theorem Vector.congr (hf : g.Vector b h f) (ho : IsOpen g.W) (he : EqOn k f (g.labels b)) :
    g.Vector b h k where
  toSymbol := hf.toSymbol.congr ho he
  tame z hz := by
    have : cycle k z = cycle f z := funext fun _ => he ⟨hz.1, hz.2.1, trivial⟩
    rw [this]
    exact hf.tame z hz

end Deck

theorem Candidate.mono {g : Deck} {p l} (c : Candidate g b h p l)
    (hb : b ≤ b') (hh : h ≤ h') : Candidate g b' h' p l where
  k := c.k.mono hb hh
  a := c.a.mono hb hh
  core z hz := c.core z (g.labels_anti hb hz)
  div θ t ht := c.div θ t (g.sea_anti hb ht)
  curl θ t ht := c.curl θ t (g.sea_anti hb ht)
  note := c.note

end Geometry

/-! ## Workspace and speed limits -/

variable [p : Params] {c : ℝ}

namespace Ship

variable {S : Set AsymptoticVector3}

theorem Wide.compl (hs : Wide S) : Wide Sᶜ := by
  intro x hx y hy hxy
  have hd : (0, -y) ∈ dirs 0 boom := by simpa using dirs_neg hy
  exact hx (by simpa using hs _ hxy _ hd)

theorem Wide.isOpen (hs : Wide S) : IsOpen S := by
  refine Metric.isOpen_iff.mpr (fun x hx => ⟨_, Real.exp_pos (-(max boom horiz)), ?_⟩)
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  simpa using hs x hx (y - x) (dirs_space hy.le (le_max_left ..) (le_max_right ..))

theorem Wide.isClosed (hs : Wide S) : IsClosed S :=
  isOpen_compl_iff.mp hs.compl.isOpen

theorem Yard.thick {e : Ship} {g : Deck} (y : e.Yard g) (hi : p.B 811 ≤ h) (b) :
    JetThick (g.area b) (dirs b h) := by
  intro z hz v hv a ha
  constructor
  · apply g.ball_subset_sea hz.1
    rw [Metric.mem_ball, dist_eq_norm, Prod.fst_add, add_sub_cancel_left, Prod.smul_fst,
      norm_smul]
    exact (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left (Real.exp_pos _) ha)
  · exact y.rim _ hz.2 _ (dirs_mono le_rfl hi
      ⟨norm_zero.trans_le (Real.exp_pos _).le, (dirs_smul hv ha.le).2⟩)

end Ship

theorem jetTime (b h : ℝ) (x : AsymptoticVector3) (t : 𝓡) :
    PositiveOrderJetBound (Metric.closedBall 0 (Real.exp (-b))) (fun s => (s, x)) t (dirs b h) := by
  let P : Set 𝓡 := Metric.closedBall 0 (Real.exp (-b))
  have hp : 0 ∈ P := Metric.mem_closedBall_self (Real.exp_pos _).le
  refine ((PositiveOrderJetBound.id hp subset_rfl).prod (.const x (mem_singleton 0))).mono ?_
  rintro ⟨a, v⟩ ⟨ha, rfl⟩
  refine ⟨?_, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩
  simpa [P] using ha

namespace Desk

omit [Params] in
theorem area_anti (r : Desk) : Antitone r.area :=
  fun _ _ h => prod_mono (r.sea_anti h) subset_rfl

namespace Speed

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {r : Desk} {f g : Tx → E}

theorem mono (hf : r.Speed b f) (h : b ≤ c) : r.Speed c f where
  reg := hf.reg.mono (r.area_anti h)
  jet := hf.jet.imp (fun _ j z hz => (j z (r.area_anti h hz)).mono_set (dirs_mono h le_rfl))

variable [ModelVectorSpace E E₀]

theorem sub (hf : r.Speed b f) (hg : r.Speed b g) : r.Speed b (f - g) := by
  obtain ⟨_, j⟩ := hf.jet
  obtain ⟨_, k⟩ := hg.jet
  exact ⟨hf.reg.sub hg.reg, _, fun z hz => (j z hz).sub (k z hz)⟩

theorem extrapolate (hf : r.Speed b f) (hb : r.full b)
    {A : ℝ} (ha : ∀ z ∈ r.zone, ‖f z‖ ≤ A) :
    ∀ z ∈ r.area b, ‖f z‖ ≤ A := by
  rintro ⟨t, x⟩ ⟨⟨s, hs, hst⟩, hx⟩
  have reg : RegularOn (fun t => f (t, x)) (r.sea b) :=
    hf.reg.comp (.prod .id (.const x)) (fun _ h => ⟨h, hx⟩)
  obtain ⟨_, j⟩ := hf.jet
  exact hb.extrapolate reg
    (fun u hu => (j (u, x) ⟨hu, hx⟩).comp (f := fun v => (v, x)) (jetTime ..))
    hs (fun u hu _ => ha (u, x) ⟨hu, hx⟩) t hst

theorem sharp (hf : r.Speed b f) (ho : IsOpen r.W)
    (th : JetThick (r.area b) (dirs b vert))
    {A : ℝ} (ha : ∀ z ∈ r.area b, ‖f z‖ ≤ A) :
    ∀ z ∈ r.area b, JetBound (dirs b vert) f z A := by
  obtain ⟨_, j⟩ := hf.jet
  exact hf.reg.interp (r.isOpen_area ho b) subset_rfl th.step j ha

end Speed
end Desk

theorem Ship.Pose.mono {e : Ship} {g : Deck} (s : e.Pose g b) (h : b ≤ c) : e.Pose g c :=
  { s with
    cy := s.cy.mono h
    ry := s.ry.mono h
    place t ht := s.place t (g.sea_anti h ht)
    vol z hz := s.vol z (g.area_anti h hz)
    leaf := s.leaf.mono h le_rfl
    F := s.F.mono h le_rfl
    B := s.B.mono h le_rfl
    jac θ := (s.jac θ).mono (g.area_anti h)
    det q hq := s.det q (g.labels_anti h hq)
    spin θ := (s.spin θ).mono (g.area_anti h)
    flux q hq := s.flux q (g.labels_anti h hq)
    agree t ht := s.agree t (g.sea_anti h ht) }

end

/-! ## Symbol sharpening, operations, and differentiation -/

section

variable [p : Params] {b h : ℝ}
variable {e : Ship} {g : Deck}

theorem Ship.Yard.thick_cap (y : e.Yard g) (hi : p.B 811 ≤ h) (b) :
    JetThick (g.labels b) (Deck.cap b h) := by
  intro x hx d hd a ha
  have u := y.thick hi b (x.1, x.2.1) ⟨hx.1, hx.2.1⟩ _ hd.1 a ha
  exact ⟨u.1, u.2, trivial⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]

omit [Model E E₀] [Params] in
theorem Deck.quiet_dirDerivWithin {f : Pt → E} {U : Set 𝓡} {S : Set AsymptoticVector3}
    (ho : IsOpen U) (hs : IsOpen S)
    (q : ∀ t ∈ U, ∀ x ∈ S, ∀ θ η, f (t, x, θ) = f (t, x, η)) (d : Pt) :
    ∀ t ∈ U, ∀ x ∈ S, ∀ θ η, dirDerivWithin univ d f
      (t, x, θ) = dirDerivWithin univ d f (t, x, η) := by
  intro t ht x hx θ η
  have he : (t, x, θ) = (t, x, η) + ((0, 0, θ - η) : Pt) := by simp
  rw [he, ← dirDerivWithin_comp_add_right]
  refine dirDerivWithin_congr_near ?_ d
  apply mem_of_superset ((ho.prod (hs.prod isOpen_univ)).mem_nhds ⟨ht, hx, trivial⟩)
  rintro ⟨t, x, α⟩ ⟨ht, hx, -⟩
  change f (_ + _) = _
  simpa using q t ht x hx (α + (θ - η)) α

namespace Deck.Symbol

variable {f : Pt → E}

theorem sharpen [ModelVectorSpace E E₀]
    (hf : g.Symbol b h f) (y : e.Yard g) (hi : p.B 811 ≤ h)
    {C : ℝ} (hC : ∀ z ∈ g.labels b, ‖f z‖ ≤ C) :
    ∀ z ∈ g.labels b, JetBound (cap b h) f z C :=
  let ⟨_, j⟩ := hf.jet
  hf.reg.interp (g.isOpen_labels y.space.isOpen _) Subset.rfl (y.thick_cap hi b).step j hC

theorem fst {u : Pt → E × F} (hu : g.Symbol b h u) :
    g.Symbol b h (fun z => (u z).1) :=
  hu.post _ hu.reg.fst (hu.jet.imp fun _ j z hz => (j z hz).fst)

theorem snd {u : Pt → E × F} (hu : g.Symbol b h u) :
    g.Symbol b h (fun z => (u z).2) :=
  hu.post _ hu.reg.snd (hu.jet.imp fun _ j z hz => (j z hz).snd)

theorem apply {ι : Type} [Fintype ι] {u : Pt → ι → E} (hu : g.Symbol b h u) (i : ι) :
    g.Symbol b h (fun z => u z i) :=
  hu.post (· i) (hu.reg.apply i) (hu.jet.imp fun _ j z hz => (j z hz).apply i)

theorem pi {ι : Type} [Fintype ι] {u : Pt → ι → E}
    (hu : ∀ i, g.Symbol b h (fun z => u z i)) :
    g.Symbol b h u where
  reg := .pi (fun i => (hu i).reg)
  jet := by
    choose C j using (fun i => (hu i).jet)
    obtain ⟨M, hM⟩ := (finite_range C).bddAbove
    exact ⟨_, fun z hz => JetBound.pi (le_max_left 0 M) fun i =>
      (j i z hz).mono ((hM (mem_range_self i)).trans (le_max_right ..))⟩
  periodic k z hz := funext (fun i => (hu i).periodic k z hz)
  quiet t ht x hx θ η := funext (fun i => (hu i).quiet t ht x hx θ η)

theorem transpose {m n : Type} [Fintype m] [Fintype n]
    {u : Pt → Matrix m n E} (hu : g.Symbol b h u) :
    g.Symbol b h (fun z => (u z)ᵀ) :=
  hu.post _ hu.reg.transpose (hu.jet.imp fun _ j z hz => (j z hz).transpose)

theorem matMul {l m n : Type} [Fintype l] [Fintype m] [Fintype n]
    {u : Pt → Matrix l m 𝓡} {v : Pt → Matrix m n 𝓡}
    (hu : g.Symbol b h u) (hv : g.Symbol b h v) :
    g.Symbol b h (fun z => u z * v z) :=
  let ⟨_, j⟩ := hu.jet
  let ⟨_, k⟩ := hv.jet
  (hu.prod hv).post (fun q => q.1 * q.2) (hu.reg.matMul hv.reg)
    ⟨_, fun z hz => (j z hz).matMul (k z hz)⟩

variable [ModelVectorSpace E E₀]

theorem sum {ι : Type} (s : Finset ι) {u : ι → Pt → E}
    (hu : ∀ i ∈ s, g.Symbol b h (u i)) :
    g.Symbol b h (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (const (g := g) (b := b) (h := h) (0 : E))
  | @insert i s hin ih =>
    simpa only [Finset.sum_insert hin] using
      (hu i (Finset.mem_insert_self ..)).add (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem slide (hf : g.Symbol b h f) (θ : Ang) :
    g.Symbol b h (fun z => f (z + (0, 0, θ))) where
  reg := hf.reg.comp (RegularOn.id.add (.const _)) (fun _ hz => g.add_angle_mem_labels hz θ)
  jet := hf.jet.imp fun _ j z hz =>
    (j _ (g.add_angle_mem_labels hz θ)).comp (f := fun z => z + (0, 0, θ))
      ((PositiveOrderJetBound.id zero_mem_cap Subset.rfl).add_const _)
  periodic i z hz := by
    rw [add_right_comm]
    exact hf.periodic i _ (g.add_angle_mem_labels hz θ)
  quiet t ht x hx θ₁ θ₂ := by
    simpa using hf.quiet t ht x hx (θ₁ + θ) (θ₂ + θ)

omit [ModelVectorSpace E E₀] in
theorem cd (hf : g.Symbol b h f) (ho : IsOpen g.W) (hc : IsClosed g.lanes) (d : Pt) :
    g.Symbol b h (dirDerivWithin univ d f) where
  reg := hf.reg.cds_univ (g.isOpen_labels ho b) [d]
  jet := by
    obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (cap_nhds (b := b) (h := h))
    obtain ⟨_, j⟩ := hf.jet
    exact ⟨_, fun z hz => (j z hz).dirDerivWithin_of_ball_subset hr hr' d⟩
  periodic i z hz := by
    rw [← dirDerivWithin_comp_add_right]
    exact dirDerivWithin_congr_near
      (mem_of_superset ((g.isOpen_labels ho b).mem_nhds hz)
        (fun _ hz' => hf.periodic i _ hz')) d
  quiet := quiet_dirDerivWithin (g.isOpen_sea b) (ho.sdiff hc) hf.quiet d

end Deck.Symbol

end

/-!
## Rolls and tacks

Calculus at phase sections (including at fixed time). Probe cycles
and preservation of standard probe spectrum by deck derivatives.
-/

namespace Deck

@[expose] def roll (p : Pt) (ξ : 𝓡) : Pt := (p.1, p.2.1, p.2.2 + Pi.single probe ξ)

@[simp] theorem roll_zero (p : Pt) : roll p 0 = p := by simp [roll]

theorem roll_eq (p : Pt) (ξ) : roll p ξ = p + (0, 0, Pi.single probe ξ) := by
  ext <;> simp [roll]

theorem regular_roll : Regular (fun z : Pt × 𝓡 => roll z.1 z.2) := by
  have k : Regular (fun z : Pt × 𝓡 => (Pi.single probe z.2 : Ang)) := by
    have a : Regular (@Prod.snd Pt 𝓡) := RegularOn.id.snd
    simpa [← Pi.single_smul] using a.smul (.const (Pi.single probe 1 : Ang))
  have p₀ : Regular (@Prod.fst Pt 𝓡) := RegularOn.id.fst
  exact p₀.fst.prod (p₀.snd.fst.prod (p₀.snd.snd.add k))

theorem dirDerivWithin_roll {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : Pt → E) (ξ : 𝓡) (p v : Pt) :
    dirDerivWithin univ v (fun z => f (roll z ξ)) p = dirDerivWithin univ v f (roll p ξ) := by
  simp_rw [roll_eq, dirDerivWithin_comp_add_right]

theorem band_cycle_dirDerivWithin {S : Set Pt}
    (ho : IsOpen S)
    (add : ∀ z ∈ S, ∀ θ : Ang, z + (0, 0, θ) ∈ S)
    {f : Pt → 𝓡} (reg : RegularOn f S) (h : ∀ z ∈ S, StdBandR (cycle f z))
    {z} (hz : z ∈ S) (v) :
    StdBandR (cycle (dirDerivWithin univ v f) z) := by
  have r : RegularOn (fun p => f (roll p.1 p.2)) (S ×ˢ univ) :=
    reg.comp (regular_roll.mono (subset_univ _)) (fun _ hp => roll_eq .. ▸ add _ hp.1 _)
  change StdBandR (fun ξ => dirDerivWithin univ v f (roll z ξ))
  simpa only [dirDerivWithin_roll] using
    StdBandR.cd (F := fun z ξ => f (roll z ξ)) ho r h hz v

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {g : Deck}

theorem dirDerivWithin_sect_slice {x} {f : AsymptoticVector3 × Ang → E} (r : Regular g.phase) (θ)
    (hf : RegularAt f (x, g.phase x + θ)) (i) :
    dirDerivWithin univ (asymptoticUnitVec i) (fun y => f (y, g.phase y + θ)) x =
      dirDerivWithin univ (asymptoticUnitVec i, dirDerivWithin univ
        (asymptoticUnitVec i) g.phase x) f (x, g.phase x + θ) := by
  have k := (r.regAt (x := x) univ_mem).add (RegularAt.const θ)
  refine (CDR.dirDerivWithin_comp (f := fun y => (y, g.phase y + θ)) hf.cdr
    (RegularAt.id.prod k).cdr (mapsTo_univ ..) _).trans ?_
  rw [RegularAt.id.cdr.dirDerivWithin_prod k.cdr]
  simp [dirDerivWithin_univ]

/-- Horizontal lift into the phase bundle in the i-th label direction. -/
@[expose] def line (g : Deck) (i : Fin 3) (x : AsymptoticVector3) : Pt :=
  (0, asymptoticUnitVec i, dirDerivWithin univ (asymptoticUnitVec i) g.phase x)

@[expose] def tack (g : Deck) (i) (f : Pt → E) (z : Pt) :=
  dirDerivWithin univ (g.line i z.2.1) f z

section
variable {f : Pt → E} (r : Regular g.phase) (θ : Ang) {t x}
    (hf : RegularAt f (t, x, g.phase x + θ))
include r hf

theorem sect_regular : RegularAt (g.sect θ f) (t, x) := by
  unfold sect
  refine RegularAt.comp (f := fun z : Tx => (z.1, z.2, g.phase z.2 + θ)) hf ?_
  exact RegularAt.id.fst.prod (RegularAt.id.snd.prod
    (((r.regAt univ_mem).comp RegularAt.id.snd).add (.const _)))

theorem sect_time :
    dirDerivWithin univ (1, 0) (g.sect θ f) (t, x) = g.sect θ (dirDerivWithin univ (1, 0) f) (t, x) :=
  ((sect_regular r θ hf).dirDerivWithin_left 1).symm.trans (hf.dirDerivWithin_left 1)

theorem sect_tack (i) :
    dirDerivWithin univ (0, asymptoticUnitVec i) (g.sect θ f) (t, x) = g.sect θ (g.tack i f) (t, x) :=
  ((sect_regular r θ hf).dirDerivWithin_right _).symm.trans <|
    (dirDerivWithin_sect_slice (f := fun z => f (t, z)) r θ
      (hf.comp ((RegularAt.const _).prod .id)) i).trans (hf.dirDerivWithin_right _)
end

omit [Model E E₀] in
theorem tack_eq (f : Pt → E) (i) (z) :
    g.tack i f z = dirDerivWithin univ (0, asymptoticUnitVec i, 0) f z +
      ∑ k : Index, dirDerivWithin univ (asymptoticUnitVec i) g.phase z.2.1 k •
        dirDerivWithin univ (0, 0, Pi.single k 1) f z := by
  have h (v : Ang) : ((0, asymptoticUnitVec i, v) : Pt) =
      (0, asymptoticUnitVec i, 0) + ∑ k : Index, v k • ((0, 0, Pi.single k 1) : Pt) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply, Finset.sum_apply]
  rw [tack, line, h]
  rw [dirDerivWithin_univ, map_add, map_sum]
  simp_rw [map_smul, dirDerivWithin_univ]

theorem Symbol.tack [Params] [ModelVectorSpace E E₀] {f : Pt → E} {b h}
    (hf : g.Symbol b h f) (ho : IsOpen g.W) (hc : IsClosed g.lanes) (i)
    (hs : g.Symbol b h (fun z => AsymptoticField.dirDerivWithin univ
      (asymptoticUnitVec i) g.phase z.2.1)) :
    g.Symbol b h (g.tack i f) := by
  rw [funext (tack_eq f i)]
  exact (hf.cd ho hc _).add (.sum _ fun k _ =>
    .smul (hs.apply k) (hf.cd ho hc _))

end Deck

end PressureFeedback.Relay

end

end OAI.MathematicalPhysics.NavierStokes
