module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ColumnSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Estimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe

/-!
# Depth balance and clock

This file puts both kinds of estimates (two-time and arc filing,
see Estimates) at the service of column geometry. See:

* `Poise`, proved for the incoming frame here. The depth estimates
  below for the dual, hats and shape then come for free. Used also for
  intermediate frames (Turns).
* `Plot` for the analogous filing. Here we spend width when taking
  denominators.
* `Tick` on a single path, with consequences like the clock's inverse
  Lipschitz bound. Includes verifying mesh adequacy for the column solver.
* `Wide` to initiate a full-history filing ladder. Also `Good.light`:
  when the times under consideration aren't too deep, we can satisfy
  the Light price conditions of that solver.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Balance

/-!
## Depth estimates for the three-column geometry

We use the depth table
```
         x    y    d
  size   2   -1   -1
  dual  -2    1    1
```
meaning powers of depth `R`, with price factors depending only
on older scales. Through fixed-depth pairs this implies analogous
prices for shape.
-/

variable [Scale]

open scoped Rates

/-- One-time version of the depth table. -/
structure Size (A R : ℝ) (m : GramTriple) : Prop where
  price : 1 ≤ A
  depth : 1 ≤ R
  valid : m.Valid
  x : ‖m.x‖ ≤ A * R ^ 2
  y : ‖m.y‖ ≤ A / R
  d : ‖m.d‖ ≤ A / R

/-- Two-time version (δ is time difference). -/
structure Balance (A R : ℝ) (δ : 𝓡) (m n : GramTriple) : Prop where
  price : 1 ≤ A
  depth : 1 ≤ R
  left_valid : m.Valid
  right_valid : n.Valid
  x : charge δ m.x n.x ≤ A * R ^ 2
  y : charge δ m.y n.y ≤ A / R
  d : charge δ m.d n.d ≤ A / R

/-- Balanced at each depth. That is: paying also for first differences
at fixed depth, each leg fits its natural size up to a common cost factor. -/
def Poise (r : Route) (A : ℝ) (f : 𝓡 → GramTriple) : Prop :=
  ∀ ⦃R t u⦄, r.At R t → r.At R u → Balance A R (t - u) (f t) (f u)

variable {A B R : ℝ} {δ : 𝓡} {m n : GramTriple}

namespace Size

variable (h : Size A R m)
include h

theorem ok : 1 ≤ A ∧ 1 ≤ R := ⟨h.price, h.depth⟩

theorem D : ‖m.D‖ ≤ A / R := m.norm_D.le.trans h.d

theorem q : ‖m.q‖ ≤ A * R ^ 2 :=
  m.norm_q.le.trans ((m.norm_proj m.x).trans h.x)

theorem d_low : 1 / (A ^ 2 * R) ≤ ‖m.d‖ := by
  have hc := h.valid.norm_Ω
  unfold GramTriple.Ω at hc
  trop [hc, h.x, h.y, h.ok]

theorem D_low : 1 / (A ^ 2 * R) ≤ ‖m.D‖ := m.norm_D.symm ▸ h.d_low

theorem kx : ‖m.kx‖ ≤ A ^ 2 / R ^ 2 := by
  unfold GramTriple.kx
  trop [h.valid.norm_Ω, h.y, h.d, h.ok]

theorem q_low : R ^ 2 / A ^ 2 ≤ ‖m.q‖ := by
  rw [m.norm_q]
  trop [congrArg norm h.valid.kx_X, h.kx, h.ok]

theorem Q : ‖m.shape.Q‖ ≤ A ^ 4 / R ^ 4 := by
  rw [m.shape_Q_inv]
  trop [h.q_low, h.ok]

theorem Q_low : 1 / (A ^ 2 * R ^ 4) ≤ ‖m.shape.Q‖ := by
  rw [m.shape_Q_inv]
  trop [h.q, h.q_low, h.ok]

theorem r : ‖m.shape.r‖ ≤ A ^ 6 / R ^ 3 := by
  change ‖m.shape.Q / m.D‖ ≤ _
  trop [h.Q, h.D_low, h.ok]

theorem r_low : 1 / (A ^ 3 * R ^ 3) ≤ ‖m.shape.r‖ := by
  change _ ≤ ‖m.shape.Q / m.D‖
  trop [h.Q_low, h.D_low, h.D, h.ok]

theorem η : ‖m.shape.η‖ ≤ A ^ 6 / R ^ 3 := by
  change ‖m.shape.Q * (m.proj m.x ⬝ᵥ m.proj m.y)‖ ≤ _
  trop [h.Q, h.x, h.y, h.ok, m.norm_proj m.x, m.norm_proj m.y]

end Size

namespace Balance

variable (h : Balance A R δ m n)
include h

theorem ok : 1 ≤ A ∧ 1 ≤ R := ⟨h.price, h.depth⟩

theorem mono (ha : A ≤ B) : Balance B R δ m n :=
  ⟨h.price.trans ha, h.depth, h.left_valid, h.right_valid, by trop [ha, h.ok, h.x],
    by trop [ha, h.ok, h.y], by trop [ha, h.ok, h.d]⟩

theorem left : Size A R m :=
  ⟨h.price, h.depth, h.left_valid, fee_left h.x, fee_left h.y, fee_left h.d⟩

theorem right : Size A R n :=
  ⟨h.price, h.depth, h.right_valid, fee_right h.x, fee_right h.y, fee_right h.d⟩

theorem Ω : charge δ m.Ω n.Ω ≤ A ^ 3 := by
  unfold GramTriple.Ω
  trop [h.x, h.y, h.d, h.ok]

theorem kx : charge δ m.kx n.kx ≤ A ^ 5 / R ^ 2 := by
  unfold GramTriple.kx
  trop [h.Ω, h.y, h.d, h.ok]

theorem ky : charge δ m.ky n.ky ≤ A ^ 5 * R := by
  unfold GramTriple.ky
  trop [h.Ω, h.x, h.d, h.ok]

theorem kd : charge δ m.kd n.kd ≤ A ^ 5 * R := by
  unfold GramTriple.kd
  trop [h.Ω, h.x, h.y, h.ok]

theorem proj (u v : AsymptoticVector3) :
    charge δ (m.proj u) (n.proj v) ≤ A ^ 12 * charge δ u v := by
  unfold GramTriple.proj GramTriple.axial
  trop [h.d, h.left.d_low, h.right.d_low, h.ok]

theorem X : charge δ m.X n.X ≤ A ^ 13 * R ^ 2 := by
  unfold GramTriple.X
  trop [h.proj m.x n.x, h.x, h.ok]

theorem Y : charge δ m.Y n.Y ≤ A ^ 13 / R := by
  unfold GramTriple.Y
  trop [h.proj m.y n.y, h.y, h.ok]

theorem D : charge δ m.D n.D ≤ A / R := by unfold GramTriple.D; trop [h.d]

theorem iD : charge δ m.D⁻¹ n.D⁻¹ ≤ A ^ 5 * R := by
  trop [h.D, h.left.D_low, h.right.D_low, h.ok]

theorem q : charge δ m.q n.q ≤ A ^ 13 * R ^ 2 := by unfold GramTriple.q; trop [h.X]

theorem iq : charge δ m.q⁻¹ n.q⁻¹ ≤ A ^ 17 / R ^ 2 := by
  trop [h.q, h.left.q_low, h.right.q_low, h.ok]

theorem Q : charge δ m.shape.Q n.shape.Q ≤ A ^ 34 / R ^ 4 := by
  rw [m.shape_Q_inv, n.shape_Q_inv]
  trop [h.iq, h.ok]

theorem r : charge δ m.shape.r n.shape.r ≤ A ^ 39 / R ^ 3 := by
  change charge _ (m.shape.Q / m.D) (n.shape.Q / n.D) ≤ _
  trop [h.Q, h.iD, h.ok]

theorem η : charge δ m.shape.η n.shape.η ≤ A ^ 60 / R ^ 3 := by
  change charge _ (m.shape.Q * (m.X ⬝ᵥ m.Y)) (n.shape.Q * (n.X ⬝ᵥ n.Y)) ≤ _
  trop [h.Q, h.X, h.Y, h.ok]

theorem hat_x : charge δ m.hat.x n.hat.x ≤ A ^ 30 := by
  change charge _ (m.q⁻¹ • m.X) (n.q⁻¹ • n.X) ≤ _
  trop [h.iq, h.X, h.ok]

theorem hat_y : charge δ m.hat.y n.hat.y ≤ A ^ 39 := by
  change charge _ ((m.Ω / m.D) • (m.d ⨯₃ m.hat.x)) ((n.Ω / n.D) • (n.d ⨯₃ n.hat.x)) ≤ _
  trop [h.Ω, h.iD, h.d, h.hat_x, h.ok]

theorem hat_d : charge δ m.hat.d n.hat.d ≤ A ^ 6 := by
  change charge _ (m.D⁻¹ • m.d) (n.D⁻¹ • n.d) ≤ _
  trop [h.iD, h.d, h.ok]

end Balance

namespace Poise

variable {r : Route} {f : 𝓡 → GramTriple} (h : Poise r A f)
include h

theorem mono (ha : A ≤ B) : Poise r B f :=
  fun _ _ _ ht hu => (h ht hu).mono ha

theorem at_time {t} (ht : t ∈ r.U) : Size A (r.depth t) (f t) :=
  (h (Route.at_depth ht) (Route.at_depth ht)).left

end Poise

/-! ## Geometry filing -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {X₀ : ℕ → Type} [Model X X₀]

/-- Frame field whose basic ingredients for column geometry are filed.
Obtain via `plot_file`: two narrowings to allow denominators and square roots. -/
structure Plot (S : MovingDomain.Sheet X) (f : X → GramTriple) : Prop where
  frame : MovingDomain.HasLineExtensionBound S f
  D : MovingDomain.HasLineExtensionBound S (fun x => (f x).D)
  denom : MovingDomain.HasLineExtensionBound S (fun x => ((f x).d ⬝ᵥ (f x).d)⁻¹)
  q : MovingDomain.HasLineExtensionBound S (fun x => (f x).q)
  Q : MovingDomain.HasLineExtensionBound S (fun x => (f x).shape.Q)

variable {S T : MovingDomain.Sheet X} {f : X → GramTriple}

theorem divide_file {g h : X → 𝓡} (hg : MovingDomain.HasLineExtensionBound S g)
    (hh : MovingDomain.HasLineExtensionBound S (fun x => (h x)⁻¹)) :
    MovingDomain.HasLineExtensionBound S (fun x => g x / h x) := by
  simp only [div_eq_mul_inv]; exact (hg.loan.mul hh.loan).filed

private theorem root_file {g h : X → 𝓡} (hg : MovingDomain.HasLineExtensionBound S g)
    (hh : MovingDomain.HasLineExtensionBound S (fun x => (h x)⁻¹))
    (hs : ∀ x, g x ^ 2 = h x) :
    MovingDomain.HasLineExtensionBound S (fun x => (g x)⁻¹) := by
  refine (divide_file hg hh).congr (fun x _ => ?_)
  dsimp only
  rw [← hs]
  rcases eq_or_ne (g x) 0 with h | h
  · simp [h]
  · field_simp

private theorem proj_file (hf : MovingDomain.HasLineExtensionBound S f)
    (hi : MovingDomain.HasLineExtensionBound S (fun x => ((f x).d ⬝ᵥ (f x).d)⁻¹))
    {g : X → AsymptoticVector3} (hg : MovingDomain.HasLineExtensionBound S g) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).proj (g x)) :=
  let hd : MovingDomain.HasLineExtensionBound S (fun x => (f x).d) := hf.loan.snd.filed
  (hg.loan.sub ((divide_file (hd.loan.dot hg.loan).filed hi).loan.smul hd.loan)).filed

theorem file_Ω (h : MovingDomain.HasLineExtensionBound S f) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).Ω) :=
  let v := h.loan
  (v.fst.fst.dot (v.fst.snd.cross v.snd)).filed

theorem file_kx (h : MovingDomain.HasLineExtensionBound S f) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).kx) :=
  ((file_Ω h).loan.smul (h.loan.fst.snd.cross h.loan.snd)).filed

theorem file_ky (h : MovingDomain.HasLineExtensionBound S f) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).ky) :=
  ((file_Ω h).loan.smul (h.loan.snd.cross h.loan.fst.fst)).filed

theorem file_kd (h : MovingDomain.HasLineExtensionBound S f) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).kd) :=
  ((file_Ω h).loan.smul (h.loan.fst.fst.cross h.loan.fst.snd)).filed

namespace Plot

variable (h : Plot S f)
include h

theorem restrict (ht : T.Sub S) : Plot T f :=
  ⟨h.frame.restrict ht, h.D.restrict ht, h.denom.restrict ht, h.q.restrict ht, h.Q.restrict ht⟩

theorem x : MovingDomain.HasLineExtensionBound S (fun x => (f x).x) := h.frame.loan.fst.fst.filed
theorem y : MovingDomain.HasLineExtensionBound S (fun x => (f x).y) := h.frame.loan.fst.snd.filed
theorem d : MovingDomain.HasLineExtensionBound S (fun x => (f x).d) := h.frame.loan.snd.filed

theorem iD : MovingDomain.HasLineExtensionBound S (fun x => (f x).D⁻¹) :=
    root_file h.D h.denom (fun _ => GramTriple.D_sq _)
theorem iq : MovingDomain.HasLineExtensionBound S (fun x => (f x).q⁻¹) :=
    root_file h.q h.Q (fun _ => GramTriple.q_sq _)

theorem proj {g : X → AsymptoticVector3} (hg : MovingDomain.HasLineExtensionBound S g) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).proj (g x)) := proj_file h.frame h.denom hg

theorem major : MovingDomain.HasLineExtensionBound S (fun x => (f x).X) := h.proj h.x

theorem iQ : MovingDomain.HasLineExtensionBound S (fun x => (f x).shape.Q⁻¹) := by
  change MovingDomain.HasLineExtensionBound S (fun x => (f x).xx⁻¹⁻¹)
  simp only [inv_inv]
  exact (h.major.loan.dot h.major.loan).filed

theorem η : MovingDomain.HasLineExtensionBound S (fun x => (f x).shape.η) :=
  (h.Q.loan.mul (h.major.loan.dot (h.proj h.y).loan)).filed

theorem r : MovingDomain.HasLineExtensionBound S (fun x => (f x).shape.r) := divide_file h.Q h.iD

theorem ir : MovingDomain.HasLineExtensionBound S (fun x => (f x).shape.r⁻¹) := by
  simp only [PlaneKinematics.Shape.r, inv_div]
  exact divide_file h.D h.iQ

theorem hat_x : MovingDomain.HasLineExtensionBound S
    (fun x => (f x).hat.x) := (h.iq.loan.smul h.major.loan).filed

theorem hat_d : MovingDomain.HasLineExtensionBound S
    (fun x => (f x).hat.d) := (h.iD.loan.smul h.d.loan).filed

theorem hat_y : MovingDomain.HasLineExtensionBound S (fun x => (f x).hat.y) :=
  ((divide_file (file_Ω h.frame) h.iD).loan.smul (h.d.loan.cross h.hat_x.loan)).filed

end Plot

private theorem Size.small_denoms {K : ℝ} (h : Size A R m) (hk : (A * R) ^ 4 ≤ K) :
    ‖m.d ⬝ᵥ m.d‖ ∈ Icc K⁻¹ K ∧ ‖m.xx‖ ∈ Icc K⁻¹ K := by
  rw [← m.q_sq]
  exact ⟨⟨by trop [hk, h.ok, h.d_low], by trop [hk, h.ok, h.d]⟩,
    by trop [hk, h.ok, h.q_low], by trop [hk, h.ok, h.q]⟩

theorem plot_file [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] {K : ℝ}
    {U : MovingDomain.Sheet X} (h : Narrow K S T) (h' : Narrow K T U)
    (hf : MovingDomain.HasLineExtensionBound S f)
      (hb : ∀ x ∈ S.dom, ∃ A R, Size A R (f x) ∧ (A * R) ^ 4 ≤ K) :
    Plot U f := by
  have facts (x) (hx : x ∈ S.dom) : (f x).Valid ∧
      ‖(f x).d ⬝ᵥ (f x).d‖ ∈ Icc K⁻¹ K ∧ ‖(f x).xx‖ ∈ Icc K⁻¹ K := by
    obtain ⟨_, _, hs, hk⟩ := hb x hx
    exact And.intro hs.valid (hs.small_denoms hk)
  have hd := (hf.loan.snd.dot hf.loan.snd).filed
  have hdb := fun x hx => (facts x hx).2.1
  have hi := h.inv hd hdb
  have hf' := hf.restrict h.sub
  have hm := (proj_file hf' hi hf'.loan.fst.fst.filed).loan
  have hx : MovingDomain.HasLineExtensionBound T (fun x => (f x).xx) := (hm.dot hm).filed
  have hxb := fun x he => (facts x (h.dom he)).2.2
  exact ⟨hf'.restrict h'.sub,
    (h.root hd (fun x he => (facts x he).1.dd_pos) hdb).restrict h'.sub,
    hi.restrict h'.sub, h'.root hx (fun x he => (facts x (h.dom he)).1.xx_pos) hxb,
    h'.inv hx hxb⟩

theorem file_push {F : X → AsymptoticMatrix3} (hf : MovingDomain.HasLineExtensionBound S f)
    (hF : MovingDomain.HasLineExtensionBound S F) :
    MovingDomain.HasLineExtensionBound S (fun x => (f x).push (F x)) :=
  let u := hf.loan
  let v := hF.loan
  ((v.mulVec u.fst.fst).prod (v.mulVec u.fst.snd) |>.prod (v.mulVec u.snd)).filed

theorem file_inv {F : X → AsymptoticMatrix3} (hF : MovingDomain.HasLineExtensionBound S F)
    (hd : ∀ x ∈ S.dom, (F x).det = 1) : MovingDomain.HasLineExtensionBound S (fun x => (F x)⁻¹) := by
  refine hF.loan.adjugate.filed.congr (fun x hx => ?_)
  simp [Matrix.inv_def, hd x hx]

/-! ## Thin venue of a scene -/

open Filter Topology

namespace Route

def full (r : Route) (δ : ℝ) (W : Set AsymptoticVector3) : Venue := ⟨r.U, δ, W⟩

variable {r : Route} {W : Set AsymptoticVector3} {g : 𝓡 × AsymptoticVector3 → X}

theorem Thin.file (hg : r.Thin W g) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), MovingDomain.HasLineExtensionBound ((r.full δ W).sheet r) g := by
  obtain ⟨d, hd, h⟩ := hg
  have hf : MovingDomain.HasLineExtensionBound ((r.full d W).sheet r) g := h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd)] with δ hδ
  exact hf.restrict (Venue.sub Subset.rfl hδ Subset.rfl)

variable [p : Params]

theorem Good.full_ready (h : r.Good) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (r.full δ (ball 404.5)).Ready r := by
  obtain ⟨d, hd, hm⟩ := h.time
  have hp : 0 < (cost 404.5)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  filter_upwards [Ioc_mem_nhdsGT hd, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)]
    with δ hδ hb
  exact ⟨h.small, h.ord, hδ.1, hb.2, fun t ht v hv => hm t ht v (lt_of_lt_of_le hv hδ.2),
    h.aperture_soft hp le_rfl⟩

end Route

namespace Scene

/-- Single-label input to column solver. -/
def seat (s : Scene) (x : AsymptoticVector3) : Orr.Seat := ⟨s.run.launch, s.frame x, s.grad x⟩

variable [p : Params]

namespace Good

variable {s : Scene} (h : s.Good)
include h

theorem file_frame {a : Venue} (hw : a.ways ⊆ ball 404.5)
    (hf : MovingDomain.HasLineExtensionBound (a.sheet s.run) s.F) :
    MovingDomain.HasLineExtensionBound (a.sheet s.run) (fun p => s.frame p.2 p.1) :=
  file_push ((h.basis.filed.restrict (S := s.run.land a.ways)
    ⟨Subset.rfl, fun _ => hw⟩).comp (a.here s.run)) hf

variable {x : AsymptoticVector3} (hx : x ∈ s.run.Ω)
include hx

theorem valid : (s.basis x).Valid := by rw [GramTriple.Valid, h.orientation x hx]; norm_num

theorem frame_valid {t} (ht : t ∈ s.run.U) : (s.frame x t).Valid :=
  (h.valid hx).push (h.det x hx t ht)

omit hx in
theorem file_grad {a : Venue} (ha : a.Ready s.run) (ht : a.times ⊆ s.run.U)
    (hf : MovingDomain.HasLineExtensionBound (a.sheet s.run) s.F) :
    MovingDomain.HasLineExtensionBound (a.sheet s.run) (fun p => s.grad p.2 p.1) :=
  ((timeDot_hasLineExtensionBound ha.soft.ok hf).loan.matMul
    (file_inv hf (fun _ hp => h.det _ hp.2 _ (ht hp.1))).loan).filed

/-- Single-label regularity for geometry; comes from filing at one thin width. -/
theorem regular : RegularOn (s.path x) s.run.U ∧ RegularOn (s.frame x) s.run.U ∧
    RegularOn (s.grad x) s.run.U := by
  obtain ⟨δ, ha, hf⟩ := (h.run.full_ready.and h.filed.file).exists
  let a := s.run.full δ (ball 404.5)
  have p := a.lane hx
  have k := ha.dial.ok
  exact ⟨(hf.comp p).reg k,
    ((h.file_frame (a := a) Subset.rfl hf).comp p).reg k,
    ((h.file_grad ha Subset.rfl hf).comp p).reg k⟩

theorem cd_path {t} (ht : t ∈ s.run.U) :
    HasRegularDerivAlongAt t 1 (s.path x) (s.grad x t * s.path x t) := by
  refine (((h.regular hx).1.regAt (h.run.openness.mem_nhds ht)).cdat 1).of_eq ?_
  rw [grad, Matrix.mul_assoc, nonsing_inv_mul _ (by simp [h.det x hx t ht]), mul_one]

theorem seat : (s.seat x).Good s.run.U where
  launch := h.run.launch
  open' := h.run.openness
  ord := h.run.ord
  reg := (h.regular hx).2.1
  valid _ := h.frame_valid hx
  reg_grad := (h.regular hx).2.2
  evolution t ht := by
    simp only [Scene.seat, frame, GramTriple.push_mat]
    rw [((h.cd_path hx ht).matMul (.const _)).eqn]
    simp [Matrix.mul_assoc]

private theorem fee_evolve [Separated p] {f : 𝓡 → AsymptoticVector3}
    (hf : RegularOn f s.run.U)
    (hd : ∀ {t}, t ∈ s.run.U → HasRegularDerivAlongAt t 1 f (s.grad x t *ᵥ f t))
    {t u} (ht : s.run.At R t) (hu : s.run.At R u)
    (hb : ∀ v, s.run.At R v → ‖f v‖ ≤ cost 307 * B) :
    fee t u f ≤ cost 307 ^ 2 * B := by
  have bp : 0 ≤ B :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hb t ht)) (by tfast)
  refine h.run.fee_from_dirDerivWithin hf ht hu (fun v hv => by trop [bp, hb v hv]) (fun v hv => ?_)
  rw [(hd hv.mem).eqn]
  trop [(h.sizes x hx v hv.mem).grad, bp, hb v hv]

/-- Balance of the incoming frame. Values are in the hypotheses on
the scene; for the derivatives use evolution and the price on the gradient. -/
theorem poise [Separated p] : Poise s.run (cost 307 ^ 2) (s.frame x) := by
  intro R t u ht hu
  have f := (h.regular hx).2.1
  have g := h.seat hx
  refine ⟨by tfast, h.run.one_le ht, h.frame_valid hx ht.mem, h.frame_valid hx hu.mem,
    ?_, ?_, ?_⟩
  · exact h.fee_evolve hx f.fst.fst (fun he => (g.evolves he).fst.fst)
      ht hu fun v hv => hv.eq ▸ (h.sizes x hx v hv.mem).fst
  · rw [div_eq_mul_inv]
    refine h.fee_evolve hx f.fst.snd (fun he => (g.evolves he).fst.snd)
      ht hu fun v hv => ?_
    rw [← div_eq_mul_inv, ← hv.eq]
    exact (h.sizes x hx v hv.mem).snd
  · rw [div_eq_mul_inv]
    refine h.fee_evolve hx f.snd (fun he => (g.evolves he).snd)
      ht hu fun v hv => ?_
    rw [← div_eq_mul_inv, ← hv.eq]
    exact (h.sizes x hx v hv.mem).ax

end Good
end Scene

end Balance

section Clock

/-!
## The running clock

Geometry of the pre-stroke seat in a scene. In particular
a separated lower estimate on the clock past a gate, and
an inverse Lipschitz estimate from any point with its local depth cost.
-/

variable [Scale]

open scoped Rates

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  {S : Set 𝓡} {f : 𝓡 → X} {a t : 𝓡}

theorem cd_intervalIntegral (ho : IsOpen S) (hs : S.OrdConnected)
    (hf : RegularOn f S) (ha : a ∈ S) (ht : t ∈ S) :
    HasRegularDerivAlongAt t 1 (fun t => intervalIntegral a t f) (f t) :=
  ⟨(hf.intervalIntegral_right ho hs ha).regAt (ho.mem_nhds ht),
    dirDerivWithin_of_hasDerivAt
      ((hasDerivWithinAt_intervalIntegral hs hf.ni ha ht).hasDerivAt (ho.mem_nhds ht))⟩

end

variable [p : Params]

open Orr

/-- Pre-clock geometry at one label. -/
structure Tick (r : Route) (m : Seat) : Prop where
  run : r.Good
  seat : m.Good r.U
  launch : m.launch = r.launch
  poise : Poise r (cost 307 ^ 2) m.frame

theorem Scene.Good.tick [Separated p] {s : Scene} (h : s.Good)
    {x} (hx : x ∈ s.run.Ω) : Tick s.run (s.seat x) :=
  ⟨h.run, h.seat hx, rfl, h.poise hx⟩

omit [Params] in
theorem peak_eq (m : Seat) (L t : 𝓡) : m.peak L t = (m.frame t).shape.η + L * m.time t := rfl

namespace Tick

variable {r : Route} {m : Seat} (h : Tick r m) {R : ℝ} {t u : 𝓡}
include h

theorem time_start : m.time r.launch = 0 := by rw [← h.launch]; exact intervalIntegral_same ..

theorem size (ht : r.At R t) : Size (cost 307 ^ 2) R (m.frame t) := (h.poise ht ht).left

theorem time_bound (ht : r.At R t) :
    ‖m.time t‖ ≤ cost 307 ^ 8 / R ^ 4 := by
  change ‖intervalIntegral m.launch t (fun x => (m.frame x).shape.Q)‖ ≤ _
  rw [h.launch]
  have nq : NearlyInternalOn (fun x => (m.frame x).shape.Q) r.U := h.seat.shape.fst.fst.ni
  refine h.run.intervalIntegral_bound nq h.run.launch ht.mem (fun v hv => ?_)
  have p := h.poise.at_time (h.run.ord.uIcc_subset h.run.launch ht.mem hv)
  trop [h.run.one_le ht, h.run.earlier ht hv, p.Q]

theorem inverse_same (ht : r.At R t) (hu : r.At R u) :
    ‖u - t‖ ≤ cost 307 ^ 4 * R ^ 4 * ‖m.time u - m.time t‖ := by
  refine h.seat.time_lower ht.mem hu.mem (by trop [h.run.one_le ht]) (fun v hv => ?_)
  change _ ≤ _ * ‖(m.frame v).shape.Q‖
  trop [(h.size (h.run.segment ht hu hv)).Q_low, h.run.one_le ht]

variable [Separated p]

/-- Inverse clock estimate even with `u` at a different depth.
Trick: integrate even just to an intermediary time v, near enough to t
to have the same depth. This avoids paying for bad conditioning at
earlier times. -/
theorem inverse (ht : r.At R t) (hu : u ∈ r.U) :
    ‖u - t‖ ≤ cost 307 ^ 6 * R ^ 4 * ‖m.time u - m.time t‖ := by
  let z := (cpowN (p.B 307) ^ 2)⁻¹
  have hz : z ∈ Icc 0 1 := ⟨by tfast, by tfast⟩
  let v := t + z * (u - t)
  have hv : v ∈ uIcc t u := by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨z, hz, rfl⟩
  have hv' := h.run.ord.uIcc_subset ht.mem hu hv
  have hm : ‖m.time v - m.time t‖ ≤ ‖m.time u - m.time t‖ := by
    exact col_span (uIcc_subset_uIcc_left
      ((h.seat.time_mono.mono (h.run.ord.uIcc_subset ht.mem hu)).mapsTo_uIcc hv))
  have hd : ‖v - t‖ = ‖z‖ * ‖u - t‖ := by simp [v, norm_mul]
  have he : r.At R v :=
    ⟨hv', (h.run.flat _ ht.mem _ hv' (by trop [hd, h.run.dist_le hu ht.mem])).trans ht.eq⟩
  trop [h.inverse_same ht he, hm, hd, h.run.one_le ht]

/-- Lower bound on accumulated clock on the suffix after a gate. -/
theorem time_low {a : 𝓡} {q} (g : r.Gate a q) (ht : t ∈ r.U) (he : a ≤ t) :
    1 / (cost 307 ^ 7 * cost (q + 0.05) ^ 4) ≤ ‖m.time t‖ := by
  have hlo := norm_mono h.run.gap_pos.le
    (show r.gap ≤ t - r.launch by
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le]
      exact g.start.le.trans (sub_le_sub_right he _))
  have hi := h.inverse (Route.at_depth ht) h.run.launch
  rw [norm_sub_rev, h.time_start, zero_sub, norm_neg] at hi
  trop [hi, hlo, h.run.gap, h.run.past g ht he, (h.run.depth t ht).1]

theorem skew_bound (ht : t ∈ r.U) : ‖(m.frame t).shape.η‖ ≤ cost 307.5 := by
  have hs := h.poise.at_time ht
  trop [hs.η, hs.depth]

theorem ratio_bound (ht : t ∈ r.U) : ‖(m.frame t).shape.r‖ ≤ cost 307.5 := by
  have hs := h.poise.at_time ht
  trop [hs.r, hs.depth]

theorem clock_bound (ht : t ∈ r.U) : ‖m.time t‖ ≤ cost 307.5 := by
  have hs := Route.at_depth ht
  trop [h.time_bound hs, h.run.one_le hs]

end Tick

omit [Params] in
def Lattice.mesh (l : Lattice) : Mesh := ⟨2 * l.m, l.m⁻¹, some l.ε⟩

namespace Tick

variable [Separated p]
variable {r : Route} {m : Seat} (h : Tick r m)
include h

/-- Pole separation of the reciprocal mesh in both column schedules.
For a pole to be at risk, `r` must be tiny; then depth estimates
put the center near zero relative to any active slope. -/
theorem pole {t L p' : 𝓡} (ht : t ∈ r.U) (hL : ‖L‖ ≤ cost 328.9) (hp : 1 < ‖p'‖) :
    (cost 329)⁻¹ ≤ max ‖m.peak L t - p'‖ ‖(m.frame t).shape.r‖ := by
  have s := Route.at_depth ht
  rw [peak_eq]
  trop [h.skew_bound ht, (h.size s).η, h.time_bound s, (h.size s).r_low,
    h.run.one_le s, hp, hL]

theorem address_bounds {a L p' : 𝓡} (ha : a ∈ r.U) (he : r.plane ≤ a)
    (hl : ‖L‖ ∈ Icc (cost 323) (cost 328.9))
    (hn : 0 ≤ m.Address a L p') (hb : ‖m.Address a L p'‖ ≤ cost 322) :
    1 < ‖p'‖ ∧ ‖p'‖ ≤ cost 329 := by
  have hnz : L ≠ 0 := norm_pos_iff.mp (by trop [hl.1])
  have ht := h.seat.time_strict h.run.launch ha ((h.run.left h.run.plane).trans_le he)
  rw [h.time_start] at ht
  have hlow := norm_mono ht.le (le_add_of_nonneg_right hn)
  have heq : (m.frame a).shape.η + L * (m.time a + m.Address a L p') = p' := by
    rw [Seat.Address, peak_eq, mul_add, mul_div_cancel₀ _ hnz, ← add_assoc, add_sub_cancel]
  rw [← heq]
  exact ⟨by trop [hl.1, h.time_low h.run.plane ha he, hlow, h.skew_bound ha],
    by trop [hl.2, h.clock_bound ha, hb, h.skew_bound ha]⟩

/-- Verify the slope mesh sufficiently resolves the address interval
for the given rates and anchor. Includes pole separation even in the distant past. -/
theorem resolves {l : Lattice} {a : 𝓡} (hl : l.Good) (ha : a ∈ r.U) (he : r.plane ≤ a)
    {c : Beats} (hr : ∀ i ∈ c.keys, ‖c.rate i‖ ∈ Icc (cost 323) (cost 328.9))
    {d : 𝓡} (hd : ‖d‖ ≤ cost 322) :
    Resolves r.U m l.mesh c (fun i => {p | m.Address a (c.rate i) p ∈ Icc 0 d}) (cost 329) := by
  have aux (i) (hi : i ∈ c.keys) (p) (hp : m.Address a (c.rate i) p ∈ Icc 0 d) :=
    h.address_bounds ha he (hr i hi) hp.1 ((norm_mono hp.1 hp.2).trans hd)
  refine ⟨by tfast, inv_pos.mpr hl.pos,
    ?_, fun i hi p hp _ ht => h.pole ht (hr i hi).2 (aux i hi p hp).1, ?_⟩
  · change ‖l.m⁻¹‖ < _
    trop [hl.mesh]
  · intro i hi p hp
    obtain ⟨hlo, hhi⟩ := aux i hi p hp
    change (cost 329)⁻¹ ≤ ‖l.ε - p‖ ∧ ‖l.ε - p‖ ≤ cost 329 ∧
      |(l.ε - p)⁻¹| ≤ 2 * l.m * l.m⁻¹
    rw [_root_.mul_assoc, mul_inv_cancel₀ hl.pos.ne', mul_one]
    exact ⟨by trop [hlo, hl.shift], by trop [hhi, hl.shift],
      (col_lt (by tfast) (by trop [hlo, hl.shift])).le⟩

end Tick

/-! ## Filing ladder: full history -/

namespace Route

/-- Full-history widths for geometry, shrinking as needed when
applying operations such as reciprocal. Until the final estimate
the actual customer widths can stay hidden under the last rung. -/
def stack (r : Route) (δ : ℝ) : Ladder :=
  ⟨r.U, cost 404, δ, (cost 404.5)⁻¹⟩

/-- Spacetime sheets in the ladder. -/
abbrev tier (r : Route) (δ : ℝ) (n : ℕ) := ((r.stack δ).rung n).sheet r

/-- Widths in space alone (independent of route and thin time width). -/
def tierWays (n : ℕ) : Set AsymptoticVector3 := aperture ((cost 404.5)⁻¹ / (cost 404 ^ 2) ^ n)

/-- Final time width. -/
def span (δ : ℝ) := δ / (cost 404 ^ 2) ^ 32

/-- Customer venue after the ladder. -/
def booth (r : Route) (δ : ℝ) := r.full (span δ)

/-- Conditions on space widths; we use isotropic or tips. -/
structure Tests (r : Route) (W : Set AsymptoticVector3) : Prop where
  width : W ⊆ ball 406
  land : Soft (r.land W)

theorem rung_zero (r : Route) (δ : ℝ) : (r.stack δ).rung 0 = r.full δ (ball 404.5) :=
  (r.stack δ).rung_zero

variable {r : Route} {δ : ℝ} {W : Set AsymptoticVector3} [Separated p]

theorem ways_bottom : ball 406 ⊆ tierWays 32 :=
  fun _ hv => lt_of_lt_of_le hv
    (show (cost 406)⁻¹ ≤ (cost 404.5)⁻¹ / (cost 404 ^ 2) ^ 32 by tfast)

theorem ways_anti {i j : ℕ} (he : i ≤ j) : tierWays j ⊆ tierWays i := by
  intro v hv
  change ‖v‖ < _ / _
  exact lt_of_lt_of_le hv (div_le_div_of_nonneg_left (by tfast)
    (pow_pos (by tfast) _) (pow_le_pow_right₀ (by tfast) he))

theorem tests_ways (hs : W ⊆ ball 406) {i} (hi : i ≤ 32) : W ⊆ tierWays i :=
  (hs.trans ways_bottom).trans (ways_anti hi)

theorem ways_top (i : ℕ) : tierWays i ⊆ ball 404.5 :=
  (ways_anti (Nat.zero_le i)).trans (by simp [tierWays]; exact Subset.rfl)

theorem span_le (hd : 0 < δ) : span δ ≤ δ := div_le_self hd.le (by tfast)

theorem Good.stack_ok (h : r.Good) (ha : (r.full δ (ball 404.5)).Ready r) :
    (r.stack δ).OK r :=
  ⟨by change 1 ≤ cost 404; tfast, h.small, h.ord, ha.pos,
    by change 0 < (cost 404.5)⁻¹; tfast,
    ha.span, ha.room, h.room⟩

theorem Good.tip_tests (h : r.Good) : r.Tests tips :=
  ⟨tips_ball, h.tips_soft⟩

theorem Good.ball_tests (h : r.Good) : r.Tests (ball 406) := by
  have hp : 0 < (cost 406)⁻¹ := by tfast
  exact ⟨Subset.rfl, h.aperture_soft hp (by tfast)⟩

end Route

open Route Filter Topology

namespace Scene

/-- Wide enough to file F at the initial rung for this (thin) δ.
Available for all sufficiently small positive δ. -/
structure Wide (s : Scene) (δ : ℝ) : Prop where
  good : s.Good
  stack : (s.run.stack δ).OK s.run
  file : MovingDomain.HasLineExtensionBound (s.run.tier δ 0) s.F

variable [Separated p] {s : Scene} {δ : ℝ} {W : Set AsymptoticVector3}

theorem Good.wide (h : s.Good) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), s.Wide δ := by
  filter_upwards [h.run.full_ready, h.filed.file] with δ ha hf
  exact ⟨h, h.run.stack_ok ha, by rwa [tier, rung_zero]⟩

namespace Wide
variable (h : s.Wide δ)
include h

omit [Separated p] in
theorem pos : 0 < δ := h.stack.span

omit [Separated p] in
theorem booth (hw : s.run.Tests W) : (s.run.booth δ W).Ready s.run :=
  let a := h.stack.ready 32
  ⟨a.small, a.ord, a.pos, a.span, a.room, hw.land⟩

theorem width : span δ ≤ (cost 330)⁻¹ := by
  have hs : δ ≤ 1 := h.stack.short
  exact (div_le_div_of_nonneg_right hs (by tfast)).trans (by tfast)

theorem sub (hw : s.run.Tests W) {i} (hi : i ≤ 32) :
    ((s.run.booth δ W).sheet s.run).Sub (s.run.tier δ i) := by
  have he : ((s.run.booth δ W).sheet s.run).Sub (s.run.tier δ 32) :=
    Venue.sub Subset.rfl le_rfl (hw.width.trans ways_bottom)
  exact ⟨Subset.rfl, fun hx => (he.dir hx).trans ((h.stack.sub hi).dir (he.dom hx))⟩

omit [Separated p] in
theorem file_frame : MovingDomain.HasLineExtensionBound (s.run.tier δ 0) (fun p => s.frame p.2 p.1) :=
  h.good.file_frame (by rw [rung_zero]; exact Subset.rfl) h.file

omit [Separated p] in
theorem file_grad : MovingDomain.HasLineExtensionBound (s.run.tier δ 0) (fun p => s.grad p.2 p.1) :=
  h.good.file_grad (h.stack.ready 0) Subset.rfl h.file

theorem plot : Plot (s.run.tier δ 2) (fun p => s.frame p.2 p.1) := by
  refine plot_file (h.stack.narrow 0) (h.stack.narrow 1) h.file_frame (fun p hp => ?_)
  have ht := (h.good.poise hp.2).at_time hp.1
  exact ⟨_, _, ht, by change _ ≤ cost 404; trop [ht.depth, (h.good.run.depth _ hp.1).2]⟩

theorem file_time : MovingDomain.HasLineExtensionBound (s.run.tier δ 2)
    (fun p => (s.seat p.2).time p.1) :=
  (h.stack.ready 2).primitive h.good.run.launch h.plot.Q

/-- The label variation fees needed across both column orders are
derived uniformly from one rung narrowing. -/
theorem land_shift (hw : W ⊆ ball 406) {f : AsymptoticVector3 → 𝓡}
    (hf : MovingDomain.HasLineExtensionBound (s.run.land (tierWays 2)) f)
      (hb : ∀ x ∈ s.run.Ω, ‖f x‖ ≤ cost 404)
    {c : ℝ} (hc : (cost 404)⁻¹ ≤ c) : Shift (s.run.land W) f c := by
  have hs : (s.run.land W).Sub (s.run.land (tierWays 3)) :=
    ⟨Subset.rfl, fun _ => tests_ways hw (by decide)⟩
  exact fun x v hr => (h.stack.land_narrow 2).shift (show 1 < cost 404 by tfast)
    hf hb hc x v (hs.ray hr)

theorem lapse (hw : W ⊆ ball 406) {t} (ht : t ∈ s.run.U) {c : ℝ} (hc : (cost 404)⁻¹ ≤ c) :
    Shift (s.run.land W) (fun x => ((s.seat x).shape t).Q) c := by
  simp only [Seat.shape, Scene.seat]
  have fq := h.plot.Q.comp (((s.run.stack δ).rung 2).slice s.run ht)
  exact h.land_shift hw fq (fun _ hx => by
    have z := (h.good.poise hx).at_time ht
    trop [z.Q, z.depth]) hc

theorem anchor (hw : W ⊆ ball 406) {t} (ht : t ∈ s.run.U) {l : AsymptoticVector3 → 𝓡}
    (hf : MovingDomain.HasLineExtensionBound (s.run.land (tierWays 2)) l)
      (hb : ∀ x ∈ s.run.Ω, ‖l x‖ ≤ cost 329)
    {c : ℝ} (hc : (cost 404)⁻¹ ≤ c) :
    Fiducial (s.run.land W) t s.seat l c := by
  have fq := ((s.run.stack δ).rung 2).slice s.run ht
  have fp := ((h.plot.η.comp fq).loan.add (hf.loan.mul (h.file_time.comp fq).loan)).filed
  refine ⟨fp.restrict ⟨Subset.rfl, fun _ => tests_ways hw (by decide)⟩,
    h.land_shift hw fp (fun x hx => ?_) hc⟩
  have e := h.good.tick hx
  change ‖((s.seat x).frame t).shape.η + _‖ ≤ _
  trop [e.skew_bound ht, hb x hx, e.clock_bound ht]

end Wide

section

omit [Params] [Separated p]

theorem X_hat (m : Seat) (t : 𝓡) : m.X t = (m.frame t).hat.x := rfl

theorem N_hat (m : Seat) (t : 𝓡) : m.N t = (m.frame t).hat.y := rfl

theorem shape_D (m : GramTriple) : m.shape.D = m.D := rfl

end

/-- Common old-geometry witness for both column orders. -/
theorem Good.light (h : s.Good) {a : Venue} (ha : a.Ready s.run) (ht : a.times ⊆ s.run.U)
    {t} (hta : t ∈ a.times)
    (hp : Plot (a.sheet s.run) (fun p => s.frame p.2 p.1))
    (hg : MovingDomain.HasLineExtensionBound (a.sheet s.run) (fun p => s.grad p.2 p.1))
    {H : ℝ} (hl : cost 307 ^ 200 ≤ H)
    (hd : ∀ t ∈ a.times, s.run.depth t ^ 10 ≤ H) :
    Light (a.run s.run) t s.seat H := by
  have h0 : 0 ≤ H := by trop [hl]
  have data (p) (he : p ∈ (a.sheet s.run).dom) :=
    h.poise he.2 (Route.at_depth (ht he.1)) (Route.at_depth (ht he.1))
  have sk : ∀ x ∈ s.run.Ω, ∀ u ∈ a.times, ‖(s.frame x u).shape.η‖ ≤ H := by
    intro x hx u hu
    have z := (h.poise hx).at_time (ht hu)
    trop [z.η, z.depth, hl]
  have anchor := (hp.η.comp (a.slice s.run hta)).comp (a.here s.run)
  constructor
  · trop [hl]
  all_goals simp only [Seat.shape, Scene.seat, shape_D, X_hat, N_hat]
  · exact ha.soft.pay hp.D h0 (fun _ he => by
      have z := data _ he
      trop [z.left.D, z.depth, hl])
  · exact ha.soft.pay hp.iD h0 (fun _ he => by
      have z := data _ he
      trop [z.left.D_low, z.depth, hl, hd _ he.1])
  · exact ha.soft.pay hp.Q h0 (fun _ he => by
      have z := data _ he
      trop [z.left.Q, z.depth, hl])
  · exact ha.soft.pay hp.iQ h0 (fun _ he => by
      have z := data _ he
      trop [z.left.Q_low, z.depth, hl, hd _ he.1])
  · exact ha.soft.pay (hp.η.loan.sub anchor.loan).filed h0
      (fun _ he => by trop [sk _ he.2 _ he.1, sk _ he.2 _ hta])
  · exact ha.soft.pay hg h0 (fun _ he => by trop [(h.sizes _ he.2 _ (ht he.1)).grad, hl])
  · exact ha.soft.pay hp.hat_x h0 (fun _ he => by trop [fee_left (data _ he).hat_x, hl])
  · exact ha.soft.pay hp.hat_y h0 (fun _ he => by trop [fee_left (data _ he).hat_y, hl])

end Scene

end Clock

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
