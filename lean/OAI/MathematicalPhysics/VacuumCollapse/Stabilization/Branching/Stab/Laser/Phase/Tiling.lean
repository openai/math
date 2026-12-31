module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase.Slabs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase

/-!
# Periodic slabs and tiling

This sets up a periodic version of `Theory.repair`. With the `long`
application in mind we use the entire slab for the geometry, but
we only ask for the carrier and produce the parametrix on a closed
target in the slab (so this will also serve to prove
`local_parametrix`).

From Hm, [V] L3. Includes:
* jet estimates interface,
* translation lemmas and a general tiling lemma,
* `Isolate.arena` and `halo_arena`: building the geometry and coefficients
  by cutting away whole packets, extending and tiling.
-/

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
open Filter Set MeasureTheory SmoothBranching.WJ SmoothBranching.Ultra SmoothBranching.Gauge

sb_fix_matrix

variable {ι : Type} [Fintype ι]

@[expose] public section

/-! ## Periodic repair -/

def Glass.comp (g : Glass ι) (f : V 4 → V 4) : Glass ι :=
  ⟨g.r ∘ f, g.φ ∘ f, g.g ∘ f, g.μ ∘ f, g.B ∘ f, g.D ∘ f⟩

structure Glass.Repeats (g : Glass ι) : Prop where
  r : Periodic g.r
  φ : Periodic g.φ
  g_ : Periodic g.g
  μ : Periodic g.μ
  B : Periodic g.B
  D : Periodic g.D

structure Plate (s : Scale) (a b : Hy ℝ) (P : Hy (Coeff ι))
    (g : Hy (Glass ι)) (T : Hy (Set (V 4))) : Prop where
  base : ∀ x : Hy (V 4), Ev (x 0 ∈ Icc a b) → Substrate P x
  geo : ∀ x : Hy (V 4), Ev (x 0 ∈ Icc a b) → Geometry s ((P x).a) g x
  power : ∀ x : Hy (V 4), Ev (x 0 ∈ Icc a b ∧ x ∈ T) → Power s P g x

abbrev cell := Zone.torus.cell
abbrev box := Zone.torus.box

/-- The setup for the torus version of `repair`. -/
structure Arena (s : Scale) (a b : Hy ℝ) (P : Hy (Coeff ι))
    (g : Hy (Glass ι)) (T : Hy (Set (V 4))) : Prop extends Plate s a b P g T where
  lt : Ev (a < b)
  per : Ev (Periodic P)
  repeats : Ev g.Repeats
  closed : Ev (IsClosed T)
  sub : Ev (T ⊆ box a b)

structure TorTrial (a : ℝ) (T : Set (V 4)) (u : Field ι) : Prop where
  per : Periodic u
  cd : ∀ x ∈ T, ContDiffAt ℝ 2 u x
  init : ∀ x ∈ T, x 0 = a → j1 u x = 0

structure Player (a b : ℝ) (u : Field ι) : Prop where
  per : Periodic u
  cd : ∀ x, x 0 ∈ Icc a b → ContDiffAt ℝ 6 u x
  init : ∀ x, x 0 = a → j1 u x = 0

/-- Rate for a strongly decaying weight. -/
structure Swift (s : Scale) (ε : Hy ℝ) : Prop where
  neg : Ev (ε < 0)
  fast : 1 ≺ ε
  bound : ε ≲ H s

/-- Periodic version of `repair`. -/
def CanAmend : Prop :=
  ∀ {ι : Type} [Fintype ι] {s : Scale} {a b ε : Hy ℝ} {P : Hy (Coeff ι)}
    {g : Hy (Glass ι)} {T : Hy (Set (V 4))} {u : Hy (Field ι)},
    Arena s a b P g T → Swift s ε → Ev (Player a b u) →
    Pay ε (box a b) (j1 u) 1 → Pay ε (box a b) (principalOp P u) 1 →
    ∃ v : Hy (Field ι), Ev (TorTrial a T v) ∧ Pay ε T (j1 v) s.K ∧
      Tiny ε T (defect s.K P g u v) 1

/-! ## Translation -/

section

variable {x y : V 4} {E F : Type} {f g : V 4 → E}

/-- Same up to translation. -/
def Copies (f : V 4 → E) (x : V 4) (g : V 4 → E) (y : V 4) : Prop :=
  f =ᶠ[𝓝 x] fun t => g (t + (y-x))

namespace Copies

lemma same : Copies f x g x ↔ f =ᶠ[𝓝 x] g := by simp [Copies]

lemma shift (x h : V 4) (f : V 4 → E) :
    Copies (fun t => f (t + h)) x f (x + h) := by simp [Copies]

variable (e : Copies f x g y)
include e

lemma eq : f x = g y := by simpa using Filter.EventuallyEq.eq_of_nhds e

lemma map (k : E → F) : Copies (k ∘ f) x (k ∘ g) y :=
  Filter.EventuallyEq.fun_comp e k

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma cd {n : ℕ∞ω} (c : ContDiffAt ℝ n g y) : ContDiffAt ℝ n f x :=
  ContDiffAt.congr_of_eventuallyEq
    (ContDiffAt.fun_comp x (by simpa) (contDiffAt_id.add contDiffAt_const)) e

omit [NormedSpace ℝ E] in
lemma cont (c : ContinuousAt g y) : ContinuousAt f x :=
  (ContinuousAt.comp (by simpa) (continuousAt_id.add continuousAt_const)).congr
    (Filter.EventuallyEq.symm e)

lemma fd : Copies (fderiv ℝ f) x (fderiv ℝ g) y :=
  (Filter.EventuallyEq.fderiv e).trans (.of_forall fun _ => fderiv_comp_add_right _)

lemma partials (i : Fin 4) : Copies (pd i f) x (pd i g) y :=
  e.fd.map (fun L => L (Pi.single i 1))

lemma grad : Copies (SmoothBranching.grad f) x (SmoothBranching.grad g) y :=
  e.fd.map (fun L i => L (Pi.single i 1))

lemma jet : j1 f x = j1 g y := Prod.ext e.eq e.grad.eq

lemma hess : hess f x = hess g y :=
  funext fun i => funext fun j => ((e.partials j).partials i).eq

lemma jet2 : j2 f x = j2 g y := Prod.ext e.jet e.hess

end Copies

structure BeamCopy (z : Glass ι) (x : V 4) (w : Glass ι) (y : V 4) : Prop where
  φ : Copies z.φ x w.φ y
  g : Copies z.g x w.g y
  μ : Copies z.μ x w.μ y

structure GlassCopy (z : Glass ι) (x : V 4) (w : Glass ι) (y : V 4)
    : Prop extends BeamCopy z x w y where
  r : Copies z.r x w.r y
  B : Copies z.B x w.B y
  D : Copies z.D x w.D y

variable {z w : Glass ι}

omit [Fintype ι] in
lemma BeamCopy.k (e : BeamCopy z x w y) : Copies z.k x w.k y :=
  e.φ.grad.map sp

omit [Fintype ι] in
lemma BeamCopy.eik (e : BeamCopy z x w y) : Copies z.eik x w.eik y := by
  filter_upwards [e.g,e.φ.grad] with t hg hp
  simp only [Glass.eik,hg,hp]

end

section

variable {s : Scale} {A G : Hy (Mat 4 4)} {z w : Hy (Glass ι)}
  {P Q : Hy (Coeff ι)} {x y : Hy (V 4)}

lemma transfer_bound {a b c : Hy ℝ} (h : b ≲ c) (e : Ev (a = b)) : a ≲ c :=
  h.congr (e.mono Eq.symm) (.of_forall rfl)

lemma transfer_norm {E : Type} [Norm E] {f g : Hy E} {c : Hy ℝ}
    (h : ‖g‖ ≲ c) (e : Ev (f = g)) : ‖f‖ ≲ c :=
  transfer_bound h (e.mono (congrArg (‖·‖)))

lemma Sound.copy (h : Sound G) (e : Ev (A = G)) : Sound A where
  good := filter_all _ => ¡e ▸ ¡h.good
  limit := h.limit.imp fun _ p => ⟨p.1,p.2.congr (e.mono Eq.symm)⟩

lemma Substrate.copy (h : Substrate Q y) (e : Ev (Copies P x Q y)) :
    Substrate P x where
  cd := filter_all _ => (¡e).cd ¡h.cd
  sound := h.sound.copy (e.mono fun c => (c.map LC.a).eq)
  grad_a := transfer_norm h.grad_a (e.mono fun c => (c.map LC.a).grad.eq)
  b := transfer_norm h.b (e.mono fun c => (c.map LC.b).eq)

lemma Beam.copy {strict : Prop} (h : Beam s G w y strict)
    (eg : Ev (A = G)) (e : Ev (BeamCopy z x w y)) :
    Beam s A z x strict where
  cdφ := filter_all _ => (¡e).φ.cd ¡h.cdφ
  cdg := filter_all _ => (¡e).g.cd ¡h.cdg
  cdμ := filter_all _ => (¡e).μ.cd ¡h.cdμ
  gradφ := transfer_norm h.gradφ (e.mono fun c => c.φ.grad.jet2)
  lowg := transfer_norm h.lowg (e.mono fun c => c.g.grad.eq)
  g := transfer_norm h.g (e.mono fun c => c.g.jet2)
  μ := transfer_norm h.μ (e.mono fun c => c.μ.jet2)
  good := filter_all _ => (¡e).g.eq ▸ ¡h.good
  close := transfer_norm h.close (filter_all _ => congrArg₂ _ (¡e).g.eq ¡eg)
  eik := transfer_norm h.eik (e.mono fun c => c.eik.jet)
  nonzero := h.nonzero.congr (.of_forall rfl) (e.mono fun c => by rw [c.k.eq])
  angular t Y Z l r := (h.angular t Y Z
    (filter_all _ => (¡e).k.eq ▸ ¡l)
    (filter_all _ => (¡e).k.eq ▸ ¡r)).congr
      (e.mono fun c => by rw [c.k.fd.eq])
      (e.mono fun c => by rw [c.k.eq])

lemma Geometry.copy (h : Geometry s G w y)
    (eg : Ev (A = G)) (e : Ev (GlassCopy z x w y)) :
    Geometry s A z x where
  cdr := filter_all _ => (¡e).r.cd ¡h.cdr
  r := transfer_norm h.r (e.mono fun c => c.r.jet2)
  beam l := (h.beam (filter_all _ => (¡e).r.eq ▸ ¡l)).copy eg (e.mono GlassCopy.toBeamCopy)

lemma Power.copy (h : Power s Q w y) (p : Ev (P x = Q y)) (e : Ev (GlassCopy z x w y)) :
    Power s P z x where
  cd := filter_all _ => (¡e).B.cd ¡h.cd
  cont := filter_all _ => (¡e).D.cont ¡h.cont
  support := by
    filter_upwards [h.support,e] with i h c
    simpa only [c.r.eq,c.B.eq,c.D.eq]
  B := transfer_norm h.B (e.mono fun c => c.B.eq)
  D := transfer_norm h.D (e.mono fun c => c.D.eq)
  wave := by
    apply transfer_norm h.wave
    filter_upwards [p,e] with i p c
    simp only [wc,p,c.B.jet2]
  error := transfer_norm h.error (e.mono fun c => by rw [c.B.grad.eq,c.φ.grad.eq,c.D.eq])
  potential := by
    apply transfer_norm h.potential
    filter_upwards [p,e] with i p c
    simp only [Glass.spike,p,c.D.eq,c.μ.eq]

end

/-! ## Tiling -/

section

variable {x : V 4} {q : V 3}

/-- Representative in the unit cube centered at `q`. -/
def rnd (q : V 3) (x : V 4) : Micro.Λ 3 := fun i => ⌊sp x i - q i + 1 / 2⌋

def rep (q : V 3) (x : V 4) : V 4 := x - lattice (rnd q x)

lemma lat_zero : lattice 0 = 0 := by
  ext i
  induction i using Fin.cases <;> simp [lattice,Micro.grid]

lemma lat_add (k l : Micro.Λ 3) : lattice (k+l) = lattice k + lattice l := by
  ext i
  induction i using Fin.cases <;> simp [lattice,Micro.grid]

lemma rep_time (q : V 3) (x : V 4) : rep q x 0 = x 0 := by simp [rep,lattice]

lemma rep_half (q : V 3) (x : V 4) : ‖sp (rep q x) - q‖ ≤ 1/2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  simp only [rep,lattice,sp_sub,sp_tx,Micro.grid,rnd,Pi.sub_apply,Real.norm_eq_abs]
  rw [abs_le]
  constructor
  · linarith [Int.floor_le (sp x i - q i + 1/2)]
  · linarith [Int.lt_floor_add_one (sp x i - q i + 1/2)]

lemma rep_self (h : ‖sp x - q‖ < 1/2) : rep q x = x := by
  have : rnd q x = 0 := by
    ext i
    have l : |sp x i - q i| < 1/2 := (pi_norm_lt_iff (by norm_num)).mp h i
    apply Int.floor_eq_zero_iff.mpr
    constructor <;> linarith [abs_lt.mp l]
  simp [rep,this,lat_zero]

lemma rep_periodic (q : V 3) : Periodic (rep q) := by
  rw [periodic_iff]
  intro x k
  have e : rnd q (x + lattice k) = rnd q x + k := by
    ext i
    simp only [rnd,sp_add,lattice,sp_tx,Pi.add_apply,Micro.grid]
    rw [← Int.floor_add_intCast]
    congr 1
    ring
  simp only [rep,e,lat_add,add_sub_add_right_eq_sub]

lemma grid_small {k : Micro.Λ 3} (h : ‖Micro.grid k‖ < 1) : k = 0 := by
  ext i
  have hi : |(k i : ℝ)| < 1 := (pi_norm_lt_iff zero_lt_one).mp h i
  have l : |k i| < 1 := by exact_mod_cast hi
  change k i = 0
  rw [abs_lt] at l
  omega

variable {E : Type} {f : V 4 → E}

lemma Periodic.minus (h : Periodic f) (x : V 4) (k : Micro.Λ 3) :
    f (x - lattice k) = f x := by
  rw [← periodic_iff.mp h (x - _) k,sub_add_cancel]

lemma Periodic.rep_eq (h : Periodic f) (q : V 3) (x : V 4) : f (rep q x) = f x :=
  h.minus ..

lemma Periodic.comp {F : Type} (h : Periodic f) (g : E → F) : Periodic (g ∘ f) :=
  fun t y k => congrArg g (h t y k)

lemma Periodic.const (a : E) : Periodic (fun _ => a) := fun _ _ _ => rfl

def Seamless (q : V 3) (f : V 4 → E) : Prop :=
  ∃ r < 1/2, ∃ g : V 4 → E, Periodic g ∧ ∀ x, r < ‖sp x - q‖ → f x = g x

lemma Seamless.agree (h : Seamless q f) (hx : ‖sp x - q‖ ≤ 1/2) :
    f ∘ rep q =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,g,hg,eq⟩ := h
  filter_upwards [(continuous_sp.sub continuous_const).norm.continuousAt.eventually
    (gt_mem_nhds (show ‖sp x - q‖ < 1 - r by linarith))] with y hy
  change ‖sp y - q‖ < 1 - r at hy
  change f (rep q y) = _
  by_cases l : ‖sp y - q‖ ≤ r
  · rw [rep_self (lt_of_le_of_lt l hr)]
  by_cases e : ‖sp (rep q y) - q‖ ≤ r
  · have : rnd q y = 0 := by
      apply grid_small
      rw [show Micro.grid (rnd q y) = (sp y - q) - (sp (rep q y) - q) by simp [rep,lattice,sp_sub]]
      exact lt_of_le_of_lt (norm_sub_le ..) (by linarith)
    simp [rep,this,lat_zero]
  rw [eq _ (lt_of_not_ge e), eq _ (lt_of_not_ge l), hg.rep_eq]

def pull (q : V 3) (p : V 4) (x : V 4) := rep q (x + p)

lemma pull_periodic (q : V 3) (p : V 4) : Periodic (pull q p) :=
  periodic_iff.mpr fun x k => by
    unfold pull
    rw [add_right_comm,periodic_iff.mp (rep_periodic q)]

lemma Seamless.pull (h : Seamless q f) (p x : V 4) :
    Copies (f ∘ pull q p) x f (pull q p x) := by
  have t : Tendsto (fun y => y + (rep q (x+p) - x)) (𝓝 x) (𝓝 (rep q (x+p))) := by
    simpa using ((tendsto_id (x := 𝓝 x)).add_const (rep q (x+p) - x))
  filter_upwards [t.eventually (h.agree (rep_half q (x+p)))] with y e
  simp only [Function.comp_apply,Phase.pull] at e ⊢
  rw [← e, show y + (rep q (x+p) - x) = y+p - lattice (rnd q (x+p)) by
    rw [rep]; abel, (rep_periodic q).minus]

lemma Seamless.rep (h : Seamless q f) (x : V 4) :
    Copies (f ∘ rep q) x f (rep q x) := by
  simpa only [show Phase.pull q 0 = Phase.rep q by ext; simp [Phase.pull]] using h.pull 0 x

end

structure Tiles (q : V 3) (P : Coeff ι) (z : Glass ι) : Prop where
  coeff : Seamless q P
  r : Seamless q z.r
  φ : Seamless q z.φ
  g : Seamless q z.g
  μ : Seamless q z.μ
  B : Seamless q z.B
  D : Seamless q z.D

omit [Fintype ι] in
lemma Tiles.copy {q : V 3} {P : Coeff ι} {z : Glass ι}
    (h : Tiles q P z) (p x : V 4) :
    GlassCopy (z.comp (pull q p)) x z (pull q p x) :=
  ⟨⟨h.φ.pull p x,h.g.pull p x,h.μ.pull p x⟩,h.r.pull p x,h.B.pull p x,h.D.pull p x⟩

section

variable {s : Scale} {a b a' b' : Hy ℝ}
  {P : Hy (Coeff ι)} {z : Hy (Glass ι)} {T W : Hy (Set (V 4))}
  {q : Hy (V 3)} {p : Hy (V 4)}

theorem Plate.arena (h : Plate s a b P z T) (tile : Ev (Tiles q P z))
    (lt : Ev (a' < b')) (time : Ev (MapsTo (· + p 0) (Icc a' b') (Icc a b)))
    (closed : Ev (IsClosed W)) (sub : Ev (W ⊆ box a' b'))
    (target : Ev (MapsTo (pull q p) W T)) :
    Arena s a' b' (P ∘ pull q p) (z.comp (pull q p)) W := by
  let y (x : Hy (V 4)) : Hy (V 4) := pull q p x
  have ytime (x : Hy (V 4)) (hx : Ev (x 0 ∈ Icc a' b')) : Ev (y x 0 ∈ Icc a b) := by
    filter_upwards [time,hx] with i t hx
    simpa only [y,pull,rep_time,Pi.add_apply] using (t hx)
  refine { lt, closed, sub, per := .of_forall ((pull_periodic q p).comp P)
           repeats := ?_, base := ?_, geo := ?_, power := ?_ }
  · intro x hx
    exact (h.base _ (ytime x hx)).copy (tile.mono fun t => t.coeff.pull p x)
  · intro x hx
    exact (h.geo _ (ytime x hx)).copy (.of_forall rfl) (tile.mono fun t => t.copy p x)
  · intro x hx
    have hp := h.power (y x) ((ytime x (hx.mono And.left)).and
      (filter_all _ => (¡target) (¡hx).2))
    exact hp.copy (.of_forall rfl) (tile.mono fun t => t.copy p x)
  · apply Ev.of_forall
    intro
    have l := pull_periodic q p
    exact ⟨l.comp _,l.comp _,l.comp _,l.comp _,l.comp _,l.comp _⟩

end

section

def center : V 3 := fun _ => 1/2

lemma mem_cell {y : V 3} : y ∈ cell ↔ ‖y - center‖ ≤ 1/2 := by
  change y ∈ Icc 0 1 ↔ _
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  simp only [mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
    ← forall_and, Pi.sub_apply, center, Real.norm_eq_abs, abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith

lemma mem_cell_int {y : V 3} : y ∈ interior cell ↔ ‖y - center‖ < 1/2 := by
  change y ∈ interior (Icc 0 1) ↔ _
  rw [interior_cell, pi_norm_lt_iff (by norm_num)]
  simp only [mem_Ioo,Pi.zero_apply,Pi.one_apply,Pi.sub_apply,center,Real.norm_eq_abs,abs_lt]
  exact forall_congr' fun i => by constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith

lemma box_int {x : V 4} {a b : ℝ} :
    x ∈ interior (box a b) ↔ x 0 ∈ Ioo a b ∧ ‖sp x - center‖ < 1/2 :=
  interior_slab.trans (and_congr_right' mem_cell_int)

lemma rep_box {x : V 4} {a b : ℝ} (h : x 0 ∈ Icc a b) :
    rep center x ∈ box a b :=
  ⟨by simpa only [rep_time], mem_cell.mpr (rep_half ..)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {f : V 4 → E}

lemma Residual.Force.tile (h : Force (box a b) f) :
    Periodic (f ∘ rep center) ∧ ContDiff ℝ ∞ (f ∘ rep center) ∧
    EqOn (f ∘ rep center) f (box a b) := by
  obtain ⟨r,hr,s⟩ : ∃ r < 1/2, ∀ x ∈ tsupport f, ‖sp x - center‖ ≤ r := by
    by_cases ne : (tsupport f).Nonempty
    · obtain ⟨x,hx,m⟩ := h.compact.exists_isMaxOn ne
        ((continuous_sp.sub (continuous_const (y := center))).norm.continuousOn)
      exact ⟨_,(box_int.mp (h.support hx)).2,fun _ hy => m hy⟩
    · exact ⟨0,by norm_num, fun x hx => (ne ⟨x,hx⟩).elim⟩
  have seam : Seamless center f :=
    ⟨r,hr,_,Periodic.const 0, fun x hx => by
      by_contra n
      exact not_le.mpr hx (s x (subset_tsupport _ n))⟩
  exact ⟨(rep_periodic center).comp f, contDiff_iff_contDiffAt.mpr
    (fun x => (seam.rep x).cd (h.cd.contDiffAt)),
    fun _ hx => (seam.agree (mem_cell.mp hx.2)).eq_of_nhds⟩

end

/-! ## Finite jet bounds -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Hy (V 4 → E)} {x : Hy (V 4)} {A : Hy ℝ} {m : ℕ}

lemma jet_grad (h : JetAt .base (m+1) A f x) : JetAt .base m A (grad f) x :=
  JetAt.pi fun i => h.pd i

lemma jet_first (h : JetAt .base (m+1) A f x) : JetAt .base m A (j1 f) x :=
  (h.of_le (.of_forall (Nat.le_succ _))).prodMk (jet_grad h)

lemma jet_second (h : JetAt .base (m+2) A f x) : JetAt .base m A (j2 f) x :=
  (jet_first (h.of_le (.of_forall (Nat.le_succ _)))).prodMk
    (JetAt.pi (p := hess f) fun i => JetAt.pi (p := fun y => hess f y i)
      fun j => (h.pd j).pd i)

lemma j1_of_jet (h : JetAt .base 1 A f x) : ‖j1 f x‖ ≲ A :=
  Budget.bound_base.mp (jet_first (m := 0) h).val

lemma grad_of_jet (h : JetAt .base 1 A f x) : ‖grad f x‖ ≲ A :=
  Budget.bound_base.mp (jet_grad (m := 0) h).val

lemma j2_of_jet (h : JetAt .base 2 A f x) : ‖j2 f x‖ ≲ A :=
  Budget.bound_base.mp (jet_second (m := 0) h).val

lemma jet_of_j1 (c : Ev (ContDiffAt ℝ 1 f x)) (h : ‖j1 f x‖ ≲ A) :
    JetAt .base 1 A f x := by
  refine JetAt.of_pds (by simpa) (fun l hl => Budget.bound_base.mpr
    (.trans (.of_le (.of_forall (norm_nonneg _)) ?_) h)) (.const _)
  filter_upwards [hl] with i hl
  generalize l = L at hl ⊢
  match L with
  | [] => exact norm_fst_le (j1 f x)
  | [a] =>
    exact (norm_le_pi_norm (grad f x) a).trans (norm_snd_le (j1 f x))
  | _::_::_ => simp at hl

lemma jet_of_j2 (c : Ev (ContDiffAt ℝ 2 f x)) (h : ‖j2 f x‖ ≲ A) :
    JetAt .base 2 A f x := by
  refine JetAt.of_pds (by simpa) (fun l hl => Budget.bound_base.mpr
    (.trans (.of_le (.of_forall (norm_nonneg _)) ?_) h)) (.const _)
  filter_upwards [hl] with i hl
  generalize l = L at hl ⊢
  match L with
  | [] => exact (norm_fst_le (j1 f x)).trans (norm_fst_le (j2 f x))
  | [a] =>
    exact (norm_le_pi_norm (grad f x) a).trans
      ((norm_snd_le (j1 f x)).trans (norm_fst_le (j2 f x)))
  | [a,b] =>
    exact (norm_le_pi_norm (hess f x a) b).trans
      ((norm_le_pi_norm (hess f x) a).trans (norm_snd_le (j2 f x)))
  | _::_::_::_ => simp at hl

lemma has_limit [FiniteDimensional ℝ E] {u : Hy E} (h : ‖u‖ ≲ 1) :
    ∃ y : E, Near (𝓝 y) u := by
  have := FiniteDimensional.proper_real E
  obtain ⟨C,_,e⟩ := h
  exact exists_near_of_norm_le (C := C) (e.mono fun l => by simpa using l)

omit [NormedSpace ℝ E] in
lemma near_bdd {u : Hy E} {v : E} (h : Near (𝓝 v) u) : ‖u‖ ≲ 1 := by
  obtain ⟨C,hc,e⟩ := h.bounded
  exact ⟨C,hc,e.mono fun l => by simpa using l.le⟩

lemma jet_post [FiniteDimensional ℝ F] {u : Hy (E → F)} {g : F → G} {y : Hy E}
    (h : JetAt .base m 1 u y) (c : ContDiff ℝ m g) :
    JetAt .base m 1 (g ∘ u) y := by
  obtain ⟨_,l⟩ := has_limit (Budget.bound_base.mp h.val)
  exact h.comp_left (JetAt.of_near c.contDiffAt l) (.const _)

lemma Sound.bdd {u : Hy (Mat 4 4)} (h : Sound u) : ‖u‖ ≲ 1 :=
  let ⟨_,_,l⟩ := h.limit
  near_bdd l

lemma Substrate.first {P : Hy (Coeff ι)} (h : Substrate P x) :
    JetAt .base 1 1 (principal P) x :=
  jet_of_j1 h.cd_a
    (Budget.bound_base.mp
      ((Budget.bound_base.mpr h.sound.bdd).max (Budget.bound_base.mpr h.grad_a)))

end

end

namespace Paste
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow

/-! ## A smooth interpolation of principal matrices -/

def mix {E : Type} [AddCommGroup E] [Module ℝ E] (t : ℝ) (v w : E) : E :=
  t • v + (1-t) • w

def vv (a b : Mat 4 4) : Mat 4 4 :=
  Matrix.vecMulVec (a 0 - b 0) (a 0 - b 0)

/-- Linear interpolation of the time row and the Schur complement. -/
def blend (t : ℝ) (a b : Mat 4 4) : Mat 4 4 :=
  mix t a b + (t*(1-t)) • vv a b

lemma blend_cd {m : ℕ∞ω} :
    ContDiff ℝ m (fun x : ℝ × Mat 4 4 × Mat 4 4 => blend x.1 x.2.1 x.2.2) := by
  unfold blend mix
  refine ((contDiff_fst.smul contDiff_snd.fst).add
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd.snd)).add
      ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).smul ?_)
  exact contDiff_matrix.mpr fun i j =>
    ((contDiff_matrix.mp contDiff_snd.fst 0 i).sub
     (contDiff_matrix.mp contDiff_snd.snd 0 i)).mul
    ((contDiff_matrix.mp contDiff_snd.fst 0 j).sub
     (contDiff_matrix.mp contDiff_snd.snd 0 j))

lemma vv_bil (a b : Mat 4 4) (v : V 4) :
    bil (vv a b) v v = ((a 0) ⬝ᵥ v - (b 0) ⬝ᵥ v)^2 := by
  rw [vv,bil,Matrix.vecMulVec_mulVec,dotProduct_smul]
  rw [dotProduct_comm v,sub_dotProduct,sq]
  rfl

lemma blend_good {a b : Mat 4 4} (ha : GoodA a) (hb : GoodA b)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    GoodA (blend t a b) := by
  let d : V 4 := Pi.single 0 1
  have row : (blend t a b) 0 = t • a 0 + (1-t) • b 0 := by
    ext i
    simp [blend,mix,vv,Matrix.vecMulVec_apply,ha.2,hb.2]
  have zero : blend t a b 0 0 = -1 := by
    rw [row]
    simp [ha.2,hb.2]
    ring
  have dd : bil (blend t a b) d d = -1 := (bil_single ..).trans zero
  refine ⟨Lorentz.of_perp_pos ?_ (dd.trans_lt (by norm_num)) ?_,zero⟩
  · refine ((ha.1.isSymm.smul _).add (hb.1.isSymm.smul _)).add (.smul ?_ _)
    ext i j
    exact mul_comm _ _
  · intro v hv n
    have nr : ¬∃ r : ℝ, v = r • d := by
      rintro ⟨r,rfl⟩
      rw [bil_smul_right,dd] at hv
      simp at hv
      exact n (by rw [hv,zero_smul])
    have pos {c : Mat 4 4} (hc : GoodA c) : 0 < bil c v v + (c 0 ⬝ᵥ v)^2 := by
      have e := (bil_single c 0 0).trans hc.2
      have l := hc.1.cauchy_lt (e.trans_lt (by norm_num)) nr
      rw [e,bil_single_left] at l
      change -1 * _ < (c 0 ⬝ᵥ v)^2 at l
      linarith only [l]
    rw [bil_single_left,Matrix.mulVec,row,add_dotProduct,
      smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hv
    have hp := (convex_Ioi (0 : ℝ)) (pos ha) (pos hb) ht.1
      (sub_nonneg.mpr ht.2) (by ring)
    simp only [smul_eq_mul,Set.mem_Ioi] at hp
    simp only [bil,blend,mix,Matrix.add_mulVec,Matrix.smul_mulVec,
      dotProduct_add,dotProduct_smul,smul_eq_mul]
    rw [show v ⬝ᵥ (vv a b *ᵥ v) = _ from vv_bil ..]
    apply hp.trans_eq
    unfold bil
    linear_combination (t * (a 0 ⬝ᵥ v) + (1-t)*(b 0 ⬝ᵥ v)) * hv

lemma blend_sound {a b : Hy (Mat 4 4)} {t : Hy ℝ} (ha : Sound a) (hb : Sound b)
    (ht : Ev (t ∈ Icc 0 1)) : Sound (blend t a b) where
  good := filter_all _ => blend_good ¡ha.good ¡hb.good ¡ht
  limit := by
    obtain ⟨u,tu,nt⟩ := isCompact_Icc.exists_near ht
    obtain ⟨p,gp,np⟩ := ha.limit
    obtain ⟨q,gq,nq⟩ := hb.limit
    exact ⟨_, blend_good gp gq tu,
      (nt.prodMk (np.prodMk nq)).map_nhds ((blend_cd (m := 1)).continuous.continuousAt)⟩

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mix_self (t : ℝ) (v : E) : mix t v v = v := by
  simp [mix,← add_smul]

lemma mix_bound {t : Hy ℝ} {v w : Hy E} (ht : Ev (t ∈ Icc 0 1))
    (hv : ‖v‖ ≲ 1) (hw : ‖w‖ ≲ 1) : ‖mix t v w‖ ≲ 1 := by
  have l : Ev (‖mix t v w‖ ≤ ‖v‖ + ‖w‖) := by
    filter_upwards [ht] with i ht
    refine (norm_add_le ..).trans ?_
    simp only [norm_smul,Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact add_le_add (mul_le_of_le_one_left (by positivity) ht.2)
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ ht.1))
  ugrow [hv,hw,l]

end

lemma clip_exists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (D : Hy (Set (V 4))) (f : Hy (V 4 → E))
    (h : ∀ x : Hy (V 4), Ev (x ∈ D) → ‖f x‖ ≲ 1) :
    ∃ k : E → E, ContDiff ℝ high k ∧ (∀ u : Hy E, ‖k u‖ ≲ 1) ∧
      ∀ x : Hy (V 4), Ev (x ∈ D) → Ev (k =ᶠ[𝓝 (f x)] id) := by
  obtain ⟨R,⟨C,hc,b⟩,_,u⟩ := Budget.base.uniform (· ∈ D)
    (fun x => ‖f x‖) (fun _ => 1) (fun x hx => Budget.bound_base.mpr (h x hx))
  let φ : ContDiffBump (0 : E) := ⟨C+1,C+2,by positivity,by linarith⟩
  let k := (φ : E → ℝ) • (id : E → E)
  have cd : ContDiff ℝ high k := (φ.contDiff (n := 100000)).smul contDiff_id
  obtain ⟨K,hK⟩ := φ.hasCompactSupport.smul_right.exists_bound_of_continuous cd.continuous
  refine ⟨k,cd,fun _ => .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (hK _))) (.const _),
    fun x hx => ?_⟩
  filter_upwards [b,u,hx] with i b u hx
  simp only [abs_one, mul_one, abs_norm] at b u
  have l : ‖f x‖ < φ.rIn := lt_of_le_of_lt ((u x hx).trans
    ((le_abs_self _).trans b)) (lt_add_one _)
  filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds l)] with v hv
  have t : φ v = 1 := φ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall,dist_zero_right])
  change φ v • v = v
  rw [t,one_smul]

/-! ## Isolating whole packets on a target

We need to extend the good phase geometry globally. The phase itself
need only live in the mask, so we can just taper the mask over the
patch, without constructing an optical function through the whole
space. Potentials are different: cutting off the carrier transversely
need not preserve the crucial subprincipal cancellation in the
`wave` estimate. We thus either

* only ask for `Power` on a target (local case), or
* select whole packets in the middle of the patch (red-ray model).

Unselected packets are discarded; outside them we may need *exact*
agreement with the input, so we clip the potential rather than
replacing it by zero.
-/

structure Data (ι : Type) where
  P : Coeff ι
  Q : Coeff ι
  z : Glass ι
  ρ : V 4 → ℝ
  S : Set (V 4)

abbrev Clip (ι : Type) := Matrix ι ι ℝ → Matrix ι ι ℝ

open scoped Classical
open Real (smoothTransition)

namespace Data

variable (d : Data ι)

def χ (x : V 4) := smoothTransition (3 - d.ρ x)
def θ (x : V 4) := smoothTransition (2*(2 - d.ρ x))

def c (k : Clip ι) (x : V 4) :=
  if x ∈ d.S then (d.P x).c else k (d.P x).c

def cold := {x | d.ρ x < 4 ∧ (1 < d.z.r x ∨ d.P x = d.Q x)}

def M (k : Clip ι) (x : V 4) : LC ι ℝ :=
  (blend (d.χ x) (d.P x).a (d.Q x).a,
    mix (d.χ x) (d.P x).b (d.Q x).b,
    mix (d.χ x) (d.c k x) (d.Q x).c)

def g : Glass ι where
  r x := mix (d.θ x) (d.z.r x) 6
  φ x := if d.ρ x < 3 then d.z.φ x else 0
  g x := if d.ρ x < 3 then d.z.g x else 0
  μ x := if d.ρ x < 3 then d.z.μ x else 0
  B x := if d.ρ x < 3 ∧ x ∈ d.S then d.z.B x else 0
  D x := if d.ρ x < 3 ∧ x ∈ d.S then d.z.D x else 0

end Data

/-- A patch (`ρ < 4`) with a selector. Near a packet point the selector
is clopen, and on the target selected packets are in fact in the center
of the patch (`ρ ≤ 1`). -/
structure Input (s : Scale) (d : Hy (Data ι)) (a b : Hy ℝ) (T : Hy (Set (V 4)))
    (q : Hy (V 3)) : Prop where
  per : Ev (Periodic d.Q)
  mild : ∀ x : Hy (V 4), Substrate d.Q x ∧ ‖(d.Q x).c‖ ≲ 1
  cd : Ev (ContDiff ℝ high d.ρ)
  patch : ∀ x : Hy (V 4), Ev (d.ρ x < 4) →
    Ev (‖sp x - q‖ < 1/3) ∧ ‖j2 d.ρ x‖ ≲ 1 ∧ Lit s d.P d.z x
  select : Ev (∀ x, x 0 ∈ Icc a b → d.ρ x < 4 → d.z.r x ≤ 1 →
    (∀ᶠ y in 𝓝 x, y ∈ d.S ↔ x ∈ d.S) ∧
    (x ∈ d.S → x ∈ T → d.ρ x ≤ 1))

structure Chosen (d : Hy (Data ι)) (k : Clip ι) : Prop where
  cd : ContDiff ℝ high k
  bound : ∀ u : Hy (Matrix ι ι ℝ), ‖k u‖ ≲ 1
  fixes : ∀ x : Hy (V 4), Ev (x ∈ d.cold) → Ev (k =ᶠ[𝓝 (d.P x).c] id)

namespace Data

variable {x : V 4} {d : Data ι} (k : Clip ι)

omit [Fintype ι] in
lemma χ_ok (d : Data ι) (x : V 4) : d.χ x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [Fintype ι] in
lemma χ_one (l : d.ρ x ≤ 2) : d.χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma agrees (l : d.ρ x ≤ 2 ∨ d.P x = d.Q x) (e : d.c k x = (d.P x).c) :
    d.M k x = d.P x := by
  rcases l with l|l
  · simp [M,e,χ_one l,blend,mix,LC.a,LC.b,LC.c]
  · have v : vv (d.Q x).a (d.Q x).a = 0 := by
      ext; simp [vv,Matrix.vecMulVec_apply]
    simp only [M,e,l,blend,v,smul_zero,add_zero,mix_self]

lemma outer (l : 3 ≤ d.ρ x) : d.M k x = d.Q x := by
  have t : d.χ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [M,blend,mix,t,LC.a,LC.b,LC.c]

omit [Fintype ι]
lemma mask_tail (l : 2 ≤ d.ρ x) : d.g.r x = 6 := by
  have t : d.θ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [g,mix,t]

lemma mask_small (h : d.g.r x < 5) : d.ρ x < 2 ∧ d.z.r x < 5 := by
  constructor
  · by_contra! l
    rw [mask_tail l] at h
    norm_num at h
  · have t : d.θ x ∈ Icc 0 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    by_contra! l
    exact not_le.mpr h ((convex_Ici (5 : ℝ)) l (show (6:ℝ) ∈ Ici 5 by norm_num)
      t.1 (sub_nonneg.mpr t.2) (by ring))

lemma beams (n : ∀ᶠ y in 𝓝 x, d.ρ y < 3) :
    BeamCopy d.g x d.z x :=
  ⟨Copies.same.mpr (n.mono fun _ l => ite_eq_left l),
   Copies.same.mpr (n.mono fun _ l => ite_eq_left l),
   Copies.same.mpr (n.mono fun _ l => ite_eq_left l)⟩

lemma copy (c : ContinuousAt d.ρ x) (l : d.ρ x ≤ 1) (n : ∀ᶠ y in 𝓝 x, y ∈ d.S) :
    GlassCopy d.g x d.z x :=
  have u := c.eventually (gt_mem_nhds (show d.ρ x < 3 by linarith))
  ⟨beams u, Copies.same.mpr (by
    filter_upwards [c.eventually (gt_mem_nhds (show d.ρ x < 1.5 by linarith))] with y hy
    have t : d.θ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [g,mix,t]),
   Copies.same.mpr ((u.and n).mono fun _ l => ite_eq_left l),
   Copies.same.mpr ((u.and n).mono fun _ l => ite_eq_left l)⟩

end Data

public lemma zero_spike {z : Glass ι} {x : V 4} (h : z.D x = 0) (K : ℝ) :
    z.spike K x = 0 := by
  ext
  simp [Glass.spike,h]

variable {s : Scale} {x : Hy (V 4)}

public lemma zero_power {z : Hy (Glass ι)} {P : Hy (Coeff ι)}
    (b : Ev (z.B =ᶠ[𝓝 x] 0)) (d : Ev (z.D =ᶠ[𝓝 x] 0)) (c : ‖(P x).c‖ ≲ 1) :
    Power s P z x := by
  have b₀ := b.mono EventuallyEq.eq_of_nhds
  have d₀ := d.mono EventuallyEq.eq_of_nhds
  have zero : ‖(0 : ι → ℝ)‖ ≲ small s := by simp only [norm_zero]; exact .zero
  refine ⟨b.mono (contDiffAt_const.congr_of_eventuallyEq ·),
    d.mono (fun e => continuousAt_const.congr e.symm),
    (b₀.and d₀).mono fun l _ => l, transfer_norm zero b₀, transfer_norm zero d₀,
    transfer_norm zero ?_, transfer_bound .zero ?_, transfer_norm c ?_⟩
  · filter_upwards [b] with i b
    rw [← wc_zero P (x := x)]
    simp only [wc,j2_congr b]
  · filter_upwards [b,d₀] with i b d₀
    have e := (Copies.same.mpr b).grad.eq
    rw [e,d₀,norm_eq_zero]
    ext j
    simp [SmoothBranching.grad,pd]
  · exact d₀.mono fun l => by rw [zero_spike l, sub_zero]

namespace Input

variable {d : Hy (Data ι)} {a b : Hy ℝ} {T : Hy (Set (V 4))}
  {q : Hy (V 3)} (h : Input s d a b T q)

include h

lemma cold_c (e : Ev (x ∈ d.cold)) : ‖(d.P x).c‖ ≲ 1 := by
  rcases ev_or.mp (e.mono And.right) with l|l
  · have p := (h.patch x (e.mono And.left)).2.2.power
    apply transfer_norm p.potential
    filter_upwards [p.support,l] with i t l
    rw [zero_spike (t l).2,sub_zero]
  · exact transfer_norm (h.mild x).2 (l.mono (congrArg LC.c))

lemma exists_clip : ∃ k, Chosen d k :=
  (clip_exists d.cold (fun x => (d.P x).c) (fun _ => h.cold_c)).imp fun _ e =>
    ⟨e.1,e.2.1,e.2.2⟩

lemma tiles (k : Clip ι) : Ev (Tiles q (d.M k) d.g) := by
  have weak : Ev (∀ x, 1/3 < ‖sp x - q‖ → 3 ≤ d.ρ x) := by
    have e : Ev (∀ x, d.ρ x < 4 → ‖sp x - q‖ < 1 / 3) :=
      ev_forall.mpr fun x => ev_imp.mpr fun l => (h.patch x l).1
    filter_upwards [e] with i e x l
    by_contra! f
    exact lt_asymm l (e x (by linarith))
  filter_upwards [weak,h.per] with i e p
  constructor
  · exact ⟨_,by norm_num,_,p,fun x l => Data.outer _ (e x l)⟩
  · exact ⟨1/3,by norm_num,_,Periodic.const 6,
      fun x l => Data.mask_tail ((by norm_num : (2:ℝ) ≤ 3).trans (e x l))⟩
  all_goals
    refine ⟨1/3,by norm_num,_,Periodic.const 0,fun x l => ?_⟩
    simp [Data.g, not_lt.mpr (e x l)]

lemma off (j : Ev (d.ρ x < 4)) (r : Ev (1 < d.z.r x)) :
    Ev (d.g.B =ᶠ[𝓝 x] 0 ∧ d.g.D =ᶠ[𝓝 x] 0) := by
  have u : Ev (∀ x, d.ρ x < 4 → 1 < d.z.r x → d.z.B x = 0 ∧ d.z.D x = 0) :=
    ev_forall.mpr fun x => ev_imp.mpr fun l => (h.patch x l).2.2.power.support
  filter_upwards [j,r,u,h.cd,(h.patch x j).2.2.geo.cdr] with i j r u c cr
  have l := (c.continuous.continuousAt.eventually (gt_mem_nhds j)).and
    (cr.continuousAt.eventually (lt_mem_nhds r))
  constructor <;> filter_upwards [l] with y ly <;>
    simp [Data.g,(u y ly.1 ly.2).1,(u y ly.1 ly.2).2]

lemma far (j : Ev (4 ≤ d.ρ x)) : Ev (∀ᶠ y in 𝓝 x, 3 ≤ d.ρ y) :=
  filter_all _ => (¡h.cd).continuous.continuousAt.eventually
    (le_mem_nhds ((by norm_num : (3:ℝ) < 4).trans_le ¡j))

lemma collar (j : Ev (4 ≤ d.ρ x)) (k : Clip ι) :
    Ev (Copies (d.M k) x d.Q x) :=
  (h.far j).mono fun n => Copies.same.mpr (n.mono fun _ l => Data.outer _ l)

lemma jet (j : Ev (d.ρ x < 4)) : JetAt .base 2 1 d.ρ x :=
  jet_of_j2 (h.cd.mono fun c => (c.of_le (by unfold high; decide)).contDiffAt)
    (h.patch x j).2.1

lemma geo (x : Hy (V 4)) (k : Clip ι) : Geometry s (d.M k x).a d.g x := by
  have big : 1 ≲ H s := by unfold H; ugrow [s.K_pos,s.K_sub]
  have six : JetAt .base 2 (H s) (fun _ => (6 : ℝ)) x :=
    .const (Budget.bound_base.mpr ((Bound.const _).trans big))
  rcases ev_or.mp (.of_forall (le_or_gt 4 (d.ρ x))) with j|j
  · have e : Ev (d.g.r =ᶠ[𝓝 x] fun _ => 6) := (h.far j).mono fun n =>
      n.mono fun _ l => Data.mask_tail ((by norm_num : (2:ℝ) ≤ 3).trans l)
    refine ⟨e.mono fun u => contDiffAt_const.congr_of_eventuallyEq u,
      j2_of_jet (six.congr e),fun l => ?_⟩
    exact False.elim (ev_const.mp (filter_all _ => (not_lt.mpr
      ((by norm_num : (5:ℝ) ≤ 6).trans (¡e).eq_of_nhds.symm.le) ¡l)))
  · have g := (h.patch x j).2.2.geo
    constructor
    · filter_upwards [h.cd,g.cdr] with i c r
      have t : ContDiffAt ℝ 6 d.θ x :=
        (Real.smoothTransition.contDiff (n := 6)).contDiffAt.fun_comp x
          (contDiffAt_const.mul (contDiffAt_const.sub
            (c.of_le (by unfold high; decide)).contDiffAt))
      exact (t.smul r).add ((contDiffAt_const.sub t).smul contDiffAt_const)
    · have t : JetAt .base 2 1 d.θ x :=
        jet_post (g := fun r => smoothTransition (2*(2-r))) (h.jet j)
          ((Real.smoothTransition.contDiff (n := 2)).comp
            (contDiff_const.mul (contDiff_const.sub contDiff_id)))
      have r := jet_of_j2 (g.cdr.mono fun c => c.of_le (by decide)) g.r
      have one : JetAt .base 2 1 (fun _ => (1:ℝ)) x := .const (.const _)
      exact j2_of_jet (((t.smul r (.const _)).add
        ((one.sub t).smul six (.const _))).mono (by simp only [one_mul]; exact .rfl))
    · intro l
      have m := l.mono Data.mask_small
      apply (g.beam (m.mono And.right)).copy
      · filter_upwards [m] with i m
        simp [Data.M,Data.χ_one m.1.le,LC.a,blend,mix]
      · filter_upwards [m,h.cd] with i m c
        exact Data.beams (c.continuous.continuousAt.eventually (gt_mem_nhds
          (m.1.trans (by norm_num))))

variable {k : Clip ι} (hk : Chosen d k)
include hk

lemma cd_c (t : Ev (x 0 ∈ Icc a b)) (j : Ev (d.ρ x < 4)) :
    Ev (ContDiffAt ℝ high (d.c k) x) := by
  have cp : Ev (ContDiffAt ℝ high (fun x => (d.P x).c) x) :=
    (h.patch x j).2.2.base.cd.mono fun c => c.snd.snd
  rcases ev_or.mp (.of_forall (le_or_gt (d.z.r x) 1)) with r|r
  · filter_upwards [t,j,r,h.select,cp] with i t j r s c
    have n := (s x t j r).1
    by_cases a : x ∈ d.S
    · exact c.congr_of_eventuallyEq (n.mono fun _ l => ite_eq_left (l.mpr a))
    · exact (hk.cd.contDiffAt.fun_comp x c).congr_of_eventuallyEq
        (n.mono fun _ l => ite_eq_right (l.not.mpr a))
  · filter_upwards [cp,hk.fixes x (filter_all _ => ⟨¡j,.inl ¡r⟩)] with i c f
    exact c.congr_of_eventuallyEq ((c.continuousAt.eventually f).mono fun _ e =>
      ite_eq_left_iff.mpr fun _ => e)

lemma base (t : Ev (x 0 ∈ Icc a b)) : Substrate (d.M k) x := by
  have q := (h.mild x).1
  rcases ev_or.mp (.of_forall (le_or_gt 4 (d.ρ x))) with j|j
  · exact q.copy (h.collar j k)
  have p := (h.patch x j).2.2.base
  have u : Ev (d.χ x ∈ Icc 0 1) := .of_forall (d.χ_ok x)
  refine ⟨?_,blend_sound p.sound q.sound u,?_, mix_bound u p.b q.b⟩
  · filter_upwards [h.cd,p.cd,q.cd,h.cd_c hk t j] with i cd p q c
    have f : ContDiffAt ℝ high d.χ x :=
      (Real.smoothTransition.contDiff (n := 100000)).contDiffAt.fun_comp x
        (contDiffAt_const.sub cd.contDiffAt)
    have g := contDiffAt_const (c := (1:ℝ)) |>.sub f
    exact (blend_cd.contDiffAt.fun_comp x (f.prodMk (p.fst.prodMk q.fst))).prodMk
      (((f.smul p.snd.fst).add (g.smul q.snd.fst)).prodMk
       ((f.smul c).add (g.smul q.snd.snd)))
  · have f : JetAt .base 1 1 d.χ x :=
      jet_post (g := fun r => smoothTransition (3-r))
        ((h.jet j).of_le (.of_forall (by intro; decide)))
        ((Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id))
    have f' := jet_post (f.prodMk (p.first.prodMk q.first)) blend_cd
    exact grad_of_jet f'

omit h in
lemma fixed (c : Ev (x ∈ d.cold)) : Ev (d.c k x = (d.P x).c) :=
  (hk.fixes x c).mono fun f => ite_eq_left_iff.mpr fun _ => f.eq_of_nhds

lemma power (hx : Ev (x 0 ∈ Icc a b ∧ x ∈ T)) : Power s (d.M k) d.g x := by
  have u : Ev (d.χ x ∈ Icc 0 1) := .of_forall (d.χ_ok x)
  have q := (h.mild x).2
  rcases ev_or.mp (.of_forall (le_or_gt 4 (d.ρ x))) with j|j
  · have n : Ev (∀ᶠ y in 𝓝 x, ¬ (d.ρ y < 3 ∧ y ∈ d.S)) :=
      (h.far j).mono fun l => l.mono fun _ i e => not_lt.mpr i e.1
    exact zero_power (n.mono fun l => l.mono fun _ i => ite_eq_right i)
      (n.mono fun l => l.mono fun _ i => ite_eq_right i)
      (transfer_norm q ((h.collar j k).mono fun c => congrArg LC.c c.eq))
  rcases ev_or.mp (.of_forall (lt_or_ge 1 (d.z.r x))) with r|r
  · have o := h.off j r
    have c : Ev (x ∈ d.cold) := filter_all _ => ⟨¡j,.inl ¡r⟩
    exact zero_power (o.mono And.left) (o.mono And.right)
      (mix_bound u (transfer_norm (h.cold_c c) (fixed hk c)) q)
  by_cases y : Ev (x ∈ d.S)
  · have e : Ev (d.M k x = d.P x ∧ GlassCopy d.g x d.z x) := by
      filter_upwards [hx,h.select,j,r,y,h.cd] with i hx s j r y cd
      obtain ⟨n,w⟩ := s x hx.1 j r
      have l := w y hx.2
      exact ⟨Data.agrees k (.inl (l.trans (by norm_num))) (ite_eq_left y),
        Data.copy cd.continuous.continuousAt l (n.mono fun _ i => i.mpr y)⟩
    exact (h.patch x j).2.2.power.copy (e.mono And.left) (e.mono And.right)
  · have n : Ev (∀ᶠ y in 𝓝 x, ¬ (d.ρ y < 3 ∧ y ∈ d.S)) := by
      filter_upwards [hx,h.select,j,r,ev_not.mpr y] with i hx s j r y
      exact (s x hx.1 j r).1.mono fun _ l e => y (l.mp e.2)
    exact zero_power (n.mono fun l => l.mono fun _ i => ite_eq_right i)
      (n.mono fun l => l.mono fun _ i => ite_eq_right i)
      (mix_bound u (transfer_norm (hk.bound ((d.P x).c))
        ((ev_not.mpr y).mono fun i => ite_eq_right i)) q)

lemma plate : Plate s a b (d.M k) d.g T :=
  ⟨fun _ => h.base hk,fun x _ => h.geo x k,fun _ => h.power hk⟩

omit h in
lemma agrees : Ev (∀ x, ((d.ρ x ≤ 1 ∧ (x ∈ d.S ∨ 1 < d.z.r x)) ∨ d.P x = d.Q x) →
    d.M k x = d.P x) := by
  have f : Ev (∀ x ∈ d.cold, d.c k x = (d.P x).c) :=
    ev_forall.mpr fun _ => ev_imp.mpr (fixed hk)
  filter_upwards [f] with i f x l
  rcases l with ⟨v,y⟩|e
  · apply Data.agrees _ (.inl (v.trans (by norm_num)))
    exact y.elim (fun s => ite_eq_left s) (fun r => f x ⟨by linarith,.inl r⟩)
  · rcases le_or_gt 3 (d.ρ x) with v|v
    · exact (Data.outer _ v).trans e.symm
    · exact Data.agrees _ (.inr e) (f x ⟨by linarith,.inr e⟩)

end Input

end Paste

/-! ## Slabs for the long and local arguments -/

open Paste

section

variable {s : Scale} {P Q : Hy (Coeff ι)} {z : Hy (Glass ι)}
  {a b : Hy ℝ} {ρ : Hy (V 4 → ℝ)} {S : Hy (Set (V 4))}

public theorem Isolate.arena (h : Isolate s P Q z a b ρ S) :
    ∃ (M : Hy (Coeff ι)) (g : Hy (Glass ι)),
      Arena s a b M g (box a b) ∧ Ev (Fits P Q z a b ρ S M) := by
  let d : Hy (Data ι) := ⟨P,Q,z,ρ,S⟩
  have inp : Input s d a b univ 0 :=
    { per := h.per, mild := h.mild, cd := h.cd
      patch := fun x hx => by simpa using h.patch x hx
      select := h.select.mono fun t x hx l r =>
        ⟨(t x hx l r).1,fun y _ => (t x hx l r).2 y⟩ }
  obtain ⟨k,hk⟩ := inp.exists_clip
  have ar := (inp.plate hk).arena (p := 0) (W := box a b)
    (inp.tiles k) h.lt
    (.of_forall fun _ {_} l => by simpa)
    (.of_forall Zone.torus.compact.isClosed)
    (.of_forall (by intro; exact subset_rfl))
    (.of_forall (by intro; exact mapsTo_univ ..))
  refine ⟨_,_,ar,?_⟩
  filter_upwards [Input.agrees hk] with i ag x _ hx
  have rp : rep 0 x = x := rep_self (by rwa [sub_zero])
  simp only [Function.comp_apply,pull,add_zero]
  rw [rp]
  exact ⟨ag x,fun l => Data.outer k ((by norm_num : (3:ℝ) ≤ 4).trans l)⟩

/-- Produces a periodic extension usable on any infinitesimal
target, up to translation by `u`. No need for a packet-free margin. -/
public theorem halo_arena {p : V 4} {W : Hy (Set (V 4))} (u : Hy (V 4))
    (h : ∀ x : Hy (V 4), Near (𝓝 p) x → Lit s P z x)
    (lt : Ev (a < b)) (closed : Ev (IsClosed W)) (sub : Ev (W ⊆ box a b))
    (near : ∀ x : Hy (V 4), Ev (x ∈ W) → Near (𝓝 p) (x + u)) :
    ∃ (M : Hy (Coeff ι)) (g : Hy (Glass ι)),
      Arena s a b M g W ∧ Ev (EqOn M (fun x => P (x + u)) W) := by
  obtain ⟨δ,hδ,lit⟩ := lit_thicken s P z (fun x => dist x p)
    (fun x hx => h x (near_nhds_iff.mpr hx))
  let r := min δ (1/3)
  have nr : 0 < r := lt_min hδ (by norm_num)
  let φ : ContDiffBump p := ⟨r/2,r,half_pos nr,half_lt_self nr⟩
  let f := fun x => 4 - 4 * φ x
  have c : ContDiff ℝ high f :=
    contDiff_const.sub (contDiff_const.mul (φ.contDiff (n := 100000)))
  have rad (x : V 4) (l : f x < 4) : dist x p < r := by
    by_contra! ge
    simp [f,φ.zero_of_le_dist ge] at l
  have space (x : V 4) (l : f x < 4) : ‖sp x - sp p‖ < 1/3 := by
    rw [← dist_eq_norm]
    exact (dist_sp_le ..).trans_lt ((rad x l).trans_le (min_le_right ..))
  let d : Hy (Data ι) := ⟨P,fun _ => ((P p).a,0,0),z,f,univ⟩
  let T := {x | f x ≤ 1}
  have inp : Input s d (a+u 0) (b+u 0) T (sp p) := by
    refine ⟨.of_forall (Periodic.const _), ?_, .of_forall c, ?_, ?_⟩
    · intro x
      refine ⟨⟨.of_forall contDiffAt_const, (h p (.const p)).base.sound, ?_, ?_⟩, ?_⟩
      · apply transfer_bound (.zero)
        apply Ev.of_forall
        intro
        rw [norm_eq_zero]
        funext i
        change pd i (fun _ => (P p).a) x = 0
        simp [pd]
      · exact Bound.const ‖(0 : Fin 4 → Matrix ι ι ℝ)‖
      · exact Bound.const ‖(0 : Matrix ι ι ℝ)‖
    · intro x l
      refine ⟨l.mono (space _), j2_of_jet ?_, lit x ?_⟩
      · exact JetAt.of_compact (isCompact_closedBall p r)
          (fun _ _ => (c.of_le (by unfold high; decide)).contDiffAt)
          (l.mono fun lx => (rad x lx).le)
      · exact l.mono fun lx => (abs_of_nonneg dist_nonneg).trans_lt
          ((rad x lx).trans_le (min_le_left ..))
    · exact .of_forall (fun _ _ _ _ => ⟨.of_forall (fun _ => iff_of_true trivial trivial),
        fun _ i => i⟩)
  obtain ⟨k,hk⟩ := inp.exists_clip
  have m : Ev (∀ x ∈ W, x + u ∈ T ∧ pull (sp p) u x = x + u) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [(near x hx).mem (Metric.closedBall_mem_nhds p φ.rIn_pos)] with i e
    have v : f (x + u) ≤ 1 := by simp [f,φ.one_of_mem_closedBall e]
    exact ⟨v,rep_self ((space _ (v.trans_lt (by norm_num))).trans (by norm_num))⟩
  have ar := (inp.plate hk).arena (p := u) (inp.tiles k) lt
    (.of_forall (by intro i x l; exact ⟨add_le_add l.1 le_rfl,add_le_add l.2 le_rfl⟩))
    closed sub
    (m.mono fun m x hx => by rw [(m x hx).2]; exact (m x hx).1)
  refine ⟨_,_,ar,?_⟩
  filter_upwards [m,Input.agrees hk] with i m ag x hx
  rw [Function.comp_apply,(m x hx).2]
  exact ag _ (.inl ⟨(m x hx).1,.inl trivial⟩)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Phase
