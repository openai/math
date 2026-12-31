module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMOpticCarton
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic

open scoped Names

open_stabilization_methods

/-!
# Source for the kernel estimates

Here we exploit the vacuum equation. Locally our metric increment
is a mask times an exact increment (plus a very small perturbation).
Hence its linearized Ricci can be estimated by

* background Ricci (small or zero),
* terms quadratic in the exact increment,
* a commutator (linear, but at least one derivative on the mask).

We package the estimate with smooth factors depending on scaled
two-jets. This is useful both for basic bounds and to get gains in
the grazing case by studying how the source changes.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Optic

open SmoothBranching.Bichar SmoothBranching.Rig.Zoom SmoothBranching.Billing Branching.Ultra SmoothBranching.Ultra Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Coord SmoothBranching.Geometry
open scoped ContDiff

namespace Source
open SmoothBranching.Rig.Optic.Extensions

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "I" => Fin 4

/-! ## Taylor remainder -/

section
variable {E F : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Normalized quadratic remainder in Taylor's theorem. -/
def rem (f : E → F) (p : (E × E) × ℝ) : F :=
  let x := p.1.1
  let v := p.1.2
  chord (chord f) ((x + p.2 • v,x),(x,x)) (v,0) v

variable {x : E} {f : E → F}

lemma chord_cd (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (chord f) (x,x) :=
  contDiffAt_chord (by simpa) (by simp)

lemma rem_cd (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (rem f) ((x,v),0) := by
  have j : ContDiffAt ℝ ∞
      (fun p => ((p.1.1 + p.2 • p.1.2,p.1.1),(p.1.1,p.1.1))) ((x,v),(0 : ℝ)) := by fun_prop
  exact ((j.opticThen (g := chord (chord f))
    (by simpa using chord_cd (chord_cd hf))).clm_apply
      (contDiffAt_fst.snd.prodMk contDiffAt_const)).clm_apply contDiffAt_fst.snd

variable [CompleteSpace F]

def Exact (f : E → F) (x v : E) (s : ℝ) :=
  f (x + s • v) = f x + fderiv ℝ f x (s • v) + s^2 • rem f ((x,v),s)

lemma exact_near (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ∀ᶠ p in 𝓝 ((x,v),(0 : ℝ)), Exact f p.1.1 p.1.2 p.2 := by
  have i : Tendsto (fun p => (p.1.1 + p.2 • p.1.2,p.1.1)) (𝓝 ((x,v),(0 : ℝ))) (𝓝 (x,x)) := by
    simpa using ((continuousAt_fst.fst.add (continuousAt_snd.smul continuousAt_fst.snd)).prodMk
      continuousAt_fst.fst (x := ((x,v),(0 : ℝ)))).tendsto
  have j : Tendsto (fun p => (p.1.1,p.1.1)) (𝓝 ((x,v),(0 : ℝ))) (𝓝 (x,x)) :=
    (continuousAt_fst.fst.prodMk continuousAt_fst.fst).tendsto
  have l : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  filter_upwards [i.eventually (eventually_chord_apply_sub (f := f) (by simpa using hf.of_le l)),
    (i.prodMk_nhds j).eventually (eventually_chord_apply_sub (f := chord f)
      (by simpa using (chord_cd hf).of_le l))] with p e a
  rcases p with ⟨⟨x,v⟩,s⟩
  dsimp only [Exact, rem] at *
  rw [add_sub_cancel_left] at e
  rw [show (x+s • v,x) - (x,x) = s • (v,(0 : E)) by ext <;> simp,
    map_smul,chord_diag] at a
  rw [add_assoc, ← sub_eq_iff_eq_add' , ← e, ← sub_eq_iff_eq_add', ← sub_apply,
    ← a, map_smul]
  simp [sq,mul_smul]

lemma rem_zero (hf : ContDiffAt ℝ ∞ f x) (v : E)
    (h : ∀ s : ℝ, f (x + s • v) = f x + fderiv ℝ f x (s • v)) :
    rem f ((x,v),0) = 0 := by
  have i : Tendsto (fun s => ((x,v),s)) (𝓝[≠] (0 : ℝ)) (𝓝 ((x,v),0)) :=
    (continuousWithinAt_const.prodMk continuousWithinAt_id).tendsto
  refine tendsto_nhds_unique ((rem_cd hf v).continuousAt.tendsto.comp i)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [i.eventually (exact_near hf v), self_mem_nhdsWithin] with s e hs
  dsimp only [Exact] at e
  rw [h, left_eq_add] at e
  exact (smul_eq_zero.mp e |>.resolve_left (pow_ne_zero _ hs)).symm

end

/-! ## Packs -/

abbrev Pack (E : Type) := (E × (I → E)) × (I → I → E)
abbrev Jets := Pack M

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E]

def flat (x : E) : Pack E := ((x,0),0)

variable [NormedSpace ℝ E]

/-- Two-jet with increments at scale s. -/
def pack (s : ℝ) (f : X → E) (x : X) : Pack E :=
  let g := probe s f x
  ((g 0, fun i => pd i g 0),fun i j => pd i (pd j g) 0)

lemma pd_probe (s : ℝ) (f : X → E) (x : X) (i : I) :
    pd i (probe s f x) = s • probe s (pd i f) x := by
  funext y
  exact Kernel.Box.pd_fieldBox x s f y i

lemma pack_eq (s : ℝ) (f : X → E) (x : X) :
    pack s f x = ((f x, fun i => s • pd i f x),
      fun i j => s^2 • pd i (pd j f) x) := by
  simp only [pack,pd_probe,pd_const_smul,Pi.smul_apply,probe_zero,sq,mul_smul]

lemma pack_value (s : ℝ) (f : X → E) (x : X) : (pack s f x).1.1 = f x :=
  probe_zero ..

lemma pack_congr {x : X} {f g : X → E} (s : ℝ) (h : f =ᶠ[𝓝 x] g) :
    pack s f x = pack s g x := by
  have a (i j) : pd i (pd j f) x = pd i (pd j g) x := (h.pd j).pd_eq
  simp only [pack_eq,h.eq_of_nhds,h.pd_eq,a]

lemma pack_const (s : ℝ) (u : E) (x : X) :
    pack s (fun _ => u) x = flat u := by
  unfold flat
  rw [pack_eq]
  unfold pd
  simp
  exact ⟨rfl,rfl⟩

lemma probe_cd {x : X} {f : X → E} {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) (s : ℝ) :
    ContDiffAt ℝ k (probe s f x) 0 :=
  (show ContDiffAt ℝ k (fun y => x + s • y) 0 from by fun_prop).opticThen
    (g := f) (by simpa)

end

lemma pack_add {f g : Met} {x : X} (s : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pack s (f+g) x = pack s f x + pack s g x :=
  jet2_add (probe_cd hf s) (probe_cd hg s)

lemma pack_sub {f g : Met} {x : X} (s : ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    pack s (f-g) x = pack s f x - pack s g x := by
  rw [eq_sub_iff_add_eq, ←pack_add (f := f-g) s (hf.sub hg) hg, sub_add_cancel]

def Response (w : Jets × Jets) : M := fderiv ℝ ricciExpr w.1 w.2

/-! ## Curvature and linearization -/

lemma metric_probe {g : Met} {x : X} (s : ℝ) (hg : Coord.IsMetricAt 2 g x) :
    Coord.IsMetricAt 2 (probe s g x) 0 :=
  ⟨probe_cd hg.contDiffAt s, probe_nhds.eventually hg.eventually_isSymm,
    by simpa only [probe_zero] using hg.det_ne⟩

lemma ricci_pack {g : Met} {x : X} (s : ℝ) (hg : Coord.IsMetricAt 2 g x) :
    ricciExpr (pack s g x) = s^2 • Coord.ricci g x := by
  refine (metric_probe s hg).ricci_eq_expr.symm.trans ?_
  exact (Kernel.Box.ricci x s g 0).trans (by simp)

lemma response {C : Carton} {x : X} {D r : ℝ} (hr : r ≠ 0)
    (hb : Coord.IsMetricAt 2 C.bg x) (hg : Coord.IsMetricAt 2 C.g x) :
    C.signal D x = (D/r)^2 • Response (pack r C.bg x, pack r C.diff x) := by
  have hd : ContDiffAt ℝ 2 C.diff x := hg.contDiffAt.sub hb.contDiffAt
  have hs : ∀ᶠ y in 𝓝 x, (C.diff y).IsSymm :=
    (hg.eventually_isSymm.and hb.eventually_isSymm).mono fun _ h => h.1.sub h.2
  have e : Response (pack r C.bg x, pack r C.diff x) = r^2 • Kernel.source C.bg C.g x :=
    (Kernel.linRic_jet (metric_probe r hb) (probe_cd hd r)
      (probe_nhds.eventually hs)).symm.trans <|
      (Kernel.Box.linRic x r C.bg C.diff 0).trans (by rw [smul_zero,add_zero]; rfl)
  rw [e, ←mul_smul,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hr)]
  rfl

/-! ## Commutator -/

def cut (h : ℝ) (c : Pack ℝ) (J : Jets) : Jets :=
  ((0, fun i => c.1.2 i • J.1.1),
   fun i j => c.1.2 i • J.1.2 j + c.1.2 j • J.1.2 i + (h * c.2 i j) • J.1.1)

lemma cut_scale (h : ℝ) (c : Pack ℝ) (J : Jets) (k v : ℝ) :
    cut h (k • c) (v • J) = (k*v) • cut h c J := by
  unfold cut
  simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Prod.smul_mk,smul_zero]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_) <;>
    simp only [Pi.smul_apply] <;> module

lemma pack_cut {χ : X → ℝ} {K : Met} {D r : ℝ} {x : X}
    (hc : ContDiffAt ℝ 2 χ x) (hk : ContDiffAt ℝ 2 K x) (hD : D ≠ 0) :
    pack r (χ • K) x = χ x • pack r K x + (r/D) • cut (r/D) (pack D χ x) (pack r K x) := by
  refine (Kernel.jet2_cut (probe_cd hk r) (probe_cd hc r)).trans ?_
  rw [probe_zero]
  refine congrArg (χ x • pack r K x + ·) ?_
  simp only [Kernel.commJet, pd_probe, pd_const_smul, Pi.smul_apply, probe_zero, cut, pack_eq]
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul]
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) (funext fun i => funext fun j => ?_) <;>
    simp only [Pi.smul_apply] <;> match_scalars <;> field_simp

/-! ## Smooth factors -/

abbrev Factor := ((Jets × Jets) × ℝ) × (ℝ × Pack ℝ)

def make (B J : Jets) (v h : ℝ) (c : Pack ℝ) : Factor :=
  (((B,J),v),(h,c))

def edge (f : Factor) := Response (f.1.1.1, cut f.2.1 f.2.2 f.1.1.2)

def bulk (f : Factor) : M := f.2.2.1.1 • rem ricciExpr f.1

def Taylor (f : Factor) := Exact ricciExpr f.1.1.1 f.1.1.2 f.1.2

def base : Set Factor := {f | f.1.1.1.1.1.det ≠ 0 ∧ f.1.2 = 0}

lemma response_cd (w : Jets × Jets) (hw : w.1.1.1.det ≠ 0) :
    ContDiffAt ℝ ∞ Response w :=
  ((contDiffAt_fst.opticThen
      ((analyticAt_ricciExpr hw).contDiffAt.fderiv_right le_rfl)).clm_apply contDiffAt_snd)

lemma edge_cd (f : Factor) (hf : f ∈ base) : ContDiffAt ℝ ∞ edge f :=
  (show ContDiffAt ℝ ∞ (fun f => (f.1.1.1,cut f.2.1 f.2.2 f.1.1.2)) f by
    unfold cut; fun_prop).opticThen (response_cd _ hf.1)

lemma bulk_cd (f : Factor) (hf : f ∈ base) : ContDiffAt ℝ ∞ bulk f := by
  unfold bulk
  refine contDiffAt_snd.snd.fst.fst.smul
    (contDiffAt_fst.opticThen (g := rem ricciExpr) ?_)
  rcases f with ⟨⟨⟨_,_⟩,_⟩,_⟩
  simp only [base,mem_ofPred_eq] at hf
  rcases hf with ⟨h,rfl⟩
  exact rem_cd (analyticAt_ricciExpr h).contDiffAt _

lemma taylor_near (f : Factor) (hf : f ∈ base) : ∀ᶠ g in 𝓝 f, Taylor g := by
  suffices e : ∀ᶠ w in 𝓝 f.1, Exact ricciExpr w.1.1 w.1.2 w.2 from
    (continuousAt_fst (p := f)).eventually e
  rcases f with ⟨⟨⟨_,_⟩,_⟩,_⟩
  simp only [base,mem_ofPred_eq] at hf
  rcases hf with ⟨h,rfl⟩
  exact exact_near (analyticAt_ricciExpr h).contDiffAt _

lemma flat_response (b : M) (J : Jets) (hb : b.det ≠ 0) (hj : J.2 = 0) :
    fderiv ℝ ricciExpr (flat b) J = 0 := by
  rw [fderiv_ricciExpr hb]
  simp [dRicExpr,dRiemExpr,flat,hj,riemExpr,christExpr]

lemma edge_flat (b j : M) (hb : b.det ≠ 0) (c : Pack ℝ) :
    edge (make (flat b) (flat j) 0 0 c) = 0 :=
  flat_response b (cut 0 c (flat j)) hb (by simp [cut, flat]; rfl)

lemma edge_flat_cut (B J : Jets) (v h z : ℝ) :
    edge (make B J v h (flat z)) = 0 := by
  have e : cut h (flat z) J = 0 := by simp [cut,flat]; exact ⟨rfl,rfl⟩
  simp [edge,make,Response,e]

lemma ricci_flat (b : M) : ricciExpr (flat b) = 0 := by
  simp [ricciExpr,flat,riemExpr,christExpr]

lemma bulk_flat (b j : M) (hb : b.det ≠ 0) (c : Pack ℝ) :
    bulk (make (flat b) (flat j) 0 0 c) = 0 := by
  simp only [bulk,make]
  apply smul_eq_zero.mpr
  right
  refine rem_zero ((analyticAt_ricciExpr (v := flat b) hb).contDiffAt) _ (fun s => ?_)
  rw [show flat b + s • flat j = flat (b + s • j) by simp [flat],
    ricci_flat, ricci_flat, map_smul, flat_response b (flat j) hb rfl, smul_zero,add_zero]

/-! ## The identity -/

section
variable {r D a N : ℝ}

/-- Size of exact metric increment. -/
def amp (r D a : ℝ) := a * (r/D)

private lemma algebra (hr : r ≠ 0) (hd : D ≠ 0)
    (B J K Z : Jets) (c : Pack ℝ) (R : M) (χ : ℝ)
    (hb : ricciExpr B = r^2 • R) (hk : K = amp r D a • J)
    (hv : ricciExpr (B+K) = 0)
    (ht : Exact ricciExpr B J (amp r D a))
    (hc : χ = N * c.1.1) :
    (D/r)^2 • Response (B, Z + (χ • K + (r/D) • cut (r/D) (N • c) K)) =
      (D/r)^2 • Response (B, Z) - (D^2*χ) • R +
      (N*a) • edge (make B J (amp r D a) (r/D) c) -
      (N*a^2) • bulk (make B J (amp r D a) (r/D) c) := by
  rw [hk, ht, hb] at hv
  have e : fderiv ℝ ricciExpr B K = -(r^2 • R) -
      amp r D a ^ 2 • rem ricciExpr ((B,J),amp r D a) := by
    rw [hk, eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, add_comm, ←add_assoc,hv]
  dsimp only [edge,bulk,make,Response]
  rw [map_add,map_add,map_smul, e, hk, cut_scale,map_smul,map_smul,hc]
  unfold amp
  match_scalars <;> field_simp

def cutJet (D N : ℝ) (χ : X → ℝ) (x : X) := N⁻¹ • pack D χ x

def waveJet (r D a : ℝ) (K : Met) (x : X) := (amp r D a)⁻¹ • pack r K x

def factor (r D a N : ℝ) (C : Carton) (K : Met) (χ : X → ℝ) (x : X) :=
  make (pack r C.bg x) (waveJet r D a K x) (amp r D a) (r/D) (cutJet D N χ x)

def tilt (r D : ℝ) (C : Carton) (π : Met) : Met :=
  fun x => (D/r)^2 • Response (pack r C.bg x, pack r π x)

def low (r D : ℝ) (C : Carton) (π : Met) (χ : X → ℝ) : Met :=
  fun x => tilt r D C π x - (D^2*χ x) • Coord.ricci C.bg x

variable {C : Carton} {π K : Met} {χ : X → ℝ} {x : X}

structure Vacuum (g : Met) (x : X) : Prop where
  metric : Coord.IsMetricAt 2 g x
  eqn : Coord.ricci g x = 0

lemma identity (hr : r ≠ 0) (hd : D ≠ 0) (ha : amp r D a ≠ 0) (hn : N ≠ 0)
    (hb : Coord.IsMetricAt 2 C.bg x) (hg : Coord.IsMetricAt 2 C.g x)
    (hp : ContDiffAt ℝ 2 π x) (hk : ContDiffAt ℝ 2 K x) (hc : ContDiffAt ℝ 2 χ x)
    (hv : Vacuum (C.bg+K) x)
    (he : C.diff =ᶠ[𝓝 x] π + χ • K)
    (ht : Taylor (factor r D a N C K χ x)) :
    C.signal D x = low r D C π χ x +
      (N*a) • edge (factor r D a N C K χ x) -
      (N*a^2) • bulk (factor r D a N C K χ x) := by
  have cm : ContDiffAt ℝ 2 (χ • K) x := hc.smul hk
  have cj : pack D χ x = N • cutJet D N χ x := (smul_inv_smul₀ hn _).symm
  rw [response hr hb hg,pack_congr r he, pack_add r hp cm, pack_cut hc hk hd,cj]
  refine algebra hr hd _ (waveJet r D a K x) _ _ _ _ _ (ricci_pack r hb)
    (smul_inv_smul₀ ha _).symm ?_ ht ?_
  · rw [← pack_add r hb.contDiffAt hk, ricci_pack r hv.metric,hv.eqn,smul_zero]
  · rw [←pack_value D χ x, cj]
    rfl

lemma edge_const (z : ℝ) :
    edge (factor r D a N C K (fun _ => z) x) = 0 := by
  unfold factor cutJet
  rw [pack_const,show N⁻¹ • flat z = flat (N⁻¹ • z) by simp [flat]]
  exact edge_flat_cut ..

end

/-! ## Estimates -/

variable {β : Budget} {x : Hy X} {r D a N A : Hy ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.Lit.metric {g : Hy Met} (h : Lit g x) :
    Ev (∀ᶠ y in 𝓝 x, Coord.IsMetricAt 2 g y) :=
  h.reg.mono fun h => by
    filter_upwards [h.cd.eventually (by decide), eventually_eventually_nhds.mpr h.sliced_near]
      with y j s
    exact ⟨j,s.mono fun _ h => h.isSymm,s.self_of_nhds.det_ne⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def collect (f : X → E) (x : X) : Pack E :=
  ((f x,fun i => pd i f x),fun i j => pd i (pd j f) x)

lemma collect_probe (f : X → E) (r : ℝ) (x : X) :
    probe r (pack r f) x = collect (probe r f x) := by
  funext y
  simp only [collect,pd_probe,pd_const_smul,Pi.smul_apply,probe,pack_eq,sq,mul_smul]

lemma collect_jet {f : Hy (X → E)} (h : AllJetAt β A f x) :
    AllJetAt β A (collect f) x :=
  (h.prodMk (AllJetAt.pi (p := fun y i => pd i f y) fun i => h.pd i)).prodMk
    (AllJetAt.pi (p := fun y i j => pd i (pd j f) y) fun i =>
      .pi fun j => (h.pd j).pd i)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.BJet.pack {f : Hy (X → E)} (h : BJet β A r f x) :
    BJet β A r (pack r f) x := by
  unfold BJet
  simp only [collect_probe]
  exact collect_jet h

end

lemma pack_halo {g : Hy Met} (h : BJet mac 1 r g x) (hg : Lit g x) :
    Halo 2 {B : Jets | B.1.1.det ≠ 0} (pack r g x) := by
  apply (Halo.univ_of_norm h.pack.value).preimage (f := fun B => B.1.1)
    (t := {b | b.det ≠ 0}) (fun _ _ => continuousAt_fst.fst)
  simp only [pack_value]
  exact hg.sound.halo.mono (fun _ h => h.det_ne)

variable {C : Hy Carton} {π K : Hy Met} {χ : Hy (X → ℝ)}

/-- Hypotheses shared between active and silent points.
`π` is the tiny smooth perturbation. -/
structure Common (r D : Hy ℝ) (C : Hy Carton) (π : Hy Met) (x : Hy X) : Prop where
  rp : Ev (0 < r)
  dp : Ev (0 < D)
  scale : r ≲[mac] D
  size : D ≲[mac] 1
  bg : Lit C.bg x
  jet : BJet mac 1 r C.bg x
  lit : Lit C.g x
  tiny : BJet mac (r^4) r π x

def Silent (C : Hy Carton) (π : Hy Met) (x : Hy X) :=
  Ev (C.diff =ᶠ[𝓝 x] π)

/-- Active calculation (allowed also where mask vanishes). `a` bounds
normalized exact increment, `N` bounds mask. -/
structure Active (r D a N : Hy ℝ) (C : Hy Carton) (π K : Hy Met)
    (χ : Hy (X → ℝ)) (x : Hy X) : Prop where
  mask : BJet mac N D χ x
  wave : BJet mac (amp r D a) r K x
  split : Ev (C.diff =ᶠ[𝓝 x] π + χ • K)
  vacuum : Ev (∀ᶠ y in 𝓝 x, Vacuum (C.bg+K) y)
  ric : BJet mac (r ^ (0.97:ℝ)) r (Coord.ricci C.bg) x

structure Sizes (r D a N : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  small : amp r D a ≺[mac] 1
  norm : Ev (0 < N)
  size : 1 ≲[mac] N

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic.BJet.feed {E F G : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {x : Hy E} {f : Hy (E → F)} {g : Hy (F → G)}
    (h : BJet β 1 r f x) (i : AllJetAt β A g (f x)) :
    BJet β A r (fun y => g (f y)) x :=
  h.comp_left (g := g) (by simpa only [probe_zero])

namespace Common

variable (h : Common r D C π x)
include h

lemma rn : Ev (r ≠ 0) := h.rp.mono (·.ne')
lemma dn : Ev (D ≠ 0) := h.dp.mono (·.ne')

lemma tilt_cost : BJet mac (r^2) r (tilt r D C π) x := by
  have j := ((pack_halo h.jet h.bg).allJetAt (f := ricciExpr)
    (fun _ ht => (analyticAt_ricciExpr ht).contDiffAt)).fderiv
  have q := (h.jet.pack.feed j).clm_apply h.tiny.pack
  exact (q.const_smul (c := (D/r)^2) .rfl).mono (by ugrow [h.size])

lemma silent_est (hs : Silent C π x) :
    BJet mac (r^2) r (C.signal D) x := by
  refine h.tilt_cost.congr_f ?_
  filter_upwards [h.rn,h.bg.metric,h.lit.metric,hs] with i hr hb hg hs
  filter_upwards [hb,hg,eventually_eventually_nhds.mpr hs] with y hb hg hs
  rw [response hr hb hg,pack_congr r hs]
  rfl

variable (s : Sizes r D a N) (g : Active r D a N C π K χ x)

include g in
lemma masked : BJet mac N r χ x :=
  g.mask.restrict h.dn h.scale

include s g

lemma factor_cost : BJet mac 1 r (factor r D a N C K χ) x := by
  have c := g.mask.pack.const_smul (c := N⁻¹) .rfl
  have cj : BJet mac 1 D (cutJet D N χ) x := c.mono (by ugrow [])
  have w := g.wave.pack.const_smul (c := (amp r D a)⁻¹) .rfl
  have wj : BJet mac 1 r (waveJet r D a K) x := w.mono (by ugrow [])
  exact ((h.jet.pack.prodMk wj).prodMk
      (.const (c := amp r D a) (by simp only [Real.norm_eq_abs]; ugrow [s.small]))).prodMk
    ((AllJetAt.const (c := r/D) (by simp only [Real.norm_eq_abs]; ugrow [h.scale])).prodMk
      (cj.restrict h.dn h.scale))

lemma factor_halo : Halo 2 base (factor r D a N C K χ x) := by
  have hv : Halo 2 {v | v = 0} (amp r D a) :=
    (Halo.const (a := (0:ℝ)) (s := {v | v = 0}) rfl).perturb_norm
      (by simp only [sub_zero, Real.norm_eq_abs]; ugrow [s.small])
  exact (Halo.univ_of_norm (h.factor_cost s g).value).preimage
    (f := fun f => (f.1.1.1,f.1.2)) (fun _ _ => continuousAt_fst.fst.fst.prodMk continuousAt_fst.snd)
    ((pack_halo h.jet h.bg).prod hv)

lemma low_cost : BJet mac (N * r ^ (0.97:ℝ)) r (low r D C π χ) x := by
  have j := ((h.masked g).const_smul (c := D^2) .rfl).smul g.ric
  exact (h.tilt_cost.mono (by ugrow [h.rp,h.scale,h.size,s.size])).sub
    (j.mono (by ugrow [h.size]))

lemma formula :
    Ev (C.signal D =ᶠ[𝓝 x] fun y => low r D C π χ y +
      (N*a) • edge (factor r D a N C K χ y) -
      (N*a^2) • bulk (factor r D a N C K χ y)) := by
  have an : Ev (amp r D a ≠ 0) := by unfold amp; ugrow [h.rn,h.dn,s.pos]
  have ht : Ev (∀ᶠ f in 𝓝 (factor r D a N C K χ x), Taylor f) :=
    (h.factor_halo s g).ev (fun f hf => eventually_eventually_nhds.mpr (taylor_near f hf))
  filter_upwards [h.rn,h.dn,an,s.norm,h.bg.metric,h.lit.metric,g.vacuum,g.split,
    h.tiny.regular h.rn 2, g.wave.regular h.rn 2, g.mask.regular h.dn 2,
    (h.factor_cost s g).regular h.rn 0,ht] with i r D a n b f v d p w m j t
  filter_upwards [b,f,v,eventually_eventually_nhds.mpr d,p.eventually (by simp),
    w.eventually (by simp),m.eventually (by simp),j.continuousAt.tendsto.eventually t]
    with y b f v d p w m t
  exact identity r D a n.ne' b f p w m v d t

end Common

/-- Scalar costs to absorb for the basic kernel estimate.
Either pay the edge cost as well, or take constant mask. -/
structure Payment (r D a N ε A τ : Hy ℝ) : Prop extends Sizes r D a N where
  tiny : r^4 ≲[mac] A*ε
  wave : N * amp r D a ≲[mac] A*ε
  low : N * r ^ (0.97:ℝ) ≲[mac] A*τ^2/ε
  bulk : N * a^2 ≲[mac] A*τ^2/ε

lemma Common.packet {ε τ : Hy ℝ}
    (h : Common r D C π x) (hb : mac ≤ β)
    (p : Payment r D a N ε A τ)
    (e : N * a ≲[mac] A*τ^2/ε ∨ Ev (∃ z, χ = fun _ => z))
    (g : Silent C π x ∨ Active r D a N C π K χ x) :
    Packet β C r D ε A τ x := by
  rcases g with g | g
  · have l : r^2 ≲[mac] A*τ^2/ε := by ugrow [p.low,p.size,h.scale,h.size,h.rp]
    exact ⟨((h.tiny.congr_f g).mono p.tiny).mono_budget hb,
      ((h.silent_est g).mono l).mono_budget hb⟩
  have fh := h.factor_halo p.toSizes g
  have fj := h.factor_cost p.toSizes g
  let f : Hy (X → Factor) := factor r D a N C K χ
  have ej : BJet mac (A*τ^2/ε) r (fun y => (N*a) • edge (f y)) x := by
    rcases e with e|e
    · exact ((fj.feed (fh.allJetAt edge_cd)).const_smul e).mono (by ugrow [])
    · apply BJet.congr_f (f := fun _ => 0) AllJetAt.zero
      exact e.mono fun ⟨z,hz⟩ => .of_forall fun _ => by simp [f,hz,edge_const]
  have bj := ((fj.feed (fh.allJetAt bulk_cd)).const_smul p.bulk).mono
    (show A*τ^2/ε * 1 ≲[mac] A*τ^2/ε by ugrow [])
  constructor
  · refine (BJet.congr_f ?_ g.split).mono_budget hb
    exact (h.tiny.mono p.tiny).add (((h.masked g).smul g.wave).mono p.wave)
  · refine (BJet.congr_f ?_ (h.formula p.toSizes g)).mono_budget hb
    exact (((h.low_cost p.toSizes g).mono p.low).add ej).sub bj

/-- Ricci difference between two slowly varying metrics. -/
lemma ricci_diff {g₀ g₁ : Hy Met}
    (h₀ : Lit g₀ x) (h₁ : Lit g₁ x)
    (j : AllJetAt mac 1 g₀ x)
    (hd : AllJetAt mac A (fun x => g₁ x - g₀ x) x)
    (ha : A ≺[mac] 1) :
    AllJetAt mac A (fun y => Coord.ricci g₁ y - Coord.ricci g₀ y) x := by
  have b := j.probe_at (s := 1) .rfl
  have g : AllJetAt mac A (fun y => pack 1 g₁ y - pack 1 g₀ y) x := by
    have d : BJet mac A 1 (g₁ - g₀) x := hd.probe_at .rfl
    refine (d.pack.back .rfl).congr ?_
    filter_upwards [h₀.metric,h₁.metric] with i h₀ h₁
    exact (h₀.and h₁).mono fun _ h =>
      (pack_sub 1 h.2.contDiffAt h.1.contDiffAt).symm
  refine ((pack_halo b h₀).diff_jet le_rfl ricciExpr
    (fun _ h => (analyticAt_ricciExpr h).contDiffAt) (b.pack.back .rfl) g ha).congr ?_
  filter_upwards [h₀.metric,h₁.metric] with i h₀ h₁
  filter_upwards [h₀,h₁] with y h k
  simp only [ricci_pack 1 h, ricci_pack 1 k, one_pow, one_smul]

end Source

/-! ## Interpolation helpers -/

section
open scoped SmoothBranching.FilterAll

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {β : Budget} {A r : Hy ℝ} {f : Hy (E → F)} {x v : Hy E}

lemma segment_bound {y z : Hy E}
    (hz : Ev (z ∈ segment ℝ y x)) (hd : ‖y-x‖ ≲[β] A) : ‖z-x‖ ≲[β] A := by
  have e : Ev (‖z-x‖ ≤ ‖y-x‖) := hz.mono fun h => by
    rw [←dist_eq_norm,←dist_eq_norm]
    exact convex_closedBall x (dist y x) |>.segment_subset
      (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall_self dist_nonneg) h
  ugrow [e,hd]

lemma strict_op {L : Hy (E →L[ℝ] F)}
    (h : ∀ v : Hy E, ‖v‖ ≲[β] 1 → ‖L v‖ ≺[β] A) : ‖L‖ ≺[β] A := by
  obtain ⟨c,hc,hp,g⟩ := β.uniform_little (fun v => ‖v‖ = 1) (fun v => ‖L v‖) (fun _ => A)
    (fun v hv => Or.inr (h _ (by ugrow [hv])))
  have e : Ev (‖L‖ ≤ c * |A|) :=
    filter_all _ => L.opNorm_le_of_unit_norm (mul_nonneg (¡hp).le (abs_nonneg A))
      (fun v hv => (le_abs_self _).trans ((¡g) v hv))
  ugrow [h 0 (by simp; ugrow []),hc,e]

lemma end_small {p q : Hy (ℝ → E)}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Ev (HasDerivAt p (q t) t) ∧ ‖q t‖ ≺[β] A) : ‖p 1 - p 0‖ ≺[β] A := by
  obtain ⟨c,hc,_,g⟩ := β.uniform_little (fun t => t ∈ Icc 0 1)
    (fun t => ‖q t‖) (fun _ => A) (fun t ht => Or.inr (h t ht).2)
  have d : Ev (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p (q t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr fun ht => (h t ht).1
  have e : Ev (‖p 1 - p 0‖ ≤ c * |A|) :=
    filter_all _ => norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => ((¡d) t ht).hasDerivWithinAt)
      (fun t ht => (le_abs_self _).trans ((¡g) t (Ico_subset_Icc_self ht)))
  ugrow [(h 0 (.of_forall (left_mem_Icc.mpr zero_le_one))).2,e,hc]

lemma slide {v x : Hy E} {p : Hy F}
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Ev (DifferentiableAt ℝ f (x+t•v)) ∧
      ‖fderiv ℝ f (x+t•v) v - p‖ ≺[β] A) :
    ‖(f (x+v) - f x) - p‖ ≺[β] A := by
  have g := end_small (p := fun t => f (x+t•v) - t•p)
    (q := fun t => fderiv ℝ f (x+t•v) v - p)
    (fun t ht => And.intro ((h t ht).1.mono fun d => ?_) (h t ht).2)
  · simpa only [one_smul,zero_smul,add_zero,sub_zero,sub_right_comm] using g
  · have e (w : E) : HasDerivAt (· • w) w t := by simpa using (hasDerivAt_id' t).smul_const w
    exact (d.hasFDerivAt.comp_hasDerivAt t ((e v).const_add x)).sub
      (by simpa using (hasDerivAt_id' t).smul_const p)

variable [CompleteSpace F]

lemma slope_small (hv : ‖v‖ ≲[β] 1)
    (j : ∀ y : Hy E, ‖y-x‖ ≲[β] 1 → AllJetAt β A f y)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → ‖f (x+t•v) - f x‖ ≺[β] A) :
    ‖fderiv ℝ f x v‖ ≺[β] A := by
  obtain ⟨c,hc,hp,g⟩ := β.uniform_little (fun t => t ∈ Icc 0 1)
    (fun t => ‖f (x+t•v)-f x‖) (fun _ => A) (fun t ht => Or.inr (h t ht))
  have an := (h 0 (.of_forall (left_mem_Icc.mpr zero_le_one))).nz
  let s : Hy ℝ := Real.sqrt c
  have sm : s ≺[β] 1 ∧ Ev (0 < s ∧ s ≤ 1) := by unfold s; ugrow [hc,hp]
  have e : ‖f (x+s•v) - f x‖ ≺[β] s*A := by
    have i := sm.2
    have l : Ev (|‖f (x+s•v) - f x‖| ≤ c*|A|) := filter_all _ => (¡g) s ⟨(¡i).1.le,(¡i).2⟩
    unfold s at *
    ugrow [l,hc,hp,an]
  have d : ‖(f (x+s•v) - f x) - s • fderiv ℝ f x v‖ ≺[β] s*A := by
    apply slide
    intro t ht
    let y : Hy E := x + t • (s • v)
    have hd : ‖y-x‖ ≲[β] s := by
      change Ev (0 ≤ t ∧ t ≤ 1) at ht
      unfold y; simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      ugrow [hv,ht]
    have de : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≲[β] A*‖y-x‖ := by
      refine lip_bridge fun z hz => (j z ?_).fderiv
      have l : Ev (‖z-x‖ ≤ ‖y-x‖) := hz.mono fun h => by
        rw [←dist_eq_norm,←dist_eq_norm]
        exact convex_closedBall x (dist y x) |>.segment_subset
          (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall_self dist_nonneg) h
      ugrow [l,hd,sm]
    refine ⟨(j y (by ugrow [hd,sm]) 1).cd.mono (fun k => k.differentiableAt (by simp)), ?_⟩
    simp only [map_smul,←smul_sub,←sub_apply]
    change ‖s • ((fderiv ℝ f y - fderiv ℝ f x) v)‖ ≺[β] s*A
    vgrow [de,hd,sm,hv,an]
  have m : ‖s • fderiv ℝ f x v‖ ≺[β] s*A := by vgrow! [e,d]
  simp only [norm_smul, Real.norm_eq_abs] at m
  ugrow [m]

lemma deriv_small (j : ∀ y : Hy E, ‖y-x‖ ≲[β] 1 → AllJetAt β A f y)
    (h : ∀ y : Hy E, ‖y-x‖ ≲[β] 1 → ‖f y‖ ≺[β] A) :
    ‖fderiv ℝ f x‖ ≺[β] A := by
  refine strict_op (fun v hv => slope_small hv j (fun t ht => ?_))
  have d : ‖(x+t•v)-x‖ ≲[β] 1 := by
    change Ev (0 ≤ t ∧ t ≤ 1) at ht
    simp only [add_sub_cancel_left]; vgrow [ht,hv]
  vgrow [h _ d,h x (by simp; ugrow [])]

lemma strict_max {x y : Hy ℝ} (h : x ≺[β] A) (g : y ≺[β] A) :
    max x y ≺[β] A := by
  have e : Ev (max x y = x ∨ max x y = y) := .of_forall (max_choice ..)
  rcases ev_or.mp e with e|e
  · ugrow [e,h]
  · ugrow [e,g]

lemma interpolate (j : ∀ y : Hy E, ‖y-x‖ ≲[β] 1 → AllJetAt β A f y)
    (h : ∀ y : Hy E, ‖y-x‖ ≲[β] 1 → ‖f y‖ ≺[β] A) (k : ℕ) :
    jnorm k f x ≺[β] A := by
  induction k generalizing F with
  | zero => simpa [jnorm_zero] using h x (by simp; ugrow [])
  | succ k ih =>
    simp only [jnorm_eq (k := k+1),osc_succ]
    have d : jnorm k (fderiv ℝ f) x ≺[β] A :=
      ih (fun _ hz => (j _ hz).fderiv) (fun _ hz =>
        deriv_small (fun _ hy => j _ (hy.vtrans hz)) (fun _ hy => h _ (hy.vtrans hz)))
    exact strict_max (h x (by simp; ugrow [])) d

omit [CompleteSpace F] in
lemma probe_at_offset {y : Hy E} (h : BJet β A r f (x+r•y)) :
    AllJetAt β A (probe r f x) y := by
  apply BJet.back (s := 1) _ .rfl
  exact h.congr (.of_forall (.of_forall fun _ => by simp [probe,smul_add,add_assoc]))

omit [CompleteSpace F] in
lemma probe_near (h : ∀ y : Hy E, ‖y-x‖ ≲[β] r → BJet β A r f y) :
    ∀ v : Hy E, ‖v-0‖ ≲[β] 1 → AllJetAt β A (probe r f x) v := by
  intro v hv
  simp only [sub_zero] at hv
  exact probe_at_offset (h _ (by simp only [add_sub_cancel_left]; vgrow [hv]))

lemma probe_slope (hv : ‖v‖ ≲[β] 1)
    (j : ∀ y : Hy E, ‖y-x‖ ≲[β] r → BJet β A r f y)
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) → ‖f (x+r•(t•v)) - f x‖ ≺[β] A) :
    r * ‖fderiv ℝ f x v‖ ≺[β] A := by
  have d := slope_small hv (probe_near j) (fun t ht => by simpa [probe] using h t ht)
  simp only [probe_fder,Pi.smul_apply,probe_zero,smul_apply,norm_smul,
    Real.norm_eq_abs] at d
  ugrow [d]

lemma boost_interpolate (j : ∀ y : Hy E, ‖y-x‖ ≲[β] r → BJet β A r f y)
    (h : ∀ y : Hy E, ‖y-x‖ ≲[β] r → ‖f y‖ ≺[β] A) (k : ℕ) :
    jnorm k (probe r f x) 0 ≺[β] A := by
  refine interpolate (probe_near j) (fun v hv => ?_) k
  simp only [sub_zero] at hv
  exact h _ (by simp only [add_sub_cancel_left]; vgrow [hv])

end

namespace Source

local notation "X" => V 4
local notation "M" => Mat 4 4

variable {β : Budget} {r D a N A : Hy ℝ} {x y : Hy X}

private lemma collect_small {f : Hy Met}
    (j : ∀ y : Hy X, ‖y-x‖ ≲[β] 1 → AllJetAt β A f y)
    (h : ∀ y : Hy X, ‖y-x‖ ≲[β] 1 → ‖f y‖ ≺[β] A) :
    ‖collect f x‖ ≺[β] A := by
  have z : JetAt β 2 (jnorm 2 f x) f x := ⟨(j x (by simp; ugrow []) 2).cd,.rfl⟩
  have t : JetAt β 0 (jnorm 2 f x) (collect f) x :=
    ((z.of_le (.of_forall (by intro; decide))).prodMk
      (JetAt.pi (p := fun y i => pd i f y) fun i =>
        JetAt.pd i (z.of_le (.of_forall (by intro; decide))))).prodMk
      (JetAt.pi (p := fun y i j => pd i (pd j f) y) fun i =>
        .pi fun j => (z.pd j).pd i)
  ugrow [t.val,interpolate j h 2]

lemma pack_compare {f g : Hy Met}
    (j : ∀ z : Hy X, ‖z-x‖ ≲[β] r → BJet β A r f z)
    (k : ∀ z : Hy X, ‖z-y‖ ≲[β] r → BJet β A r g z)
    (h : ∀ u : Hy X, ‖u‖ ≲[β] r → ‖f (x+u) - g (y+u)‖ ≺[β] A) :
    ‖pack r f x - pack r g y‖ ≺[β] A := by
  let F : Hy Met := probe r f x
  let G : Hy Met := probe r g y
  have v : ‖collect (F-G) 0‖ ≺[β] A := by
    refine collect_small (fun _ hu => (probe_near j _ hu).sub (probe_near k _ hu))
      (fun u hu => ?_)
    simp only [sub_zero] at hu
    exact h _ (by vgrow [hu])
  have b : ‖(0:X)-0‖ ≲[β] 1 := by simp; ugrow []
  have eq : Ev (‖collect (F-G) 0‖ = ‖pack r f x-pack r g y‖) := by
    filter_upwards [(probe_near j 0 b 2).cd,(probe_near k 0 b 2).cd] with i hf hg
    congr 1
    change jet2 (F-G) 0 = jet2 F 0 - jet2 G 0
    rw [eq_sub_iff_add_eq, ←jet2_add (g := F-G) (hf.sub hg) hg, sub_add_cancel]
  ugrow [v,eq]

/-! ## Grazing

Around good grazing points we use a larger budget, in which both
the box scale and normalization parameters have unit size. We
show that if the first derivative of the exact increment is
negligible, then the source is negligible; and if only the
derivative in a certain direction is negligible, then so is
the rate of change of the source in this direction at wavelength
scale. -/

variable {C : Hy Carton} {π K : Hy Met} {χ : Hy (X → ℝ)}

structure Garden (β : Budget) (r D a N : Hy ℝ) (C : Hy Carton) (π K : Hy Met)
    (χ : Hy (X → ℝ)) (x : Hy X) : Prop where
  budget : mac ≤ β
  sizes : Sizes r D a N
  tick : r ≺[β] 1 ∧ D ≐[β] 1 ∧ a ≐[β] 1 ∧ N ≐[β] 1
  patch {y : Hy X} : ‖y-x‖ ≲[β] r →
    Common r D C π y ∧ Active r D a N C π K χ y ∧
      AllJetAt mac 1 C.bg y ∧ BJet β 1 r (C.signal D) y

namespace Garden

variable (h : Garden β r D a N C π K χ x)
include h

lemma move (hd : ‖y-x‖ ≲[β] r) : Garden β r D a N C π K χ y :=
  ⟨h.budget,h.sizes,h.tick,fun e => h.patch (e.vtrans hd)⟩

lemma center : Common r D C π x ∧ Active r D a N C π K χ x ∧
    AllJetAt mac 1 C.bg x ∧ BJet β 1 r (C.signal D) x :=
  h.patch (by simp; ugrow [])

lemma amp_size : amp r D a ≐[β] r := by unfold amp; ugrow [h.tick]

lemma wave (y : Hy X) (hy : ‖y-x‖ ≲[β] r) :
    BJet β r r K y :=
  (((h.patch hy).2.1.wave).mono_budget h.budget).mono h.amp_size.1

def centerVal (a N : ℝ) (f : Factor) : M := (N*a) • edge f - (N*a^2) • bulk f

lemma close {f : Hy Factor}
    (hd : ‖f - factor r D a N C K χ x‖ ≺[β] 1) :
    ‖C.signal D x - centerVal a N f‖ ≺[β] 1 := by
  let F : Hy Factor := factor r D a N C K χ x
  change ‖f-F‖ ≺[β] 1 at hd
  obtain ⟨c,g,-⟩ := h.center
  have q (P : Factor → M) (hp : ∀ w ∈ base, ContDiffAt ℝ ∞ P w) :
      ‖P F - P f‖ ≺[β] 1 := by
    have t : ‖P f - P F‖ ≲[mac] 1*‖f-F‖ :=
      lip_bridge fun z hz =>
        ((c.factor_halo h.sizes g).perturb_norm
          (on_segment hz (by ugrow [hd,h.budget]))).allJetAt hp
    exact Budget.StrictBound.vsymm (by ugrow [t,hd,h.budget])
  have l := (c.low_cost h.sizes g).value
  have m : ‖low r D C π χ x‖ ≺[β] 1 := by ugrow [l,h.tick,h.budget,c.rp]
  let T : Hy M := low r D C π χ x +
    ((N*a) • (edge F - edge f) - (N*a^2) • (bulk F - bulk f))
  have st : ‖T‖ ≺[β] 1 := by
    unfold T
    vgrow [m,h.tick,q edge edge_cd,q bulk bulk_cd]
  have e : Ev (‖C.signal D x - centerVal a N f‖ = ‖T‖) :=
    (c.formula h.sizes g).mono fun hz => by
      rw [hz.eq_of_nhds]
      congr 1
      unfold T centerVal F
      rw [smul_sub,smul_sub]
      abel
  ugrow [st,e]

omit h in
lemma close_flat {g : Hy Met}
    (j : ∀ z : Hy X, ‖z-x‖ ≲[β] r → BJet β A r g z)
    (hl : ∀ u : Hy X, ‖u‖ ≲[β] r → ‖g (x+u)-g x‖ ≺[β] A) :
    ‖pack r g x - flat (g x)‖ ≺[β] A := by
  have k := (j x (by simp; ugrow [])).value
  simpa only [pack_const] using
    pack_compare (g := fun _ => g x) (y := x) j (fun _ _ => AllJetAt.const k) hl

lemma bg_lip (hd : ‖y-x‖ ≲[β] r) : ‖C.bg y - C.bg x‖ ≺[β] 1 := by
  have q : ‖C.bg y - C.bg x‖ ≲[mac] 1*‖y-x‖ := by
    refine lip_bridge fun z hz => (h.patch ?_).2.2.1
    exact segment_bound hz hd
  ugrow [q,hd,h.tick,h.budget]

lemma bg_flat : ‖pack r C.bg x - flat (C.bg x)‖ ≺[β] 1 :=
  close_flat (fun _ hz => (h.patch hz).1.jet.mono_budget h.budget)
    (fun _ hu => h.bg_lip (by simpa))

lemma cut_lip (hd : ‖y-x‖ ≲[β] r) :
    ‖cutJet D N χ y - cutJet D N χ x‖ ≺[β] 1 := by
  have q : ‖cutJet D N χ y - cutJet D N χ x‖ ≲[β] 1 * ‖y-x‖ := by
    refine lip_bridge fun z hz => ?_
    have j := (h.patch (segment_bound hz hd)).2.1.mask.pack
    exact ((((BJet.back (j.mono_budget h.budget) (by ugrow [h.tick])).const_smul
      (c := N⁻¹) .rfl).mono (by ugrow [])))
  ugrow [q,h.tick,hd]

lemma close_flat_signal (hp : ‖pack r K x - flat (K x)‖ ≺[β] r) :
    ‖C.signal D x‖ ≺[β] 1 := by
  let v : Hy ℝ := amp r D a
  have e : ‖flat (v⁻¹ • K x) - waveJet r D a K x‖ ≺[β] 1 := by
    change ‖flat (v⁻¹ • K x) - v⁻¹ • pack r K x‖ ≺[β] 1
    have eq (G : M) (s : ℝ) : flat (s • G) = s • flat G := by simp [flat]
    simp only [eq,←smul_sub,norm_smul,Real.norm_eq_abs]
    unfold v
    ugrow [hp.vsymm,h.amp_size]
  let F : Hy Factor := make (flat (C.bg x)) (flat (v⁻¹ • K x)) 0 0 (cutJet D N χ x)
  have cl : ‖F - factor r D a N C K χ x‖ ≺[β] 1 := by
    have i : ‖0 - amp r D a‖ ≺[β] 1 := by simp; ugrow [h.amp_size,h.tick]
    have m : ‖0 - r/D‖ ≺[β] 1 := by simp; ugrow [h.tick]
    unfold F factor make
    exact .vpair (.vpair (.vpair h.bg_flat.vsymm e) i)
      (.vpair m (by simp; ugrow []))
  have z : Ev (‖C.signal D x - centerVal a N F‖ = ‖C.signal D x‖) :=
    h.center.1.bg.sound.sliced.mono fun b => by
      unfold centerVal F
      rw [edge_flat _ _ b.det_ne,bulk_flat _ _ b.det_ne]
      simp
  ugrow [h.close cl,z]

lemma vary (hd : ‖y-x‖ ≲[β] r)
    (g : ∀ u : Hy X, ‖u‖ ≲[β] r → ‖K (y+u) - K (x+u)‖ ≺[β] r) :
    ‖C.signal D y - C.signal D x‖ ≺[β] 1 := by
  have hy := h.move hd
  have w : ‖waveJet r D a K y - waveJet r D a K x‖ ≺[β] 1 := by
    simp only [waveJet,←smul_sub,norm_smul,Real.norm_eq_abs]
    ugrow [pack_compare hy.wave h.wave g,h.amp_size]
  have b : ‖flat (C.bg y) - flat (C.bg x)‖ ≺[β] 1 :=
    .vpair (.vpair (h.bg_lip hd) (by simp [flat]; ugrow [])) (by simp [flat]; ugrow [])
  have p : ‖factor r D a N C K χ y - factor r D a N C K χ x‖ ≺[β] 1 := by
    unfold factor make
    exact .vpair (.vpair (.vpair ((hy.bg_flat.vtrans b).vtrans h.bg_flat.vsymm) w)
      (by simp; ugrow [])) (.vpair (by simp; ugrow []) (h.cut_lip hd))
  exact (hy.close (by simp; ugrow [])).vtrans (h.close p).vsymm

lemma diff : Ev (DifferentiableAt ℝ K x) :=
  ((h.wave x (by simp; ugrow [])).regular h.center.1.rn 1).mono
    (fun j => j.differentiableAt (by simp))

lemma wave_slide {V : Hy X} (hv : ‖V‖ ≲[β] 1)
    (hg : ∀ z : Hy X, ‖z-x‖ ≲[β] r → ‖fderiv ℝ K z V‖ ≺[β] 1)
    {s : Hy ℝ} (hs : s ≲[β] r) : ‖K (x+s•V)-K x‖ ≺[β] r := by
  suffices ‖K (x+s•V)-K x-0‖ ≺[β] r by simpa
  refine slide (fun t ht => ?_)
  change Ev (0 ≤ t ∧ t ≤ 1) at ht
  have d : ‖x+t•(s•V)-x‖ ≲[β] r := by simp only [add_sub_cancel_left]; vgrow [ht,hs,hv]
  exact ⟨(h.move d).diff, by simp only [map_smul,sub_zero]; vgrow [hg _ d,hs,h.tick,h.center.1.rp]⟩

lemma transverse {V : Hy X} (hv : ‖V‖ ≲[β] 1)
    (hg : ∀ z : Hy X, ‖z-x‖ ≲[β] r → ‖fderiv ℝ K z V‖ ≺[β] 1) :
    r * ‖fderiv ℝ (C.signal D) x V‖ ≺[β] 1 := by
  refine probe_slope hv (fun _ hz => (h.patch hz).2.2.2) (fun t ht => h.vary ?_ (fun u hu => ?_))
  · change Ev (0 ≤ t ∧ t ≤ 1) at ht
    simp only [add_sub_cancel_left]; vgrow [ht,hv]
  · have hd : ‖x+u-x‖ ≲[β] r := by simpa
    change Ev (0 ≤ t ∧ t ≤ 1) at ht
    exact ((h.move hd).wave_slide hv (fun _ hz => hg _ (hz.vtrans hd)) (s := r*t)
      (by ugrow [ht])).vleft (.of_forall (by intro; rw [mul_smul,add_right_comm]))

lemma off (hg : ∀ z : Hy X, ‖z-x‖ ≲[β] r → ‖fderiv ℝ K z‖ ≺[β] 1) :
    ‖C.signal D x‖ ≺[β] 1 := by
  refine h.close_flat_signal (close_flat h.wave (fun u hu => ?_))
  have hv : ‖r⁻¹ • u‖ ≲[β] 1 := by vgrow [hu]
  exact (h.wave_slide hv (fun _ hz => by vgrow [hg _ hz,hv]) .rfl).vleft
    (h.center.1.rn.mono fun hr => by rw [smul_inv_smul₀ hr])

end Garden
end Source

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Optic
