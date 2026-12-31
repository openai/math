module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response.RealHomotopy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Radius

/-!
# From forcing to metric

Third part of the construction for `RealTheory` (ADS Chapter Q).
The steps of solving for Weyl curvature and recovering a metric,
and the associated estimates and symmetries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Producing the Weyl field

Transport the lifted forcing to compatible chiral sources,
apply the chiral Green operator (`ChimeTheory`), then transport
back. Taking the normalized period difference of these sources
gives the sources of the desired forced problem, so we obtain
both chiral equations; also reflection at the wall. The resulting
field in particular ensures closure of the Cartan flux. We say
it "fits" the original forcing.

We also give the correspondence between fields fitting zero forcing
and the free fields on the cylinder.
-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open WCart

abbrev Field4 := V 4 → R4 ℂ

structure Fits (f : TDisk) (w : Field4) : Prop where
  sm : ContDiff ℝ ∞ w
  isW : ∀ x ∈ tube, IsW (w x)
  reflects : ∀ x, z x = 0 → Reflects (algebraMap ℝ ℂ ∘ sp x) (w x)
  closed : ∀ x ∈ tube, Closed (flux (lower f) w) x

local notation "σ" => ESU.stereo
local notation "I" => Complex.I

variable {ι : Type} {n : ℕ} {S : Driver.Tests ι} {p : Test}

/-! ## Relay families

A small generalization of the slot bookkeeping in the divergence
primitive, to check both good-family estimates and blend invariance
at once. -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]

structure Relay (n : ℕ) (S : Driver.Tests ι) (f : ι → V 4 → E) : Prop where
  good : Good n f
  rel {p i j k} : S p i j k → Blend p (f i) (f j) (f k)

namespace Relay

lemma empty {f : ι → V 4 → E} (h : Good n f) : Relay n (fun _ _ _ _ => False) f :=
  ⟨h, fun hh => hh.elim⟩

lemma blend {op : (V 4 → E) → (V 4 → F)} {k : ℕ}
    (a : ∀ {S : Driver.Tests (Fin 3)} {f}, Relay n S f → Relay k S (fun i => op (f i)))
    {f g h : V 4 → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (b : Blend p f g h) :
    Blend p (op f) (op g) (op h) := by
  let T : Driver.Tests (Fin 3) := fun q i j l => q = p ∧ i = 0 ∧ j = 1 ∧ l = 2
  have t : T p 0 1 2 := ⟨rfl,rfl,rfl,rfl⟩
  have e : Relay n T ![f,g,h] := by
    refine ⟨Driver.finite_good ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hf
      · exact hg
      · exact hh
    · rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
      exact b
  exact (a e).rel t

lemma prod {f : ι → V 4 → E} {g : ι → V 4 → F} (a : Relay n S f) (b : Relay n S g) :
    Relay n S (fun i x => (f i x, g i x)) :=
  ⟨a.good.prodMk b.good, fun h => (a.rel h).prod (b.rel h)⟩

open Driver

variable {α β : Type} [Fintype α] [Fintype β]

lemma vec {f : ι → V 4 → α → ℂ} (h : ∀ a, Slot n S (fun i x => f i x a)) :
    Relay n S f :=
  ⟨Good.pi fun a => (h a).good, fun b => Blend.pi fun a => (h a).rel b⟩

lemma mat {f : ι → V 4 → Matrix α β ℂ} (h : ∀ a b, Slot n S (fun i x => f i x a b)) :
    Relay n S f :=
  ⟨Good.mat fun a b => (h a b).good, fun p => Blend.mat fun a b => (h a b).rel p⟩

lemma elem {f : ι → V 4 → Matrix α β ℂ} (h : Relay n S f) (a b) :
    Slot n S (fun i x => f i x a b) :=
  ⟨h.good.matrix_elem a b, fun p => (h.rel p).elem a b⟩

end Relay
end

structure Fixed (q : V 4 → ℂ) : Prop where
  sm : ContDiff ℝ ∞ q
  shift : ∀ s x, q (τ s x) = q x

lemma Fixed.const (c : ℂ) : Fixed (fun _ => c) := ⟨contDiff_const, fun _ _ => rfl⟩

namespace Driver.Slot

variable {f g : ι → V 4 → ℂ} {q : V 4 → ℂ}

lemma down (a : Slot (n+1) S f) : Slot n S f :=
  ⟨a.good.of_le (by omega), a.rel⟩

lemma add (a : Slot n S f) (b : Slot n S g) : Slot n S (fun i x => f i x + g i x) :=
  ⟨a.good.add b.good, fun h => (a.rel h).add (b.rel h)⟩

lemma left (b : Fixed q) (a : Slot n S f) : Slot n S (fun i x => q x * f i x) :=
  a.mul b.sm b.shift

lemma right (a : Slot n S f) (b : Fixed q) : Slot n S (fun i x => f i x * q x) := by
  simp only [mul_comm _ (q _)]
  exact a.left b

lemma times (a : Slot n S f) (c : ℂ) : Slot n S (fun i x => c * f i x) :=
  a.left (.const c)

lemma D (a : Slot (n+1) S f) (j) : Slot n S (fun i => Cal.D j (f i)) :=
  ⟨a.good.D j, fun h => (a.rel h).D (a.good.sm _) (a.good.sm _) j⟩

end Driver.Slot

/-! ## Chiral source operator -/

lemma fixed_z [Collar.Theory] : Fixed (fun x => algebraMap ℝ ℂ (z x)) where
  sm := sm_cast Collar.nice_z
  shift s x := by rw [z_τ]

lemma fixed_base [Collar.Theory] (i j) : Fixed (fun x => baseB x i j) where
  sm := sm_iff.mpr fun _ => FG.metric_base.nice i j
  shift s x := by rw [base_τ]

lemma fixed_inv [Collar.Theory] (i j) : Fixed (fun x => (baseB x)⁻¹ i j) where
  sm := sm_iff.mpr fun _ => FG.metric_base.nice.inv FG.metric_base.det_ne i j
  shift s x := by rw [base_τ]

lemma frame_τ (s x) : Hyp.frame (τ s x) = Hyp.frame x := by
  have h : Collar.tail (τ s x) = Collar.tail x := sp_τ ..
  simp [Hyp.frame, Hyp.axes, h]

section
variable [Hyp.API]

lemma fixed_frame (i j) : Fixed (fun x => algebraMap ℝ ℂ (Hyp.frame x i j)) where
  sm := sm_cast fun x => Hyp.nice_frame x i j
  shift s x := by rw [frame_τ]

noncomputable def vFrame (x : V 4) :=
  algebraMap ℝ ℂ ∘ ((Hyp.frame x)ᵀ *ᵥ Hyp.v x)

lemma vFrame_τ (s x) : vFrame (τ s x) = vFrame x := by
  have e := Hyp.v_transform (R := 1) (by simp) s x
  rw [transform_one, Collar.border_one, one_mulVec] at e
  rw [vFrame, vFrame, frame_τ, e]

lemma fixed_vFrame (i) : Fixed (fun x => vFrame x i) where
  sm := sm_cast fun x => (Hyp.nice_frame x).transpose.mulVec (Hyp.nice_v x) i
  shift s x := by rw [vFrame_τ]

lemma fixed_eta_vFrame (i) : Fixed (fun x => (Hyp.η4 *ᵥ vFrame x) i) where
  sm := by
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun j _ => contDiff_const.mul (fixed_vFrame j).sm
  shift s x := by rw [vFrame_τ]

open Driver

variable {f : ι → TDisk}

lemma Relay.cd (a : Relay (n+1) S f) (m j k) :
    Slot n S (fun i x => cd (f i) x m j k) := by
  refine Slot.sub (Slot.sub ?_
      (Slot.sum fun l => (a.elem l k).down.times _))
    (Slot.sum fun l => (a.elem j l).down.right (.const (conn m l k)))
  simp only [fdM, of_apply, fd, Complex.real_smul]
  refine Slot.sum fun r => ?_
  exact ((a.elem j k).D r).left (fixed_frame r m)

variable [Collar.Theory]

omit [Hyp.API] in
lemma Relay.sch (a : Relay n S f) (j k) :
    Slot n S (fun i x => sch x (f i x) j k) :=
  ((a.elem j k).times _).sub
    (((Slot.sum fun r => Slot.sum fun l => (a.elem r l).left (fixed_inv r l)).div _).right
      (fixed_base j k))

lemma Relay.schFrame (a : Relay n S f) : Relay n S (fun i => schFrame (f i)) :=
  Relay.mat fun j k => Slot.sum fun r =>
    (Slot.sum fun l => (a.sch l r).left (fixed_frame l j)).right (fixed_frame r k)

lemma Relay.curl (a : Relay (n+1) S f) (m i j) :
    Slot n S (fun t x => srcCurl (f t) x m i j) := by
  have b := a.schFrame
  have u (i j) := (b.elem m j).down.left (fixed_vFrame i)
  have v (i j) := (Slot.sum fun r => (b.elem j r).down.right (fixed_eta_vFrame r)).times
    (Hyp.η4 m i)
  exact ((((b.cd i m j).sub (b.cd j m i)).left fixed_z).add
    (((u i j).sub (u j i)).times 3)).sub ((v i j).sub (v j i))

lemma Relay.current (a : Relay (n+1) S f) (l m i j k) :
    Slot n S (fun t x => current (f t) x l m i j k) := by
  have u (r s i j k) := (a.curl s j k).times (Hyp.η4 r i)
  have v (r s) := ((u r s i j k).add (u r s j k i)).add (u r s k i j)
  exact (v m l).sub (v l m)

lemma Relay.source (a : Relay (n+1) S f) (χ) : Relay n S (fun i => source χ (f i)) := by
  have p (r : Fin 3) i j k := (a.current 0 r.succ i j k).sub
    ((a.current (fstC r).succ (sndC r).succ i j k).times χ)
  have q (r s) := p r 0 (fstC s).succ (sndC s).succ
  unfold WCart.source
  exact (Relay.mat fun r s => ((q r s).add (q s r)).times (χ/2)).prod
    (Relay.vec fun r => (p r 1 2 3).times χ)

lemma source_good (a : Good (n+1) f) (χ) : Good n (fun i => source χ (f i)) :=
  ((Relay.empty a).source χ).good

lemma source_sm {f : TDisk} (a : ContDiff ℝ ∞ f) (χ) : ContDiff ℝ ∞ (source χ f) :=
  (source_good (n := 0) (Good.one a _) χ).sm ()

lemma source_blend {f g h : TDisk} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (c : ContDiff ℝ ∞ h) (r : Blend p f g h) (χ) :
    Blend p (source χ f) (source χ g) (source χ h) :=
  Relay.blend (op := source χ) (k := 0) (fun m => m.source χ) a b c r

end

/-! ## Transport to the cylinder -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : V 4 → E} {b : ESU → E} {x : V 4}

lemma fd_congr (hx : x ∈ tube) {a b : V 4 → ℂ}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (h : EqOn a b tube) (i) :
    fd a x i = fd b x i := by
  simp only [fd, D_congr hx ha hb h]

lemma fd_component [Hyp.RealAPI] (hx : x ∈ tube) (ha : ContDiffAt ℝ ∞ a x)
    (hb : CmAt ESU ∞ b ((σ).symm x)) (h : EqOn (b ∘ (σ).symm) a tube)
    (L : E →L[ℝ] ℂ) (i) : fd (L ∘ a) x i = L (TT.jet b ((σ).symm x) i) := by
  have hl := hb.postcomp L.contDiff.contDiffAt
  exact ((fd_congr hx (TT.cmAt_unstereo.mp hl) (L.contDiff.contDiffAt.comp x ha)
    (fun _ hy => congrArg L (h hy)) i).symm.trans (TT.fd_unstereo hl.one i)).trans
      (frD_clm _ hb.one L i)

lemma fdB_component [Hyp.RealAPI] (hx : x ∈ tube)
    {a : V 4 → RHS ℂ} {b : Chime.Input}
    (ha : ContDiff ℝ ∞ a) (hb : Cm ESU ∞ b) (h : EqOn (b ∘ (σ).symm) a tube) :
    fdB a x = TT.jet b ((σ).symm x) := by
  funext i
  have c := fd_component hx ha.contDiffAt (hb _) h
  exact Prod.ext
    (Matrix.ext fun j k => c (((entryLinearMap ℝ ℂ j k).toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ..)) i)
    (funext fun j => c ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ..)) i)

end

lemma normal_wall [Hyp.RealAPI] {x} (hx : z x = 0) :
    Chime.normal ((σ).symm x) = algebraMap ℝ ℂ ∘ sp x := by
  have e : Hyp.spatial x = sp x := by
    rw [Hyp.spatial, show Collar.factor (Collar.tail x) = 1 from sub_eq_zero.mp hx, one_smul]; rfl
  have v : S3.xyz ((σ).symm x).2 = sp x := by
    rw [S3.xyz, Hyp.val_unstereo, e, imQ_packQ]
  rw [Chime.normal, v]; rfl

lemma unit_wall {x} (hx : z x = 0) :
    (algebraMap ℝ ℂ ∘ sp x) ⬝ᵥ (algebraMap ℝ ℂ ∘ sp x) = 1 := by
  rw [← RingHom.map_dotProduct, show sp x ⬝ᵥ sp x = 1 from FG.z_eq_zero.mp hx, map_one]

/-- Input to the chiral Green operator. -/
noncomputable def input (χ : ℂ) (f : TDisk) : Chime.Input := extend (source χ (lower f))

lemma input_eq [Hyp.RealAPI] (χ f) {x} (hx : x ∈ tube) :
    input χ f ((σ).symm x) = source χ (lower f) x :=
  coat_eq _ hx

lemma side_tube (x) : ∀ᶠ y in FG.side x, y ∈ tube :=
  FG.side_pos.mono fun _ hy => (tube_iff _).mpr hy.le

lemma half_cases [Hyp.RealAPI] {y} (hy : y ∈ ESU.half) :
    ∃ x ∈ tube, (σ).symm x = y :=
  ⟨σ y, stereo_mem hy, (σ).left_inv (TT.stereo_mem hy)⟩

section
variable [Hyp.API] [Hyp.RealAPI] [Collar.Theory] [HalfTheory] [FG.Theory]

lemma input_good {f : ι → TDisk} (a : Good (n+1) f) (χ) :
    Nice ESU n (fun i => input χ (f i)) univ :=
  extend_good (source_good (lower_good a) _)

lemma input_sm {f} (a : ContDiff ℝ ∞ f) (χ) : Cm ESU ∞ (input χ f) :=
  extend_sm fun _ _ => (source_sm (lower_sm a) χ).contDiffAt

lemma input_valid [FluxTheory] [WAction.Theory] {f} (h : Force f) :
    Chime.Source (input I f) (input (-I) f) := by
  have c {χ} (hχ : χ ^ 2 = (-1 : ℂ)) (y) (hy : y ∈ ESU.half) :
      Stf (input χ f y).1 ∧ TT.q χ (input χ f) y = 0 := by
    obtain ⟨x,hx,rfl⟩ := half_cases hy
    rw [TT.q, input_eq _ _ hx,
      ← fdB_component hx (source_sm (lower_sm h.sm) χ) (input_sm h.sm χ)
        (fun _ hy => input_eq _ _ hy)]
    exact compat_source hχ ((tube_iff _).mp hx) (h.lower_side x)
      ((side_tube x).mono h.lower_div)
  refine ⟨input_sm h.sm _, input_sm h.sm _, c Complex.I_sq, c (by rw [neg_sq, Complex.I_sq]), ?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := half_cases (show y ∈ ESU.half from hy.ge)
  rw [TT.z_unstereo] at hy
  rw [input_eq _ _ hx, input_eq _ _ hx, normal_wall hy]
  exact fluxMatch_source Complex.I_sq hy (h.lower_side x) (h.lower_div _ hx)

end

def Mix {E : Type} [AddCommGroup E] [Module ℂ E] (p : Test) (a b c : ESU → E) : Prop :=
  ∀ x, c x = p.c • a (ESU.shift p.s x) + p.d • b x

lemma extend_add {E : Type} [AddCommGroup E] [Module ℝ E] (f g : V 4 → E) :
    extend (f+g) = extend f + extend g :=
  halfExt_linear.map_add (f ∘ σ) (g ∘ σ)

lemma extend_smul {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (c : ℂ) (f : V 4 → E) : extend (c • f) = c • extend f :=
  funext fun _ => halfExt_map_slice (f := f ∘ σ)
    (fun _ => (LinearMap.lsmul ℂ E c).restrictScalars ℝ)

lemma extend_blend {E : Type} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
    {f g h : V 4 → E} (a : Blend p f g h) : Mix p (extend f) (extend g) (extend h) := by
  rw [show h = p.c • (f ∘ τ p.s) + p.d • g from funext a, extend_add, extend_smul,
    extend_smul, extend_shift]
  exact fun _ => rfl

lemma input_blend [Hyp.API] [Collar.Theory] [FG.Theory] {f g h : TDisk}
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (c : ContDiff ℝ ∞ h) (r : Blend p f g h)
    (χ) : Mix p (input χ f) (input χ g) (input χ h) :=
  extend_blend (source_blend (lower_sm a) (lower_sm b) (lower_sm c) r.lower χ)

private lemma mix_sum {E : Type} [AddCommGroup E] [Module ℂ E] (p : Test)
    (f : Fin 3 → ESU → E) :
    Mix p (f 0) (f 1) (f 2) ↔ ∀ x, ∑ i : Fin 3,
      ![p.c,p.d,-1] i • f i (ESU.shift (![p.s,0,0] i) x) = 0 := by
  simp only [Mix, Fin.sum_univ_three, cons_val_zero, cons_val_one, show ![p.s,0,0] 2 = 0 from rfl,
    show ![p.c,p.d,-1] 2 = -1 from rfl,
    neg_one_smul, add_neg_eq_zero, show ∀ x, ESU.shift 0 x = x from fun x => by simp [ESU.shift]]
  exact forall_congr' fun _ => eq_comm

section
variable [ChimeTheory]

noncomputable def response (f : TDisk) : Field4 :=
  ChimeTheory.play (input I f) (input (-I) f) ∘ (σ).symm

variable [Hyp.API] [Hyp.RealAPI] [Collar.Theory] [HalfTheory] [FG.Theory]

lemma response_blend {f g h : TDisk} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (c : ContDiff ℝ ∞ h) (r : Blend p f g h) :
    Blend p (response f) (response g) (response h) := by
  let u := ![f,g,h]
  let bp (χ) (i) := input χ (u i)
  have hu (i) : ContDiff ℝ ∞ (u i) := by
    fin_cases i
    · exact a
    · exact b
    · exact c
  have hb (χ i) : Cm ESU ∞ (bp χ i) := input_sm (hu i) χ
  have ru : Blend p (u 0) (u 1) (u 2) := r
  have m (χ) := (mix_sum p (bp χ)).mp (input_blend (hu _) (hu _) (hu _) ru χ)
  let w (i) := ChimeTheory.play (bp I i) (bp (-I) i)
  have s := (mix_sum p w).mpr (ChimeTheory.linear _ _ _ (hb _) (hb _) (m _) (m _))
  rw [show f = u 0 from rfl, show g = u 1 from rfl, show h = u 2 from rfl]
  intro x
  simp only [response, Function.comp_apply]
  rw [unstereo_τ]
  exact s _

lemma response_good {f : ι → TDisk} (a : Good (4*n+101) f) :
    Good n (fun i => response (f i)) :=
  unstereo_good (ChimeTheory.nice (input_good a I) (input_good a (-I)))

lemma play_sm {f} (a : ContDiff ℝ ∞ f) :
    Cm ESU ∞ (ChimeTheory.play (input I f) (input (-I) f)) :=
  fun _ => (ChimeTheory.nice (n := 0) (input_good (Good.one a _) I)
    (input_good (Good.one a _) (-I))).cmAt () _ trivial

end

/-! ## Solving -/

noncomputable def step : Test := ⟨-(2*π), -(((2*π)⁻¹ : ℝ):ℂ), (((2*π)⁻¹ : ℝ):ℂ)⟩

lemma raise_blend_step [Hyp.API] {f g} (hf : Loop f) (hg : Loop g) :
    Blend step (raise (pair f g)) (raise (pair f g)) g := by
  intro x
  simp only [step, neg_smul, Complex.coe_smul]
  rw [add_comm, ← sub_eq_add_neg, ← smul_sub, raise_step hf hg x,
    inv_smul_smul₀ (by positivity : 2*π ≠ 0)]

lemma input_difference [Hyp.API] [Hyp.RealAPI] [Collar.Theory] [FG.Theory]
    {f g} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) (r : Blend step f f g)
    (χ) {x} (hx : x ∈ tube) :
    Chime.difference (input χ f) ((σ).symm x) = source χ (lower g) x := by
  rw [← input_eq χ g hx, input_blend a a b r χ ((σ).symm x)]
  simp only [step, Chime.difference, smul_add, smul_neg, neg_smul, Complex.coe_smul,
    sub_eq_add_neg, add_comm]

lemma smR_iff {w : Field4} : ContDiff ℝ ∞ w ↔ ∀ x, niceR w x := by
  simp only [R4, contDiff_pi, sm_iff, niceR]
  exact ⟨fun h x i j k l => h i j k l x, fun h i j k l x => h x i j k l⟩

lemma chiral_unstereo [Hyp.RealAPI] {w : TWeyl} (hw : Cm ESU ∞ w) (χ) (H : TDisk) (x) :
    ChiralEq χ H (asDisk w) x ↔
    TT.d χ (chiral χ ∘ w) ((σ).symm x) = source χ H x := by
  rw [TT.d, ← TT.fdM_unstereo (TT.cmAt_chiral χ (hw _)).one]
  rfl

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]

lemma fits_of_chiral {g w} (hg : Force g) (hw : ContDiff ℝ ∞ w)
    (isW : ∀ x ∈ tube, IsW (w x))
    (plus : ∀ x ∈ tube, ChiralEq I (lower g) w x)
    (minus : ∀ x ∈ tube, ChiralEq (-I) (lower g) w x)
    (refl : ∀ x, z x = 0 → Reflects (algebraMap ℝ ℂ ∘ sp x) (w x)) :
    Fits g w :=
  ⟨hw, isW, refl, fun x hx => closed_flux ((tube_iff _).mp hx) (hg.lower_side x)
    ((side_tube x).mono hg.lower_div) (smR_iff.mp hw x)
    ((side_tube x).mono isW) Complex.I_sq
    ((side_tube x).mono plus) ((side_tube x).mono minus)⟩

lemma response_fits [Hyp.RealAPI] [ChimeTheory] [HalfTheory]
    {f g} (a : Force f) (b : Force g) (r : Blend step f f g) :
    Fits g (response f) := by
  have s := ChimeTheory.solves (input_valid a)
  have w := play_sm a.sm
  have isW (x) (hx : x ∈ tube) : IsW (response f x) :=
    s.isW _ ((unstereo_mem _).mpr hx)
  refine fits_of_chiral b (cm_flat_iff.mp (w.comp unstereo_cd)) isW ?_ ?_ ?_
  · exact fun x hx => (chiral_unstereo w _ _ _).mpr
      ((s.plus _ ((unstereo_mem x).mpr hx)).trans (input_difference a.sm b.sm r I hx))
  · exact fun x hx => (chiral_unstereo w _ _ _).mpr
      ((s.minus _ ((unstereo_mem x).mpr hx)).trans (input_difference a.sm b.sm r (-I) hx))
  · intro x hx
    rw [reflects_iff Complex.I_sq (unit_wall hx) (isW _ ((tube_iff x).mpr hx.ge)),
      ← normal_wall hx]
    exact s.seam _ ((TT.z_unstereo x).trans hx)

end

/-- The initial solution operator for Weyl (before projecting for
additional symmetries). -/
noncomputable def ringOut [ChimeTheory] (u : Datum) : Field4 :=
  response (raise u)

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [Hyp.RealAPI] [ChimeTheory] [HalfTheory]

lemma ringOut_fits [FluxTheory] [WAction.Theory] [TractorTheory]
    {f g} (hf : Loop f) (hg : Loop g) : Fits g (ringOut (pair f g)) :=
  response_fits (raise_force hf.toForce hg.toForce) hg.toForce (raise_blend_step hf hg)

lemma ringOut_good {f : ι → Datum} (h : Good (4*n+103) f) :
    Good n (fun i => ringOut (f i)) :=
  response_good (raise_good h)

lemma ringOut_blend {u v w : Datum}
    (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ v) (c : ContDiff ℝ ∞ w)
    (r : Blend p u v w) : Blend p (ringOut u) (ringOut v) (ringOut w) :=
  response_blend (raise_sm a) (raise_sm b) (raise_sm c) (raise_blend a b c r)

end

/-! ## The free case -/

variable {v w : Field4}

private lemma transfer {χ H x} (hx : x ∈ tube) (hv : ContDiffAt ℝ ∞ v x)
    (hw : ContDiffAt ℝ ∞ w x) (e : EqOn w v tube) (c : ChiralEq χ H v x) :
    ChiralEq χ H w x := by
  have eq : fdM (fun y => chiral χ (w y)) x = fdM (fun y => chiral χ (v y)) x := by
    funext i
    refine Matrix.ext fun j k => ?_
    let L := (entryLinearMap ℝ ℂ j k).toContinuousLinearMap.comp
      ((TT.chiralL χ).restrictScalars ℝ)
    exact fd_congr hx (L.contDiff.contDiffAt.comp _ hw) (L.contDiff.contDiffAt.comp _ hv)
      (fun _ hy => congrArg L (e hy)) i
  rwa [ChiralEq, eq, e hx]

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [WAction.Theory]

lemma fits_zero (a : TT.DiskFree v) (hw : ContDiff ℝ ∞ w) (e : EqOn w v tube) :
    Fits 0 w := by
  refine fits_of_chiral Loop.zero.toForce hw ?_ ?_ ?_ ?_
  · intro x hx
    rw [e hx]
    exact a.isW _ ((tube_iff x).mp hx)
  · rw [lower_zero]
    exact fun _ h => transfer h (a.smooth _ ((tube_iff _).mp h)) hw.contDiffAt e
      (a.plus _ ((tube_iff _).mp h))
  · rw [lower_zero]
    exact fun _ h => transfer h (a.smooth _ ((tube_iff _).mp h)) hw.contDiffAt e
      (a.minus _ ((tube_iff _).mp h))
  · intro x hx
    rw [e ((tube_iff x).mpr hx.ge)]
    exact a.reflects _ hx

lemma Fits.chiral {f} (a : Fits f w) (b : Force f) (x) (hx : 0 ≤ z x) :
    ChiralEq I (lower f) w x ∧ ChiralEq (-I) (lower f) w x := by
  have m := smR_iff.mp a.sm
  have c : ∀ᶠ y in FG.side x, ChiralEq I (lower f) w y ∧ ChiralEq (-I) (lower f) w y := by
    filter_upwards [side_tube x, FG.side_pos, FG.side_hood ((side_tube x).mono a.isW)]
      with y hy pos alg
    exact (closed_iff Complex.I_sq pos (b.lower_side y) (b.lower_div y hy)
      (m y) alg).mp (a.closed _ hy)
  exact ⟨.of_side hx (b.lower_side x).nice (m x) (c.mono fun _ h => h.1),
    .of_side hx (b.lower_side x).nice (m x) (c.mono fun _ h => h.2)⟩

lemma Fits.diskFree (a : Fits 0 w) : TT.DiskFree w := by
  have c := a.chiral Loop.zero.toForce
  rw [lower_zero] at c
  exact ⟨fun _ _ => a.sm.contDiffAt, fun x hx => a.isW x ((tube_iff x).mpr hx),
    fun x hx => (c x hx).1, fun x hx => (c x hx).2, a.reflects⟩

end

end

/-!
# Symmetries for the real response

A motion (time shift and spatial orthogonal transformation) acts
on forces, frame fields, ambient forms and metrics. Here we give
the basic operations on fields, with local boundedness properties.

The two symmetries used for projection later are inversion and
complex conjugation. Spatial inversion preserves reflection
because its frame rotation at the wall coincides with reflection.

-/

section

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open WCart

local notation "ιc" => algebraMap ℝ ℂ

lemma real_linear {E F : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    {f : E → F} (h : IsLinearMap ℂ f) : IsLinearMap ℝ f :=
  ((h.mk' _).restrictScalars ℝ).isLinear

namespace Motion

variable (m : Motion)
variable {ι : Type} {n : ℕ} {p : Test}

lemma shift_comm (t x) : m.go (τ t x) = τ t (m.go x) := by
  rw [τ_add, m.add, m.rot_tx, mulVec_zero, τ_add]

noncomputable def jac := border m.O

noncomputable def J := m.jac.map ιc

noncomputable def sky := Hyp.rot m.s m.O

noncomputable def U := m.sky.map ιc

noncomputable def box (x) := (Hyp.frameRot m.O x).map ιc

noncomputable def matrix (f : TDisk) : TDisk :=
  fun x => pullM m.jac (f (m.go x))

noncomputable def frame (w : Field4) : Field4 :=
  fun x => WCart.pull (m.box x) (w (m.go x))

lemma matrix_blend {f g h} (r : Blend p f g h) :
    Blend p (m.matrix f) (m.matrix g) (m.matrix h) := by
  intro x
  simp only [matrix, r (m.go x), pullM_add, pullM_smul, shift_comm]

lemma matrix_good {f : ι → TDisk} (a : Good n f) :
    Good n (fun i => m.matrix (f i)) :=
  (a.pre m.sm).clm ((pullML m.jac).restrictScalars ℝ).toContinuousLinearMap

lemma matrix_sm {f} (a : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (m.matrix f) :=
  (m.matrix_good (Good.one a 0)).sm ()

lemma matrix_zero : m.matrix 0 = 0 := funext fun _ => map_zero (pullML m.jac)

lemma coat_matrix [Hyp.API] [Hyp.RealAPI] (f) : coat (m.matrix f) = m.matrix (coat f) := by
  refine (coat_map ((pullML m.jac).restrictScalars ℝ) (f ∘ Hyp.transform m.s m.O)).trans ?_
  rw [coat_transform m.orth]
  rfl

lemma matrix_cc (f) : m.matrix (cc ∘ f) = cc ∘ m.matrix f :=
  funext fun _ => pullM_cc ..

lemma orth_cast {α : Type} [Fintype α] [DecidableEq α] {R : Matrix α α ℝ}
    (h : Rᵀ * R = 1) : (R.map ιc)ᵀ * R.map ιc = 1 := by
  change (Rᵀ).map ιc * R.map ιc = _
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma matrix_mul (f g) : m.matrix (f*g) = m.matrix f * m.matrix g := by
  have h : m.Jᵀ * m.J = 1 :=
    orth_cast (by rw [jac, Collar.border_transpose, Collar.border_mul, m.orth, Collar.border_one])
  funext x
  let F := f (m.go x)
  let G := g (m.go x)
  change m.Jᵀ * (F * G) * m.J = m.Jᵀ * F * m.J * (m.Jᵀ * G * m.J)
  simp only [mul_assoc]
  rw [← mul_assoc m.J m.Jᵀ, mul_eq_one_comm.mp h, one_mul]

section
variable [Hyp.API]

lemma matrix_base : m.matrix baseB = baseB := by
  funext x
  change m.jacᵀ.map ιc * (Collar.g _).map _ * m.jac.map ιc = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, jac, go, Hyp.g_transform m.orth]
  rfl

lemma volume (x) : volB (m.go x) = volB x := by
  have h := sub_left_inj.mp (Hyp.z_transform m.orth m.s x)
  rw [volB, go, h]; rfl

lemma lower_matrix (f) : lower (m.matrix f) = m.matrix (lower f) := by
  have h : m.matrix (baseB * f * baseB) = baseB * m.matrix f * baseB := by
    rw [matrix_mul, matrix_mul, matrix_base]
  funext x
  symm
  rw [matrix, lower, volume, pullM_smul]
  exact congrArg ((2 * volB x)⁻¹ • ·) (congrFun h x)

lemma box_shift (t x) : m.box (τ t x) = m.box x := by
  simp only [box, Hyp.frameRot_eq m.orth m.s]
  rw [← Motion.go, ← Motion.go, shift_comm]
  have k (x) : Hyp.axes (τ t x) = Hyp.axes x := by
    have h : Collar.tail (τ t x) = Collar.tail x := sp_τ ..
    simp [Hyp.axes, h]
  rw [k, k]

lemma frame_blend {f g h} (r : Blend p f g h) :
    Blend p (m.frame f) (m.frame g) (m.frame h) := by
  intro x
  simp only [frame, r (m.go x), pull_add, pull_smul, shift_comm, box_shift]

lemma frame_good {w : ι → Field4} (a : Good n w) :
    Good n (fun i => m.frame (w i)) := by
  refine (a.pre m.sm).linear (L := fun x => WCart.pull (m.box x)) ?_ ?_
  · intro x
    exact real_linear ⟨pull_add _, pull_smul _⟩
  · intro W
    exact smR_iff.mpr fun x => nice_pull
      (fun i j => Cal.nice_map (Hyp.nice_frameRot m.O x i j))
      (fun _ _ _ _ => Cal.nice_const _)

lemma frame_sm {w} (a : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (m.frame w) :=
  (m.frame_good (Good.one a 0)).sm ()

end

lemma frame_disk [Hyp.API] (w x) :
    WCart.disk x (m.frame w x) =
      WCart.pull m.J (WCart.disk (m.go x) (w (m.go x))) :=
  (TT.pull_disk ..).symm

lemma frame_add (u v) : m.frame (u+v) = m.frame u + m.frame v :=
  funext fun _ => pull_add ..

lemma frame_smul (c : ℂ) (u) : m.frame (c • u) = c • m.frame u :=
  funext fun _ => pull_smul ..

/-! ### Shifts -/

lemma shift_matrix (s f) : (shift s).matrix f = f ∘ τ s := by
  funext x
  rw [matrix, shift_go, jac, shift]
  simp [Collar.border_one, pullM_one]

lemma shift_frame [Hyp.API] (s w) : (shift s).frame w = w ∘ τ s := by
  funext x
  rw [frame, shift_go, box, Hyp.frameRot_rot (shift s).orth (by simp [shift])]
  simp [shift, Collar.border_one]

lemma period_sky : (shift (2*π)).sky = 1 := by
  change Hyp.rot (2*π) 1 = _
  have c : Cal.Circle.cos (2*π) = 1 := Real.cos_two_pi
  have s : Cal.Circle.sin (2*π) = 0 := Real.sin_two_pi
  rw [Hyp.rot, c, s, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Inversion -/

lemma matrix_zero_time (O : Mat 3 3) (hO) :
    (Motion.mk 0 O hO).matrix = rotate O := by
  funext f x
  unfold matrix go
  simp only [transform_zero]
  rfl

def inv : Motion := ⟨0, -1, by simp⟩

lemma inv_matrix : inv.matrix = invert := matrix_zero_time ..

lemma inv_time (x) : inv.go x 0 = x 0 := by simp [go, inv]

lemma inv_sp (x) : sp (inv.go x) = -sp x := by simp [go, inv, neg_mulVec]

lemma inv_go (x) : inv.go (inv.go x) = x := by
  rw [← tx_sp (inv.go _), inv_time, inv_time, inv_sp, inv_sp, neg_neg, tx_sp]

lemma inv_jac : inv.jac * inv.jac = 1 := by simp [inv, jac, Collar.border_mul, Collar.border_one]

lemma matrix_involution (f) : inv.matrix (inv.matrix f) = f := by
  funext x
  rw [matrix, matrix, inv_go, pullM_pullM, inv_jac, pullM_one]

lemma frame_involution [Hyp.API] (w) : inv.frame (inv.frame w) = w := by
  funext x
  rw [← frameR_disk x (inv.frame _ x), frame_disk, frame_disk, inv_go, pull_pull,
    J, ← Matrix.map_mul, inv_jac]
  simp [frameR_disk]

section
variable [Hyp.RealAPI]

lemma inv_box (x) : inv.box x = border (TT.flipO (ESU.stereo.symm x).2) := by
  change (Hyp.frameRot (-1) x).map _ = _
  rw [Hyp.frameRot_inv, TT.map_mirrorRot]

lemma inv_frame_isW [FluxTheory] {w x} (h : IsW (w (inv.go x))) :
    IsW (inv.frame w x) := by
  rw [frame, inv_box]
  exact pull_isW (TT.flipO_orth _) h

variable [TT.Theory]

lemma inv_ref {x} (hx : z x = 0) : inv.box x = border (refM (ιc ∘ sp x)) := by
  have h1 := FG.z_eq_zero.mp hx
  let u : S2 := ⟨_, h1⟩
  have e : (ESU.stereo.symm x).2 = S3.equator u := by
    apply Subtype.ext
    change (ESU.stereo.symm x).2.1 = packQ (Collar.tail x) 0
    rw [Hyp.val_unstereo, Hyp.spatial, hx]
    norm_num [Collar.factor, h1]
  rw [inv_box, e, TT.Theory.flipO_equator]
  rfl

lemma inv_reflects {x} (hx : z x = 0) {w : Field4}
    (h : Reflects (ιc ∘ sp (inv.go x)) (w (inv.go x))) :
    Reflects (ιc ∘ sp x) (inv.frame w x) := by
  have r : refM (ιc ∘ sp (inv.go x)) = refM (ιc ∘ sp x) := by
    ext i j : 1
    simp [refM, inv_sp, vecMulVec]
  rw [Reflects, r] at h
  rw [frame, inv_ref hx, h]
  exact h

end

private def kick : Bounce ℝ := ⟨0,true⟩

private lemma kick_mat : kick.mat ℝ = inv.jac := by
  simp [Bounce.mat_border, Bounce.parity, kick, jac, inv]

private lemma kick_go (x) : kick.pos x = inv.go x := by
  rw [kick.pos_of_time_zero rfl, kick_mat, go, inv]
  exact (transform_zero ..).symm

private lemma kick_matrix (f) : kick.ten f = inv.matrix f := by
  have e : inv.J = kick.mat ℂ := by rw [J, ← kick_mat, kick.map_mat]
  funext x
  change _ = inv.Jᵀ * _ * inv.J
  rw [e, kick.mat_transpose, Bounce.ten, kick_go]

lemma inv_loop [Collar.Theory] {f} (a : Loop f) : Loop (inv.matrix f) where
  sm := inv.matrix_sm a.sm
  symm _ := pullM_symm _ (a.symm _)
  per x := by rw [matrix, shift_comm, a.per, matrix]
  div x hx := by
    rw [← kick_matrix, kick.divB_base (smM_iff.mp a.sm _), Bounce.vec, kick_go,
      a.div _ ((inv.mem x).mpr hx), mulVec_zero]

end Motion

/-! ## Complex conjugation -/

namespace Conj

open Ext Ext.EE.Spot

lemma base_fixed (x) : cc (baseB x) = baseB x := cc_real _

lemma base_el (x i j) : conj (baseB x i j) = baseB x i j :=
  congrArg (fun A => A i j) (base_fixed x)

lemma lower_eq (f) : lower (cc ∘ f) = cc ∘ lower f := by
  funext x
  simp only [lower, Function.comp_apply, cc_smul, cc_mul, base_fixed]
  simp [volB]

lemma loop [Collar.Theory] {f} (a : Loop f) : Loop (cc ∘ f) where
  sm := ccL.toContinuousLinearMap.contDiff.comp a.sm
  symm x := cc_symm (a.symm x)
  per x := congrArg cc (a.per x)
  div x hx := by
    have d := scalarMap_conj.divB_map (Collar.nice_z x) FG.nice_base (smM_iff.mp a.sm x)
    rw [scalarMap_conj.base_map, a.div x hx] at d
    exact d.trans (funext fun _ => map_zero _)

lemma isW {W : R4 ℂ} (h : IsW W) : IsW (star W) where
  skew₁ i j k l := by simpa using congrArg conj (h.skew₁ i j k l)
  skew₂ i j k l := by simpa using congrArg conj (h.skew₂ i j k l)
  swap i j k l := congrArg conj (h.swap i j k l)
  cyclic i j k l := by simpa using congrArg conj (h.cyclic i j k l)
  trace i j := by simpa using congrArg conj (h.trace i j)

lemma pull_re {A : CM 4} (a : cc A = A) (W) :
    WCart.pull A (star W) = star (WCart.pull A W) := by
  have e (i j) : conj (A i j) = A i j := congrArg (fun M => M i j) a
  funext i j k l
  change _ = conj (WCart.pull A W i j k l)
  simp [WCart.pull, e]

lemma pull_real (R : Mat 4 4) (W) :
    WCart.pull (R.map ιc) (star W) = star (WCart.pull (R.map ιc) W) :=
  pull_re (cc_real _) _

lemma frame_eq (m : Motion) (w) : m.frame (star w) = star (m.frame w) :=
  funext fun _ => pull_real ..

lemma reflects {y : V 3} {W} (h : Reflects (ιc ∘ y) W) : Reflects (ιc ∘ y) (star W) := by
  rw [Reflects, pull_re, h]
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [cc, border, Collar.block, refM, vecMulVec, Collar.put_succ, Matrix.one_apply, apply_ite conj, map_ofNat]

lemma inv_el (x : V 4) (i j) : conj ((FG.base ℂ x)⁻¹ i j) = ((baseB x)⁻¹ i j) := by
  have h : cc ((baseB x)⁻¹) = (baseB x)⁻¹ :=
    (inv_map_field _ _).symm.trans (congrArg (·⁻¹) (base_fixed x))
  exact congrArg (fun M => M i j) h

lemma ric (x : V 4) (H) : ricBlock x (cc H) = star (ricBlock x H) := by
  funext i j k l
  change _ = conj (ricBlock x H i j k l)
  simp [ricBlock, sch, EE.pair, cc, base_el, inv_el, map_ofNat]

lemma full_eq (x : V 4) (H W) : full x (cc H) (star W) = star (full x H W) := by
  rw [full, full, WCart.disk, WCart.disk, pull_real, ric, star_add]
  simp

lemma eta (i j) : conj (Hyp.eta i j : ℂ) = Hyp.eta i j := by
  by_cases h : i = j
  · subst j
    simp [Hyp.eta]
    fin_cases i <;> simp [Hyp.pair] <;> exact map_one conj
  · simp [Hyp.eta, h]

lemma push_eq (x : V 4) (A) : WCart.push x (cc A) = cc (WCart.push x A) := by
  ext i j : 1
  simp [WCart.push, cc, vecMulVec, mulVec, dotProduct, mul_apply, eta, inv_el, map_ofNat]

lemma flux_eq (x : V 4) (H W i j) :
    fluxAt x (cc H) (star W) i j = cc (fluxAt x H W i j) := by
  rw [fluxAt, fluxAt, of_apply, of_apply, ← push_eq]
  simp only [full_eq]
  rfl

lemma seed_eq (x : V 4) (a) : seedAt x (cc ∘ a) = cc (seedAt x a) := by
  ext i j : 1
  simp [seedAt, pitch, cc, mulVec, dotProduct]

end Conj

section
variable {ι α : Type} {n : ℕ} {p : Test}

noncomputable def Test.cc (p : Test) : Test := ⟨p.s, star p.c, star p.d⟩

lemma Test.cc_cc (p : Test) : p.cc.cc = p := by simp [Test.cc]

lemma Blend.cc {f g h : V 4 → Matrix α α ℂ} (r : Blend p f g h) :
    Blend p.cc (cc ∘ f) (cc ∘ g) (cc ∘ h) := by
  intro x
  rw [Function.comp_apply, r x, cc_add, cc_smul, cc_smul]
  rfl

lemma star_blend {u v w : Field4} (r : Blend p u v w) :
    Blend p.cc (star u) (star v) (star w) := by
  intro x
  change star (w x) = _
  rw [r x, star_add, star_smul, star_smul]
  rfl

lemma Good.cc [Fintype α] {f : ι → V 4 → Matrix α α ℂ} (a : Good n f) :
    Good n (fun i => cc ∘ f i) :=
  a.clm ccL.toContinuousLinearMap

noncomputable def starW : R4 ℂ →ₗ[ℝ] R4 ℂ where
  toFun := star
  map_add' := star_add
  map_smul' r w := by simp

lemma Good.conj {u : ι → Field4} (a : Good n u) : Good n (fun i => star (u i)) :=
  a.clm starW.toContinuousLinearMap

lemma cc_sm [Fintype α] {f : V 4 → Matrix α α ℂ} (a : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cc ∘ f) :=
  ccL.toContinuousLinearMap.contDiff.comp a

lemma star_sm {u : Field4} (a : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (star u) :=
  (Good.one a 0).conj.sm ()

end

end

/-!
# Recovery from the flux

For a force and a frame field, build a primitive `pin` and a metric `forge`.
When the frame field fits, the flux is relative and recovery applies.
On all smooth inputs, these operators commute with blends, motion
and conjugation. They only use data on the tube.
-/

open scoped VacuumCollapse.Extensions.Matrix

open Matrix Set Filter RSec
open Collar (z border radius)
open scoped ContDiff Matrix.Norms.Elementwise Real ComplexConjugate
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open WCart Form

sb_fix_matrix

attribute [local instance 1001] fastTop
attribute [local instance 1002] fastNorm fastNS

local notation "ιc" => algebraMap ℝ ℂ

abbrev Potential := Vd → Form1 ℂ

noncomputable def stream (f : TDisk) (w : Field4) : FluxField :=
  flux (lower f) w

noncomputable def pin (f : TDisk) (w : Field4) : Potential :=
  socket (stream f w)

noncomputable def forge (f : TDisk) (w : Field4) : TDisk :=
  seed (pin f w)

/-! ## Regularity -/

lemma sm1_iff {a : Potential} :
    ContDiff ℝ ∞ a ↔ ∀ x, nice1 a x := by
  unfold nice1
  rw [contDiff_pi, forall_comm]
  simp only [smM_iff]

lemma sm2 {B : FluxField} (h : ∀ x, nice2 B x) : ContDiff ℝ ∞ B :=
  smM_iff.mpr fun x i j =>
    sm_iff.mp (smM_iff.mpr fun y => h y i j) x

variable {ι : Type} {n : ℕ}
variable {f g : TDisk} {u v w : Field4}

section
variable [Hyp.API] [Collar.Theory] [FG.Theory]

lemma stream_good {f : ι → TDisk} {w : ι → Field4}
    (a : Good n f) (b : Good n w) :
    Good n (fun i => stream (f i) (w i)) :=
  Good.linear ((lower_good a).prodMk b)
    (L := fun x p => fluxAt x p.1 p.2)
    (fun _ => real_linear ⟨fun _ _ => fluxAt_add .., fun _ _ => fluxAt_smul ..⟩)
    (fun p => sm2 fun _ => nice_flux (Cal.niceM.const p.1) (fun _ _ _ _ => Cal.nice_const _))

lemma stream_sm (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (stream f u) :=
  (stream_good (Good.one a 0) (Good.one b 0)).sm ()

variable [Hyp.RealAPI] [HalfTheory]

lemma pin_good {f : ι → TDisk} {w : ι → Field4}
    (a : Good n f) (b : Good n w) :
    Good n (fun i => pin (f i) (w i)) :=
  socket_good (stream_good a b)

lemma forge_good {f : ι → TDisk} {w : ι → Field4}
    (a : Good n f) (b : Good n w) :
    Good n (fun i => forge (f i) (w i)) :=
  (pin_good a b).linear (L := seedAt)
    (fun _ => real_linear ⟨seedAt_add _, seedAt_smul _⟩)
    (fun p => smM_iff.mpr fun _ => nice_seed (fun i => Cal.niceM.const (p i)))

lemma pin_sm (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (pin f u) :=
  socket_sm (stream_sm a b)

lemma forge_sm (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (forge f u) :=
  (forge_good (Good.one a 0) (Good.one b 0)).sm ()

end

lemma forge_symm (f w x) : (forge f w x).IsSymm := seed_symm _ _

lemma pin_far [Hyp.RealAPI] (f w) {x} (hx : z x < -(1/8)) : pin f w x = 0 :=
  socket_far hx

lemma forge_far [Hyp.RealAPI] (f w) {x} (hx : z x < -(1/8)) : forge f w x = 0 := by
  rw [forge, seed, pin_far _ _ hx, seedAt_zero]

/-! ## When the curvature fits -/

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory]

lemma Fits.sealed (h : Fits f u) (a : ContDiff ℝ ∞ f) : Sealed (stream f u) where
  sm := stream_sm a h.sm
  skew x hx := (fluxAt_valid x _ (h.isW x hx)).1
  closed := h.closed
  trace x hx := by
    have hz : z x = 0 := FG.z_eq_zero.mpr (rad_eq_one.mp hx)
    exact fluxAt_trace _ hz (h.isW x ((tube_iff x).mpr hz.ge)) (h.reflects x hz)

end

open Form.Collapse (r tube_mem)

lemma near_collar {x} (hx : r x = 1) :
    ∀ᶠ y in Cal.hood x, 9/10 < r y := by
  rw [Cal.hood_real]
  exact (continuous_rad.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds (show 9/10 < r x by rw [hx]; norm_num))

/-- Quiet cubic behavior of the metric. No equation or periodicity. -/
structure Rest (k : TDisk) : Prop where
  sm : ContDiff ℝ ∞ k
  symm : ∀ x, (k x).IsSymm
  radial : RSec.Radial k
  jets : ∀ t y, y ⬝ᵥ y = 1 → FG.Quiet k t y ∧ FG.CubicTF baseB k t y

lemma r_put (t y) : r (Collar.put t y) = rad y :=
  congrArg rad (sp_tx t y)

lemma radius_tail [Collar.Theory] (x) : radius (Collar.tail x) = r x :=
  (sq_eq_sq₀ (Collar.radius_nonneg _) (rad_nonneg (sp x))).mp
    ((Collar.radius_sq _).trans (rad_sq (sp x)).symm)

lemma radial3 [Collar.Theory] {k : TDisk} (a : ContDiff ℝ ∞ k) (b : RSec.Radial k)
    {t y} (hy : y ⬝ᵥ y = 1) :
    FG.RadialVar3 k t y := by
  refine FG.radialVar3_side hy (smM_iff.mp a _) ?_
  have r := near_collar ((r_put t y).trans (rad_eq_one.mpr hy))
  exact ((side_tube _).and (r.filter_mono FG.side_le)).mono fun x h => b x h.1 ((radius_tail x).symm ▸ h.2)

lemma Rest.clean [Collar.Theory] {k} (a : Rest k) : Clean k := fun t y hy =>
  (FG.cleanVar_quiet hy FG.nice_base (FG.side_base.wall_ne hy (FG.radial3_base hy))
    ⟨smM_iff.mp a.sm _, Eventually.of_forall a.symm⟩ (a.jets t y hy).1.radial3
    (FG.Here.of_forall fun _ _ h => (a.jets _ _ h).1.wall)).mpr (a.jets t y hy)

lemma Rest.exact [Collar.Theory] {k} (a : Rest k) (p : ∀ x, k (τ (2*π) x) = k x) :
    Exact k where
  smooth := a.sm
  symm := a.symm
  per := funext p
  radial := a.radial
  clean := a.clean
  fixed := funext fun y => (a.jets y.1 _ y.2.prop).1.wall

section
variable [Hyp.API] [Collar.Theory] [FG.Theory] [FluxTheory] [Hyp.RealAPI] [HalfTheory]

lemma Fits.field (h : Fits f u) (a : Force f) {x} (hx : x ∈ tube) :
    L (forge f u) x = (z x)^4 • f x ∧
      curvature (forge f u) x = z x • WCart.disk x (u x) := by
  have s := h.sealed a.sm
  have e := seed_solves ((tube_iff x).mp hx)
    (sm1_iff.mp (pin_sm a.sm h.sm) x)
    (a.lower_side x) (smR_iff.mp h.sm x) (Eventually.of_forall s.anti)
    ((side_tube x).mono h.isW)
    ((side_tube x).mono fun _ => s.exterior)
  exact ⟨L_of_dB (forge_symm ..) e.1, e.2⟩

lemma Fits.radial (h : Fits f u) (a : Force f) : RSec.Radial (forge f u) := by
  have s := h.sealed a.sm
  intro x hx high
  rw [radius_tail] at high
  let t := x 0
  let y := dir (sp x)
  have hp : 0 < r x := lt_trans (by norm_num) high
  have hy : rad y = 1 := rad_dir (rad_pos_iff.mp hp)
  have e : Radius.ray t y (r x) = x := by
    rw [Radius.ray, Collapse.r, rad_smul_dir]
    exact tx_sp x
  rw [forge, ← e]
  refine seed_radial_real hp ((tube_mem x).mp hx)
    (fun _ _ => sm1_iff.mp (pin_sm a.sm h.sm) _)
    (s.vanishes ((r_put t y).trans hy)) ?_
  intro p p_mem
  have rp : r (Radius.ray t y p) = p := by
    rw [Radius.ray, r_put, rad_smul, hy, mul_one, abs_of_pos (hp.trans_le p_mem.1)]
  have ht := (tube_mem _).mpr ((rp.trans_lt p_mem.2).le)
  have c : Continuous r := continuous_rad.comp continuous_sp
  refine ⟨s.anti _, ?_, ?_⟩
  · rw [pin, s.exterior ht]
    exact (fluxAt_valid _ _ (h.isW _ ht)).2.1
  · have hi : 4/5 < r (Radius.ray t y p) :=
      ((show (4:ℝ)/5 < 9/10 by norm_num).trans high).trans_le (p_mem.1.trans_eq rp.symm)
    rw [Cal.hood_real]
    exact (c.continuousAt.eventually (Ioo_mem_nhds hi (rp.trans_lt p_mem.2))).mono
      fun z hz => s.radial ((tube_mem z).mpr hz.2.le) hz.1

lemma Fits.rest (h : Fits f u) (a : Force f) : Rest (forge f u) where
  sm := forge_sm a.sm h.sm
  symm := forge_symm f u
  radial := h.radial a
  jets t y hy := by
    have s := h.sealed a.sm
    refine quiet_seed hy (sm1_iff.mp (pin_sm a.sm h.sm) _) (a.lower_side _)
      (smR_iff.mp h.sm _) (Eventually.of_forall s.anti)
      ((side_tube _).mono h.isW) ((side_tube _).mono fun _ => s.exterior)
      (FG.Here.of_forall fun _ _ hw => s.vanishes ((r_put ..).trans (rad_eq_one.mpr hw))) ?_
    have b := near_collar ((r_put t y).trans (rad_eq_one.mpr hy))
    exact ((side_tube _).and (b.filter_mono FG.side_le)).mono fun x hx =>
      h.radial a x hx.1 (hx.2.trans_eq (radius_tail x).symm)

end

/-! ## Transport of closedness and primitives -/

abbrev Rule := Pairing (CM 5)

section
variable {l : Rule} {m : Motion} {A B C : FluxField}

def Joint (l : Rule) (m : Motion) (A B C : FluxField) (x : Vd) : Prop :=
  l.Cov2 m (up ∘ A) (up ∘ B) (up ∘ C) x

lemma Joint.closed (a : Sealed A) (b : Sealed B) (c : ContDiff ℝ ∞ C)
    (r : ∀ x, Joint l m A B C x) (x) (hx : x ∈ tube) :
    Closed C x := by
  have hy := (m.mem x).mpr hx
  exact up_closed c (Pairing.law_cov a.relative.sm b.relative.sm (up_sm c)
    r (a.relative.alt _ hy) (a.relative.law _ hy) (b.relative.law _ hx))

lemma Joint.flat {x}
    (r : ∀ i j, l.Rel (A x i j) (B x i j) (C x i j)) :
    Joint l (Motion.shift 0) A B C x := by
  apply Pairing.cov2_basis
  intro i j
  simpa only [Motion.shift_zero, Motion.shift_rot, Function.comp_apply, up_e] using r i j

variable [Hyp.API] [Hyp.RealAPI]

lemma socket_flat (a : ContDiff ℝ ∞ A) (b : ContDiff ℝ ∞ B) (c : ContDiff ℝ ∞ C)
    (r : ∀ x ∈ tube, Joint l (Motion.shift 0) A B C x) (x i) :
    l.Rel (socket A x i) (socket B x i) (socket C x i) := by
  have h := socket_cov a b c r x i
  rw [Motion.shift_zero, Motion.shift_rot, socket, Function.comp_apply, down_eval] at h
  exact h

end

/-! ## Linearity -/

noncomputable def combine (c d : ℂ) : Rule :=
  ⟨c • ContinuousLinearMap.id ℝ _, d • ContinuousLinearMap.id ℝ _⟩

lemma combine_rel (c d : ℂ) (A B C) : (combine c d).Rel A B C ↔ C = c • A + d • B :=
  Iff.rfl

lemma joint_combine {j : TDisk} {c d : ℂ} {x}
    (a : j x = c • f x + d • g x) (b : w x = c • u x + d • v x) :
    Joint (combine c d) (Motion.shift 0) (stream f u) (stream g v) (stream j w) x := by
  have k : lower j x = c • lower f x + d • lower g x := by
    simp only [lower, a, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_comm _ c, smul_comm _ d]
  refine Joint.flat fun i j => ?_
  simp only [combine_rel, stream, flux, k, b, fluxAt_add, fluxAt_smul,
    Matrix.add_apply, Matrix.smul_apply]

lemma isW_combine {W V : R4 ℂ} (a : IsW W) (b : IsW V) (c d : ℂ) :
    IsW (c • W + d • V) where
  skew₁ i j k l := by simp only [Pi.add_apply, Pi.smul_apply]; rw [a.skew₁, b.skew₁]; simp only [smul_neg, neg_add]
  skew₂ i j k l := by simp only [Pi.add_apply, Pi.smul_apply]; rw [a.skew₂, b.skew₂]; simp only [smul_neg, neg_add]
  swap i j k l := by simp only [Pi.add_apply, Pi.smul_apply]; rw [a.swap, b.swap]
  cyclic i j k l := by
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [add_add_add_comm (c • _), add_add_add_comm]
    simp only [← smul_add, a.cyclic, b.cyclic, smul_zero, add_zero]
  trace i j := by
    simp only [Pi.add_apply, Pi.smul_apply, neg_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
    simp only [← Finset.smul_sum, ← smul_neg, ← smul_add, a.trace, b.trace, smul_zero, add_zero]

variable [Hyp.API] [Collar.Theory] [FG.Theory]

lemma Fits.combine [FluxTheory]
    (h : Fits f u) (k : Fits g v)
    (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (c d : ℂ) : Fits (c • f + d • g) (c • u + d • v) := by
  have t : ContDiff ℝ ∞ (c • u + d • v) := (h.sm.const_smul c).add (k.sm.const_smul d)
  refine ⟨t, fun x hx => isW_combine (h.isW x hx) (k.isW x hx) _ _, ?_, ?_⟩
  · intro x hx
    rw [Reflects, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, pull_add, pull_smul, pull_smul,
      h.reflects x hx, k.reflects x hx]
  · exact Joint.closed (h.sealed a) (k.sealed b)
      (stream_sm ((a.const_smul c).add (b.const_smul d)) t)
      (fun x => joint_combine (c := c) (d := d) rfl rfl)

section
variable [Hyp.RealAPI]

structure Ready (f : TDisk) (u : Field4) : Prop where
  force : ContDiff ℝ ∞ f
  field : ContDiff ℝ ∞ u

lemma Ready.combine {j} {c d : ℂ} (a : Ready f u) (b : Ready g v) (k : Ready j w)
    (e : EqOn j (c • f + d • g) tube)
    (p : EqOn w (c • u + d • v) tube) :
    pin j w = c • pin f u + d • pin g v ∧
      forge j w = c • forge f u + d • forge g v := by
  have h : pin j w = c • pin f u + d • pin g v :=
    funext fun x => funext fun i =>
      socket_flat (l := Response.combine c d)
        (stream_sm a.force a.field) (stream_sm b.force b.field) (stream_sm k.force k.field)
        (fun _ hx => joint_combine (e hx) (p hx)) x i
  refine ⟨h, funext fun x => ?_⟩
  rw [forge, seed, h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    seedAt_add, seedAt_smul, seedAt_smul]
  rfl

lemma Ready.congr (a : Ready f u) (b : Ready g v)
    (e : EqOn f g tube) (p : EqOn u v tube) :
    pin f u = pin g v ∧ forge f u = forge g v := by
  simpa using b.combine b (c := 1) (d := 0) a (by simpa) (by simpa)

end

/-! ## Conjugation -/

section

noncomputable def anti : Rule := ⟨ccL.toContinuousLinearMap,0⟩

omit [Hyp.API] [Collar.Theory] [FG.Theory] in
lemma anti_rel (A B C) : anti.Rel A B C ↔ C = cc A := by
  change C = cc A + 0 ↔ _
  rw [add_zero]

omit [Hyp.API] [Collar.Theory] [FG.Theory] in
lemma anti_joint (f u x) :
    Joint anti (Motion.shift 0) (stream f u) (stream f u) (stream (cc ∘ f) (star u)) x :=
  Joint.flat fun i j => by
    rw [anti_rel]
    simp only [stream, flux, Conj.lower_eq, Function.comp_apply]
    exact Conj.flux_eq ..

lemma Fits.cc [FluxTheory] (h : Fits f u) (a : ContDiff ℝ ∞ f) :
    Fits (cc ∘ f) (star u) where
  sm := star_sm h.sm
  isW _ hx := Conj.isW (h.isW _ hx)
  reflects _ hx := Conj.reflects (h.reflects _ hx)
  closed := Joint.closed (h.sealed a) (h.sealed a)
    (stream_sm (cc_sm a) (star_sm h.sm)) (anti_joint f u)

lemma Ready.cc_forge [Hyp.RealAPI] (a : Ready f u) :
    forge (cc ∘ f) (star u) = cc ∘ forge f u := by
  funext x
  have s := stream_sm a.force a.field
  have h : pin (cc ∘ f) (star u) x = cc ∘ pin f u x := funext fun i =>
    (anti_rel ..).mp (socket_flat s s (stream_sm (cc_sm a.force) (star_sm a.field))
      (fun y _ => anti_joint f u y) x i)
  rw [forge, seed, h, Conj.seed_eq]
  rfl

end

/-! ## Motion -/

section

namespace Motion

variable (m : Motion)

noncomputable def rule : Rule :=
  ⟨((pullML m.sky).restrictScalars ℝ).toContinuousLinearMap, 0⟩

omit [Hyp.API] [Collar.Theory] [FG.Theory] in
lemma rule_rel (A B C) : m.rule.Rel A B C ↔ C = m.Uᵀ * A * m.U := by
  change C = m.Uᵀ * A * m.U + 0 ↔ _
  rw [add_zero]

omit [Hyp.API] [Collar.Theory] [FG.Theory] in
lemma col (i) : m.Jᵀ i = Complex.ofReal ∘ m.rot (e i) := by
  funext j
  change (m.jac j i : ℂ) = (((m.jac *ᵥ e i) j : ℝ) : ℂ)
  simp [e, mulVec, dotProduct, Pi.single_apply]

end Motion

variable [FluxTheory]

omit [Collar.Theory] [FG.Theory] in
lemma Motion.joint (m : Motion) (f u x) :
    Joint m.rule m (stream f u) (stream f u)
      (stream (m.matrix f) (m.frame u)) x := by
  have h : stream (m.matrix f) (m.frame u) x =
      pull2 m.J m.U (stream f u (m.go x)) := by
    rw [stream, m.lower_matrix]
    exact fluxAt_pull m.s x _ _ m.orth
  refine Pairing.cov2_basis fun i j => ?_
  simp only [Function.comp_apply, m.rule_rel, up_e]
  rw [h, pull2, of_apply, m.col, m.col, up_eval_cast]

lemma Fits.inv [Hyp.RealAPI] [TT.Theory] (h : Fits f u) (a : ContDiff ℝ ∞ f) :
    Fits (Motion.inv.matrix f) (Motion.inv.frame u) where
  sm := Motion.inv.frame_sm h.sm
  isW _ hx := Motion.inv_frame_isW (h.isW _ ((Motion.inv.mem _).mpr hx))
  reflects x hx := Motion.inv_reflects hx (h.reflects _
    ((Hyp.z_transform Motion.inv.orth _ x).trans hx))
  closed := Joint.closed (h.sealed a) (h.sealed a)
    (stream_sm (Motion.inv.matrix_sm a) (Motion.inv.frame_sm h.sm)) (Motion.inv.joint f u)

namespace Ready

omit [Collar.Theory] [FG.Theory] [FluxTheory] in
lemma motion (a : Ready f u) (m : Motion) : Ready (m.matrix f) (m.frame u) :=
  ⟨m.matrix_sm a.force, m.frame_sm a.field⟩

variable [Hyp.RealAPI]

lemma pin_eval (a : Ready f u) (m : Motion) (x i) :
    pin (m.matrix f) (m.frame u) x i =
      m.Uᵀ * eval1 (pin f u (m.go x)) (m.rot (e i)) * m.U := by
  have b := a.motion m
  have s := stream_sm a.force a.field
  exact (m.rule_rel ..).mp (socket_cov s s (stream_sm b.force b.field)
    (fun y _ => m.joint f u y) x i)

lemma motion_pin (a : Ready f u) (m : Motion) (x) :
    pin (m.matrix f) (m.frame u) x = pull1 m.J m.U (pin f u (m.go x)) := by
  funext i
  rw [a.pin_eval, pull1, m.col, pin, socket, Function.comp_apply, down_eval_cast, down_eval]

lemma motion_forge (a : Ready f u) (m : Motion) :
    forge (m.matrix f) (m.frame u) = m.matrix (forge f u) := by
  funext x
  rw [forge, seed, a.motion_pin]
  exact seedAt_pull m.s x _ m.orth

omit [Collar.Theory] [FG.Theory] [FluxTheory] [Hyp.RealAPI] [Hyp.API] in
lemma shift (a : Ready f u) (s) : Ready (f ∘ τ s) (u ∘ τ s) :=
  ⟨a.force.comp (sm_τ s), a.field.comp (sm_τ s)⟩

lemma shift_forge (a : Ready f u) (s) :
    forge (f ∘ τ s) (u ∘ τ s) = forge f u ∘ τ s := by
  simpa only [Motion.shift_matrix, Motion.shift_frame] using a.motion_forge (Motion.shift s)

lemma period_pin (a : Ready f u) :
    pin (f ∘ τ (2*π)) (u ∘ τ (2*π)) = pin f u ∘ τ (2*π) := by
  funext x i
  have h := a.pin_eval (Motion.shift (2*π)) x i
  rw [Motion.shift_matrix, Motion.shift_frame, Motion.shift_rot,
    Motion.shift_go, Motion.U, Motion.period_sky, Matrix.map_one _ (map_zero _) (map_one _),
    transpose_one, one_mul, mul_one] at h
  rw [h, pin, socket, Function.comp_apply, down_eval]
  rfl

lemma blend {j} {p : Test} (a : Ready f u) (b : Ready g v) (z : Ready j w)
    (h : Blend p f g j) (k : Blend p u v w) :
    Blend p (forge f u) (forge g v) (forge j w) := by
  intro x
  rw [((a.shift p.s).combine b (c := p.c) (d := p.d) z (fun y _ => h y) (fun y _ => k y)).2,
    a.shift_forge]
  rfl

end Ready
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Response
