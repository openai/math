module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Feed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WKBTranslate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Dressing a profile for the crossing test

Wave coefficients and their bounds in a zoom. We allow an additional smooth change
to an aligned chart. Packages the slow coefficients in `background`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open _root_.Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Classical
open scoped FastInstances.Normed
local notation "∞" => (WithTop.some (⊤ : ℕ∞))

local notation "X4" => V 4
local notation "Z4" => V 4 × ℝ

variable {E ι : Type} [Fintype ι]
local notation "U" => (ι → ℝ)
variable {W : Window} {z : Hy (V 5)} {b : Budget} {r : Hy ℝ}

/-- Inverse coordinate changes. -/
structure Lens where
  X : Hy (V 4 → V 4)
  Z : Hy (V 4 → V 4)
  inv : Ev (Function.LeftInverse Z X ∧ Function.LeftInverse X Z)

/-- Regularity at a point in new coordinates. -/
structure Lens.Good (M : Lens) (x : Hy X4) : Prop where
  X : AllJetAt .base 1 M.X x
  Z : AllJetAt .base 1 M.Z (M.X x)

def Lens.shift (M : Lens) (e : Hy (X4 → LC ι ℂ)) : Hy (X4 → LC ι ℂ) :=
  fun z => (e (M.X z)).push (j2 M.Z (M.X z))

def lensId : Lens := ⟨id, id, .of_forall ⟨fun _ => rfl, fun _ => rfl⟩⟩

theorem shift_id (e : Hy (X4 → LC ι ℂ)) :
    Eq (α := Hy _) (lensId.shift e) e := by
  funext k x
  simp [Lens.shift, lensId, ← Jet2.ident_eq]

/-! ### Differentiation in zoom coordinates -/

def zmap (W : Window) (z : Hy (V 5)) : Hy (X4 → X4) :=
  fun y => sp z + W.slen z * y

/-- Zoom to Euler map. -/
def screen (M : Lens) (W : Window) (z : Hy (V 5)) : Hy (X4 → X4) :=
  M.X ∘ zmap W z

def withAngle (f : X4 → X4) : Z4 → Z4 := fun y => (f y.1, y.2)

section

variable {A B F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Chart (g i : Hy (A → A)) (o : Hy A) : Prop where
  cont : Ev (ContinuousAt g o)
  inv : Ev (Function.LeftInverse i g ∧ Function.LeftInverse g i)
  icd (k : ℕ) : Ev (ContDiffAt ℝ k i (g o))

variable {g i : Hy (A → A)} {o : Hy A} {f : Hy (A → F)}

theorem Chart.cd (h : Chart g i o) (hf : AllJetAt b r (f ∘ g) o) (k : ℕ) :
    Ev (ContDiffAt ℝ k f (g o)) := by
  filter_upwards [h.inv, h.icd k, (hf k).cd] with _ hi hd hf
  simpa only [Function.comp_assoc, hi.2.comp_eq_id, Function.comp_id] using
    ContDiffAt.comp (g o) (by simpa only [hi.1 _] using hf : ContDiffAt ℝ k (f ∘ g) (i (g o))) hd

theorem Chart.deriv (h : Chart g i o) {v : A} {s : Hy ℝ}
    (hi : AllJetAt .base s (fun y => fderiv ℝ i (g y) v) o)
    (hf : AllJetAt b r (f ∘ g) o) :
    AllJetAt b (r * s) (fun y => fderiv ℝ f (g y) v) o := by
  apply (hf.fderiv.clm_apply (hi.mono_budget ?_)).congr
  · filter_upwards [h.inv, h.icd 1, h.cont, (hf 1).cd] with _ hin hi hg hf
    filter_upwards [hg.eventually (hi.eventually (by decide)), hf.eventually (by decide)]
      with y hi hf
    have d : DifferentiableAt ℝ (f ∘ g) (i (g y)) := by
      rw [hin.1 _]; exact hf.differentiableAt (by decide)
    have := fderiv_comp (g y) d (hi.differentiableAt (by decide))
    rw [hin.1 _, Function.comp_assoc, hin.2.comp_eq_id, Function.comp_id] at this
    rw [this]; rfl
  · exact Budget.base_le _

end

variable {M : Lens}

structure Spot (M : Lens) (W : Window) (z : Hy (V 5)) : Prop
    extends W.NormalAt z, M.Good (sp z)

namespace Spot

variable (h : Spot M W z)
include h

theorem x_bound : ‖sp z‖ ≲[.base] 1 :=
  by
    have e : Ev (‖sp z‖ = ‖M.Z (M.X (sp z))‖) := M.inv.mono fun hi => congrArg norm (hi.1 _).symm
    ugrow [e, h.Z.val]

theorem zm : AllJetAt .base 1 (zmap W z) 0 := by
  unfold zmap
  apply AllJetAt.add
  · exact .const h.x_bound
  apply AllJetAt.pi
  intro i
  have e : AllJetAt .base 1 (fun y : X4 => y i) 0 := (AllJetAt.id (.const _)).apply i
  have := e.const_smul (c := W.L z i.succ) (B := 1) (Budget.bound_base.mpr (h.L_le i.succ))
  simpa [Window.slen] using this

omit h in
theorem center : Ev (M.X (sp z) = screen M W z 0) := .of_forall (by simp [screen, zmap])

theorem scr : AllJetAt .base 1 (screen M W z) 0 :=
  h.zm.comp_left (h.X.congr_point (.of_forall (by simp [zmap])))

def unscr (M : Lens) (W : Window) (z : Hy (V 5)) : Hy (X4 → X4) :=
  fun y i => (W.slen z i)⁻¹ * (M.Z y i - sp z i)

theorem uns : AllJetAt .base (W.d z)⁻¹ (unscr M W z) (screen M W z 0) := by
  have hd := h.d_pos
  apply AllJetAt.pi
  intro i
  have e := ((h.Z.sub (.const h.x_bound)).congr_point (center (W := W))).apply i
  have hi : W.d z ≲ W.slen z i := h.d_L _
  exact (e.const_smul (c := (W.slen z i)⁻¹) .rfl).mono (by ugrow [hd, hi])

theorem chart : Chart (screen M W z) (unscr M W z) 0 where
  cont := (h.scr 0).cd.mono fun h => h.continuousAt
  inv := by
    have e : Ev (∀ i, W.slen z i ≠ 0) :=
      eventually_all.mpr fun i => (h.L_pos i.succ).mono fun e => e.ne'
    filter_upwards [e, M.inv] with _ e hi
    constructor
    · intro x
      funext i
      simp [unscr, screen, zmap, hi.1 _, e]
    · intro x
      have v : zmap W z (unscr M W z x) = M.Z x := by
        funext i; simp [zmap, unscr, e]
      simp [screen, v, hi.2 _]
  icd k := (h.uns k).cd

theorem pd {f : Hy (X4 → E)} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : AllJetAt b r (f ∘ screen M W z) 0) (j : Fin 4) :
    AllJetAt b (r/W.d z) (pd j f ∘ screen M W z) 0 := by
  simp only [div_eq_mul_inv]
  exact h.chart.deriv (v := Pi.single j 1)
    (h.scr.comp_left (h.uns.pd j)) hf

variable {θ : Hy ℝ}

theorem angle : Chart (withAngle (screen M W z)) (withAngle (unscr M W z)) (0, θ) where
  cont := h.chart.cont.mono fun hc =>
    (hc.comp (x := (0, θ)) (f := Prod.fst) continuousAt_fst).prodMk_nhds continuousAt_snd
  inv := h.chart.inv.mono fun hi => ⟨fun _ => Prod.ext (hi.1 _) rfl, fun _ => Prod.ext (hi.2 _) rfl⟩
  icd k := (h.chart.icd k).mono fun hc =>
    (hc.fun_comp (f := Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd

omit h in
theorem withAngle_deriv {f : X4 → X4} {x : Z4} (hf : DifferentiableAt ℝ f x.1) (v : Z4) :
    fderiv ℝ (withAngle f) x v = (fderiv ℝ f x.1 v.1, v.2) := by
  exact congrArg (fun d : Z4 →L[ℝ] Z4 => d v) (((hf.hasFDerivAt.comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd).fderiv)

private theorem tang (v : Z4) {s : Hy ℝ}
    (hs : 1 ≲[.base] s)
    (hi : AllJetAt .base s (fun y => fderiv ℝ (unscr M W z) (screen M W z y) v.1) 0) :
    AllJetAt .base s
      (fun y => fderiv ℝ (withAngle (unscr M W z)) (withAngle (screen M W z) y) v) (0, θ) := by
  apply ((all_pre (x := (0, θ)) (ContinuousLinearMap.fst ℝ X4 ℝ) hi).prodMk
    (.const (Budget.Bound.const ‖v.2‖ |>.trans hs))).congr
  filter_upwards [h.chart.cont, h.chart.icd 1] with _ hc hd
  filter_upwards [continuousAt_fst.eventually (hc.eventually (hd.eventually (by decide)))] with y hy
  exact withAngle_deriv (hy.differentiableAt (by decide)) v

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Hy (Z4 → E)}

theorem theta (hf : AllJetAt b r (f ∘ withAngle (screen M W z)) (0, θ)) :
    AllJetAt b r (dTheta f ∘ withAngle (screen M W z)) (0, θ) :=
  (h.angle.deriv (h.tang (0, 1) .rfl (by simp only [map_zero]; exact .zero)) hf).mono
    (by ugrow [])

theorem space (hf : AllJetAt b r (f ∘ withAngle (screen M W z)) (0, θ)) (j : Fin 4) :
    AllJetAt b (r/W.d z) (dSpace j f ∘ withAngle (screen M W z)) (0, θ) :=
  (h.angle.deriv (h.tang (Pi.single j 1, 0) (by ugrow [h.d_pos, h.d_le])
    (h.scr.comp_left (h.uns.pd j))) hf).mono (by ugrow [])

end Spot

/-! ### Wave coefficients

Compare two slow columns (parametrized two-jets) and their linearizations.
-/

def complexL : LC ι ℝ →L[ℝ] LC ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := LC.toComplex
      map_add' := by
        intro l m
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
          ext <;> simp [LC.toComplex, LC.b, LC.c]
      map_smul' := by
        intro r l
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
          ext <;> simp [LC.toComplex, LC.b, LC.c] }

theorem complex_cd : ContDiff ℝ ∞ (LC.toComplex (I := ι)) :=
  by exact (complexL (ι := ι)).contDiff

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Column (E ι : Type) := E × Jet2 (ι → ℝ)

def bottom (c : Column E ι) := (c.1, c.2.1.1)

def fieldOp (F : QForm E ι) (j : Jet2 X4) (c : Column E ι) : LC ι ℂ :=
  ((F.form 1).lin c).toComplex.push j

theorem fieldOp_cd {F : QForm E ι} {j : Jet2 X4} {c : Column E ι} (h : law F (bottom c)) :
    ContDiffAt ℝ ∞ (fun w => fieldOp F w.1 w.2) (j, c) := by
  have hl : ContDiffAt ℝ ∞ (F.form 1).lin c := h.self_of_nhds.1.lin
  have hp := complex_cd.contDiffAt.fun_comp _ (hl.fun_comp (f := Prod.snd) (j, c) contDiffAt_snd)
  have he := LC.push_cd (I := ι) (K := ℂ) (n := ∞)
  have hr := he.contDiffAt.fun_comp _ (hp.prodMk contDiffAt_fst)
  exact hr

variable {A B : Type} [NormedAddCommGroup A]

theorem toLimit [ProperSpace A] {x : Hy A} (hx : ‖x‖ ≲[.base] 1) :
    ∃ y, Near (𝓝 y) x := by
  obtain ⟨c, hc, h⟩ := Budget.bound_base.mp hx
  exact exists_near_of_norm_le (C := c) (by simpa using h)

theorem moveNear {x y : Hy A} {x₀ : A} (h : Near (𝓝 x₀) x) (hxy : ‖y-x‖ ≺ 1) :
    Near (𝓝 x₀) y :=
  h.trans_dist (near_zero_iff.mpr (by simpa only [dist_eq_norm', ] using hxy))

variable [NormedSpace ℝ A]

structure Sound (F : QForm E ι) (o : Hy A) (c : Hy (A → Column E ι)) : Prop where
  jet : AllJetAt .base 1 c o
  lim : ∃ v, Near (𝓝 v) (c o) ∧ law F (bottom v)

variable {F : QForm E ι} {o : Hy A} {j : Hy (A → Jet2 X4)}
variable {c u : Hy (A → Column E ι)}

theorem Sound.op (h : Sound F o c) (hj : AllJetAt .base 1 j o) :
    AllJetAt .base 1 (fun x => fieldOp F (j x) (c x)) o := by
  obtain ⟨v, hv, L⟩ := h.lim
  obtain ⟨t, ht⟩ := toLimit hj.val
  have p := (hj.prodMk h.jet).comp_left (.of_near (fieldOp_cd L) (ht.prodMk hv))
  exact p

theorem error_add {f g : Hy (A → E)} (hf : AllJetAt .base 1 f o)
    (h : AllJetAt b r (fun x => g x - f x) o) (hr : r ≺[b] 1) :
    AllJetAt .base 1 g o := by
  have p : AllJetAt .base 1 (fun x => g x - f x) o :=
    fun k => ⟨(h k).cd, by ugrow [(h k).bound, hr]⟩
  simpa only [sub_add_cancel] using p.add hf

theorem Sound.compare (h : Sound F o c)
    (hd : AllJetAt b r (fun x => u x - c x) o)
    (hr : r ≺[b] 1) (hj : AllJetAt .base 1 j o) :
    Sound F o u ∧ AllJetAt b r (fun x => fieldOp F (j x) (u x) - fieldOp F (j x) (c x)) o := by
  obtain ⟨v, hv, L⟩ := h.lim
  obtain ⟨t, ht⟩ := toLimit hj.val
  have hn := moveNear hv (y := u o) (by ugrow [hd.val, hr])
  have hu := error_add h.jet hd hr
  refine ⟨⟨hu, v, hn, L⟩, ?_⟩
  have e : AllJetAt b r (fun x => (j x, u x) - (j x, c x)) o := by
    apply AllJetAt.prodMk _ hd
    simp only [sub_self]
    exact .zero
  exact e.comp_sub_of_near ((hj.prodMk hu).mono_budget (Budget.base_le _))
    ((hj.prodMk h.jet).mono_budget (Budget.base_le _))
    (fieldOp_cd L) (ht.prodMk hn) (ht.prodMk hv)

theorem Sound.compare_a (h : Sound F o c)
    (hd : AllJetAt b r (fun x => bottom (u x) - bottom (c x)) o)
    (hr : r ≺[b] 1) (hj : AllJetAt .base 1 j o) :
    AllJetAt b r (fun x => (fieldOp F (j x) (u x)).a - (fieldOp F (j x) (c x)).a) o := by
  let g : Hy (A → Column E ι) := fun x =>
    ((u x).1, ((u x).2.1.1, (c x).2.1.2), (c x).2.2)
  have d : AllJetAt b r (fun x => g x - c x) o := by
    simp only [g, Prod.sub_def, sub_self]
    exact hd.fst.prodMk ((hd.snd.prodMk .zero).prodMk .zero)
  have e := (h.compare d hr hj).2.fst
  exact e

private theorem field_match (j : Jet2 X4) {c u : Column E ι}
    (hp : c.1 = u.1) (hg : c.2.1 = u.2.1) :
    (fieldOp F j c).a = (fieldOp F j u).a ∧
    (fieldOp F j c).b = (fieldOp F j u).b := by
  simp only [fieldOp, LC.push, LC.a, LC.b, LC.toComplex, LC.c, Form.lin, hp, hg]
  exact ⟨trivial, trivial⟩

theorem Sound.compare_b (h : Sound F o c)
    (hd : AllJetAt b r (fun x => ((u x).1 - (c x).1, (u x).2.1 - (c x).2.1)) o)
    (hr : r ≺[b] 1) (hj : AllJetAt .base 1 j o) :
    AllJetAt b r (fun x => (fieldOp F (j x) (u x)).b - (fieldOp F (j x) (c x)).b) o := by
  let g : Hy (A → Column E ι) := fun x => ((u x).1, (u x).2.1, (c x).2.2)
  have d : AllJetAt b r (fun x => g x - c x) o := by
    simp only [g, Prod.sub_def, sub_self]
    exact hd.fst.prodMk (hd.snd.prodMk .zero)
  apply (h.compare d hr hj).2.snd.fst.congr
  refine .of_forall (Eventually.of_forall fun x => ?_)
  exact congrArg (· - (fieldOp F (j x) (c x)).b)
    (field_match (F := F) (c := u x) (u := g x) (j x) rfl rfl).2

theorem Sound.comp [NormedAddCommGroup B] [NormedSpace ℝ B] {g : Hy (B → A)} {p : Hy B}
    (h : Sound F o c) (hg : AllJetAt .base 1 g p) (e : Ev (o = g p)) :
    Sound F p (c ∘ g) := by
  obtain ⟨v, hv, L⟩ := h.lim
  exact ⟨hg.comp_left (h.jet.congr_point e), v, hv.congr (e.mono fun e => congrArg c e), L⟩

theorem Sound.code (h : Sound F o c) :
    ∃ v, Near (𝓝 v) (bottom (c o)) ∧ law F v := by
  obtain ⟨v, hv, L⟩ := h.lim
  exact ⟨_, hv.fst.prodMk hv.snd.fst.fst, L⟩

theorem code_sound [FiniteDimensional ℝ E] (h : AllJetAt .base 1 c o)
    (hc : ∃ v, Near (𝓝 v) (bottom (c o)) ∧ law F v) : Sound F o c := by
  obtain ⟨v, hv, L⟩ := hc
  obtain ⟨w, hw⟩ := toLimit h.val
  have e : v = bottom w := hv.unique (hw.fst.prodMk hw.snd.fst.fst)
  exact ⟨h, w, hw, e ▸ L⟩

theorem fieldOp_symm (j : Jet2 X4) {v : Column E ι} (h : (F.a (bottom v)).IsSymm) :
    (fieldOp F j v).a.IsSymm := by
  change (j.1.jac * F.a (bottom v) * j.1.jacᵀ).IsSymm
  simp [Matrix.IsSymm, Matrix.transpose_mul, h.eq, mul_assoc]

omit [NormedSpace ℝ A] in
theorem code_symm (hc : ∃ v, Near (𝓝 v) (bottom (c o)) ∧ law F v)
    (h : Ev (ContinuousAt c o)) (j : Hy (A → Jet2 X4)) :
    Ev (∀ᶠ x in 𝓝 o, (fieldOp F (j x) (c x)).a.IsSymm) := by
  obtain ⟨v, hv, L⟩ := hc
  filter_upwards [h, hv.tendsto.eventually (eventually_eventually_nhds.mpr L)] with _ hc hL
  exact ((hc.fst.prodMk_nhds hc.snd.fst.fst).eventually hL).mono fun x hx =>
    fieldOp_symm _ hx.2

theorem all_j2 {f : Hy (X4 → A)} {x : Hy X4}
    (h : AllJetAt b r f x) : AllJetAt b r (j2 f) x :=
  (h.prodMk (.pi fun _ => h.pd _)).prodMk (.pi fun _ => .pi fun _ => (h.pd _).pd _)

/-! ### The slow coefficients -/

variable (R : Profile E ι)

def col (g : Hy (X4 → U)) : Hy (X4 → Column E ι) :=
  fun x => (R.p x, j2 g x)

def coat (M : Lens) (g : Hy (X4 → U)) : Hy (X4 → LC ι ℂ) :=
  M.shift (coeff R.F R.p g)

/-- Under and actual slow coefficients. -/
def slow (M : Lens) (G : Hy (X4 → U)) : Slow ι where
  a i z := (if i then R.coat M R.g (sp z) else R.coat M G (sp z)).a
  b i z := (if i then R.coat M R.g (sp z) else R.coat M G (sp z)).b
  c i z := (if i then R.coat M R.g (sp z) else R.coat M G (sp z)).c
structure Wardrobe (M : Lens) (G : Hy (X4 → U)) (W : Window) : Prop where
  normal : W.Normal
  chart (z : Hy (V 5)) : W.under z → M.Good (sp z)
  under (z : Hy (V 5)) : W.under z → Sound R.F (M.X (sp z)) (R.col G)
  low (z : Hy (V 5)) : W.Low z → Ev (R.g =ᶠ[𝓝 (M.X (sp z))] G)
  gap (z : Hy (V 5)) : W.Band z → ∃ r : Hy ℝ, r ≲ W.w z ∧ r / W.d z ^ 2 ≺ 1 ∧
    AllJetAt .base r ((R.g-G) ∘ screen M W z) 0
  aligned (z : Hy (V 5)) (_ : W.Band z) (i j : Fin 4) :
    AllJetAt .base (W.slen z i * W.slen z j / W.d z)
      (fun y => (R.coat M R.g (zmap W z y)).a i j) 0

variable {R} {G : Hy (X4 → ι → ℝ)}

theorem scaled_sp {f : Hy (X4 → A)}
    (h : AllJetAt b r (f ∘ zmap W z) 0) :
    W.ScaledAt b r (fun y => f (sp y)) z := by
  have a : Ev (0 = sp (0 : V 5)) := .of_forall rfl
  exact all_pre (x := 0) (spCLM 4) (h.congr_point a)

namespace Wardrobe

variable (h : Wardrobe R M G W)
include h

theorem spot (hz : W.Band z) : Spot M W z :=
  ⟨h.normal z hz, h.chart z hz.1⟩
theorem under_op (hz : W.under z) :
    AllJetAt .base 1 (R.coat M G) (sp z) :=
  (h.chart z hz).X.comp_left ((h.under z hz).op (all_j2 (h.chart z hz).Z))

theorem low_op (hz : W.Low z) :
    Ev (R.coat M R.g =ᶠ[𝓝 (sp z)] R.coat M G) := by
  filter_upwards [h.low z hz, ((h.chart z hz.1).X 0).cd] with _ he hc
  filter_upwards [hc.continuousAt.eventually he.eventuallyEq_nhds] with x hx
  simp only [coat, Lens.shift, coeff, j2_congr hx]

end Wardrobe

theorem Spot.gap_pd (h : Spot M W z) {f g : Hy (X4 → A)}
    (hd : AllJetAt b r (fun y => f (screen M W z y) - g (screen M W z y)) 0)
    (hg : AllJetAt .base 1 (g ∘ screen M W z) 0) (i : Fin 4) :
    AllJetAt b (r / W.d z)
      (fun y => SmoothBranching.pd i f (screen M W z y) - SmoothBranching.pd i g (screen M W z y)) 0 := by
  apply (h.pd (f := f-g) hd i).congr
  filter_upwards [h.chart.cd (f := f-g) hd 1, h.chart.cd hg 1, h.chart.cont] with _ hd hg hc
  have hf : ContDiffAt ℝ 1 f (screen M W z 0) := by
    simpa using hd.add hg
  filter_upwards [hc.eventually (hf.eventually (by decide)), hc.eventually
    (hg.eventually (by decide))] with y hf hg
  exact (pd_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide))).symm

namespace Wardrobe

structure BandOp (R : Profile E ι) (M : Lens) (G : Hy (X4 → U)) (W : Window)
    (z : Hy (V 5)) : Prop where
  sound : Sound R.F 0 (R.col R.g ∘ screen M W z)
  a : AllJetAt .base (1 * W.w z) ((fun x => (R.coat M R.g x).a - (R.coat M G x).a) ∘ zmap W z) 0
  b : AllJetAt .base (1 * W.w1 z) ((fun x => (R.coat M R.g x).b - (R.coat M G x).b) ∘ zmap W z) 0
  c : AllJetAt .base (1 * W.w2 z) ((fun x => (R.coat M R.g x).c - (R.coat M G x).c) ∘ zmap W z) 0

end Wardrobe

theorem Spot.coord (hs : Spot M W z) :
    AllJetAt .base 1 (j2 M.Z ∘ screen M W z) 0 :=
  hs.scr.comp_left ((all_j2 hs.Z).congr_point Spot.center)

namespace Wardrobe

variable (h : Wardrobe R M G W)
include h

theorem band (hz : W.Band z) : BandOp R M G W z := by
  have s := h.spot hz
  have p := s.d_pos
  have d := s.d_le
  let scr : Hy (X4 → X4) := screen M W z
  let u : Hy (X4 → Column E ι) := R.col R.g ∘ scr
  let c : Hy (X4 → Column E ι) := R.col G ∘ scr
  have h0 : Sound R.F 0 c := (h.under z hz.1).comp s.scr Spot.center
  obtain ⟨r, hr, e, g⟩ := h.gap z hz
  have g1 := s.gap_pd (f := R.g) (g := G) g h0.jet.snd.fst.fst
  have d0 : AllJetAt .base r (fun x => bottom (u x) - bottom (c x)) 0 := by
    apply AllJetAt.prodMk
    · simp only [u, c, Function.comp_apply, col, bottom, sub_self]
      exact .zero
    · exact g
  have d1 : AllJetAt .base (r / W.d z)
      (fun x => ((u x).1 - (c x).1, (u x).2.1 - (c x).2.1)) 0 := by
    have e := d0.mono (B := r / W.d z) (by ugrow [p, d])
    exact e.fst.prodMk (e.snd.prodMk (.pi g1))
  have d2 : AllJetAt .base (r / W.d z ^ 2) (fun x => u x - c x) 0 := by
    have e := d1.mono (B := r / W.d z ^ 2) (by ugrow [p, d])
    exact e.fst.prodMk (e.snd.prodMk (.pi fun i => .pi fun j =>
      (s.gap_pd (g1 j) (h0.jet.snd.fst.snd.apply j) i).mono (by ugrow [])))
  have a := h0.compare_a d0 (by ugrow [e, p, d]) s.coord
  have b := h0.compare_b d1 (by ugrow [e, p, d]) s.coord
  obtain ⟨sound, c'⟩ := h0.compare d2 (by ugrow [e]) s.coord
  refine ⟨sound, a.mono ?_, b.mono ?_, c'.snd.snd.mono ?_⟩
  · ugrow [hr]
  · unfold Window.w1; ugrow [hr]
  · unfold Window.w2; ugrow [hr]

private theorem sym_under (hz : W.under z) :
    Ev (∀ᶠ x in 𝓝 (sp z), (R.coat M G x).a.IsSymm) := by
  have hc := h.under z hz
  filter_upwards [code_symm hc.code ((hc.jet 0).cd.mono fun h => h.continuousAt)
    (j2 M.Z), ((h.chart z hz).X 0).cd] with _ he hx
  exact hx.continuousAt.eventually he

private theorem sym (i : Bool) (hz : W.Here i z) :
    Ev (∀ᶠ x in 𝓝 (sp z), (if i then R.coat M R.g x else R.coat M G x).a.IsSymm) := by
  cases i; · exact h.sym_under hz
  simp only [↓reduceIte]
  rcases hz with hz|hz
  · filter_upwards [h.low_op hz, h.sym_under hz.1] with _ e sym
    filter_upwards [e, sym] with x e sym using e.symm ▸ sym
  have s := h.spot hz
  have hc := (h.band hz).sound
  have center := Spot.center (M := M) (z := z) (W := W)
  obtain ⟨v, n, L⟩ := hc.code
  have cd := s.chart.cd (f := R.col R.g) hc.jet 0
  have sy := code_symm (c := R.col R.g) ⟨v, n, L⟩
    (cd.mono fun h => h.continuousAt) (j2 M.Z)
  filter_upwards [sy, center, (s.X 0).cd] with _ sy e hc
  rw [←e] at sy
  exact hc.continuousAt.eventually sy

theorem background : Background W (R.slow M G) where
  symm i _ hz := (h.sym i hz).mono fun h => (spCLM 4).continuous.continuousAt.eventually h
  a := {
    under := fun _ hz => all_pre (spCLM 4) (h.under_op hz).fst
    low := fun _ hz => (h.low_op hz).mono fun he =>
      (spCLM 4).continuous.continuousAt.eventually (he.mono fun _ e => congrArg LC.a e)
    band := fun _ hz => scaled_sp (h.band hz).a
  }
  b := {
    under := fun _ hz => all_pre (spCLM 4) (h.under_op hz).snd.fst
    low := fun _ hz => (h.low_op hz).mono fun he =>
      (spCLM 4).continuous.continuousAt.eventually (he.mono fun _ e => congrArg LC.b e)
    band := fun _ hz => scaled_sp (h.band hz).b
  }
  c := {
    under := fun _ hz => all_pre (spCLM 4) (h.under_op hz).snd.snd
    low := fun _ hz => (h.low_op hz).mono fun he =>
      (spCLM 4).continuous.continuousAt.eventually (he.mono fun _ e => congrArg LC.c e)
    band := fun _ hz => scaled_sp (h.band hz).c
  }
  aligned z hz i j := scaled_sp (f := fun x => (R.coat M R.g x).a i j) (h.aligned z hz i j)

end Wardrobe
/-! ### Fast column

Prescribe the full wave by an arbitrary phase shift. This keeps periodicity,
matching, and evaluation simple even on the inactive set. -/

def embed : U →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

def point (X : X4 → X4) (y : V 6) : Z4 := (X (sp (sp y)), y 0)

variable (R) (M : Lens) (ω : Scale)

def shot : Hy (Z4 → Column E ι) :=
  fun y => (R.p y.1, j2 (R.g + ω.K⁻¹ • (R.amp ∘ turnTo R.φ ω.K⁻¹ y.1 y.2)) y.1)

def stamp : Hy (Z4 → LC ι ℂ) :=
  fun y => fieldOp R.F (j2 M.Z y.1) (R.shot ω y)

def echo : Hy (V 6 → ι → ℂ) :=
  fun y => embed (dTheta R.amp (point M.X y))

def acoustic (c : E × U) (ξ : X4) :=
  embed ((R.F.form 1).acoustic c ξ)

def heed : Hy (X4 → ι → ℂ) :=
  fun x => R.acoustic (R.p x, R.g x) (grad R.φ x)

/-- Delta coefficients at arbitrary angle, splitting off the rank-one potential. -/
def fast : Cross.Fast ι where
  period := 2 * Real.pi
  active z := R.active (M.X (sp z))
  Φ := R.φ ∘ M.X
  a y := (R.stamp M ω (point M.X y)).a - (R.coat M R.g (sp (sp y))).a
  b y := (R.stamp M ω (point M.X y)).b - (R.coat M R.g (sp (sp y))).b
  c y := (R.stamp M ω (point M.X y)).c - (R.coat M R.g (sp (sp y))).c
    - ω.K • Matrix.vecMulVec (pd 0 (R.echo M) y) (R.heed (M.X (sp (sp y))))
  Z := R.echo M
  ℓ z := R.heed (M.X (sp z))

theorem model_true [UIdx] (y : V 6) (G : Hy (X4 → U)) :
    (R.fast M ω).model ω (R.slow M G) true y = R.stamp M ω (point M.X y) := by
  simp only [Fast.model, Fast.a', Fast.b', Fast.c', addFast, slow, fast, ↓reduceIte,
    add_sub_cancel, ← add_sub_assoc, sub_add_cancel]

theorem physical_true [UIdx] (z : V 5) (G : Hy (X4 → U)) :
    (R.fast M ω).physical ω (R.slow M G) true z = M.shift (R.model ω) (sp z) := by
  rw [Fast.physical, model_true]
  simp only [fast, stamp, shot, point, Function.comp_apply, sp_tx, tx_zero]
  have e : turnTo R.φ ω.K⁻¹ (M.X (sp z)) (ω.K * R.φ (M.X (sp z))) = angle R.φ ω.K⁻¹ := by
    simpa [angle] using turnTo_angle R.φ ω.K⁻¹ (M.X (sp z))
  rw [e]
  rfl

theorem physical_under [UIdx] (z : V 5) (G : Hy (X4 → U)) :
    (R.fast M ω).physical ω (R.slow M G) false z = R.coat M G (sp z) := by
  simp only [Fast.physical, Fast.model, Fast.a', Fast.b', Fast.c', addFast, slow, sp_tx]
  simp

theorem stamp_quiet [UIdx] {x : X4} (h : ¬R.active (M.X x)) (θ : ℝ) :
    R.stamp M ω (M.X x, θ) = R.coat M R.g x := by
  have e := j2_congr (f := R.g + ω.K⁻¹ • (R.amp ∘ turnTo R.φ ω.K⁻¹ (M.X x) θ))
    (g := R.g) ((not_not.mp h).mono fun y hy => by simp [turnTo, hy])
  simp only [stamp, shot, e]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem echo_quiet [UIdx] {y : V 6} (h : ¬R.active (M.X (sp (sp y)))) :
    R.echo M y = 0 := by
  have e : R.amp =ᶠ[𝓝 (point M.X y)] fun _ => 0 :=
    ((continuousAt_fst (p := point M.X y)).eventually (not_not.mp h)).mono fun _ hy => hy _
  simp [echo, dTheta, e.fderiv_eq]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem dormant [UIdx] {x : X4} (h : ¬R.active x) : ∀ᶠ y in 𝓝 x, ¬R.active y :=
  (eventually_eventually_nhds.mpr (not_not.mp h)).mono fun _ hy => not_not.mpr hy

theorem quiet (hc : Ev (ContinuousAt M.X (sp z))) (h : Ev (¬R.active (M.X (sp z)))) :
    QuietAt (R.fast M ω) z := by
  have e : Ev (∀ᶠ w in 𝓝 z, ¬R.active (M.X (sp w))) := by
    filter_upwards [hc, h] with _ hc h using
      (spCLM 4).continuous.continuousAt.eventually (hc.eventually (R.dormant h))
  constructor
  · exact e.mono fun e => e.mono fun w h θ => by simp [fast, point, R.stamp_quiet M ω h]
  · exact e.mono fun e => e.mono fun w h θ => by simp [fast, point, R.stamp_quiet M ω h]
  · refine e.mono fun e => ((eventually_eventually_nhds.mpr e).and e).mono fun w h θ => ?_
    have z : R.echo M =ᶠ[𝓝 (tx θ w)] fun _ => 0 :=
      ((spCLM 5).continuous.continuousAt.eventually (by
        change ∀ᶠ _ in 𝓝 (sp (tx θ w)), _
        simpa using h.1)).mono fun _ h => R.echo_quiet M h
    simp [fast, point, R.stamp_quiet M ω h.2, z.pd_eq, pd_const]
  · exact e.mono fun e => e.mono fun w h θ => R.echo_quiet M (by simpa)

local notation "T" => 2 * Real.pi

theorem amp_period [UIdx] {x : X4}
    (h : ∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => R.amp (y, θ)) T)
    (θ : ℝ) :
    R.stamp M ω (x, θ + T) = R.stamp M ω (x, θ) ∧
    dTheta R.amp (x, θ + T) = dTheta R.amp (x, θ) := by
  constructor
  · simp only [stamp, shot]
    refine congrArg (fieldOp _ _) (congrArg (Prod.mk _) (j2_congr ?_))
    filter_upwards [h] with y hy
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, turnTo, add_right_comm θ (T)]
    exact congrArg (fun u => R.g y + ω.K⁻¹ • u) (hy _)
  · have e : (fun y => R.amp (y + (0, T))) =ᶠ[𝓝 (x, θ)] R.amp := by
      filter_upwards [continuousAt_fst.eventually h] with y hy
      simpa only [Prod.add_def, add_zero] using hy y.2
    have d := e.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp_add_right] at d
    simpa only [dTheta, Prod.add_def, add_zero] using congrArg (fun L => L (0, 1)) d

theorem period (hc : Ev (ContinuousAt M.X (sp z)))
    (h : Ev (∀ᶠ y in 𝓝 (M.X (sp z)), Function.Periodic (fun θ => R.amp (y, θ)) T)) :
    let f := R.fast M ω
    OverPeriodic T z f.a ∧ OverPeriodic T z f.b ∧
      OverPeriodic T z f.c ∧ OverPeriodic T z f.Z := by
  dsimp only
  unfold OverPeriodic
  simp only [←ev_and]
  filter_upwards [hc, h] with _ hc h
  have e : ∀ᶠ w in 𝓝 z, ∀ᶠ y in 𝓝 (M.X (sp w)), Function.Periodic (fun θ => R.amp (y, θ)) T :=
    (spCLM 4).continuous.continuousAt.eventually (hc.eventually (eventually_eventually_nhds.mpr h))
  have p : ∀ᶠ w in 𝓝 z, Function.Periodic (fun θ => R.echo M (tx θ w)) T := by
    refine e.mono fun w h θ => ?_
    simp only [echo, point, sp_tx, tx_zero, (R.amp_period M ω h θ).2]
  refine ⟨?_, ?_, ?_, p⟩
  · refine e.mono fun w h θ => ?_
    simp only [fast, point, sp_tx, tx_zero, (R.amp_period M ω h θ).1]
  · refine e.mono fun w h θ => ?_
    simp only [fast, point, sp_tx, tx_zero, (R.amp_period M ω h θ).1]
  · filter_upwards [e, eventually_eventually_nhds.mpr p] with w h hp θ
    have d : pd 0 (R.echo M) (tx (θ + T) w) = pd 0 (R.echo M) (tx θ w) := by
      have e : (fun y => R.echo M (y + tx T 0)) =ᶠ[𝓝 (tx θ w)] R.echo M := by
        rw [← sp_tx θ w] at hp
        filter_upwards [(spCLM 5).continuous.continuousAt.eventually hp] with y hy
        rw [←tx_sp y, ←tx_add, add_zero]; exact hy (y 0)
      simpa only [pd, fderiv_comp_add_right, ←tx_add, add_zero] using (e.pd_eq (i := 0))
    simp only [fast, point, sp_tx, tx_zero, (R.amp_period M ω h θ).1, d]

/-- Column for tamely bounding the modulated coefficients; drops the part of
the hessian explicitly of size K. -/
def soft : Hy (Z4 → Column E ι) :=
  fun y => (R.p y.1, beat ω.K⁻¹ (j2 R.g y.1) (jCov R.φ y.1) (jFast R.amp y))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem base_soft [UIdx] (y : Z4) :
    bottom (R.soft ω y) = (R.p y.1, R.g y.1 + ω.K⁻¹ • R.amp y) :=
  Prod.ext rfl (beat_val _ _ _ _)

/-- Active site. -/
structure Fire (W : Window) (z : Hy (V 5)) : Prop where
  spot : Spot M W z
  slow : Sound R.F 0 (R.col R.g ∘ screen M W z)
  busy : R.Busy ω (M.X (sp z)) 0 (screen M W z) (W.d z) (W.w z)

variable {R M ω}

theorem all_fst {f : Hy (X4 → A)} (h : AllJetAt b r f 0) {θ : Hy ℝ} :
    AllJetAt b r (fun y : Z4 => f y.1) (0, θ) :=
  all_pre (x := (0, θ)) (ContinuousLinearMap.fst ℝ X4 ℝ) h

theorem sound_fst {c : Hy (X4 → Column E ι)} (h : Sound F 0 c) {θ : Hy ℝ} :
    Sound F (0, θ) (fun y : Z4 => c y.1) :=
  ⟨all_fst h.jet, h.lim⟩

namespace Fire

variable (h : R.Fire M ω W z)
include h

local notation "s" => screen M W z
local notation "d" => W.d z
local notation "w" => W.w z
local notation "a" => ω.a

variable (θ : Hy ℝ)

theorem amp : AllJetAt ω.sub (a * w) (R.amp ∘ withAngle s) (0, θ) := h.busy.amp _

theorem gradφ : AllJetAt .base (1/d) (grad R.φ ∘ s) 0 :=
  .pi fun i => h.spot.pd h.busy.phase i

theorem diff0 : AllJetAt ω.sub (ω.K⁻¹ * a * w) (fun y =>
    bottom (R.soft ω (withAngle s y)) - bottom (R.col R.g (s y.1))) (0, θ) := by
  simp only [base_soft]
  simp only [bottom, col, j2, j1, withAngle, Prod.sub_def, sub_self, add_sub_cancel_left]
  exact .prodMk .zero (((h.amp θ).const_smul (c := ω.K⁻¹) .rfl).mono (by ugrow []))

theorem diff1 : AllJetAt ω.sub (a * W.w1 z)
    (fun y => let c := R.soft ω (withAngle s y); let u := R.col R.g (s y.1)
              (c.1-u.1, c.2.1-u.2.1)) (0, θ) := by
  have dd := (h.diff0 θ).mono (B := a * W.w1 z) (by
    unfold Window.w1; ugrow [ω.K_sub, h.spot.d_pos, h.spot.d_le])
  refine dd.fst.prodMk (dd.snd.prodMk (.pi fun i => ?_))
  change AllJetAt _ _ (fun y => pd i R.g (s y.1) + ω.K⁻¹ • dSpace i R.amp (withAngle s y)
    + pd i R.φ (s y.1) • dTheta R.amp (withAngle s y) - pd i R.g (s y.1)) _
  simp only [add_assoc, add_sub_cancel_left, Window.w1]
  have x := h.amp θ
  have g := (all_fst (θ := θ) (h.gradφ.apply i)).mono_budget (Budget.base_le ω.sub)
  exact .add (((h.spot.space x i).const_smul (c := ω.K⁻¹) .rfl).mono (by ugrow [ω.K_sub]))
    ((g.smul (h.spot.theta x)).mono (by ugrow []))

theorem diff : AllJetAt ω.sub (a * W.w2 z)
    (fun y => R.soft ω (withAngle s y) - R.col R.g (s y.1)) (0, θ) := by
  have dd := (h.diff1 θ).mono (B := a * W.w2 z) (by
    unfold Window.w1 Window.w2; ugrow [h.spot.d_pos, h.spot.d_le])
  refine dd.fst.prodMk (dd.snd.prodMk (.pi fun i => .pi fun j => ?_))
  let v : Hy (Z4 → U) := dTheta R.amp
  change AllJetAt _ _ (fun y => hess R.g (s y.1) i j
    + ω.K⁻¹ • dSpace i (dSpace j R.amp) (withAngle s y)
    + (pd i R.φ (s y.1) • dSpace j v (withAngle s y)
      + pd j R.φ (s y.1) • dSpace i v (withAngle s y)
      + pd i (pd j R.φ) (s y.1) • v (withAngle s y))
    - hess R.g (s y.1) i j) _
  simp only [add_assoc, add_sub_cancel_left, Window.w2]
  have x := h.amp θ
  have t := h.spot.theta x
  have g k := (all_fst (θ := θ) (h.gradφ.apply k)).mono_budget (Budget.base_le ω.sub)
  have e := h.spot.pd (f := pd j R.φ) (h.gradφ.apply j) i
  have g2 := (all_fst (θ := θ) e).mono_budget (Budget.base_le ω.sub)
  have f := (h.spot.space (h.spot.space x j) i).const_smul (c := ω.K⁻¹) .rfl
  exact .add (f.mono (by ugrow [ω.K_sub])) (.add (((g i).smul (h.spot.space t j)).mono
    (by ugrow [])) (.add (((g j).smul (h.spot.space t i)).mono (by ugrow []))
      ((g2.smul t).mono (by ugrow []))))

theorem small : ω.K⁻¹ * a * w ≺[ω.sub] 1 := by
  ugrow [ω.K_sub, ω.a_sub, h.spot.w_le, h.spot.d_le]

def mild (R : Profile E ι) (M : Lens) (ω : Scale) : Hy (Z4 → LC ι ℂ) :=
  fun y => fieldOp R.F (j2 M.Z y.1) (R.soft ω y) -
    fieldOp R.F (j2 M.Z y.1) (R.col R.g y.1)

theorem mild_a : AllJetAt ω.sub (ω.K⁻¹ * a * w)
    (fun y => (mild R M ω (withAngle s y)).a) (0, θ) :=
  (sound_fst h.slow).compare_a (u := R.soft ω ∘ withAngle s) (h.diff0 θ) h.small (all_fst h.spot.coord)

theorem mild_b : AllJetAt ω.sub (a * W.w1 z)
    (fun y => (mild R M ω (withAngle s y)).b) (0, θ) :=
  (sound_fst h.slow).compare_b (u := R.soft ω ∘ withAngle s) (h.diff1 θ)
    (by unfold Window.w1; ugrow [ω.a_sub, h.spot.w_le, h.spot.d_le])
    (all_fst h.spot.coord)

theorem mild_all : Sound R.F (0, θ) (R.soft ω ∘ withAngle s) ∧
    AllJetAt ω.sub (a * W.w2 z) (mild R M ω ∘ withAngle s) (0, θ) :=
  (sound_fst h.slow).compare (h.diff θ)
    (by unfold Window.w2; ugrow [ω.a_sub, h.spot.w_le, h.spot.d_le])
    (all_fst h.spot.coord)

omit h in
theorem acoustic_scale {D : ℝ} (hne : D ≠ 0) (c : E × U) (ξ : X4) :
    R.acoustic c ξ = (D ^ 2)⁻¹ • R.acoustic c (D • ξ) := by
  unfold acoustic
  rw [←map_smul]
  congr 1
  rw [eq_inv_smul_iff₀ (pow_ne_zero 2 hne)]
  funext i
  simp only [Form.acoustic, symb, boxJet, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit h in
theorem acoustic_cd {c : E × U} {ξ : X4} (L : law R.F c) :
    ContDiffAt ℝ ∞ (fun y => R.acoustic y.1 y.2) (c, ξ) :=
  embed.contDiff.contDiffAt.fun_comp _ (L.self_of_nhds.1.acoustic ξ)

theorem scaled_grad : AllJetAt .base 1 (fun x => d • grad R.φ (s x)) 0 :=
  (h.gradφ.const_smul (c := d) .rfl).mono (by ugrow [])

theorem heed : AllJetAt .base (1/d ^ 2) (R.heed ∘ s) 0 := by
  obtain ⟨v, hv, L⟩ := h.slow.code
  obtain ⟨ξ, hξ⟩ := toLimit h.scaled_grad.val
  have hp := h.slow.jet.fst.prodMk h.slow.jet.snd.fst.fst
  have he := (hp.prodMk h.scaled_grad).comp_left
    (.of_near (acoustic_cd (R := R) L) (hv.prodMk hξ))
  apply ((he.const_smul (c := (d ^ 2)⁻¹) .rfl).mono (by ugrow [])).congr
  exact h.spot.d_pos.mono fun hd => .of_forall fun _ => acoustic_scale (R := R) hd.ne' _ _

def shift (R : Profile E ι) (ω : Scale) : Hy (Z4 → ι → ℂ) :=
  fun y => R.acoustic (bottom (R.soft ω y)) (grad R.φ y.1) - R.heed y.1

theorem shift_est : AllJetAt ω.sub (ω.K⁻¹ * a * w/d ^ 2)
    (shift R ω ∘ withAngle s) (0, θ) := by
  let pair : Hy (X4 → (E × U) × X4) := fun y =>
    (bottom (R.col R.g (s y)), d • grad R.φ (s y))
  let u : Hy (Z4 → (E × U) × X4) := fun y =>
    (bottom (R.soft ω (withAngle s y)), d • grad R.φ (s y.1))
  have hp : AllJetAt .base 1 (fun y : Z4 => pair y.1) (0, θ) :=
    all_fst ((h.slow.jet.fst.prodMk h.slow.jet.snd.fst.fst).prodMk h.scaled_grad)
  have diff : AllJetAt ω.sub (ω.K⁻¹ * a * w) (fun y => u y - pair y.1) (0, θ) := by
    simp only [u, pair, Prod.sub_def, sub_self]
    exact (h.diff0 θ).prodMk .zero
  obtain ⟨v, hv, L⟩ := h.slow.code
  obtain ⟨ξ, hξ⟩ := toLimit h.scaled_grad.val
  have hn : Near (𝓝 (v, ξ)) (pair 0) := hv.prodMk hξ
  have hu := error_add hp diff h.small
  have he := diff.comp_sub_of_near (hu.mono_budget (Budget.base_le _))
    (hp.mono_budget (Budget.base_le _)) (acoustic_cd (R := R) L)
    (moveNear hn (by ugrow [diff.val, h.small])) hn
  apply ((he.const_smul (c := (d ^ 2)⁻¹) .rfl).mono (by ugrow [])).congr
  refine h.spot.d_pos.mono fun hd => .of_forall fun _ => ?_
  simp only [shift, Function.comp_apply, Profile.heed, smul_sub]
  exact congrArg₂ (·-·) (acoustic_scale (R := R) hd.ne' _ _) (acoustic_scale (R := R) hd.ne' _ _)

def spark (R : Profile E ι) (M : Lens) (ω : Scale) : Hy (Z4 → Matrix ι ι ℂ) :=
  fun y => (mild R M ω y).c + ω.K • Matrix.vecMulVec
    (embed (dTheta (dTheta R.amp) y)) (shift R ω y)

theorem spark_est : AllJetAt ω.sub (W.w2 z) (spark R M ω ∘ withAngle s) (0, θ) := by
  apply AllJetAt.add
  · exact (h.mild_all θ).2.snd.snd.mono (by ugrow [ω.a_sub])
  · have e0 := (h.spot.theta (h.spot.theta (h.amp θ))).map embed
    apply AllJetAt.pi
    intro i
    apply AllJetAt.pi
    intro j
    have g := (e0.apply i).mul ((h.shift_est θ).apply j)
    exact (g.const_smul (c := ω.K) .rfl).mono (B := W.w2 z)
      (by unfold Window.w2; ugrow [ω.a_sub, h.spot.w_le, h.spot.d_le])

/-- Tame updated principal symbol, evaluated against Eulerian phase. -/
def tuned (R : Profile E ι) (ω : Scale) : Hy (Z4 → ℝ) :=
  fun y => symb (R.F.a (bottom (R.soft ω y))) (grad R.φ y.1)

theorem tuned_est : AllJetAt ω.sub (ω.K⁻¹/d) (tuned R ω ∘ withAngle s) (0, θ) := by
  let da : Hy (Z4 → Mat 4 4) := fun y => R.F.a (bottom (R.soft ω (withAngle s y)))
    - R.F.a (bottom (R.col R.g (s y.1)))
  have daJ : AllJetAt ω.sub (ω.K⁻¹ * a * w) da (0, θ) := by
    have he := (sound_fst h.slow).compare_a (u := R.soft ω ∘ withAngle s)
      (h.diff0 θ) h.small (j := fun _ => Jet2.ident 0) (.const (.const _))
    simp only [fieldOp, LC.push_ident] at he
    exact he
  have g := (all_fst (θ := θ) h.gradφ).mono_budget (Budget.base_le ω.sub)
  have ja : AllJetAt ω.sub (ω.K⁻¹/d) (fun y => symb (da y) (grad R.φ (s y.1))) (0, θ) := by
    unfold symb boxJet
    apply AllJetAt.sum
    intro i _
    apply AllJetAt.sum
    intro j _
    exact (((daJ.apply i).apply j).smul ((g.apply i).mul (g.apply j))).mono
        (by ugrow [h.spot.d_pos, h.spot.d_le, h.spot.w_le, ω.a_sub])
  apply (ja.add ((all_fst h.busy.eik).mono (by ugrow [ω.K_sub]))).congr
  refine .of_forall (Eventually.of_forall fun _ => ?_)
  simp only [Function.comp_apply, tuned, da, WJ.symb_sub]
  exact (sub_add_cancel _ _).symm

def resid (R : Profile E ι) (ω : Scale) : Hy (Z4 → U) :=
  fun y => ω.K • (dTheta (R.del ω) y -
    (ω.K * R.eik y.1) • dTheta (dTheta (dTheta R.amp)) y)

theorem resid_est : AllJetAt ω.sub (a * W.w1 z) (resid R ω ∘ withAngle s) (0, θ) := by
  have d3 := h.spot.theta (h.spot.theta (h.spot.theta (h.amp θ)))
  have e := ((all_fst (θ := θ) h.busy.eik).const_smul (c := ω.K) .rfl).smul d3
  have j := ((h.busy.angle θ).sub (e.mono (by ugrow []))).const_smul (c := ω.K) .rfl
  exact j.mono (by unfold Window.w1; ugrow [])

end Fire

/-! ### Phase translation -/

open Fire

structure Site [UIdx] (R : Profile E ι) (M : Lens) (ω : Scale) (y : V 6) : Prop where
  K : ω.K ≠ 0
  X : ContDiffAt ℝ 2 M.X (sp (sp y))
  Z : ContDiffAt ℝ 2 M.Z (M.X (sp (sp y)))
  inv : Function.LeftInverse M.Z M.X ∧ Function.LeftInverse M.X M.Z
  phase : ContDiffAt ℝ 3 R.φ (M.X (sp (sp y)))
  g : ContDiffAt ℝ 3 R.g (M.X (sp (sp y)))
  amp : ContDiffAt ℝ 3 R.amp (point M.X y)
  del : ContDiffAt ℝ 1 (R.del ω) (point M.X y)
  slow : (R.F.a (bottom (R.col R.g (M.X (sp (sp y)))))).IsSymm
  mild : R.F.form 1 |>.smoothAt (bottom (R.soft ω (point M.X y)))
  full : (R.F.a (bottom (R.soft ω (point M.X y)))).IsSymm

theorem grad_chain {f : X4 → ℝ} {X : X4 → X4} {y : X4}
    (hf : DifferentiableAt ℝ f (X y)) (hx : DifferentiableAt ℝ X y) :
    grad (f ∘ X) y = (jacmat X y)ᵀ *ᵥ grad f (X y) := by
  have e := congrArg Prod.snd (j1_comp hf hx)
  exact e

theorem quad_dot (A : Mat 4 4) (q : X4) : symb A q = q ⬝ᵥ A *ᵥ q := by
  simp only [symb, boxJet, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem embed_resid (L : LC ι ℝ) {f : X4 → U} {x : X4} (hf : ContDiffAt ℝ 2 f x) :
    L.toComplex.resid (j2 (embed ∘ f) x) = embed (L.resid (j2 f x)) := by
  have e1 i : pd i (embed ∘ f) =ᶠ[𝓝 x] embed ∘ pd i f :=
    (hf.eventually (by decide)).mono fun _ h =>
      pd_clm_comp _ (h.differentiableAt (by decide))
  have e2 i j : pd i (pd j (embed ∘ f)) x = embed (pd i (pd j f) x) :=
    (e1 j).pd_eq.trans (pd_clm_comp embed
      ((hf.pd j (m := 1) (by decide)).differentiableAt (by decide)))
  funext k
  simp only [LC.resid, boxJet, j2, hess, j1, grad, LC.lower, e2, (e1 _).eq_of_nhds]
  have eq (v : U) (i : ι) : embed v i = (v i : ℂ) := rfl
  simp [eq, LC.toComplex, LC.a, LC.b, LC.c, Finset.sum_apply, Matrix.mulVec, dotProduct]

namespace Site

variable [UIdx] {y : V 6}

local notation "p" => point M.X y
local notation "x" => M.X (sp (sp y))

variable (h : Site R M ω y)
include h

theorem shot : R.shot ω p =
    (R.p x, beatFull ω.K⁻¹ (j2 R.g x) (jCov R.φ x) (jFast R.amp p)) :=
  Prod.ext rfl (jet_modulated_turn (inv_ne_zero h.K) (h.g.of_le (by decide))
    (h.phase.of_le (by decide)) (h.amp.of_le (by decide)))

theorem match_ab :
    (R.stamp M ω p).a = (fieldOp R.F (j2 M.Z x) (R.soft ω p)).a ∧
    (R.stamp M ω p).b = (fieldOp R.F (j2 M.Z x) (R.soft ω p)).b := by
  unfold stamp
  exact field_match _ rfl (by rw [h.shot]; rfl)

theorem fast_a : (R.fast M ω).a y = (Fire.mild R M ω p).a :=
  congrArg (· - (R.coat M R.g (sp (sp y))).a) h.match_ab.1

theorem fast_b : (R.fast M ω).b y = (Fire.mild R M ω p).b :=
  congrArg (· - (R.coat M R.g (sp (sp y))).b) h.match_ab.2

theorem symm : ((R.fast M ω).a y).IsSymm :=
  h.fast_a.symm ▸ (fieldOp_symm _ h.full).sub (fieldOp_symm _ h.slow)

omit h [UIdx] in
private theorem cast_c (j : Jet2 X4) (c u : Column E ι) (w : ℝ) (v b : U)
    (hc : ((F.form 1).lin c).c = ((F.form 1).lin u).c + w • Matrix.vecMulVec v b) :
    (fieldOp F j c).c = (fieldOp F j u).c + w • Matrix.vecMulVec (embed v) (embed b) := by
  ext i k
  change (((F.form 1).lin c).c i k : ℂ) =
    (((F.form 1).lin u).c i k : ℂ) + w • ((v i : ℂ) * (b k : ℂ))
  rw [hc]
  simp [Matrix.vecMulVec]

theorem stamp_c :
    (R.stamp M ω p).c =
      (fieldOp R.F (j2 M.Z x) (R.soft ω p)).c + ω.K • Matrix.vecMulVec
        (embed (dTheta (dTheta R.amp) p)) (R.acoustic (bottom (R.soft ω p)) (grad R.φ x)) := by
  unfold stamp acoustic
  apply cast_c
  rw [h.shot, R.base_soft, Form.lin_beatFull_c, inv_inv]
  rfl

theorem echo_pd : pd 0 (R.echo M) y = embed (dTheta (dTheta R.amp) p) := by
  have ht := (cd_dTheta h.amp (m := 2) (by decide)).differentiableAt (by decide)
  have hp : DifferentiableAt ℝ (point M.X) y :=
    ((h.X.differentiableAt (by decide)).comp (f := fun v => sp (sp v)) y ((spCLM 4).differentiableAt.comp y
      (spCLM 5).differentiableAt)).prodMk (differentiableAt_apply 0 y)
  have he : DifferentiableAt ℝ (R.echo M) (tx (y 0) (sp y)) :=
    tx_sp y ▸ embed.differentiableAt.comp y (ht.comp y hp)
  have hh := hasDerivAt_tx_left he
  rw [tx_sp] at hh
  apply hh.unique
  simp only [echo, point, sp_tx, tx_zero]
  exact embed.hasFDerivAt.comp_hasDerivAt _ (dTheta_slice ht)

theorem fast_c : (R.fast M ω).c y = spark R M ω p := by
  simp only [fast, h.stamp_c, h.echo_pd, spark, shift]
  let v := embed (dTheta (dTheta R.amp) p)
  let b := R.acoustic (bottom (R.soft ω p)) (grad R.φ x)
  let t := R.heed x
  have e : Matrix.vecMulVec v (b-t) = Matrix.vecMulVec v b - Matrix.vecMulVec v t := by
    ext; exact mul_sub _ _ _
  let M₀ := (fieldOp R.F (j2 M.Z x) (R.soft ω p)).c
  let M₁ := (R.coat M R.g (sp (sp y))).c
  change M₀ + ω.K • Matrix.vecMulVec v b - M₁ - ω.K • Matrix.vecMulVec v t =
    M₀ - M₁ + ω.K • Matrix.vecMulVec v (b-t)
  rw [e, smul_sub, add_sub_right_comm M₀, add_sub_assoc]

theorem cov : grad R.φ x = (jacmat M.Z x)ᵀ *ᵥ grad (R.φ ∘ M.X) (sp (sp y)) := by
  have g := (h.phase.differentiableAt (by decide)).comp (sp (sp y)) (h.X.differentiableAt (by decide))
  have g' : DifferentiableAt ℝ (R.φ ∘ M.X) (M.Z x) := by rwa [h.inv.1 _]
  have e := grad_chain g' (h.Z.differentiableAt (by decide))
  rwa [Function.comp_assoc, h.inv.2.comp_eq_id, Function.comp_id, h.inv.1 _] at e

theorem fast_eik (G : Hy (X4 → U)) :
    (R.fast M ω).covΦ (sp y) ⬝ᵥ (R.fast M ω).a' (R.slow M G) true y *ᵥ
      (R.fast M ω).covΦ (sp y) = tuned R ω p := by
  have e : (R.fast M ω).a' (R.slow M G) true y = (R.stamp M ω p).a :=
    congrArg LC.a (R.model_true M ω y G)
  rw [e, h.match_ab.1]
  let k := (R.fast M ω).covΦ (sp y)
  let J := jacmat M.Z x
  let A := R.F.a (bottom (R.soft ω p))
  change k ⬝ᵥ (J * A * Jᵀ) *ᵥ k = symb A (grad R.φ x)
  rw [quad_dot, h.cov]
  change _ = (Jᵀ *ᵥ k) ⬝ᵥ A *ᵥ (Jᵀ *ᵥ k)
  rw [←Matrix.mulVec_mulVec, ←Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

theorem read :
    ((R.F.form 1).lin (R.shot ω p)).resid
      (j2 (dTheta R.amp ∘ turnTo R.φ ω.K⁻¹ x (y 0)) x) = resid R ω p := by
  have hs := R.base_soft ω p ▸ h.mild
  have e : dTheta (R.del ω) p = ω.K⁻¹ • ((R.F.form 1).lin (R.shot ω p)).resid
      (j2 (dTheta R.amp ∘ turnTo R.φ ω.K⁻¹ x (y 0)) x) +
      (ω.K * R.eik x) • dTheta (dTheta (dTheta R.amp)) p := by
    rw [h.shot]
    have d := R.F.dTheta_del 1 (Y := R.p) (θ := y 0) (inv_ne_zero h.K) h.g h.phase h.amp hs
      (h.del.differentiableAt (by decide))
    rw [inv_inv] at d
    exact d
  rw [resid, e]
  simp only [point, add_sub_cancel_right, smul_smul, mul_inv_cancel₀ h.K, one_smul]

theorem translate (G : Hy (X4 → U)) :
    (R.fast M ω).translation ω (R.slow M G) y = -embed (resid R ω p) := by
  let q := turnTo R.φ ω.K⁻¹ x (y 0)
  let f := dTheta R.amp ∘ q
  have hq : ContDiffAt ℝ 2 q x :=
    contDiffAt_id.prodMk (contDiffAt_const.add (contDiffAt_const.mul
      ((h.phase.of_le (by decide)).sub contDiffAt_const)))
  have e : q x = p := by simp [q, turnTo, point]
  have hf : ContDiffAt ℝ 2 f x :=
    (show ContDiffAt ℝ 2 (dTheta R.amp) (q x) from e.symm ▸ cd_dTheta h.amp (by decide)).comp _ hq
  let v := (embed ∘ f) ∘ M.X
  have hv : ContDiffAt ℝ 2 v (M.Z x) :=
    (h.inv.1 _).symm ▸ (embed.contDiff.contDiffAt.comp _ hf).comp _ h.X
  have j := j2_comp hv h.Z
  simp only [v, Function.comp_assoc, h.inv.2.comp_eq_id, Function.comp_id, h.inv.1 _] at j
  let L := (R.F.form 1).lin (R.shot ω p)
  dsimp only [Fast.translation]
  rw [model_true, ←h.read, ←embed_resid L hf, j, ←LC.resid_push]
  let u := fun x' => (R.fast M ω).Z (tx (y 0 + ω.K *
    ((R.fast M ω).Φ x' - (R.fast M ω).Φ (sp (sp y)))) (tx (sp y 0) x'))
  have uv : u = v := by
    funext x'
    simp [u, v, f, q, turnTo, fast, echo, point]
  exact congrArg (fun g => -(R.stamp M ω p).resid (j2 g (sp (sp y)))) uv

end Site

namespace Fire

variable (h : R.Fire M ω W z)
include h

theorem site (θ : Hy ℝ) : Ev (∀ᶠ y in 𝓝 (tx θ z), Site R M ω y) := by
  let s : Hy (X4 → X4) := screen M W z
  let x : Hy X4 := M.X (sp z)
  let p : Hy Z4 := (x, θ)
  have cen : Ev (x = s 0) := Spot.center
  have cen' : Ev (p = withAngle s (0, θ)) := cen.mono fun e => Prod.ext e rfl
  obtain ⟨v, n, L⟩ := h.slow.code
  obtain ⟨v', n', L'⟩ := (h.mild_all θ).1.code
  have cd := h.spot.chart.cd (f := R.col R.g) h.slow.jet 3
  have ph := h.spot.chart.cd h.busy.phase 3
  have am := h.spot.angle.cd (h.amp θ) 3
  have so := h.spot.angle.cd (f := R.soft ω) (h.mild_all θ).1.jet 3
  filter_upwards [cd, ph, am, so, n.tendsto.eventually (eventually_eventually_nhds.mpr L),
    n'.tendsto.eventually (eventually_eventually_nhds.mpr L'), cen, cen',
    (h.spot.X 2).cd, (h.spot.Z 2).cd, M.inv, ω.K_pos, h.busy.del_cd θ]
    with _ cd ph am so L L' cen cen' hX hZ inv k de
  simp only [Function.comp_apply] at L L'
  dsimp only [s] at cen cen'
  rw [←cen] at cd ph L
  rw [←cen'] at am so L'
  have t : Tendsto (fun y => sp (sp y)) (𝓝 (tx θ z)) (𝓝 (sp z)) := by
    have c : Continuous (fun y : V 6 => sp (sp y)) := (spCLM 4).continuous.comp (spCLM 5).continuous
    simpa using c.tendsto (tx θ z)
  have u := hX.continuousAt.tendsto.comp t
  have p' : Tendsto (point M.X) (𝓝 (tx θ z)) (𝓝 p) :=
    u.prodMk_nhds (by simpa using (continuous_apply 0).tendsto (tx θ z))
  have c : Continuous (bottom (E := E) (ι := ι)) :=
    continuous_fst.prodMk continuous_snd.fst.fst
  filter_upwards [t.eventually (hX.eventually (by decide)),
    u.eventually (hZ.eventually (by decide)), u.eventually (ph.eventually (by decide)),
    u.eventually (cd.eventually (by decide)), p'.eventually (am.eventually (by decide)),
    p'.eventually (de.eventually (by decide)),
    ((c.tendsto _).comp (cd.continuousAt.tendsto.comp u)).eventually L,
    ((c.tendsto _).comp (so.continuousAt.tendsto.comp p')).eventually L']
    with _ hX hZ ph cd am de L L'
  exact ⟨k.ne', hX, hZ, inv, ph, cd.snd.fst.fst, am, de, L.2, L'.1, L'.2⟩

omit h in
def slice : V 6 →L[ℝ] Z4 :=
  ((spCLM 4).comp (spCLM 5)).prod (ContinuousLinearMap.proj 0)

theorem fiber {g : Hy (Z4 → A)} {f : Hy (V 6 → A)}
    (hg : ∀ θ : Hy ℝ, AllJetAt b r (g ∘ withAngle (screen M W z)) (0, θ))
    (he : ∀ [UIdx] (y : V 6), Site R M ω y → f y = g (point M.X y)) :
    Fiber W z b r f := by
  intro θ
  have jet := all_pre (x := 0) slice
    ((hg θ).congr_point (.of_forall (by intro; rw [map_zero, add_zero])) |>.comp_add_left (0, θ))
  apply jet.congr
  refine (h.site θ).mono fun h => ?_
  let v y := tx θ z + tx 1 (W.L z) * y
  have vc : Continuous v :=
    continuous_const.add (continuous_pi fun i => continuous_const.mul (continuous_apply i))
  have vt : Tendsto v (𝓝 0) (𝓝 (tx θ z)) := by simpa [v] using vc.tendsto 0
  filter_upwards [vt.eventually h] with y hy
  rw [he _ hy]
  apply congrArg g
  refine Prod.ext (congrArg M.X ?_) ?_
  · change sp (sp (tx θ z + tx 1 (W.L z) * y)) = sp z + W.slen z * (0 + sp (sp y))
    rw [zero_add]
    funext i
    simp [sp_apply, Window.slen]
  · change v y 0 = θ + y 0
    simp [v]

theorem symm (hp : OverPeriodic T z (R.fast M ω).a) :
    Over z fun y => ((R.fast M ω).a y).IsSymm := by
  have ha : Ev (∀ θ : ℝ, ∀ᶠ y in 𝓝 (tx θ z), ((R.fast M ω).a y).IsSymm) :=
    ev_forall.mpr fun θ => (h.site θ).mono fun hs => hs.mono fun _ h => h.symm
  unfold Over
  filter_upwards [hp, ha] with _ hp ha
  have e : ∀ᶠ u in 𝓝 z, ∀ θ ∈ Set.Icc 0 T, ((R.fast M ω).a (tx θ u)).IsSymm :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      (show ContinuousAt (fun w => tx w.2 w.1) (z, θ) from continuousAt_snd.tx continuousAt_fst).eventually (ha θ)
  filter_upwards [hp, e] with u hp he θ
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico (by positivity : 0 < T) θ 0).exists
  rw [zero_add] at hk
  exact hp.zsmul k θ ▸ he _ (Set.Ico_subset_Icc_self hk)

theorem active (G : Hy (X4 → U)) : ActiveAt ω W ω.a (R.slow M G) (R.fast M ω) z := by
  obtain ⟨pa, pb, pc, pz⟩ := R.period M ω
    ((h.spot.X 0).cd.mono fun h => h.continuousAt) h.busy.periodic
  constructor
  · exact h.symm pa
  · exact pa
  · exact pb
  · exact pc
  · exact pz
  · have u : ‖R.φ (M.X (sp z))‖ ≲[.base] 1 := by
      simpa only [screen, zmap, Function.comp_apply, mul_zero, add_zero] using h.busy.phase.val
    exact scaled_sp (f := fun x => R.φ (M.X x) - R.φ (M.X (sp z)))
      (h.busy.phase.sub (.const u))
  · exact h.fiber (g := fun y => (mild R M ω y).a) h.mild_a (fun _ hy => hy.fast_a)
  · exact h.fiber (g := fun y => (mild R M ω y).b) h.mild_b (fun _ hy => hy.fast_b)
  · exact h.fiber h.spark_est (fun _ hy => hy.fast_c)
  · exact h.fiber (g := embed ∘ dTheta R.amp)
      (fun θ => (h.spot.theta (h.amp θ)).map embed) (fun _ _ => rfl)
  · exact scaled_sp (f := R.heed ∘ M.X) (h.heed.mono_budget (Budget.base_le _))
  · exact h.fiber h.tuned_est (fun _ hy => hy.fast_eik G)
  · exact h.fiber (g := fun y => -embed (resid R ω y)) (fun θ => ((h.resid_est θ).map embed).neg)
      (fun _ hy => hy.translate G)

end Fire

theorem Wardrobe.signal (h : Wardrobe R M G W) {P : Passage}
    (low : ∀ z : Hy (V 5), W.Low z → Ev (¬R.active (M.X (sp z))))
    (launch : ∀ z : Hy (V 5), W.Band z → Ev (z 0 = 0) → Ev (¬R.active (M.X (sp z))))
    (active : ∀ z : Hy (V 5), W.Band z → Ev (R.active (M.X (sp z))) →
      R.Busy ω (M.X (sp z)) 0 (screen M W z) (W.d z) (W.w z) ∧
      1 ≲ W.d z * (P.p (z 0) ⬝ᵥ (R.coat M R.g (sp z)).a *ᵥ grad (R.φ ∘ M.X) (sp z))) :
    Signal ω P W ω.a (R.slow M G) (R.fast M ω) where
  small := ⟨ω.a_pos, ω.a_sub, ω.a_poly.2⟩
  period_pos := by change 0 < T; positivity
  low := low
  launch z hz hx := Or.elim hz (low z) (fun hz => launch z hz hx)
  inactive z hz := R.quiet M ω (((h.chart _ (Or.elim hz (·.1) (·.1))).X 0).cd.mono
    fun h => h.continuousAt)
  active z hz ha := Fire.active ⟨h.spot hz, (h.band hz).sound, (active z hz ha).1⟩ _
  transverse z hz ha := (active z hz ha).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Profile
