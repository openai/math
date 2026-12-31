module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch.Lay

/-!
# The pitch and solver kit

Setting up the pitch for the Picard proposal, the internal choice of
oscillatory modifications and of nominal-parametrix kit; estimates
from `CheckAPI` at its several requested levels. The bounds on the
oscillatory coefficients are parameterized here by `InkLaw`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Corr Micro Ultra Render Stat.High Render.High
open Cyl hiding shift
open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut

open Stat.Chart Render.High.Chart Render.Gravity

/-- Inputs to the approximate inverse other than its linear argument. -/
structure Act where
  d : Core
  x : Tensor
  u : Tensor

namespace Act

def h (a : Act) : Tensor := a.u + a.x

def localize (a : Act) := discord a.d a.h a.x

def ink (a : Act) (c : Config) (j : ℤ) : Ink where
  a i k := look j (coat c.w) (puncture (a.localize.a i k))
  b i := look j (fun y => coat c.w y / rad y) (puncture (a.localize.b i))
  h := look j (coat c.w) a.h

def source (a : Act) (j : ℤ) : Page := page a.d 0 j

variable (a : Act) (c : Config) (j : ℤ)

theorem stitch : Stitch c.w a.localize (fun j => localOp (a.ink c j)) := by
  have h (m) {y} (hy : y ∈ tsupport (γ c.w)) : dy m y ≠ 0 := by
    change (2 : ℝ) ^ (m : ℤ) • y ≠ 0
    exact smul_ne_zero (by positivity) (supp_γ hy).1
  constructor
  · intro m i k y hy
    simp [localOp,ink,look_eq _ _ _ (small_coat ((γ_coat hy).trans_ne one_ne_zero)),
      γ_coat hy,puncture_eq _ (h m hy)]
  · intro m i y hy
    simp [localOp,ink,look_eq _ _ _ (small_coat ((γ_coat hy).trans_ne one_ne_zero)),
      γ_coat hy,puncture_eq _ (h m hy)]

theorem compatible : Compatible (a.source j) c (a.ink c j) := by
  intro y hy i k
  have hv := η_on_ν (subset_tsupport _ hy)
  have ht := in_supp_of_one (γ_on_η (in_supp_of_one hv))
  have he := γ_coat ht
  have ha : (a.ink c j).a i k y = _ := (a.stitch c).a j i k ht
  have hh : (a.ink c j).h y = a.h (dy j y) := by
    simp [ink,look_eq _ _ _ (small_coat (he.trans_ne one_ne_zero)),he]
  rw [ha,hh]
  simp only [localize,discord,source,page,Page.coeffA,Page.met,map_zero,add_zero,
    linA,Pi.zero_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  rfl

variable {n : ℕ} (hd : Loops n a.d)
include hd

theorem source_period : a.source (j+n) = a.source j := by
  simp [source,page,scroll_add,hd.fst.fst.eq,hd.snd.snd.eq]

theorem ink_period (hx : Loops n a.x) (hu : Loops n a.u) :
    a.ink c (j+n) = a.ink c j := by
  have hg : Loops n a.d.g := hd.fst.fst
  have hh : Loops n a.h := hu.add hx
  have e {η} {f : V 4 → RM} (hf : ∀ x, f (dy n x) = f x) :
      look (j+n) η (puncture f) = look j η (puncture f) := by
    have hp : recenter n (puncture f) = puncture f := by
      funext x
      rw [recenter_apply]
      rcases eq_or_ne x 0 with rfl|h
      · rw [dy_of_zero]
      · have h' : dy n x ≠ 0 := smul_ne_zero (by positivity) h
        rw [puncture_eq _ h',puncture_eq _ h,hf]
    rw [← look_recenter,hp]
  have e1 {f : Tensor} (hf : Loops n f) (x) : f (dy n x) = f x := congrFun hf.eq x
  have e2 {f : Tensor} (hf : Loops n f) (x) : rj1 f (dy n x) = rj1 f x :=
    calc
      _ = rj1 (scroll n f) x := (congrFun (rj1_dilate (a := (2:ℝ)^(n:ℤ)) (by positivity) f) x).symm
      _ = _ := by rw [hf.eq]
  unfold ink
  congr 1
  · exact funext fun _ => funext fun _ => e fun x => by
      simp only [localize, discord, e1 hg, e1 (hg.add hh)]
  · exact funext fun _ => e fun x => by simp only [localize,discord,e2 hg,e2 (hg.add hx)]
  · rw [← look_recenter, show recenter n a.h = a.h from hh.eq]

end Act

variable [Freq]
local notation "N" => Freq.N

structure Stage (C : Hy Calendar) (t : Tune) (i : ℕ) (a : Hy Act) : Prop where
  mem : Ev (a.d ∈ C.K)
  level : RunLevel t i
  ansatz : Ansatz t i a.x a.u

structure Step (C : Hy Calendar) (t : Tune) (i : ℕ) (a a' : Hy Act) (r : Hy ℝ) : Prop where
  pos : Ev (0 < r)
  size : r ≲ 1
  data : a.d - a'.d ≺₀g[poly, C.macroG] r
  hard : CNice subpow N (N⁻¹*r) (a.x-a'.x)
  soft : Cushioned t i (a.u-a'.u) r

variable {C : Hy Calendar} {t : Tune} {i : ℕ} {a a' : Hy Act} {r : Hy ℝ}

theorem Stage.size (h : Stage C t i a) : 1000 ≤ i :=
  le_trans (by norm_num) h.level.big

/-- Laws of the ink, both nominal and actual coefficients. -/
structure InkLaw (C : Hy Calendar) (t : Tune) (c : Hy Config) : Prop where
  pieces {i : ℕ} {a : Hy Act} (hs : Stage C t i a) (j : Hy ℤ) :
    Suitable (a.source j) ∧ Prepared c (a.source j) (a.ink c j) ∧
    Motif i 1 (a.ink c j) ∧ Limpid 1 (localNom c a.d j)
  lip {i : ℕ} {a a' : Hy Act} {r : Hy ℝ} (hs : Stage C t i a) (hs' : Stage C t i a')
    (h : Step C t i a a' r) (j : Hy ℤ) :
    CNice subpow 1 (N⁻¹*r) ((a.source j).g - (a'.source j).g) ∧
    CNice subpow 1 (N⁻¹*r) ((a.source j).b - (a'.source j).b) ∧
    InkBounds (a.ink c j - a'.ink c j) r ∧
    Motif i r (a.ink c j - a'.ink c j) ∧
    Limpid (N⁻¹*r) (difference (localNom c a.d j) (localNom c a'.d j))

theorem down (h : Ansatz t (i+1) a.x a.u) : Ansatz t i a.x a.u := by
  refine ⟨h.hard,h.fade,?_⟩
  obtain ⟨f,hf,hx,hu⟩ := h.soft
  refine ⟨f,hf.map (.of_forall fun _ => scC_mono (by omega)),
    hx.map (.of_forall fun _ => scC_mono (midLevel_mono (by omega))),hu.map ?_⟩
  exact Freq.huge.pos.mono fun h _ => twoG_mono h (by positivity) (by push_cast; linarith)

/-! ## Setting the kit -/

def levels (t : Tune) : Finset ℝ :=
  insert 20 <| insert sExp <| insert (sExp+1) <| (Finset.Icc 1 t.k).image Nat.cast

variable {s : ℝ}

omit [Freq] in
theorem in_levels (hi : RunLevel t i) (hs : ScalePt i s) : s ∈ levels t := by
  have hk := hi.big
  have hl := hi.2
  simp only [levels,Finset.mem_insert,Finset.mem_image,Finset.mem_Icc]
  rcases hs with (rfl|rfl)|⟨_,rfl|rfl,rfl⟩
  · exact .inr (.inl rfl)
  · right; right; right; exact ⟨i-1, by omega, by rw [Nat.cast_sub (by omega),Nat.cast_one]⟩
  · exact .inr (.inr (.inl rfl))
  · right; right; right; exact ⟨i, by omega, by rw [sub_add_cancel]⟩

omit [Freq] in
theorem levels_ok (ht : t.Good) {l : ℕ} (hl : t.k ≤ l) :
    ∀ s ∈ levels t, s ∈ Icc (1/2 : ℝ) (l : ℝ) := by
  have h20 : (20:ℝ) ≤ l := by
    exact_mod_cast le_trans (by omega) (ht.top_run.big.trans hl)
  simp only [levels,Finset.mem_insert,Finset.mem_image,Finset.mem_Icc,Set.mem_Icc]
  rintro s (rfl|rfl|rfl|⟨i,⟨hi,hk⟩,rfl⟩)
  · constructor <;> linarith
  · constructor
    · norm_num [sExp]
    · exact le_trans (by norm_num [sExp]) h20
  · constructor
    · norm_num [sExp]
    · exact le_trans (by norm_num [sExp]) h20
  · have : (1:ℝ) ≤ i := by exact_mod_cast hi
    exact ⟨by linarith,Nat.cast_le.mpr (hk.trans hl)⟩

structure Pack extends Kit where
  pen : Pen

abbrev kitLaw (L : Core → Ctrl → Force) (C : Calendar) (t : Tune) :=
  KitLawWith L C.c C.p C.l C.K (levels t) C.l C.l (1/32)

structure Sound (L : Hy (Core → Ctrl → Force)) (C : Hy Calendar) (t : Tune) (P : Hy Pack) : Prop where
  cal : Calendar.Good C
  tune : t.Good
  old : Std 2 P.toKit
  law : Ev (kitLaw L C t P.toKit)
  stencil : ∃ st : Stencil 4, Ev (P.cfg.stencil = st)
  works : Works t.beta P.cfg P.τ C.l P.pen
  ink : InkLaw C t P.cfg

omit [Freq] in
theorem tiny (ht : t.Good) : t.beta ≤ 0.0000000001 := by
  have ha := ht.ag.2
  unfold gap at ha
  linarith only [ha,ht.delta.2,ht.beta_le]

theorem tau_ok [Later] {Q : Hy Kit} (h : Std 2 Q) (hp : Ev (0 < Q.τ)) : Q.τ ≐ₛ 1 := by
  have hs := h.map Kit.τ
  have hi := (hs.map Inv.inv).level_bound.mono sharp_le
  exact ⟨hs.level_bound.mono sharp_le,by ugrow [hp,hi]⟩

theorem arrange [CheckAPI] [ParaAPI] [Later] {L : Hy (Core → Ctrl → Force)}
    (hc : Calendar.Good C) (ht : t.Good)
    (hi : ∀ c : Hy Config, Std 2 c → InkLaw C t c)
    {Q : Hy Kit} (hQ : Std 2 Q) (he : ∃ st : Stencil 4, Ev (Q.cfg.stencil = st))
    (h : Ev (kitLaw L C t Q)) :
    ∃ V : Hy Pen, Sound L C t ⟨Q,V⟩ := by
  have hp : Ev (0 < Q.τ) := h.mono fun h => h.pos
  have ho := hQ.map Kit.cfg
  obtain ⟨V,hV⟩ := CheckAPI.recipe ht.beta_pos (tiny ht) ho he hp (tau_ok hQ hp) hc.huge
  exact ⟨V,hc,ht,hQ,h,he,hV,hi _ ho⟩

theorem organize [StatAPI] [CheckAPI] [ParaAPI] [Later]
    (hc : Calendar.Classic C) (ht : t.Good)
    (hi : ∀ c : Hy Config, Std 2 c → InkLaw C t c) :
    ∃ P, Sound linOp C t P := by
  obtain ⟨st,-⟩ := Stencil.exists_narrow 4 zero_lt_one
  obtain ⟨Q,hQ,h⟩ := (hc.old'.map (fun C Q =>
      Q.cfg.stencil = st ∧ kitLaw linOp C t Q)).ev_exists.mp (by
    filter_upwards [hc.setup,hc.budget t.k,hc.budget 1000000] with _ hs hk hm
    exact StatAPI.parametrix hs hs.compact st _ (levels_ok ht hk) (by simp [levels])
      _ _ hm le_rfl (by norm_num))
  obtain ⟨_,hp⟩ := arrange hc.toGood ht hi hQ ⟨st,h.mono fun h => h.1⟩ (h.mono fun h => h.2)
  exact ⟨_,hp⟩

/-! ## Internal recipe -/

namespace Pack

def edit (P : Pack) (n : ℝ) (t : Tune) (a : Act) (j : ℤ) :=
  draw n (shiftFreq n t.beta) P.pen (a.source j) (a.ink P.cfg j)

variable (L : Core → Ctrl → Force) (P : Pack) (n : ℝ) (t : Tune) (a : Act)

def answer : Force →ₗ[ℝ] Ctrl := P.full a.d (P.edit n t a)

def tiles : Force →ₗ[ℝ] Tiles := P.z a.d (P.edit n t a)

def image (f : Force) := P.lz a.d (P.edit n t a) f

def remainder (f : Force) := P.errWith L a.d (P.edit n t a) f

def make (l q : Ctrl) (z : Tiles) : Y :=
  (l.1.1 + softLay P.cfg.w (shiftFreq n t.beta) z,
    hardLay P.cfg.w (shiftFreq n t.beta) z,q.2.1,l.2.2,l.1.2)

omit [Freq] in
irreducible_def propose : Force →ₗ[ℝ] Y := {
  toFun f := P.make n t (P.low a.d f) (P.answer n t a f) (P.tiles n t a f)
  map_add' f g := by
    simp [make]
    exact add_add_add_comm ..
  map_smul' c f := by simp [make,smul_add] }

section
omit [Freq]

theorem make_sub (l q l' q' : Ctrl) (z z' : Tiles) :
    P.make n t l q z - P.make n t l' q' z' = P.make n t (l-l') (q-q') (z-z') := by
  simp [make,add_sub_add_comm]

theorem propose_eq (f : Force) :
    P.propose n t a f = P.make n t (P.low a.d f) (P.answer n t a f) (P.tiles n t a f) := by
  rw [propose]; rfl

theorem answer_eq (f : Force) :
    P.answer n t a f = P.low a.d f +
      inject (lay (γ P.cfg.w) (P.tiles n t a f), P.pipe f.2) := rfl

theorem ctrl (f : Force) :
    (P.propose n t a f).ctrl = P.answer n t a f := by
  rw [propose_eq, make, Y.ctrl_apply,Y.u_apply]
  change (( ((P.low a.d f).1.1 + (_:Tensor)) + hardLay _ _ _,
     (P.low a.d f).1.2), (P.answer n t a f).2.1, (P.low a.d f).2.2) = _
  rw [add_assoc,splitLay,answer_eq]
  simp [inject_apply,Prod.ext_iff]

theorem cap_eq (f : Force) :
    (P.propose n t a f).c - P.pipe f.2 = (P.low a.d f).2.1 := by
  rw [propose_eq]
  change (P.answer n t a f).2.1 - _ = _
  rw [answer_eq]
  exact add_sub_cancel_right ..

def plan : Proposal :=
  fun d x u => P.propose n t ⟨d,x,u⟩

def miss (f : Force) : Force :=
  errorWith L (P.plan n t) a.d a.x a.u f

def noise (f : Force) : Force :=
  (flaw P.cfg.w n (shiftFreq n t.beta) (a.ink P.cfg) (P.tiles n t a f),0)

theorem error_eq (f : Force) (hz : ∀ j, Fits (vsob 5) (P.tiles n t a f j)) :
    P.miss L n t a f = P.noise n t a f - P.remainder L n t a f := by
  rw [miss,errorWith,plan,modelWith,show (⟨a.d,a.x,a.u⟩ : Act) = a from rfl, ctrl,
    propose_eq, noise, flaw_eq n _ (a.stitch P.cfg) hz]
  let δ := deltaOp a.d a.h a.x (hardLay P.cfg.w (shiftFreq n t.beta) (P.tiles n t a f))
  let e := lay (ret P.cfg.w) (fun i => (P.edit n t a i).1 (P.tiles n t a f i))
  change L a.d (P.answer n t a f) + (δ,0) - f =
    (δ - e,0) - (f - L a.d (P.answer n t a f) - (e,0))
  rw [show ((δ-e,0): Force) = (δ,0) - (e,0) by simp]
  abel

variable {L}

theorem loops {C : Calendar} (h : kitLaw L C t P.toKit)
    {p : ℕ} (hp : C.p ∣ p) (hd : Loops p a.d) (hx : Loops p a.x) (hu : Loops p a.u)
    {f : Force} (hf : Loops p f) : Loops p (P.propose n t a f) := by
  have he : Function.Periodic (P.edit n t a) (p : ℤ) := fun j => by
    simp only [edit,a.ink_period _ _ hd hx hu,a.source_period _ hd]
  have hl := h.loops_low hp hd hf
  have ha : Loops p (P.answer n t a f) := h.loops hp hd he hf
  have hz : Function.Periodic (P.tiles n t a f) (p : ℤ) := h.loops_z hp hd he hf
  have m := mask_γ P.cfg.w
  rw [propose_eq, make]
  exact .prod (hl.fst.fst.add (loops_lay m fun j => congrArg (lpLow _) (hz j)))
    (.prod (loops_lay m fun j => congrArg (fun u => u - lpLow _ u) (hz j))
      (.prod ha.snd.fst (.prod hl.snd.snd hl.fst.snd)))

end

end Pack

/-! ## From Check to Pass -/

variable {L : Hy (Core → Ctrl → Force)}

namespace Sound

variable {P : Hy Pack} (h : Sound L C t P)
include h

theorem old_cfg : Std 2 P.cfg := h.old.map Kit.cfg

theorem bp : 0 < t.beta := h.tune.beta_pos

theorem bl : t.beta ≤ 1 := (tiny h.tune).trans (by norm_num)

theorem tau_pos : Ev (0 < P.τ) := h.law.mono fun h => h.pos

theorem tau [Later] : P.τ ≐ₛ 1 := tau_ok h.old h.tau_pos

theorem cost [Later] : P.C ≲ₛ 1 := (h.old.map Kit.C).level_bound.mono sharp_le

theorem para [Later] : ParaCfg.SmallCfg subpow P.cfg.para :=
  ⟨h.stencil, (h.old_cfg.map (fun c => c.para.scale)).level_bound.mono sharp_le⟩

variable (ha : Stage C t i a)
include ha

theorem studio : Studio C a.d i P.cfg :=
  ⟨h.cal, ha.mem, h.old_cfg, fun j => (h.ink.pieces ha j).2.2.2, ha.size⟩

theorem checks (j : Hy ℤ) (s : ℝ) :
    Ev (Check (a.source j) P.cfg C.l s P.τ (P.edit N t a j)) ∧
    Minor s (P.edit N t a j) N⁻¹ :=
  h.works.check s (h.ink.pieces ha j).1 (h.ink.pieces ha j).2.1

theorem pass : Ev (P.Pass a.d (P.edit N t a) C.l (levels t)) :=
  ev_forall.mpr fun j => (eventually_all_finset _).mpr fun s _ => (h.checks ha j s).1

theorem melody : Melody (β := t.beta) i 1 (a.ink P.cfg) := by
  refine ⟨fun j => (h.ink.pieces ha j).2.2.1, fun j => ?_⟩
  have hs := (minor_first (h.checks ha j 3).2).maps
  norm_num at hs
  exact hs

variable (ha' : Stage C t i a') (hst : Step C t i a a' r)
include ha' hst

theorem minor_lip (j : Hy ℤ) (s : ℝ) :
    Minor s (P.edit N t a j - P.edit N t a' j) (N⁻¹*r) :=
  let u := h.ink.pieces ha j
  let v := h.ink.pieces ha' j
  let w := h.ink.lip ha ha' hst j
  h.works.lip s u.1 v.1 u.2.1 v.2.1 hst.pos hst.size w.1 w.2.1 w.2.2.1

theorem melody_lip : Melody (β := t.beta) i r (a.ink P.cfg - a'.ink P.cfg) := by
  refine ⟨fun j => (h.ink.lip ha ha' hst j).2.2.2.1, fun j => ?_⟩
  have hs := (minor_first (h.minor_lip ha ha' hst j 3)).maps
  norm_num at hs
  filter_upwards [hs,shift_one h.bp] with _ hs hu
  rw [Pi.sub_apply,shift_sub hu]
  exact hs

end Sound

theorem uniform_minor {A : Hy ℝ} {Δ : Hy (ℤ → Change)} (hp : Ev (0 < A))
    (h : ∀ j : Hy ℤ, Minor s (Δ j) A) :
    ∃ x : Hy ℝ, x ≲ₛ A ∧ Ev (A ≤ x) ∧ Ev (∀ j, High.Small s x (Δ j)) := by
  let S : Hy (ℤ → Set ℝ) := fun j => {y | 0 ≤ y ∧ High.Small s y (Δ j)}
  have hb : Ev (∀ j, BddBelow (S j)) := .of_forall fun _ => ⟨0,fun _ h => h.1⟩
  obtain ⟨c,hc,hcp,hw⟩ := subpow.uniform (fun _ => True) (fun j => sInf (S j)) (fun _ => A)
    (fun j _ => by
      obtain ⟨y,hy,h⟩ := h j
      refine .trans (.of_abs_le ?_) hy
      filter_upwards [h,hb] with _ h hb
      have h : |y| ∈ S j := ⟨abs_nonneg _,h.mono (le_abs_self _)⟩
      have hp : 0 ≤ sInf (S j) := le_csInf ⟨_,h⟩ fun _ h => h.1
      rw [abs_of_nonneg hp]
      exact csInf_le (hb j) h)
  refine ⟨c*A + A,by ugrow [subpow.bound_one.mpr hc],
    (hcp.and hp).mono (fun h => le_add_of_nonneg_left (mul_pos h.1 h.2).le),
    ev_forall.mpr fun j => ?_⟩
  obtain ⟨y,-,h⟩ := h j
  filter_upwards [hp,h,hw] with _ hp h hw
  have h : |y| ∈ S j := ⟨abs_nonneg _,h.mono (le_abs_self _)⟩
  have hl : sInf (S j) < c*A + A := by
    have hw := (le_abs_self _).trans (hw j trivial)
    rw [abs_of_pos hp] at hw
    exact hw.trans_lt (lt_add_of_pos_right _ hp)
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_csInf_lt ⟨_,h⟩ hl
  exact hz.2.mono hz'.le

omit [Freq] in
theorem little_ball {E : Type} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)}
    {x : Hy E} {A : Hy ℝ} {b : Budget} (hp : EvValid p) (ha : Ev (0 ≤ A))
    (h : x ≺₀g[b,p] A) : Ev (p x A) := by
  filter_upwards [hp.little_iff.mp (h.little_mono (Budget.base_le _)) 1 zero_lt_one,ha]
    with _ h ha
  rwa [one_mul,abs_of_nonneg ha] at h

theorem Step.small (h : Step C t i a a' r) :
    Ev (C.macroG (a.d-a'.d) (N⁻¹*r)) :=
  little_ball Calendar.macroG_evValid
    ((Freq.huge.pos.and h.pos).mono fun h => (mul_pos (inv_pos.mpr h.1) h.2).le)
    (h.data.trans (by fgrow [Freq.tame]))

namespace Sound

variable {P : Hy Pack} (h : Sound L C t P)
include h

/-- Difference cost for kit Lipschitz estimates at level s. -/
theorem rate (ha : Stage C t i a) (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (s : ℝ) :
    ∃ x : Hy ℝ, x ≲ₛ N⁻¹*r ∧ Ev (C.macroG (a.d-a'.d) x) ∧
      Ev (∀ j, High.Small s x (P.edit N t a j - P.edit N t a' j)) := by
  obtain ⟨x,hx,hle,hs⟩ := uniform_minor (Δ := P.edit N t a - P.edit N t a')
    ((Freq.huge.pos.and hst.pos).mono fun g => mul_pos (inv_pos.mpr g.1) g.2)
    (fun j => h.minor_lip ha ha' hst j s)
  exact ⟨x,hx,(hst.small.and hle).mono fun g => Calendar.macroG_valid.mono g.1 g.2,hs⟩

end Sound

/-! ## Two-level forcing -/

variable {P : Hy Pack} {f : Hy Force} {A : Hy ℝ}

omit [Freq] in
theorem ScalePt.range (hs : ScalePt i s) (hi : 1000 ≤ i) : sExp ≤ s ∧ s ≤ i := by
  have : (1000:ℝ) ≤ i := by exact_mod_cast hi
  rcases hs with (rfl|rfl)|⟨_,(rfl|rfl),rfl⟩ <;> unfold sExp <;> constructor <;> linarith

def Request (C : Hy Calendar) (i : ℕ) (f : Hy Force) (A : Hy ℝ) : Prop :=
  Ev (forceG N C.α i f A)

namespace Request

theorem at_level (h : Request C i f A) (hs : sExp ≤ s ∧ s ≤ i) :
    Ev (forceH C.c s f (N^(s-sExp)*A)) := by
  filter_upwards [h,Freq.huge.pos] with _ h hp
  refine ⟨((twoG_ball hp).mp (twoG_mono hp hs.1 hs.2 h.1)).2,h.2.1,?_⟩
  simpa only [sub_sub_sub_cancel_right] using ((twoG_ball hp).mp (twoG_mono hp
    (sub_le_sub_right hs.1 _) (sub_le_sub_right hs.2 _) h.2.2)).2

theorem bottom (h : Request C i f A) :
    Ev (forceH C.c sExp f A) := by
  filter_upwards [h,Freq.huge.pos] with _ h hp
  exact ⟨((twoG_ball hp).mp h.1).1,h.2.1,((twoG_ball hp).mp h.2.2).1⟩

theorem mem20 (h : Request C i f A) (hi : 1000 ≤ i) :
    Ev ((forceH C.c 20).mem f) :=
  have hk : (20:ℝ) ≤ i := by exact_mod_cast (by omega : 20 ≤ i)
  (h.at_level ⟨by norm_num [sExp],hk⟩).mono fun h => ⟨_,h⟩

theorem down (h : Request C (i+1) f A) (hi : 1000 ≤ i) :
    Request C i f A :=
  ((show Ev _ from h).and Freq.huge.pos).mono fun h =>
    forceG_mono h.2 (by omega) (by omega) h.1

theorem higher (h : Request C (i+1) f A) (hi : 1000 ≤ i) (hs : ScalePt i s) :
    Ev (forceH C.c (s+1) f (N^(s+1-sExp)*A)) :=
  h.at_level (by push_cast; have := hs.range hi; constructor <;> linarith)

end Request

theorem force_up (C : Hy Calendar) {g : Hy Tensor}
    (h : g ≲g[subpow, plusG N i] A) :
    (g,0) ≲g[subpow, forceG N C.α i] A :=
  h.map (.of_forall fun _ hg =>
    ⟨hg,(capG_valid twoG_valid).zero_of_nonneg (twoG_valid.nonneg hg)⟩)

theorem force_of_levels
    (h : ∀ s : ℝ, ScalePt i s → f ≲g[subpow, forceH C.c s] N^(s-sExp)*A) :
    f ≲g[subpow, forceG N C.α i] A := by
  have h0 : f ≲g[subpow, forceH C.c sExp] A := by simpa using h _ (.inl (.inl rfl))
  have h1 := h _ peak_pt
  refine gbound_forceG.mpr
    ⟨(gbound_twoG Freq.huge.pos).mpr ⟨h0.map (.of_forall fun _ h => h.1),
       h1.map (.of_forall fun _ h => h.1)⟩,
     h0.mem.mono (fun ⟨_,h⟩ => h.2.1),
     (gbound_twoG Freq.huge.pos).mpr ⟨h0.map (.of_forall fun _ h => h.2.2),?_⟩⟩
  simp only [sub_sub_sub_cancel_right]
  exact h1.map (.of_forall fun _ h => h.2.2)

/-! ## Bounds from the parametrix -/

def responseG (C : Calendar) (s : ℝ) : Gauge (Tiles × Tiles × Ctrl) :=
  (tilesH (s+1)).prod ((tilesH s).prod (ctrlH C.c C.l s))

structure Layers (C : Hy Calendar) (i : ℕ) (A : Hy ℝ)
    (l q : Hy Ctrl) (z v : Hy Tiles) : Prop where
  low : l ≲g[subpow, ctrlC C.c C.l] A
  high (s : ℝ) : ScalePt i s →
    (z,v,q) ≲g[subpow, responseG C s] N^(s-sExp)*A

namespace Layers

variable {l q : Hy Ctrl} {z v : Hy Tiles}

theorem note (h : Layers C i A l q z v) (j : Hy ℤ) :
    Note i A (z j) (v j) :=
  ⟨fun s hs => (h.high s hs).map (.of_forall fun _ h => tilesH_ball.mp h.1 j),
   fun s hs => (h.high s (.inl hs)).map (.of_forall fun _ h => tilesH_ball.mp h.2.1 j)⟩

theorem low_cap (h : Layers C i A l q z v) (hc : Calendar.Good C) :
    l.2.1 ≲g[subpow, cdGauge 10] A :=
  h.low.map ((hc.budget 10).mono fun hk _ h => CdBall.lower h.2.1.2 hk)

theorem low_nice (h : Layers C i A l q z v) (hc : Calendar.Good C) :
    CNice subpow 1 A l.1.1 := by
  refine cnice_of_scC (.of_forall le_rfl) fun k =>
    (gbound_scC_fin (.of_forall zero_lt_one)).mpr fun j => ?_
  simp only [one_pow,one_mul]
  exact h.low.map ((hc.budget k).mono fun hk _ h =>
    CdBall.lower h.1.1 (j.is_le.trans hk))

variable [Later] [DilationAPI] [TorBoxAPI] [QTAPI] [TraceAPI]

theorem make (h : Layers C i A l q z v) (hst : Studio C a.d i P.cfg)
    (ht : t.Good) (hz : Chorus P.cfg a.d i A z) :
    P.make N t l q z ≲g[subpow, yG N C t.beta a.d i] A := by
  have h0 := h.high _ (.inl (.inl rfl))
  simp only [sub_self, Real.rpow_zero, one_mul] at h0
  unfold Pack.make
  exact gbound_yG.mpr
    ⟨vG_evValid.add (hst.nice_v ht.beta_pos (h.low_nice hst.good)) (hst.soft ht.beta_pos hz),
      hst.hard ht.beta_pos hz,
      h0.mem.mono (fun ⟨_,h⟩ => h.2.2.2.1.1),
      (gbound_twoG Freq.huge.pos).mpr ⟨h0.map (.of_forall fun _ h => h.2.2.2.1.2),
        (h.high _ peak_pt).map (.of_forall fun _ h => h.2.2.2.1.2)⟩,
      h.low.map (.of_forall fun _ h => h.2.2),
      h.low.map (.of_forall fun _ h => h.1.2.2)⟩

end Layers

namespace Sound

variable [Later] (h : Sound L C t P) (ha : Stage C t i a)
include h ha

theorem layers (hf : Request C i f A) :
    Layers C i A (P.low a.d f) (P.answer N t a f)
      (P.tiles N t a f) (P.image N t a f) := by
  constructor
  · refine ⟨P.C * A,?_,by ugrow [h.cost]⟩
    filter_upwards [h.law,ha.mem,hf.bottom] with _ h hm hf
    exact h.bound_low hm (by simp [levels]) hf
  · intro s hs
    refine ⟨P.C * (N^(s-sExp)*A),?_,by ugrow [h.cost]⟩
    filter_upwards [h.law,ha.mem,h.pass ha,hf.mem20 ha.size,hf.at_level (hs.range ha.size)]
      with _ h hm hp hf0 hf
    exact h.bound hm hp (in_levels ha.level hs) hf0 hf

theorem layers_lip (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (hf : Request C (i+1) f A) :
    Layers C i (r*A) (P.low a.d f - P.low a'.d f)
      (P.answer N t a f - P.answer N t a' f)
      (P.tiles N t a f - P.tiles N t a' f)
      (P.image N t a f - P.image N t a' f) := by
  constructor
  · refine ⟨P.C * (N⁻¹*r) * A, ?_,by ugrow [h.cost,n1]⟩
    filter_upwards [h.law,ha.mem,ha'.mem,hst.small,hf.bottom] with _ h hm hm' hd hf
    exact h.lip_low hm hm' (by simp [levels]) hd hf
  · intro s hs
    obtain ⟨x,hx,hd,hΔ⟩ := h.rate ha ha' hst s
    refine ⟨P.C * x * (N^(s+1-sExp)*A), ?_,by dgrow [hx,h.cost,n1]⟩
    filter_upwards [h.law,ha.mem,ha'.mem,h.pass ha,h.pass ha',hd,hΔ,
      (hf.down ha.size).mem20 ha.size,hf.higher ha.size hs] with _ h hm hm' hp hp' hd hΔ hf0 hf
    exact h.lip hm hm' hp hp' (in_levels ha.level hs) hd hΔ hf0 hf

omit [Later] in
theorem crop (hf : Request C i f A) (j : Hy ℤ) :
    Ev (Cropped P.cfg.w (P.tiles N t a f j)) := by
  filter_upwards [h.law,ha.mem,h.pass ha,hf.mem20 ha.size] with _ h hm hp hf
  exact fun _ => h.support hm hp hf j

section
variable [TorBoxAPI] [ParaAPI]

theorem chorus (hf : Request C i f A) :
    Chorus P.cfg a.d i A (P.tiles N t a f) :=
  ⟨fun j => Clear.obtain ((h.studio ha).clear j) h.para (h.studio ha).level
    (fun s => (h.checks ha j s).2) ((h.layers ha hf).note j), h.crop ha hf⟩

theorem chorus_lip (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (hf : Request C (i+1) f A) :
    Chorus P.cfg a.d i (r*A) (P.tiles N t a f - P.tiles N t a' f) := by
  have hf₀ := hf.down ha.size
  refine ⟨fun j => Clear.obtain_lip ((h.studio ha).clear j) h.para (h.studio ha).level
    (h.ink.lip ha ha' hst j).2.2.2.2 (fun s => (h.checks ha j s).2)
    (fun s => h.minor_lip ha ha' hst j s) ((h.layers ha' hf₀).note j).field
    ((h.layers_lip ha ha' hst hf).note j), fun j => ?_⟩
  filter_upwards [h.crop ha hf₀ j,h.crop ha' hf₀ j] with _ u v x hx
  rw [Pi.sub_apply,map_sub,Pi.sub_apply,u x hx,v x hx,sub_zero]

end

theorem remainder_lip (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (he : Ev (a.d = a'.d)) (hf : Request C (i+1) f A) :
    P.remainder L N t a f - P.remainder L N t a' f ≲g[subpow, forceG N C.α i] r*A := by
  refine force_of_levels fun s hs => ?_
  obtain ⟨x,hx,-,hΔ⟩ := h.rate ha ha' hst s
  refine ⟨P.C * x * (N^(s+1-sExp)*A), ?_,by dgrow [hx,h.cost,n1]⟩
  filter_upwards [h.law,ha.mem,h.pass ha,h.pass ha',he,hΔ,
    (hf.down ha.size).mem20 ha.size,hf.higher ha.size hs] with _ h hm hp hp' he hΔ hf0 hf
  rw [Pack.remainder, Pack.remainder,← he]
  rw [← he] at hp'
  exact h.lip_err hm hp hp' (in_levels ha.level hs) hΔ hf0 hf

theorem remainder (hf : Request C i f A) : Request C i (P.remainder L N t a f) (1/32*A) := by
  have hti : N^(sExp-i) ≺ₛ P.τ := by
    have hi : sExp < i :=
      (by norm_num [sExp] : sExp < 1).trans_le (by exact_mod_cast ha.level.pos)
    dgrow [n1,h.tau,freq_large (sub_pos.mpr hi)]
  unfold Request at hf ⊢
  have hib' : baseLevel ≤ i := by
    apply le_trans _ ha.level.1
    rw [bottomLevel,densityLevel_eq]
    omega
  filter_upwards [h.law,ha.mem,h.pass ha,hf,hti.strict.lt,Freq.huge.pos]
    with _ h hm hp hf hti hpN
  rw [forceG_eq_mixG hpN] at hf ⊢
  rw [abs_of_pos h.pos] at hti
  exact h.contract hm hp (by simp [levels]) (in_levels ha.level peak_pt)
    (by rw [baseLevel_eq]; norm_num [sExp]) (Nat.cast_le.mpr hib')
    ⟨by positivity,(le_abs_self _).trans hti.le⟩ hf

variable [ParaAPI] [TorBoxAPI]

theorem fit (hf : Request C i f A) :
    Ev (∀ j, Fits (vsob 5) (P.tiles N t a f j)) :=
  (h.studio ha).fits (h.chorus ha hf)

theorem miss_eq (hf : Request C i f A) :
    Ev (P.miss L N t a f = P.noise N t a f - P.remainder L N t a f) :=
  (h.fit ha hf).mono fun h => P.error_eq _ _ _ _ _ h

variable [DilationAPI] [TraceAPI]

theorem noise (hf : Request C i f A) :
    Request C i (P.noise N t a f) (1/32*A) := by
  have hA : Ev (0 ≤ 1/32*A) :=
    (show Ev _ from hf).mono fun hf =>
      mul_nonneg (by norm_num) (forceG_valid.nonneg hf)
  exact little_ball (b := subpow) forceG_evValid hA
    ((force_up C ((h.studio ha).discordant h.bp h.bl (h.melody ha) (h.chorus ha hf))).trans_rel
      (by dgrow [n1,freq_large h.bp]))

theorem error (hf : Request C i f A) :
    Request C i (P.miss L N t a f) (A/8) := by
  unfold Request
  filter_upwards [h.noise ha hf,h.remainder ha hf,h.miss_eq ha hf] with _ hn hr he
  rw [he]
  exact forceG_valid.mono (forceG_valid.sub hn hr) (by linarith only [forceG_valid.nonneg hr])

theorem noise_lip (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (hf : Request C (i+1) f A) :
    P.noise N t a f - P.noise N t a' f ≲g[subpow, forceG N C.α i] r*A := by
  have hf₀ := hf.down ha.size
  have ha1 := (h.studio ha).discordant h.bp h.bl
    (h.melody ha) (h.chorus_lip ha ha' hst hf)
  have ha2 := (h.studio ha').discordant h.bp h.bl
    (h.melody_lip ha ha' hst) (h.chorus ha' hf₀)
  unfold Pack.noise
  simp only [Prod.mk_sub_mk,sub_self]
  refine force_up C ((twoG_evValid.add (ha1.trans ?_) (ha2.trans ?_)).congr ?_)
  · dgrow [n1,freq_large h.bp]
  · dgrow [n1,freq_large h.bp]
  filter_upwards [h.fit ha hf₀,h.fit ha' hf₀,shift_one h.bp] with _ z z' hu
  exact (flaw_jump _ _ hu _ _ z z').symm

theorem error_lip (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (he : Ev (a.d = a'.d)) (hf : Request C (i+1) f A) :
    P.miss L N t a f - P.miss L N t a' f ≲g[subpow, forceG N C.α i] r*A := by
  have hf₀ := hf.down ha.size
  refine (forceG_evValid.sub (h.noise_lip ha ha' hst hf)
    (h.remainder_lip ha ha' hst he hf)).congr ?_
  filter_upwards [h.miss_eq ha hf₀,h.miss_eq ha' hf₀] with _ x y
  rw [x,y,sub_sub_sub_comm]

variable [QTAPI]

theorem answer (hf : Request C i f A) :
    P.propose N t a f ≲g[subpow, yG N C t.beta a.d i] A := by
  simp only [Pack.propose_eq]
  exact (h.layers ha hf).make (h.studio ha) h.tune (h.chorus ha hf)

theorem answer_lip (ha' : Stage C t i a') (hst : Step C t i a a' r)
    (hf : Request C (i+1) f A) :
    P.propose N t a f - P.propose N t a' f ≲g[subpow, yG N C t.beta a.d i] r*A := by
  simp only [Pack.propose_eq,Pack.make_sub]
  exact (h.layers_lip ha ha' hst hf).make (h.studio ha) h.tune (h.chorus_lip ha ha' hst hf)

omit ha in
theorem ready : GoodProposalWith L C t (P.plan N t) P.pipe where
  old := h.old.map Kit.pipe
  shape := h.law.mono fun h => h.pipe
  bound {d i x u f r} hd hi hx hf := by
    have ha : Stage C t i ⟨d,x,u⟩ := ⟨hd,hi,hx⟩
    have ans := h.answer ha (f := f) (A := r) hf
    have err := h.error ha (f := f) (A := r) hf
    exact ⟨ans,err,
      ((h.layers ha (f := f) (A := r) hf).low_cap h.cal).congr
        (.of_forall (P.cap_eq N t ⟨d,x,u⟩ f).symm)⟩
  loops {d p i x u f} hd hp _ _ _ hx hu hf := by
    filter_upwards [h.law,h.cal.loops hd,hp,hx,hu,hf] with _ h hd hp hx hu hf
    exact P.loops N t ⟨d,x,u⟩ h hp (hd.of_dvd hp) hx hu hf
  lip {d d' i x x' u u' f r τ} hd hd' hi _ ha ha' hp ht he hx hu hf := by
    let a : Hy Act := ⟨d,x,u⟩
    let b : Hy Act := ⟨d',x',u'⟩
    have hs : Stage C t i a := ⟨hd,hi,down (a := a) ha⟩
    have hs' : Stage C t i b := ⟨hd',hi,down (a := b) ha'⟩
    have hh : Step C t i a b τ := ⟨hp,ht,he,hx,hu⟩
    have ans := h.answer_lip hs hs' hh (f := f) (A := r) hf
    refine ⟨ans,?_⟩
    intro he
    have err := h.error_lip hs hs' hh he (f := f) (A := r) hf
    exact err

end Sound

theorem propose [Later] [DilationAPI] [TorBoxAPI] [QTAPI] [ParaAPI]
    [TraceAPI] [StatAPI] [CheckAPI]
    (hc : Calendar.Classic C) (ht : t.Good)
    (hi : ∀ c : Hy Config, Std 2 c → InkLaw C t c) :
    ∃ p : Hy Proposal, ∃ pipe : Hy (VField →ₗ[ℝ] Tensor), GoodProposal C t p pipe :=
  let ⟨_,h⟩ := organize hc ht hi
  ⟨_,_,h.ready⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch
