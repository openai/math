module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.CoreOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Along
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAG
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Basic

/-!
# Travel pack

Building blocks of the high-frequency traveling-price argument (Hm3):
* `Line.price`, `Line.field`: along a null segment through regular crossings, splice
  short Hamilton passages to propagate price fronts, and field fronts (using transpose
  packets and opposite sign). Either time direction.
* `red_exit`: use the special passage through red and the refund rule.
* `collar`: retarded test, to navigate vertices and carriers without crossing criteria
  through a vertex. Also saves a pulse for later backwards testing.
* `dusk`: if an obstruction persists it accumulates at the sink or a bridge, equipped
  with arbitrarily small windows suitable for the masked-return argument. Uses only the
  reference dynamics and classification of trapped trajectories; no box estimates needed
  here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.Travel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Cross WJ Ultra Port.HJ Filter Topology
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4

variable {ι : Type} [Fintype ι] {ω : Scale} {m n : ℕ} {A : Principal}
  {u : Hy (Signal ι)} {v : Hy (Price ι)} {E : Hy (Eqn ι)}

variable {dirty : Set X} {k : X → X} {g : Met} {s t r : ℝ} {e : Phase} {S : Set X}

def mark (g : Met) (s : ℝ) (e : Phase) (r t : ℝ) := r • cov g t (ray g s e t)

lemma mark_ne (hl : Lives g s e t) (hr : r ≠ 0) : mark g s e r t ≠ 0 :=
  smul_ne_zero hr (wav_spec hl.finish.1.sliced hl.finish.2).ne

/-- Geometric and crossing inputs along this ray segment to carry fronts. -/
structure Line (ω : Scale) (A : Principal) (dirty : Set X) (k : X → X)
    (n : ℕ) (E : Hy (Eqn ι)) (g : Met) (S : Set X) (s : ℝ) (e : Phase) (t : ℝ) : Prop where
  through : Through g S s e t
  same : ∀ a ∈ Set.uIcc s t, Same A g (event g s e a)
  criterion : ∀ a ∈ Set.uIcc s t,
    RegularCriterion ω A dirty k n E (event g s e a)
  start : tx s e.1 ∉ dirty
  finish : event g s e t ∉ dirty
  dense : Set.uIcc s t ⊆ closure {a | event g s e a ∉ dirty}
  transverse : ∀ a ∈ Set.uIcc s t, let x := event g s e a
    x ∈ dirty → cov g a (ray g s e a) ⬝ᵥ A x *ᵥ k x ≠ 0

namespace Line
open Ultra.Extensions
open scoped Ultra.Grow

variable (l : Line ω A dirty k n E g S s e t)
include l

variable [AlongAPI]

def Bright (dirty : Set X) (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  ∀ a ∈ Set.uIcc s t, event g s e a ∉ dirty

lemma carry (hr : r ≠ 0) (hm : m ≤ n)
    {M : X → X → Prop} (τ : Bool) (hstart : M (tx s e.1) (r • cov g s e))
    (step : ∀ P : Passage, Traverses P S →
      (∀ a ∈ Set.Icc 0 P.H, ∃ t' ∈ Set.uIcc s t,
        P.x a = event g s e t' ∧ P.p a = mark g s e r t') →
      Passes ω P τ m E (Bright dirty g s e t) →
      M (P.x 0) (P.p 0) → M (P.x P.H) (P.p P.H)) :
    M (event g s e t) (mark g s e r t) := by
  by_contra hend
  refine AlongAPI.propagateDense l.through.lives hr l.same
    (M := fun x p => ¬ M x p) hend (Clean := fun x => x ∉ dirty)
    l.start l.finish l.dense ?_ hstart
  intro a ha
  obtain ⟨δ,hδ,H⟩ := l.criterion a ha (mark g s e r a)
  refine ⟨δ,hδ,fun P h start finish hend mx => hend ?_⟩
  have lies b (hb : b ∈ Set.Icc 0 P.H) : ∃ t' ∈ Set.uIcc s t,
      P.x b = event g s e t' ∧ P.p b = mark g s e r t' :=
    ⟨_,(h.lies b hb).1,(h.lies b hb).2⟩
  refine step P ?_ lies ?_ mx
  · refine ⟨h.good,?_,?_,fun b hb =>
      (h.trajectory b hb).2.continuousAt.continuousWithinAt⟩
    · intro b hb
      obtain ⟨_,ht,e,_⟩ := lies b hb
      rw [e]; exact l.through.mem _ ht
    · intro b hb
      obtain ⟨_,ht,_,e⟩ := lies b hb
      rw [e]; exact mark_ne (l.through.lives.sub ht) hr
  intro b q c hb hq hc
  obtain ⟨w,hw,C⟩ := H P h.good h.trajectory h.short h.close start (by
    intro u hu
    obtain ⟨_,ht,x,p⟩ := lies u hu
    rw [x,p,mark,smul_dotProduct]
    exact fun hd => smul_ne_zero hr (l.transverse _ ht hd)) τ b q c hb (near_iff.mp hq) hc
  refine ⟨w,hw.lower hm,?_⟩
  intro z hz stop
  obtain ⟨u,hu,hzu⟩ := isCompact_Icc.exists_near hz
  refine C u hu ?_ z hz ?_
  · rcases stop with eq | bright
    · have eu : u = P.H := hzu.unique ((Near.const _).congr (eq.mono fun e => e.symm))
      rwa [eu]
    obtain ⟨_,ht,x,_⟩ := lies u hu
    rw [x]; exact bright _ ht
  · ugrow [near_iff.mp hzu]

variable [FrontAPI]

lemma price (hr : r ≠ 0) (hm : m ≤ n)
    (hs : Sound ω v m S) (he : Solves ω v E m S)
    (h : Front ω v (tx s e.1) (r • cov g s e)) :
    Front ω v (event g s e t) (mark g s e r t) :=
  l.carry hr hm false h fun _ tr _ pass h => h.step tr pass hs he

lemma field (hr : r ≠ 0) (hu : Reg ω 2 u S) (he : Reg ω 2 E S)
    (h : FrontOf ω u (tx s e.1) (r • cov g s e))
    (source : Mist ω 0 (wave E u) S ∨ Bright dirty g s e t ∧
      ∀ a ∈ Set.uIcc s t, ¬FrontOf ω (wave E u) (event g s e a) (mark g s e r a)) :
    FrontOf ω u (event g s e t) (mark g s e r t) := by
  have start : FrontOf ω u (tx s e.1) (-(-r • cov g s e)) := by
    rwa [neg_smul,neg_neg]
  rw [show mark g s e r t = -(mark g s e (-r) t) by simp [mark]]
  refine l.carry (M := fun x p => FrontOf ω u x (-p))
    (neg_ne_zero.mpr hr) (Nat.zero_le _) true start ?_
  intro P tr lies pass h
  refine h.stepOf tr pass hu he (source.imp_right ?_)
  rintro ⟨bright,off⟩
  refine ⟨bright,fun a ha => ?_⟩
  obtain ⟨t',ht',x,p⟩ := lies a ha
  rw [x,p,mark,neg_smul,neg_neg]
  exact off _ ht'

end Line

/-! ## Flags on normalized phases -/

def Flag (F : X → X → Prop) (g : Met) (s : ℝ) (e : Phase) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ F (tx s e.1) (r • cov g s e)

lemma wav_alternative {G : Mat 4 4} {p : X} (hg : Sliced G) (hp : p ≠ 0)
    (hn : bil G⁻¹ p p = 0) : Wav G p ∨ Wav G (-p) := by
  rcases lt_trichotomy ((G⁻¹ *ᵥ p) 0) 0 with h|h|h
  · exact Or.inl ⟨hn,h⟩
  · exact (hg.good.raise_ne_zero hp (hg.spacelikeTime _ ((hg.bil_raise p p).trans hn).le h)).elim
  exact Or.inr ⟨(bil_neg_neg ..).trans hn, by rwa [Matrix.mulVec_neg,Pi.neg_apply,neg_lt_zero]⟩

lemma flag_representation {x p} (hg : Sliced (g x)) (ha : Same A g x) (hp : p ≠ 0)
    (hn : p ⬝ᵥ A x *ᵥ p = 0) :
    ∃ e : Phase, tx (x 0) e.1 = x ∧ rad e.2 = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ p = r • cov g (x 0) e := by
  obtain ⟨c,hc,h⟩ := ha.pos.self_of_nhds
  rw [h,Matrix.smul_mulVec,dotProduct_smul] at hn
  have wav {p} (h : Wav (g x) p) :
      ∃ e : Phase, tx (x 0) e.1 = x ∧ rad e.2 = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ p = r • cov g (x 0) e := by
    refine ⟨(sp x,dir (sp p)),tx_sp _,rad_dir (h.sp_ne hg),rad (sp p),
      (rad_pos_iff.mpr (h.sp_ne hg)).ne',?_⟩
    simp only [Bichar.cov, tx_sp]
    rw [← wav_smul _ _ (rad_nonneg _),rad_smul_dir]
    exact h.eq hg
  rcases wav_alternative hg hp ((smul_eq_zero.mp hn).resolve_left hc.ne') with w|w
  · exact wav w
  obtain ⟨e,ex,ue,r,hr,p⟩ := wav w
  exact ⟨e,ex,ue,-r,neg_ne_zero.mpr hr,by rw [neg_smul,← p,neg_neg]⟩

variable {F : X → X → Prop}

lemma flag_mark (hl : Lives g s e t) (hr : r ≠ 0)
    (h : F (event g s e t) (mark g s e r t)) : Flag F g t (pRay g s e t) := by
  refine ⟨r * rad (ray g s e t).2,mul_ne_zero hr hl.rad_pos.ne',?_⟩
  rw [pRay_fst,Bichar.cov,mul_smul,← wav_smul _ _ hl.rad_pos.le,
    pRay_fst,pRay,normed_snd,rad_smul_dir]
  exact h

section
variable [AlongAPI] [FrontAPI]

lemma Line.price_flag (l : Line ω A dirty k n E g S s e t) (hm : m ≤ n)
    (hs : Sound ω v m S) (he : Solves ω v E m S)
    (h : Flag (Front ω v) g s e) :
    Flag (Front ω v) g t (pRay g s e t) := by
  obtain ⟨_,hr,h⟩ := h
  exact flag_mark l.through.lives hr (l.price hr hm hs he h)

lemma Line.field_flag (l : Line ω A dirty k n E g S s e t)
    (hu : Reg ω 2 u S) (he : Reg ω 2 E S)
    (h : Flag (FrontOf ω u) g s e)
    (source : Mist ω 0 (wave E u) S ∨ Bright dirty g s e t ∧
      ∀ a ∈ Set.uIcc s t, ¬Flag (FrontOf ω (wave E u)) g a (pRay g s e a)) :
    Flag (FrontOf ω u) g t (pRay g s e t) := by
  obtain ⟨_,hr,h⟩ := h
  refine flag_mark l.through.lives hr (l.field hr hu he h (source.imp_right fun s =>
    ⟨s.1,fun a ha h => s.2 a ha (flag_mark (l.through.lives.sub ha) hr h)⟩))

end

/-! ## Transversality and the red exit -/

variable {p q : V 3} {x : X} {G : Mat 4 4}

lemma transverse_pos (h : Sliced G) (hp : p ≠ 0) (hq : q ≠ 0)
    (ht : dir p ≠ dir q) : 0 < wav G p ⬝ᵥ tang G q := by
  have a := tang_causal h hp
  have b := tang_causal h hq
  refine ((wav_spec h hp).mono h _ b).lt_of_ne ?_
  intro eq
  have nz (p) : tang G p ≠ 0 := by
    intro h
    simpa [tang] using congrFun h 0
  obtain ⟨r,_,eq⟩ := h.good.eq_smul_pos a (nz _) b (nz _) (by
    rw [← h.bil_raise_left, raise_wav h hp, bil_smul_left] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (aff_neg h hp).ne)
  have hr : r = 1 := by simpa [tang] using congrFun eq.symm 0
  apply ht
  rw [hr,one_smul] at eq
  apply (vel_eq_iff h hp hq).mp
  simpa [tang] using congrArg sp eq.symm

lemma transverse_neg (h : Sliced (g x)) (ha : Same A g x) (hp : p ≠ 0) (hq : q ≠ 0)
    (ht : dir p ≠ dir q) : wav (g x) p ⬝ᵥ A x *ᵥ wav (g x) q < 0 := by
  obtain ⟨c,hc,e⟩ := ha.pos.self_of_nhds
  rw [e, Matrix.smul_mulVec, raise_wav h hq, dotProduct_smul, dotProduct_smul]
  exact mul_neg_of_pos_of_neg hc
    (mul_neg_of_neg_of_pos (aff_neg h hq) (transverse_pos h hp hq ht))

/-- Suppose fronts have propagated into a clean tail approaching red transversely;
the red criterion now lets us test just past the end of that segment. -/
lemma red_exit [AlongAPI] {a : Pitch ι} (refund : Refund a v)
    (hst : s < t) (l : Lives g s e t) (hit : event g s e t = a.src t)
    (same : Same A g (a.src t))
    {Z₀ band quiet} (red : RedCriterion a.scale A a.r a.D a.e (a.src t) Z₀ a.Z band quiet)
    (hq : q ≠ 0) (dq : deriv a.src t = tang (g (a.src t)) q)
    (row : jacmat Z₀ (a.src t) 1 = wav (g (a.src t)) q)
    (transv : dir (ray g s e t).2 ≠ dir q) (hr : r ≠ 0)
    (tail : ∀ᶠ u in 𝓝[<] t, event g s e u ∈ a.region ∧
      Front a.scale v (event g s e u) (mark g s e r u)) :
    False := by
  let p := (ray g s e t).2
  have hp : p ≠ 0 := l.finish.2
  have sl : Sliced (g (a.src t)) := hit ▸ l.finish.1.sliced
  have markeq : mark g s e r t = r • wav (g (a.src t)) p := by rw [← hit]; rfl
  obtain ⟨δ,hδ,test⟩ := refund t (mark g s e r t) (by
    rw [markeq,dq,smul_dotProduct]
    exact smul_ne_zero hr (transverse_pos sl hp hq transv).ne')
  obtain ⟨σ,hσ,sign⟩ : ∃ σ, (σ = 1 ∨ σ = -1) ∧ σ * r < 0 := by
    rcases hr.lt_or_gt with h|h
    · exact ⟨1,Or.inl rfl,by simpa⟩
    · exact ⟨-1,Or.inr rfl,by simpa⟩
  have enter := AlongAPI.enter (r := r) (σ := σ) l (hit.symm ▸ same) (by
    rw [mul_assoc,mul_comm r]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hst) sign)
  have ct : Tendsto (fun x => x 0) (𝓝 (a.src t)) (𝓝 t) := by
    rw [← hit]; simpa [event] using ((continuous_apply 0).continuousAt (x := event g s e t)).tendsto
  obtain ⟨ε,hε,hclose⟩ := Metric.eventually_nhds_iff.mp
    (ct.eventually (eventually_nhdsWithin_iff.mp tail))
  obtain ⟨_,en,P,hP,tr,_,_,x,p',close,_,stop,H⟩ :=
    (enter.and (red (mark g s e r t) σ hσ (by
      change 0 < σ * (_ ⬝ᵥ _)
      rw [row,markeq,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,← mul_assoc]
      exact mul_pos_of_neg_of_neg sign (transverse_neg sl same hq hp (Ne.symm transv)))
      (min δ ε) (lt_min hδ hε))).exists
  obtain ⟨ht,x,p⟩ := en _ _ tr (x.trans hit.symm) p'
  rw [Set.uIoo_of_lt hst] at ht
  obtain ⟨region,front⟩ := hclose (lt_min_iff.mp (close 0 ⟨le_rfl,hP.pos.le⟩).1).2 ht.2
  refine test P hP (fun u hu =>
    ⟨(lt_min_iff.mp (close u hu).1).1,(lt_min_iff.mp (close u hu).2).1⟩)
    ?_ (fun y hy => stop y (near_iff.mp hy)) ?_ ?_
  · rw [x]; exact region
  · intro b q c hb hq hc
    obtain ⟨_,hw,C,_⟩ := H b q c hb (near_iff.mp hq) hc
    exact ⟨_,hw,C⟩
  rw [x]
  rw [p]
  exact front

/-! ## Retarded collar test

Forward escape test from an arbitrary price front (the start needn't be clean).
Besides escape, it gives a field carrying the matching front at clean escape points;
backwards propagation for that field can then be used to contradict its retarded support.
-/

open Set
open scoped ContDiff

lemma cutoff {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨C,c,m,o⟩ := exists_compact_between hK hU h
  obtain ⟨χ,hχ,_,i,z⟩ := PDE.exists_contDiff_cutoff_of_isClosed hK.isClosed
    isOpen_interior.isClosed_compl (disjoint_compl_right.mono_left m)
  have s : tsupport χ ⊆ C := (show tsupport χ ⊆ interior C from fun x hx =>
    by_contra fun h => notMem_tsupport_iff_eventuallyEq.mpr
      (z.filter_mono (nhds_le_nhdsSet (show x ∈ _ from h))) hx).trans interior_subset
  exact ⟨χ,hχ,c.of_isClosed_subset (isClosed_tsupport _) s,s.trans o,
    fun _ h => i.filter_mono (nhds_le_nhdsSet h)⟩

structure Pulse (a : Pitch ι) (x : X) (u : Hy (Signal ι)) : Prop where
  reg : Reg a.scale 2 u a.region
  free : Mist a.scale 0 (wave a.e u) (a.region \ {x})
  support : ∀ y ∈ a.region, Shades u y → a.caus x y

def Bounce (a : Pitch ι) (v : Hy (Price ι)) (x y : X) : Prop :=
  a.caus x y ∧ ∃ p : X, Front a.scale v y p ∧
    (Soft a.scale 0 a.e {y} → ∃ u, Pulse a x u ∧ FrontOf a.scale u y p)

variable {a : Pitch ι}

lemma collar [FrontAPI] (paid : Paid a v) (quiet : Quiet a.scale v a.region)
    (e : Reg a.scale (a.m+1) a.e a.region)
    {p} (hp : Front a.scale v x p)
    {K U} (hx : x ∈ K) (hK : IsCompact K) (hU : IsOpen U)
    (sub : K ⊆ U) (m : U ⊆ a.region) :
    ∃ y ∈ U \ K, Bounce a v x y := by
  obtain ⟨_,f,F,bad⟩ := hp
  obtain ⟨u,r,wc,sp⟩ := paid.launch (a.m+3) (by omega) (by omega) x
    (m (sub hx)) f F.fits (F.reg _ _)
  have off {y : Hy X} (hy : Here (a.region \ {x}) y) : Ev (f y = 0) := by
    obtain ⟨_,hz,n⟩ := hy
    exact (F.fits.gone (fun h => hz.2 (h.mem n))).mono fun h => h.self_of_nhds
  have pulse : Pulse a x u := by
    refine ⟨r.le (by omega),fun y hy => tiny_gone (germ ?_ hy),sp⟩
    exact fun _ hz => ((wc _ (hz.mono sdiff_subset)).and (off hz)).mono
      fun h => h.1.trans h.2
  obtain ⟨χ,hχ,c,o,one⟩ := cutoff hK hU sub
  have slow (S) : Slow a.scale χ S := .of_std fun _ _ => hχ.contDiffAt
  let w : Hy (Signal ι) := fun y => χ y • u y
  have χfit : Fits χ U := (Fits.of_compact (f := χ) c (.of_forall (fun h => h))).mono o
  have fit : Fits w U := χfit.smul_right u
  have reg : Reg a.scale (a.m+3) w a.region := ((slow _).reg _).smul r
  have fail : ¬ Cheap a.scale v (wave a.e w - f) := by
    intro h
    have h' := paid.solves w (fit.mono m) (reg.le (by omega))
    exact bad ((h'.sub h).congr (.of_forall (by intro; rw [sub_sub_cancel])))
  obtain ⟨y,hy,q,hq,h⟩ := detect (paid.sound.mono m) (quiet.mono m)
    ((fit.wave a.e).sub (F.fits.mono (singleton_subset_iff.mpr (sub hx))))
    (((reg.wave e).mono m).sub (F.reg _ _)) fail
  have out : y ∉ K := by
    intro yK
    refine FrontOf.no_zero (h.congr fun z hz => ?_)
    filter_upwards [wc z ⟨y,m hy,hz⟩,
      hz.ev (eventually_eventually_nhds.mpr (one y yK))] with _ eq i
    rw [Pi.sub_apply, ← eq,wave_germ (v := u) ?_, sub_self]; rfl
    filter_upwards [i] with _ e
    dsimp only [w]; rw [e,one_smul]
  have yoff : y ∈ a.region \ {x} := ⟨m hy,fun e => out ((mem_singleton_iff.mp e).symm ▸ hx)⟩
  have wf : FrontOf a.scale (wave a.e w) y q :=
    h.congr fun _ hz => (off ⟨y,yoff,hz⟩).mono fun he => by rw [Pi.sub_apply,he,sub_zero]
  refine ⟨y,⟨hy,out⟩, sp y (m hy) ?_, q,hq,fun s => ⟨u,pulse,?_⟩⟩
  · obtain ⟨z,hz,h⟩ := wf.shades
    exact ⟨z,hz,h.mono fun h =>
      tsupport_smul_subset_right _ _ (tsupport_wave _ _ h)⟩
  · exact FrontOf.of_smul (a := χ) (wf.of_wave s
      ((reg.mono (singleton_subset_iff.mpr (m hy))).le (by omega))) (slow _)

lemma collar_block [FrontAPI] (paid : Paid a v) (quiet : Quiet a.scale v a.region)
    (e : Reg a.scale (a.m+1) a.e a.region) (o : IsOpen a.region)
    {K} (hK : IsCompact K) (sub : K ⊆ a.region)
    (block : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x,y), Bounce a v z.1 z.2 → z.2 ∈ K) :
    ∀ᶠ x' in 𝓝 x, x' ∈ K → ∀ p, ¬ Front a.scale v x' p := by
  obtain ⟨U,W,oU,oW,xU,Kw,b⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hK (isOpen_interior (s := {z | Bounce a v z.1 z.2 → z.2 ∈ K}))
    (by rintro ⟨_,y⟩ ⟨rfl,hy⟩; exact mem_interior_iff_mem_nhds.mpr (block y hy))
  filter_upwards [oU.mem_nhds (xU rfl)] with x hx hx' p front
  obtain ⟨y,⟨⟨hy,_⟩,h⟩,bounce⟩ := collar paid quiet e front hx' hK (oW.inter o)
    (subset_inter Kw sub) inter_subset_right
  exact h ((interior_subset (b (a := (x,y)) ⟨hx,hy⟩)) bounce)

end

open Set Filter
open scoped Topology

/-! ## Blocker

Elementary strict trapping lemma: for a compact transition relation `R`
with a fixed point, if no other point has infinite past, the fixed point admits
arbitrarily small windows O such that R(O) ⊂⊂ O.
-/

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

lemma blocker {R : Set (X × X)} (hR : IsCompact R)
    {c : X} (hc : (c, c) ∈ R)
    (hpast : ∀ x : ℕ → X, (∀ i, (x (i+1), x i) ∈ R) → x 0 = c)
    {U : Set X} (hU : U ∈ 𝓝 c) :
    ∃ K O : Set X, K ∈ 𝓝 c ∧ IsCompact K ∧ K ⊆ O ∧ IsOpen O ∧ O ⊆ U ∧
      ∀ ⦃x y⦄, x ∈ O → (x,y) ∈ R → y ∈ K := by
  let Tr := {K : Set X | c ∈ K ∧ IsClosed K ∧ ∀ p ∈ R, p.1 ∈ K → p.2 ∈ interior K}
  have : Nonempty Tr := ⟨⟨univ, trivial, isClosed_univ, by simp⟩⟩
  let H := {x : X | ∀ K ∈ Tr, x ∈ K}
  -- For any open V containing R(H), refine to a trap contained in V.
  have refine_trap (V : Set X) (hV : IsOpen V) (h : ∀ p ∈ R, p.1 ∈ H → p.2 ∈ V) :
      ∃ K ∈ Tr, ∃ O, K ∈ 𝓝 c ∧ IsCompact K ∧ K ⊆ O ∧ IsOpen O ∧ O ⊆ V ∧
        ∀ p ∈ R, p.1 ∈ O → p.2 ∈ K := by
    let F := fun K : Tr ↦ (Prod.fst ⁻¹' K.1ᶜ) ∪ Prod.snd ⁻¹' V

    obtain ⟨⟨A,hA⟩,hin⟩ := hR.elim_directed_cover F (fun K =>
        (K.2.2.1.isOpen_compl.preimage continuous_fst).union (hV.preimage continuous_snd))
      (by
        intro p hp
        by_cases hH : p.1 ∈ H
        · exact mem_iUnion.mpr ⟨Classical.ofNonempty, Or.inr (h _ hp hH)⟩
        change ¬∀ _, _ → _ at hH
        push Not at hH
        obtain ⟨K,hK,hp⟩ := hH
        exact mem_iUnion.mpr ⟨⟨K,hK⟩, Or.inl hp⟩)
      (by
        rintro ⟨L,hL⟩ ⟨M,hM⟩
        refine ⟨⟨L∩M, ⟨hL.1,hM.1⟩, hL.2.1.inter hM.2.1, fun p hp hi => ?_⟩,
          fun _ => Or.imp_left fun hx h => hx h.1,
          fun _ => Or.imp_left fun hx h => hx h.2⟩
        rw [interior_inter]
        exact ⟨hL.2.2 _ hp hi.1, hM.2.2 _ hp hi.2⟩)
    obtain ⟨K,hK,hRK,hKV⟩ := exists_compact_between
      ((hR.inter_right (hA.2.1.preimage continuous_fst)).image continuous_snd)
      (hV.inter (isOpen_interior (s := A))) (by
        rintro _ ⟨p,⟨hp,hi⟩,rfl⟩
        exact ⟨(hin hp).resolve_left (fun h => h hi), hA.2.2 p hp hi⟩)
    have map (p) (hp : p ∈ R) (hi : p.1 ∈ A) : p.2 ∈ interior K := hRK ⟨p,⟨hp,hi⟩,rfl⟩
    have mc := map (c,c) hc hA.1
    exact ⟨K, ⟨interior_subset mc, hK.isClosed,
        fun p hp hi => map p hp (interior_subset (hKV hi).2)⟩, V ∩ interior A,
      mem_interior_iff_mem_nhds.mp mc, hK, hKV, hV.inter isOpen_interior,
      inter_subset_left, fun p hp hi => interior_subset (map p hp (interior_subset hi.2))⟩
  have pred (y : H) : ∃ x : H, (x.val, y.val) ∈ R := by
    by_contra! bad
    obtain ⟨K,hK,O,_,_,hs,_,ha,_⟩ := refine_trap {y.1}ᶜ isClosed_singleton.isOpen_compl
      (by rintro ⟨x,z⟩ hp hx (he : z=y.1); subst z; exact bad ⟨x,hx⟩ hp)
    exact ha (hs (y.2 K hK)) rfl
  choose f hf using pred
  have collapse (y : H) : y.1 = c := by
    exact hpast (fun n => ((Nat.rec y (fun _ z => f z) n : H)).1) fun _ => hf _
  obtain ⟨K,_,O,m,hK,hKO,o,s,b⟩ := refine_trap (interior U) isOpen_interior (by
    intro p hp hi
    have hH : p.2 ∈ H := fun _ h => interior_subset (h.2.2 _ hp (hi _ h))
    simpa [show p.2=c from collapse ⟨_,hH⟩] using mem_interior_iff_mem_nhds.mpr hU)
  exact ⟨K,O,m,hK,hKO,o,s.trans interior_subset, fun _ _ hi hp => b _ hp hi⟩

end

open Bichar Code Geometry
open scoped FastInstances

/-! ## Seams -/

structure Hop (g : Met) (K : Set (V 3)) (s : ℝ) (x : Phase) (t : ℝ) (y : Phase) : Prop where
  unit : rad x.2 = 1
  through : Through g (sp ⁻¹' K) s x t
  end_eq : pRay g s x t = y

variable {g : Met} {P R : ℝ}

lemma metric_echo (h : shift P g = g) (k : ℤ) : shift (k * P) g = g := by
  simpa only [zsmul_eq_mul, shift_zero] using (Sheet.regionShift_periodic h).zsmul_eq k

lemma metric_neg (h : shift P g = g) : shift (-P) g = g := by simpa using metric_echo h (-1)

namespace Hop

variable {K : Set (V 3)} {s t u : ℝ} {x y z : Phase}

lemma trans (h : Hop g K s x t y) (h' : Hop g K t y u z) : Hop g K s x u z := by
  cases h.end_eq
  have hu := h.through.p_iff.mp h'.through
  exact ⟨h.unit, hu, (h.through.lives.p_comp hu.lives).symm.trans h'.end_eq⟩

lemma rev (h : Hop g K s x t y) : Hop g K t y s x := by
  cases h.end_eq
  exact ⟨h.through.lives.rad_pRay, h.through.p_rev,
    h.through.lives.p_back.trans (normed_eq h.unit)⟩

lemma echo (h : Hop g K s x t y) (hm : shift P g = g) : Hop g K (s+P) x (t+P) y := by
  refine ⟨h.unit, (through_shift (U := sp ⁻¹' K) P (by simp [sp_add])).mp ?_, ?_⟩
  · rw [hm]; exact h.through
  rw [← pRay_shift, hm]; exact h.end_eq

lemma rev_zero (h : Hop g K 0 x P y) (hm : shift P g = g) : Hop g K 0 y (-P) x := by
  simpa only [add_neg_cancel, zero_add] using h.rev.echo (metric_neg hm)

lemma chain (hm : shift P g = g) (x : ℕ → Phase)
    (hx : ∀ i, Hop g K 0 (x i) P (x (i+1))) (i : ℕ) : Hop g K 0 (x 0) (i*P) (x i) := by
  induction i with
  | zero => rw [Nat.cast_zero, zero_mul]; exact (hx 0).trans (hx 0).rev
  | succ i ih =>
    apply ih.trans
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ P]
    simpa only [Int.cast_natCast, zero_add] using (hx i).echo (metric_echo hm i)

end Hop

/-! ## Dusk

`D` is a closed forward-invariant set at the seam, representing possible persistent
uncontrolled obstructions. If it contains a point other than red then we can apply
`blocker` near a bridge (or sink) in `D`, producing arbitrarily small windows to
which our one-return mask argument can be applied.
-/

structure Survivor (g : Met) (P R : ℝ) (D : Set Phase) : Prop where
  closed : IsClosed D
  unit : ∀ ⦃x⦄, x ∈ D → rad x.2 = 1
  future : ∀ ⦃x⦄, x ∈ D → ∀ t ≥ 0, Through g (shell 0 R) 0 x t
  step : ∀ ⦃x⦄, x ∈ D → ∀ i : ℕ, pRay g 0 x (i*P) ∈ D

abbrev disc (R : ℝ) := {x : V 3 | rad x ∈ Icc 0 R}

def Windows (g : Met) (P : ℝ) (D : Set Phase) (b : Phase) : Prop :=
  ∀ U ∈ 𝓝 b, ∃ K O : Set Phase, K ∈ 𝓝 b ∧ IsCompact K ∧ K ⊆ O ∧ IsOpen O ∧ O ⊆ U ∧
    ∀ ⦃x⦄, x ∈ O → pRay g 0 x P ∈ D → pRay g 0 x P ∈ K

lemma seams_past (hp : 0 < P) : Tendsto (fun i : ℕ => i*(-P)) atTop atBot := by
  simp only [mul_neg]
  exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp)

namespace Survivor

variable {D : Set Phase} (d : Survivor g P R D)
include d

lemma windows (hP : 0 < P) (hm : shift P g = g) {b : Phase} (hb : b ∈ D)
    (hf : pRay g 0 b P = b) {V} (hV : V ∈ 𝓝 b)
    (only : ∀ x ∈ D, (∀ t ≤ 0, Through g (shell 0 R) 0 x t) →
      (∀ i : ℕ, pRay g 0 x (i*(-P)) ∈ V) → x = b) :
    Windows g P D b := by
  let f (x) := pRay g 0 x P
  obtain ⟨C,hC,bc,sub⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr
      (inter_mem hV (d.future hb P hP.le).lives.eventually_phase))
  let r := ((fun x => (x, f x)) '' C) ∩ (Prod.snd ⁻¹' D)
  have rr {x y} : (x,y) ∈ r ↔ (x ∈ C ∧ f x = y) ∧ y ∈ D := by simp [r, -Prod.exists]

  have cp : IsCompact r := by
    refine (hC.image_of_continuousOn (continuousOn_id.prodMk ?_)).inter_right
      (d.closed.preimage continuous_snd)
    intro x hx
    have l : Lives g 0 x P := (interior_subset (sub hx)).2
    exact (l.p_cd1.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))).mono_left
        nhdsWithin_le_nhds
  have past (x : ℕ → Phase) (hx : ∀ i, (x (i+1), x i) ∈ r) : x 0 = b := by
    replace hx i := rr.mp (hx i)
    have tail := Hop.chain (K := disc R) (metric_neg hm) (fun n => x (n+1)) fun i => by
      refine Hop.rev_zero ?_ hm
      have h := (hx (i+1+1)).2
      exact ⟨d.unit h, d.future h P hP.le, (hx (i+1)).1.2⟩
    have eq : x 1 = b := by
      apply only _ (hx 1).2
      · intro t ht
        obtain ⟨i,hi⟩ := ((seams_past hP).eventually (eventually_le_atBot t)).exists
        exact (tail i).through.sub (mem_uIcc_of_ge hi ht)
      · intro i
        rw [(tail i).end_eq]
        exact (interior_subset (sub (hx i).1.1)).1
    rw [← (hx 0).1.2, show x (0+1) = b from eq]; exact hf
  intro U hU
  obtain ⟨K,O,bK,k,ko,o,ou,fK⟩ := blocker cp (rr.mpr ⟨⟨interior_subset bc,hf⟩,hb⟩)
    past (inter_mem hU (mem_interior_iff_mem_nhds.mp bc))
  exact ⟨K,O,bK,k,ko,o,ou.trans inter_subset_left,fun _ hx hy =>
    fK hx (rr.mpr ⟨⟨(ou hx).2,rfl⟩,hy⟩)⟩

end Survivor

lemma periodic_past {X : Type*} {f : ℝ → X}
    (h : Function.Periodic f P) (i : ℕ) : f (i*(-P)) = f 0 := by
  simpa [zsmul_eq_mul] using h.zsmul_eq (-(i : ℤ))

lemma periodic_future {X : Type*} {f : ℝ → X}
    (h : Function.Periodic f P) (i : ℕ) : f (i*P) = f 0 := by
  simpa [zsmul_eq_mul] using h.zsmul_eq i

variable {h : Sheet}

lemma defect_away (hv : h.Valid g) {b : Phase} (hb : h.gap (tx 0 b.1) < 0) :
    ∃ ε > 0, ∀ᶠ x in 𝓝 b, ε ≤ |(h.defect 0 x).1| := by
  have r := hv.radGraph_reg
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp (r.eventually_neg trivial hb)
  have ct : ContinuousAt (fun x : Phase => tx 0 x.1) b :=
    ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_fst)).continuousAt
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [ct (Metric.ball_mem_nhds _ (half_pos hε))] with x hx
  by_contra! hlt
  refine (r.gap_proj (p := tx 0 x.1) trivial) |>.not_lt (H ?_)
  refine (dist_triangle _ (tx 0 x.1) _).trans_lt (add_halves ε ▸ ?_)
  refine add_lt_add ?_ hx
  rw [dist_comm]
  refine (RadGraph.dist_proj_le _ _).trans_lt ?_
  rw [RadGraph.gap_tx]; exact hlt

namespace Survivor

variable {c : Circuit} {B : Node → Phase}
  {D : Set Phase} (d : Survivor g P R D) (G : Hb.DAG c P R g h B)

include G

lemma bridge_hop {n} (hn : n ∈ c.nodes) : Hop g univ 0 (B n) P (B n) := by
  have b := G.bridge n hn
  exact ⟨b.unit, ⟨b.lives,fun _ _ => trivial⟩, by rw [pRay,b.fixed,normed_eq b.unit]⟩

include d

lemma of_ends {x} (hx : x ∈ D) {n} (hn : n ∈ c.nodes)
    (he : Hb.EndsAt g .stable (B n) 0 x) : B n ∈ D := by
  refine d.closed.mem_of_tendsto (b := atTop) ?_ (Eventually.of_forall (d.step hx))
  have hm := G.setting.periodic.metric
  rw [tendsto_iff_dist_tendsto_zero]
  refine (he.tends.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
    G.setting.periodic.pos)).congr (fun i => ?_)
  rw [Function.comp_apply, (Hop.chain hm (fun _ => _) (fun _ => bridge_hop G hn) i).end_eq]

lemma bridge_windows {n} (hn : n ∈ c.nodes) (hb : B n ∈ D)
    (hmx : ∀ i, Hb.Adjacent c n i → B i ∉ D) :
    Windows g P D (B n) := by
  have hp := G.setting.periodic.pos
  have hm := G.setting.periodic.metric
  have self : pRay g 0 (B n) 0 = B n := by rw [pRay_self,normed_eq (d.unit hb)]
  obtain ⟨ε,hε,hd⟩ := defect_away G.setting.valid
    (show h.gap (tx 0 (B n).1) < 0 from self ▸ G.inside n hn 0)
  obtain ⟨C,bc,cl,cs⟩ := exists_mem_nhds_isClosed_subset
    (((c.nodes.finite_toSet.image B).sdiff (t := {B n})).isClosed.isOpen_compl.mem_nhds
      (x := B n) (fun h => h.2 rfl))
  apply d.windows hp hm hb (bridge_hop G hn).end_eq (inter_mem bc hd)
  intro x hx past near
  rcases G.past _ _ (d.unit hx) past with ha | ⟨i,hi,hei⟩
  · obtain ⟨i,hi⟩ := (((ha.defect.comp (seams_past hp)).fst_nhds.abs).eventually
      (gt_mem_nhds (show |((0 : ℝ × V 3).1)| < ε from by simpa using hε))).exists
    have per (e) : Function.Periodic (fun t => h.defect t e) P := by
      intro t
      simp only [Sheet.defect,G.setting.periodic.state_period]
    dsimp only [Function.comp_apply] at hi
    rw [periodic_past (per _) i] at hi
    exact absurd hi (not_lt.mpr (near i).2)
  have hic : B i ∈ C := by
    have ht : Tendsto (fun j : ℕ => pRay g 0 x (j*(-P))) atTop (𝓝 (B i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine (hei.tends.comp (seams_past hp)).congr (fun j => ?_)
      rw [Function.comp_apply, (Hop.chain (metric_neg hm) (fun _ => _)
        (fun _ => (bridge_hop G hi).rev_zero hm) j).end_eq]
    exact cl.mem_of_tendsto ht (Eventually.of_forall fun j => (near j).1)
  have en : i = n := G.distinct hi hn (by_contra fun h => cs hic ⟨⟨i,hi,rfl⟩,h⟩)
  subst i
  rcases G.future _ _ (d.unit hx) (d.future hx) with he | ⟨k,hk,hek⟩
  · have contradict := (near 0).2
    simp [normed_eq (d.unit hx), he, not_le.mpr hε] at contradict
  rcases G.links _ _ (d.unit hx) _ hn _ hk hei hek with hh | hh
  · exact hh.2.trans self
  exact (hmx k hh.1 (d.of_ends G hx hk hek)).elim

omit d in
lemma basin {α q : ℝ} {p : ℝ → V 3} (ha : 0 < α * q)
    (hq : q = P ∨ q = -P) (hu : rad (p 0) = 1) (hp : Function.Periodic p P)
    {y} (hy : h.Basin g α p 0 y) :
    Tendsto (fun i : ℕ => pRay g 0 (h.phase 0 y) (i*q)) atTop (𝓝 (h.phase 0 (p 0))) := by
  have per : Function.Periodic h.phase P := fun _ =>
    funext fun _ => G.setting.periodic.phase_period ..
  have step : Tendsto (fun i : ℕ => h.step g 0 y (i*q)) atTop (𝓝 (p 0)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨T,hT⟩ := hy _ (half_pos hε)
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ha).eventually
      (eventually_ge_atTop T)] with i hi
    specialize hT (i*q) (by rw [sub_zero,mul_left_comm]; exact hi)
    rw [show p (i*q) = p 0 from hq.elim (fun e => e ▸ periodic_future hp i)
      (fun e => e ▸ periodic_past hp i)] at hT
    exact hT.trans_lt (half_lt_self hε)
  refine ((G.setting.valid.reg.phase 0 hu).continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds step)).congr fun i => ?_
  rw [G.setting.valid.invariant]
  rcases hq with rfl | rfl
  · rw [periodic_future per]; rfl
  rw [periodic_past per]; rfl

lemma central {src sink : ℝ → V 3} (poles : Hb.TwoPoles P g h src sink)
    {x} (hx : x ∈ D) (hne : x ≠ h.phase 0 (src 0)) :
    ∃ b ∈ D, Windows g P D b ∧ pRay g 0 b P = b ∧
      (b = h.phase 0 (sink 0) ∨ ∃ i ∈ c.nodes, b = B i) := by
  let S : Set Node := {i ∈ c.nodes | B i ∈ D}
  by_cases hs : S.Nonempty
  · let : LE Node := ⟨c.Reaches⟩
    have : IsTrans Node LE.le := ⟨fun _ _ _ => Circuit.Reaches.trans⟩
    obtain ⟨n,⟨hn,hb⟩,hm⟩ :=
      (show S.Finite from c.nodes.finite_toSet.subset fun _ h => h.1).exists_maximal hs
    refine ⟨_,hb,d.bridge_windows G hn hb ?_,(bridge_hop G hn).end_eq,Or.inr ⟨n,hn,rfl⟩⟩
    rintro i ⟨w,hw,rfl,rfl⟩ hi
    obtain ⟨r,ne⟩ := c.reaches_link hw
    exact ne (r.antisymm (hm ⟨r.mem.2,hi⟩ r))
  -- D lies on the lifted sheet; with both time ends the claim is just NS.
  have hp := G.setting.periodic.pos
  have v := G.setting.valid
  have src_u := poles.ns.sourcePole.orbit.rad 0
  have sink_u := poles.ns.sinkPole.orbit.rad 0
  have all : ∀ z ∈ D, z = h.phase 0 (angle z.1) := by
    intro z hz
    rcases G.future _ _ (d.unit hz) (d.future hz) with he|⟨i,hi,h⟩
    · exact (v.defect_eq_zero ..).mp he
    exact (hs ⟨i,hi,d.of_ends G hz hi h⟩).elim
  have inD : h.phase 0 (sink 0) ∈ D := by
    have hx' := all x hx
    have ht := poles.ns.forward (rad_angle x.1) (fun e =>
      hne (hx'.trans (congrArg _ e)))
    apply d.closed.mem_of_tendsto _ (b := atTop) (Eventually.of_forall (d.step hx))
    rw [hx']
    exact basin G (by simpa) (Or.inl rfl) sink_u poles.periodic_sink ht
  have f : pRay g 0 (h.phase 0 (sink 0)) P = h.phase 0 (sink 0) := by
    rw [v.invariant,poles.ns.sinkPole.orbit.step,
      show sink P = sink 0 by simpa using poles.periodic_sink 0]
    simpa using G.setting.periodic.phase_period 0 (sink 0)
  refine ⟨_,inD,?_,f,Or.inl rfl⟩
  have ne : h.phase 0 (sink 0) ≠ h.phase 0 (src 0) := fun e => poles.ns.ne 0 (by
    simpa [v.angle_phase, angle_eq src_u, angle_eq sink_u] using
      congrArg (fun y => angle y.1) e.symm)
  obtain ⟨V,m,c,hV⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds ne)
  apply d.windows hp G.setting.periodic.metric inD f m
  intro z hz _ hi
  have eq := all z hz
  by_contra e
  have ht := poles.ns.backward (rad_angle z.1) (fun h =>
    e (eq.trans (congrArg _ h)))
  rw [eq] at hi
  exact hV (c.mem_of_tendsto (basin G (by simpa) (Or.inr rfl) src_u poles.periodic_src ht)
    (Eventually.of_forall hi)) rfl

end Survivor

/-! ## Producing D -/

lemma compact_tube {I : Set ℝ} (h : IsCompact I) : IsCompact (tube 0 R I) := by
  convert (h.prod (isCompact_rad_le (n := 3) R)).image (txCLE 3).continuous using 1
  ext z
  constructor
  · intro hz; exact ⟨(z 0,sp z),⟨hz.1,hz.2.2⟩,tx_sp z⟩
  rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
  change tx t x 0 ∈ I ∧ rad (sp (tx t x)) ∈ _
  rw [tx_zero,sp_tx]
  exact ⟨ht,rad_nonneg _,hx⟩

lemma complete_future {s : ℝ} {x : Phase} {U : Set (V 4)}
    (hu : IsOpen U) (h : shell 0 R ⊆ U) (reg : ∀ z ∈ shell 0 R, Regular g z)
    (dom : (s,x) ∈ domain g) (hx : tx s x.1 ∈ U)
    (future : ∀ t ≥ s, Through g U s x t → event g s x t ∈ shell 0 R)
    (t) (ht : s ≤ t) : Through g (shell 0 R) s x t := by
  have sub : tube 0 R (Icc s t) ⊆ shell 0 R := fun _ hz => hz.2
  have ok := trap_compact (compact_tube isCompact_Icc)
    (fun z hz => reg z (sub hz)) hu (sub.trans h) isPreconnected_Icc
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) dom hx
    fun t ht p => ⟨by rwa [tx_zero], future t ht.1 p⟩
  exact ⟨ok.lives,fun t h => future t ((uIcc_of_le ht ▸ h).1) (ok.sub h)⟩

lemma survivor_closure (hs : Setup g 0 R) (hp : 0 ≤ P) {X : Set Phase}
    (hu : ∀ x ∈ X, rad x.2 = 1)
    (hf : ∀ x ∈ X, ∀ t ≥ 0, Through g (shell 0 R) 0 x t)
    (hstep : ∀ x ∈ X, ∀ i : ℕ, pRay g 0 x (i*P) ∈ X) :
    Survivor g P R (closure X) := by
  have unit ⦃x⦄ (hx : x ∈ closure X) : rad x.2 = 1 :=
    closure_minimal hu (isClosed_eq (continuous_rad.comp continuous_snd) continuous_const) hx
  have future ⦃x⦄ (hx : x ∈ closure X) : ∀ t ≥ 0, Through g (shell 0 R) 0 x t := by
    have hc : IsClosed (shell 0 R) :=
      isClosed_Icc.preimage (continuous_rad.comp (spCLM 3).continuous)
    have r (z) (hz : z ∈ shell 0 R) := hs.reg z ⟨trivial,hz⟩
    refine complete_future isOpen_univ (subset_univ _) r
      ⟨r _ ?_,rad_pos_iff.mp ((unit hx).symm ▸ zero_lt_one)⟩ trivial ?_
    · exact closure_minimal (fun _ h => (hf _ h 0 le_rfl).start)
        (hc.preimage ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_fst))) hx
    · intro t ht p
      have c : ContinuousAt (fun y => event g 0 y t) x :=
        p.lives.cd1_event.continuousAt.tendsto.comp (f := fun y => (0,y,t))
          (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
      have he := mem_closure_image c hx
      exact closure_minimal (by rintro _ ⟨y,hy,rfl⟩; exact (hf y hy t ht).finish) hc he
  refine ⟨isClosed_closure,unit,future,fun x hx i => ?_⟩
  have c : ContinuousAt (fun y => pRay g 0 y (i*P)) x :=
    (future hx (i*P) (mul_nonneg (Nat.cast_nonneg i) hp)).lives.p_cd1.continuousAt.tendsto.comp
      (f := fun y => (0,y,i*P))
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  have he := mem_closure_image c hx
  exact closure_mono (by rintro _ ⟨y,hy,rfl⟩; exact hstep y hy i) he

/-- Seam arrivals from earlier sparks, at any nonnegative integer translate. -/
def arrivals (g : Met) (P : ℝ) (spark : ℝ → Phase → Prop) : Set Phase :=
  {x | ∃ (i : ℕ), ∃ s y, s ≤ i*P ∧ spark s y ∧ pRay g s y (i*P) = x}

variable {spark : ℝ → Phase → Prop}

lemma arrival_of_spark {i : ℕ} {x} (h : spark (i*P) x)
    (u : rad x.2 = 1) : x ∈ arrivals g P spark :=
  ⟨i,_,_,le_rfl,h,by rw [pRay_self,normed_eq u]⟩

lemma arrivals_nonempty (hP : 0 < P) {s x} (h : spark s x) :
    (arrivals g P spark).Nonempty := by
  obtain ⟨i,hi⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const hP).eventually
    (eventually_ge_atTop s)).exists
  exact ⟨_,i,s,x,hi,h,rfl⟩

lemma survivor_arrivals (hs : Setup g 0 R) (hP : 0 ≤ P)
    (hm : shift P g = g)
    (hf : ∀ s x, spark s x → ∀ t ≥ s, Through g (shell 0 R) s x t) :
    Survivor g P R (closure (arrivals g P spark)) := by
  have echo (i : ℕ) : shift (i*P) g = g := by simpa using metric_echo hm i
  refine survivor_closure hs hP ?_ ?_ ?_
  · rintro _ ⟨_,_,_,ht,h,rfl⟩; exact (hf _ _ h _ ht).lives.rad_pRay
  · rintro _ ⟨i,s,x,ht,h,rfl⟩ u hu
    have p := hf _ _ h
    have eq := through_shift (g := g) (s := 0) (t := u)
      (e := pRay g s x (i*P)) (U := shell 0 R) (W := shell 0 R) (i*P)
      (by simp [shell,sp_add])
    rw [echo, zero_add] at eq
    rw [eq, (p _ ht).p_iff]
    exact p _ (ht.trans (le_add_of_nonneg_left hu))
  · rintro _ ⟨i,s,x,ht,h,rfl⟩ j
    have ht' := ht.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg j) hP))
    refine ⟨j+i,s,x,by rwa [Nat.cast_add,add_mul],h,?_⟩
    have eq := pRay_shift (i*P) g 0 (pRay g s x (i*P)) (j*P)
    rw [echo,zero_add] at eq
    rw [Nat.cast_add,add_mul,eq,(hf _ _ h _ ht).lives.p_comp (hf _ _ h _ ht').lives]

lemma Windows.mono {D E : Set Phase} {b} (w : Windows g P D b)
    (h : E ⊆ D) : Windows g P E b := by
  intro U m
  obtain ⟨K,O,a,c,d,e,f,r⟩ := w U m
  exact ⟨K,O,a,c,d,e,f,fun _ hx hy => r hx (h hy)⟩

/-- If a spark exists, then at a sink or bridge we both have windows and are approached by
seam arrivals. -/
theorem dusk {c : Circuit} {B : Node → Phase} {src sink : ℝ → V 3}
    (G : Hb.DAG c P R g h B) (poles : Hb.TwoPoles P g h src sink)
    (hf : ∀ s x, spark s x → ∀ t ≥ s, Through g (shell 0 R) s x t)
    (safe : h.phase 0 (src 0) ∉ arrivals g P spark)
    {s x} (hx : spark s x) :
    ∃ b, (b = h.phase 0 (sink 0) ∨ ∃ i ∈ c.nodes, b = B i) ∧
      rad b.2 = 1 ∧ Through g (shell 0 R) 0 b P ∧ pRay g 0 b P = b ∧
      Windows g P (arrivals g P spark) b ∧
      (∃ᶠ y in 𝓝 b, y ∈ arrivals g P spark) := by
  obtain ⟨_,hy⟩ := arrivals_nonempty (g := g) G.setting.periodic.pos hx
  have hp := G.setting.periodic.pos.le
  have d := survivor_arrivals G.setting.setup hp G.setting.periodic.metric hf
  obtain ⟨b,hb,w,f,c⟩ := d.central G poles (subset_closure hy)
    (fun e => safe (e ▸ hy))
  exact ⟨b,c,d.unit hb,d.future hb P hp,f,w.mono subset_closure,
    mem_closure_iff_frequently.mp hb⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Dual.Travel
