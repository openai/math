module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Write
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyHalfCriterion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Reed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolPencil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.TempoCyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootProofFormPow

/-!
# Coefficients, mass, and physical differentiation

Calculus in the escape equation construction: fully smooth
coefficients on the cylinder (later used to make one-sided
coefficients), with cost control on jets.

Also here is the application of the polarity reduction argument
to the action principal matrix symbol. For the jump estimates
we transfer the solder costs through a smooth dependence.

Next we construct the specific completion and give
one-sided coefficient extensions.

Then we introduce the tracking rule; `push_tier` is the final
cost estimate here for high differentiation of the nonlinearity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Desk

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix Hour Ultra.Auction
open Action Micro Ultra RM Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

@[expose] public section
open SmoothBranching.Extensions
open scoped Ultra.JPrice

/-! ## Store coefficients -/

open Hour (Roomy patch_jet)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
lemma globe_size {f : S3 → E} (hf : Continuous f) (q : Hy S3) :
    ‖f q‖ ≲ 1 := by
  obtain ⟨C,hc⟩ := (isCompact_range hf.norm).bddAbove
  have d : Ev (‖f q‖ ≤ C) := .of_forall (hc (Set.mem_range_self _))
  aprice [d]

section
variable [FiniteDimensional ℝ E] {T : S3 → E → E} {d : ℕ}

lemma turn_expand (ht : Turns T d) (q : S3) (u : E) :
    let b := Module.finBasis ℝ E
    T q u = ∑ i, b.coord i u • T q (b i) := by
  intro b
  let L := IsLinearMap.mk' _ (ht.lin q)
  exact (congrArg L (b.sum_repr u).symm).trans (by rw [map_sum]; simp [L])

lemma turn_bound (ht : Turns T d) (q : Hy S3) {x : Hy E} (hx : ‖x‖ ≲ 1) :
    ‖T q x‖ ≲ 1 := by
  let b := Module.finBasis ℝ E
  refine .trans (.of_abs_le (.of_forall ?_))
    (Bound.sum (f := fun i => ‖b.coord i x • T q (b i)‖) (s := Finset.univ) ?_)
  · intro; rw [turn_expand ht, abs_norm]
    exact (norm_sum_le _ _).trans (le_abs_self _)
  · intro i _
    change ‖(b.coord i).toContinuousLinearMap x • T q (b i)‖ ≲ 1
    hprice [globe_size (ht.smooth (b i)).continuous q,hx]

end

lemma static_cm {f : S3 → E} (hf : Cm S3 ∞ f) : Cm ESU ∞ (fun p => f p.2) :=
  hf.comp (cd_snd S3.reg)

lemma static_bound {f : S3 → E} (hf : Cm S3 ∞ f) (l : List (Fin 4)) (p : Hy ESU) :
    ‖Ederivs l (fun x => f x.2) p‖ ≲ 1 := by
  let g : ESU → E := fun x => f x.2
  have c : Continuous (fun q => Ederivs l g (0,q)) :=
    ((static_cm hf).Ederivs l).continuous.comp (continuous_const.prodMk continuous_id)
  have e (x : ESU) : Ederivs l g x = Ederivs l g (0,x.2) := by
    rw [show ((0,x.2) : ESU) = ESU.shift (-x.1) x by simp [ESU.shift], ← Ederivs_shift]
    rfl
  have d : Ev (‖Ederivs l g p‖ = ‖Ederivs l g (0,p.2)‖) :=
    .of_forall (congrArg _ (e p))
  change ‖Ederivs l g p‖ ≲ _
  aprice [d,globe_size c p.2]

lemma static_jet [LocalGeoAPI] {f : S3 → E} (hf : Cm S3 ∞ f)
    (s : Hy Patch) {x : Hy (V 4)} (hx : Roomy x) :
    AllJetAt .base 1 (fun y => f (s.pt y).2) x :=
  fun _ => patch_jet (f := fun p => f p.2) hx
    (.of_forall ((static_cm hf).cmAt.of_le (WithTop.coe_le_coe.mpr le_top)))
    (fun l _ => by aprice [static_bound hf l (s.pt x)])

def insignia (q : S3) := ESU.I₀ (0,q)

lemma insignia_cm : Cm S3 ∞ insignia := by
  have k : Cm S3 ∞ (fun q => vecT (0:ℝ) (-S3.xyz q)) :=
    cm_pi.mpr (Fin.cases cm_const (fun i => by simp only [vecT_succ]; exact S3.cm_xyz.neg.apply i))
  exact S3.cm_z.prodMk (k.prodMk (S3.cm_z.postcomp (contDiff_id.div_const 2)))

section
variable [Request] [Design] [Scene]

/-- Smooth coefficients with costs through the indicated order. -/
structure Stock (k : ℕ) (f : Hy (ESU → E)) : Prop where
  per : Ev (Per f)
  cm : Ev (Cm ESU ∞ f)
  jet (s : Hy Patch) {x : Hy (V 4)} (hx : Roomy x) :
    JetAt coarse k 1 (fun y => f (s.pt y)) x

namespace Stock

variable {k : ℕ} {f : Hy (ESU → E)} {g : Hy (ESU → F)}

lemma lower (hf : Stock k f) {j : ℕ} (h : j ≤ k) : Stock j f :=
  ⟨hf.per,hf.cm,fun s _ hx => by ajprice [hf.jet s hx,h]⟩

lemma of_bound [LocalGeoAPI] (hp : Ev (Per f)) (hc : Ev (Cm ESU ∞ f))
    (h : ∀ l : List (Fin 4), l.length ≤ k → ∀ p : Hy ESU, ‖Ederivs l f p‖ ≲[coarse] 1) :
    Stock k f :=
  ⟨hp, hc, fun _ _ hx => patch_jet hx
   (hc.mono fun c => c.cmAt.of_le (WithTop.coe_le_coe.mpr le_top))
   (fun l hl => h l hl _)⟩

lemma bound [LocalGeoAPI] (hf : Stock k f) (l : List (Fin 4)) (hl : l.length ≤ k)
    (p : Hy ESU) : ‖Ederivs l f p‖ ≲[coarse] 1 := by
  obtain ⟨s,x,hx,rfl⟩ := Hour.cover @p
  obtain ⟨C,h⟩ := Patch.jnorm_pt (E := E) k
  have e : Ev (‖Ederivs l f (s.pt x)‖ ≤ C * jnorm k (fun y => f (s.pt y)) x) := by
    filter_upwards [hf.cm,hx] with i hf hx
    exact (h _ _ hx _ (hf.cmAt.of_le (WithTop.coe_le_coe.mpr le_top))).2 l hl
  aprice [e,(hf.jet s hx).bound]

lemma low [LocalGeoAPI] (hf : Stock k f) (h : 100 ≤ k) : LowCoeff f :=
  ⟨hf.per,hf.cm,(hf.lower h).bound⟩

lemma static [LocalGeoAPI] {a : S3 → E} (ha : Cm S3 ∞ a) :
    Stock k (fun p => a p.2) :=
  of_bound (.of_forall (fun _ => rfl)) (.of_forall (static_cm ha))
    (fun l _ p => by aprice [static_bound ha l p])

lemma prod (hf : Stock k f) (hg : Stock k g) : Stock k (fun p => (f p,g p)) :=
  ⟨(hf.per.and hg.per).mono fun h p => Prod.ext (h.1 p) (h.2 p),
   (hf.cm.and hg.cm).mono fun h => h.1.prodMk h.2,
   fun s _ hx => (hf.jet s hx).prodMk (hg.jet s hx)⟩

lemma smooth [FiniteDimensional ℝ E]
    (hf : Stock k f) {a : E → F} (ha : ContDiff ℝ ∞ a)
    (h : ∀ p : Hy ESU, ‖f p‖ ≲ 1) :
    Stock k (fun p => a (f p)) where
  per := hf.per.mono fun g p => congrArg a (g p)
  cm := hf.cm.mono fun g => g.postcomp ha
  jet s x hx := by ajprice [hf.jet s hx,(Hour.Stable.smooth ha (h (s.pt x))).jet]

lemma map (hf : Stock k f) (L : E →L[ℝ] F) :
    Stock k (fun p => L (f p)) where
  per := hf.per.mono fun g p => congrArg L (g p)
  cm := hf.cm.mono fun g => g.postcomp L.contDiff
  jet s _ hx := by ajprice [hf.jet s hx]

lemma congr (hf : Stock k f) {f' : Hy (ESU → E)} (e : Ev (f' = f)) :
    Stock k f' :=
  ⟨(hf.per.and e).mono fun h => h.2.symm ▸ h.1,
   (hf.cm.and e).mono fun h => h.2.symm ▸ h.1,
   fun s _ hx => (hf.jet s hx).congr
     (e.mono fun e => .of_forall fun _ => congrFun e _)⟩

lemma const (a : E) : Stock k (fun _ => a) :=
  ⟨.of_forall (fun _ => rfl), .of_forall cm_const, fun _ _ _ => by ajprice []⟩

lemma add (hf : Stock k f) {g : Hy (ESU → E)} (hg : Stock k g) :
    Stock k (fun p => f p + g p) :=
  ⟨(hf.per.and hg.per).mono fun h p => congrArg₂ _ (h.1 p) (h.2 p),
   (hf.cm.and hg.cm).mono fun h => h.1.add h.2,
   fun s _ hx => by ajprice [hf.jet s hx,hg.jet s hx]⟩

lemma smul {a : Hy (ESU → ℝ)} (ha : Stock k a) (hf : Stock k f) :
    Stock k (fun p => a p • f p) :=
  ⟨(ha.per.and hf.per).mono fun h p => congrArg₂ _ (h.1 p) (h.2 p),
   (ha.cm.and hf.cm).mono fun h => h.1.smul h.2,
   fun s _ hx => by ajprice [ha.jet s hx,hf.jet s hx]⟩

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma sum {a : Hy (ESU → I → E)} (ha : ∀ i, Stock k (fun p => a p i)) :
    Stock k (fun p => ∑ i, a p i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using const (k := k) (0:E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

lemma mul {a b : Hy (ESU → ℂ)} (ha : Stock k a) (hb : Stock k b) :
    Stock k (fun p => a p * b p) :=
  ⟨(ha.per.and hb.per).mono fun h p => congrArg₂ _ (h.1 p) (h.2 p),
   (ha.cm.and hb.cm).mono fun h => h.1.mul h.2,
   fun s _ hx => by
     exact ((ha.jet s hx).bilinear (ContinuousLinearMap.mul ℝ ℂ) (hb.jet s hx) (.const _)).mono
       (by aprice [])⟩

lemma apply {a : Hy (ESU → I → E)} (ha : Stock k a) (i : I) :
    Stock k (fun p => a p i) :=
  ⟨ha.per.mono fun h p => congrFun (h p) i,ha.cm.mono fun h => h.apply i,
   fun s _ hx => (ha.jet s hx).apply i⟩

lemma pi {a : Hy (ESU → I → E)} (ha : ∀ i, Stock k (fun p => a p i)) :
    Stock k a where
  per := by
    have u : Ev (∀ i, Per (fun p => a p i)) := eventually_all.mpr fun i => (ha i).per
    exact u.mono fun h p => funext fun i => h i p
  cm := by
    simp only [cm_pi]
    exact eventually_all.mpr fun i => (ha i).cm
  jet s _ hx := .pi fun i => (ha i).jet s hx

lemma entries {a : Hy (ESU → Matrix I J E)} :
    Stock k a ↔ ∀ i j, Stock k (fun p => a p i j) :=
  ⟨fun h i j => ((show Stock k (fun p => fun i j => a p i j) from h).apply i).apply j,
   fun h => show Stock k (fun p => fun i j => a p i j) from pi fun i => pi (h i)⟩

lemma mat_mul {a : Hy (ESU → Matrix I J ℂ)} {b : Hy (ESU → Matrix J K ℂ)}
    (ha : Stock k a) (hb : Stock k b) : Stock k (fun p => a p * b p) :=
  entries.mpr fun i j => sum fun l => (entries.mp ha i l).mul (entries.mp hb l j)

lemma adj {a : Hy (ESU → Matrix I J ℂ)}
    (ha : Stock k a) : Stock k (fun p => (a p)ᴴ) :=
  entries.mpr fun i j => (entries.mp ha j i).map Complex.conjCLE.toContinuousLinearMap

lemma mirror [LocalGeoAPI] [ReflectionAPI] (hf : Stock k f) (r : Reflection) :
    Stock k (fun p => f (r.map p)) where
  per := hf.per.mono fun h p => h (r.map p)
  cm := hf.cm.mono fun h => h.comp (ReflectionAPI.map_smooth _)
  jet s x hx := by
    simp only [← Patch.flip_pt]
    have d : Roomy (Patch.flipMat r *ᵥ x) := by
      unfold Roomy; simp only [Patch.norm_flipMat]; exact hx
    have a : JetAt coarse k 1 (fun y => Patch.flipMat r *ᵥ y) x := by ajprice [hx.size]
    exact a.comp_left (hf.jet (s.flip r) d) (.const _)

lemma turns [LocalGeoAPI] [FiniteDimensional ℝ E]
    (hf : Stock k f) {T : S3 → E → E} {d} (ht : Turns T d) :
    Stock k (fun p => T p.2 (f p)) := by
  let b := Module.finBasis ℝ E
  refine (show Stock k (fun p => ∑ i, b.coord i (f p) • T p.2 (b i)) from ?_).congr
    (.of_forall (funext fun p => turn_expand ht ..))
  exact sum fun i => smul (hf.map (b.coord i).toContinuousLinearMap)
    (static (ht.smooth _))

end Stock
end

/-! ## Actual mass increment -/

def gain (z : CEFE.Tcr × Mat 4 4) :=
  (Pencil.Ambient.main z.1)ᴴ *
    (Pencil.Ambient.mass z.1 z.2 - Pencil.Ambient.mass z.1 1) *
    Pencil.Ambient.main z.1

lemma gain_smooth [Pencil.API] : ContDiff ℝ ∞ gain := by
  have d : ContDiff ℝ ∞ (fun z : CEFE.Tcr × Mat 4 4 => Pencil.Ambient.main z.1) :=
    Pencil.API.main_smooth.comp contDiff_fst
  let L : Matrix Ix.Phase Ix.State ℂ →ₗ[ℝ] Matrix Ix.State Ix.Phase ℂ :=
    { toFun := conjTranspose, map_add' := conjTranspose_add
      map_smul' := by intro r x; simp }
  have k := L.toContinuousLinearMap.contDiff.comp d
  have m := Pencil.API.mass_smooth.sub (Pencil.API.mass_smooth.comp
    (contDiff_fst.prodMk (contDiff_const (c := 1))))
  exact Reed.b_mul.contDiff.comp ((Reed.b_mul.contDiff.comp (k.prodMk m)).prodMk d)

section
variable [Request] [Design]

def weightMass [Moment] (f : ESU → Phase) (b : Bool) (p : ESU) :=
  gain (insignia p.2,mast f b p)

lemma mass_herm [Moment] [Pencil.API] (f : ESU → Phase) (b : Bool) (p : ESU) :
    (weightMass f b p)ᴴ = weightMass f b p := by
  let M := Pencil.main p.2
  let V := Pencil.mass p.2 (mast f b p) - Pencil.mass p.2 1
  have e : Vᴴ = V := by unfold V; rw [conjTranspose_sub,Pencil.API.mass_adj,Pencil.API.mass_adj]
  change (Mᴴ * V * M)ᴴ = Mᴴ * V * M
  rw [conjTranspose_mul,conjTranspose_mul,e,conjTranspose_conjTranspose,Matrix.mul_assoc]

variable [Scene]

/-- The completed field properties needed here. -/
structure Uniform (f : Hy (ESU → Phase)) : Prop where
  stock (b : Bool) : Stock 100 (mast f b)
  near (b : Hy Bool) (p : Hy ESU) : Ultra.Near (𝓝 1) (mast f b p)

variable {f : Hy (ESU → Phase)}

def seed [Moment] (f : ESU → Phase) (b : Bool) (p : ESU) :=
  (insignia p.2,mast f b p)

lemma Uniform.held (h : Uniform f) (b : Hy Bool) (p : Hy ESU) :
    ‖seed f b p‖ ≲ 1 := by
  simp only [seed,Prod.norm_def]
  aprice [Hour.bounded_near (h.near b p),globe_size insignia_cm.continuous p.2]

variable [LocalGeoAPI] [Pencil.API]

lemma Uniform.low (h : Uniform f) (b : Bool) : LowCoeff (weightMass f b) :=
  (((Stock.static insignia_cm).prod (h.stock b)).smooth gain_smooth (h.held b)).low le_rfl

omit [Pencil.API] [LocalGeoAPI] in
lemma Uniform.cm (h : Uniform f) :
    Ev (∀ b, Cm ESU ∞ (mast f b)) :=
  eventually_all.mpr fun b => (h.stock b).cm

lemma local_eq (h : Uniform f) (b : Hy Bool) (j : Hy Site) (i : Fin 4) :
    Ev (j.partialAt (weightMass f b) i =
      fderiv ℝ gain (seed f b j.pt)
        (j.partialAt (fun p => insignia p.2) i, j.partialAt (mast f b) i)) := by
  filter_upwards [h.cm] with m c
  have d := ((j.s.cmAt_pt le_rfl).mp ((c b) j.pt)).differentiableAt (by simp)
  have k := ((j.s.cmAt_pt le_rfl).mp ((static_cm insignia_cm) j.pt)).differentiableAt (by simp)
  exact (((HasTan.of_diff (v := Pi.single i 1) k).prod (.of_diff d)).comp
    (g := gain) (.of_diff (gain_smooth.differentiable (by simp) _))).eq

variable {j : Hy Site}

omit [LocalGeoAPI] in
lemma d_bound (h : Uniform f) (j : Hy Site) (b : Hy Bool) :
    ‖fderiv ℝ gain (seed f b j.pt)‖ ≲ 1 := by
  aprice [(Hour.Stable.smooth gain_smooth (h.held b j.pt)).jet.fderiv.val]

variable [Span] {P : Hy Pen} (h : Uniform f)
variable (w : Beacon f P) (hj : Ev j.active)

include w hj

omit [Pencil.API] in
lemma pair_size (i : Fin 4) :
    ‖(j.partialAt (fun p => insignia p.2) i,
      j.partialAt (mast f j.side) i)‖ ≲[toll j] P.rate j := by
  have hx : Roomy j.x := hj.mono fun u => u.1.trans (by norm_num)
  have d : ‖j.partialAt (fun p => insignia p.2) i‖ ≲ 1 := by
    unfold Site.partialAt
    hprice [(static_jet insignia_cm j.s hx).fderiv.val]
  simp only [Prod.norm_def]
  aprice [d,(w.stitch j hj).deriv i,(w.policy.margin j hj).rate_ge]

omit [Pencil.API] [LocalGeoAPI] in
lemma seam (hw : Ev j.wall) :
    ‖seed f false j.pt - seed f true j.pt‖ ≲[faint] N ^ (-kap) := by
  simpa [seed,Prod.norm_def] using (w.stitch j hj).jump hw

include h

lemma stitch : Stitch P j (weightMass f) where
  val := by
    change ‖gain (seed f j.side j.pt)‖ ≲[_] _
    aprice [(Hour.Stable.smooth gain_smooth (h.held j.side j.pt)).jet.val]
  deriv i := by
    hprice [Hour.sz (local_eq h j.side j i), d_bound h j j.side,pair_size w hj i]
  jump hw := by
    let s := fun (b : Bool) => Hour.Stable.smooth gain_smooth (h.held b j.pt)
    change ‖gain (seed f false j.pt) - gain (seed f true j.pt)‖ ≲[_] _
    aprice [(s false).diff (s true),seam w hj hw]
  jump_deriv hw i := by
    let x : Hy (Bool → _) := fun b => (j.partialAt (fun p => insignia p.2) i,
      j.partialAt (mast f b) i)
    let Dg : Hy (Bool → _) := fun b => fderiv ℝ gain (seed f b j.pt)
    let s := fun (b : Bool) => Hour.Stable.smooth (gain_smooth.fderiv_right (by simp))
      (h.held b j.pt)
    have g : ‖Dg false - Dg true‖ ≲[faint] N ^ (-kap) := by
      unfold Dg
      aprice [(s false).diff (s true),seam w hj hw]
    have k : ‖Dg false‖ ≲ 1 := d_bound h j false
    have a : ‖x true‖ ≲[faint] P.rate j := by
      have s : ‖x j.side‖ ≲[toll j] P.rate j := pair_size w hj i
      have e : Ev (‖x true‖ = ‖x j.side‖) :=
        hw.mono fun hw => by simp [Site.side,face,show ESU.z _ = 0 from hw]
      rw [toll,ite_eq_left hw] at s
      aprice [s,e]
    have b : ‖x false - x true‖ ≲[faint] P.rate j * N ^ (-kap) := by
      simpa [x,Prod.norm_def] using (w.stitch j hj).jump_deriv hw i
    have e : Ev (j.partialAt (weightMass f false) i - j.partialAt (weightMass f true) i =
        Dg false (x false - x true) + (Dg false - Dg true) (x true)) := by
      filter_upwards [local_eq h false j i, local_eq h true j i] with m hf ht
      rw [hf,ht,map_sub,_root_.sub_apply]
      dsimp only [Dg,x]
      abel
    hprice [g,k,a,b,Hour.sz e]

end

/-! ## Polarity proper -/

open Reed

lemma atlas [LocalGeoAPI] : Atlas where
  norm j hx p := by
    have e : Ev (p = j.s.cot j.x *ᵥ j.freq p) := .of_forall
      (by intro; rw [Site.freq,mulVec_mulVec,Patch.cot_freq,one_mulVec])
    have x : Roomy j.x := hx.mono fun h => h.trans (by norm_num)
    hprice [Hour.sz e,(Patch.jet_cot j.s .base x).val]
  diff a z _ := by
    have h := ((a.cmAt_pt le_rfl).mp
      (static_cm (sph.cd_incl ∞).cm (a.pt z.1))).differentiableAt (by simp)
    exact (h.comp z differentiableAt_fst).prodMk
      (((a.contDiff_freq.differentiable (by simp) _).comp z differentiableAt_fst).matrix_mulVec
        differentiableAt_snd)
  deriv j hx p hp := by
    have x : Roomy j.x := hx.mono fun h => h.trans (by norm_num)
    have k : ‖(j.x,p)‖ ≲ 1 := by simp only [Prod.norm_def]; aprice [hx,hp]
    have d : AllJetAt .base 1 (layout j.s) (j.x,p) := by
      have v := static_jet (sph.cd_incl ∞).cm j.s x
      have z : AllJetAt .base 1 Prod.fst (j.x,p) := by ajprice [k]
      refine (z.comp_left v).prodMk ?_
      ajprice [Patch.jet_freq j.s .base x,k]
    aprice [d.fderiv.val]

lemma dispersion [DispersionAPI] : ∀ᶠ e in 𝓝 1, Disp e := by
  have c : Tendsto metric (𝓝 1) (𝓝 ESU.eta) := by
    have d : Tendsto metric (𝓝 1) (𝓝 (metric 1)) := (metric_diff _).continuousAt
    simpa [metric] using d
  filter_upwards [c.eventually DispersionAPI.dispersion] with e h
  exact
    ⟨fun _ _ hz => (h.smooth _ _ hz).differentiableAt (by simp),
     fun _ _ hz => dPi_cone _ _ _ (by unfold Reed.Cone at hz; aprice [hz]),
     fun _ _ _ hr => dPi_smul _ _ _ hr, h.root_close⟩

def fixed [KitSym] (p : ESU) := symK p.2 1

section
variable [Request] [Design] [Scene] [Sparse] [LocalGeoAPI] [DispersionAPI]

open scoped Years.TimePrice in
lemma resources : Resources where
  disp := dispersion
  atlas := atlas
  small := by price []
  tiny := by price []
  pos := .of_forall (Real.rpow_pos_of_pos N_pos _)

variable [Span] [Pencil.API] [Primitive] [KitSym] [KitSymOK] [KitPencil]

theorem polarity {f : Hy (ESU → Phase)} {J : Type} {B : Hy (Nib Ix.State J)} {P : Hy Pen}
    (h : Uniform f)
    (mk : ∀ [UIdx], B.k = fixed)
    (mm : ∀ [UIdx], B.M = weightMass f)
    (w : Beacon f P) : Polarity B P := by
  refine Match.polarity (f := f) ⟨w,?_,fun _ _ => h.near _ _,?_,?_⟩ resources
  · intro j hj
    simp only [mm]
    exact stitch h w hj
  · exact h.cm.mono fun c j _ =>
      ((j.s.cmAt_pt le_rfl).mp ((c j.side) j.pt)).differentiableAt (by simp)
  · refine .of_forall ?_
    intro _ j _ _ _
    refine Eventually.of_forall fun z => ?_
    rw [Nib.symb,mk,mm,Patch.inChart,fixed,raw,KitPencil.k,KitPencil.k]
    rw [← eq_sub_iff_add_eq' ,Pencil.API.K_sub]
    rfl

end

/-! ## Periodic completion -/

open CEFE Reflection

/-- Branches of the double. -/
def copy (f : ESU → Phase) (b : Bool) :=
  if b then f else pullPhase .wall f

lemma copy_stock [Request] [Design] [Scene] [LocalGeoAPI] [ReflectionAPI]
    {k : ℕ} {f : Hy (ESU → Phase)} (hf : Stock k f) (b : Bool) :
    Stock k (copy f b) := by
  cases b
  · exact (hf.mirror .wall).turns (ReflectionAPI.viaPhase_unit _).toTurns
  · exact hf

lemma double_eq (f : ESU → Phase) (p : ESU) :
    doublePhase f p = copy f (face p) p := by
  by_cases h : 0 ≤ ESU.z p <;> simp [doublePhase,doubled,copy,face,h]
  rfl

lemma wall_half [ReflectionAPI] {p : ESU} (h : ¬ 0 ≤ ESU.z p) :
    Reflection.wall.map p ∈ ESU.half := by
  change 0 ≤ ESU.z _
  rw [ReflectionAPI.map_z]
  change 0 ≤ -1 * _
  aprice [h]

lemma double_congr [ReflectionAPI] {f g : ESU → Phase} (h : Set.EqOn f g ESU.half) :
    doublePhase f = doublePhase g := by
  funext p
  by_cases hp : 0 ≤ ESU.z p
  · rw [doublePhase,doubled,doubled,ite_eq_left hp,ite_eq_left hp]; exact h hp
  rw [doublePhase,doubled,doubled,ite_eq_right hp,ite_eq_right hp]
  exact congrArg (viaPhase .wall p.2) (h (wall_half hp))

def fstA : Phase →L[ℝ] Frm TAlg :=
  ContinuousLinearMap.fst ..

section
variable [Request] [Design] [Moment] {f : ESU → Phase}

lemma mast_true (hf : Per f) (p : ESU) : mast f true p = (f p).solder :=
  congrArg Phase.solder (periodic_fold (f := fun t => f (t,p.2)) (fun t => hf (t,p.2)) p.1)

lemma mast_false [CovarianceAPI] (hf : Per f) (p : ESU) :
    mast f false p = otherSolder f p := by
  change otherSolder f (fold p.1,p.2) = _
  rw [CovarianceAPI.otherSolder_eq,CovarianceAPI.otherSolder_eq]
  exact congrArg (fun z : Phase => turnSolder p.2 z.solder) (periodic_fold
    (f := fun t => f (t,(Reflection.wall.map p).2)) (fun t => hf (t,_)) p.1)

lemma mast_face [CovarianceAPI] (hf : Per f) (p : ESU) :
    mast f (face p) p = bothSolder f p := by
  by_cases h : 0 ≤ ESU.z p <;> simp [face,bothSolder,h,mast_true hf,mast_false hf]
end

section
variable [Request] [Design] [Scene]
variable [LocalGeoAPI] [ReflectionAPI] [PairingAPI] [CovarianceAPI]

/-- A fit criterion given smallness of the connection increment
on the whole cylinder. -/
lemma uniform {k : ℕ} {f : Hy (ESU → Phase)} (hf : Stock k f)
    (small : ∀ p : Hy ESU, ‖(f p).a‖ ≺ 1) :
    (∀ b, Stock k (mast f b)) ∧
      (∀ (b : Hy Bool) (p : Hy ESU), Ultra.Near (𝓝 1) (mast f b p)) := by
  let d : Frm TAlg →L[ℝ] Mat 4 4 :=
    (IsLinearMap.mk' _ PairingAPI.legPart_lin).toContinuousLinearMap
  let e : Hy (ESU → Mat 4 4) := fun p => (f p).solder
  have eq : Ev (mast f true = e) := hf.per.mono fun hp => funext (mast_true hp)
  have eq' : Ev (mast f false = fun p => turnSolder p.2 (e (Reflection.wall.map p))) :=
    hf.per.mono fun hp => funext fun p => (mast_false hp p).trans (CovarianceAPI.otherSolder_eq ..)
  have u : Stock k e := ((Stock.const 1).add ((hf.map fstA).map d)).congr
    (.of_forall (funext fun _ => PairingAPI.solder_eq ..))
  have diff (p : Hy ESU) : ‖e p - 1‖ ≺ 1 := by
    have j : Ev (e p - 1 = d (f p).a) := .of_forall
      (sub_eq_iff_eq_add'.mpr (PairingAPI.solder_eq ..))
    hprice [Hour.sz j,small p]
  refine ⟨fun b => ?_, fun b p => Hour.near_iff.mpr ?_⟩
  · cases b
    · exact ((u.mirror .wall).turns ReflectionAPI.turnSolder_turns).congr eq'
    · exact u.congr eq
  by_cases hb : Ev (b = true)
  · have j : Ev (mast f b p - 1 = e p - 1) := (hb.and eq).mono fun h => by rw [h.1,h.2]
    aprice [Hour.sz j,diff p]
  have j : Ev (mast f b p - 1 = (rot4 p.2)ᵀ * (e (Reflection.wall.map p) - 1) * rot4 p.2) := by
    filter_upwards [ev_not.mpr hb,eq'] with i hb e
    rw [show b = false by simpa using hb, e, Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,ReflectionAPI.rot4_orth]
    rfl
  hprice [Hour.sz j,diff (Reflection.wall.map p),
    globe_size ReflectionAPI.rot4_smooth.continuous p.2]
end

section
variable [Request] [Design] [Dial] [Fleet] [Vessel]

section
variable [StagePt] [Voyage] [Aim] [UIdx] [Moment] [Horizon]

/-- The tapered field, extended from the half. -/
def layer : ESU → Phase := halfExt (tailPert actual)

/-- Our completion for the solder and escape function. -/
def coat : ESU → Phase := pump + layer

lemma layer_half : Set.EqOn layer (tailPert actual) ESU.half :=
  fun _ hp => halfExt_half hp

lemma values_layer [ReflectionAPI] :
    tailValues actual = Pack.enc Pack.phase ∘ doublePhase layer := by
  rw [double_congr layer_half]
  rfl
end

variable [Scene] [Pace] [Stage]

section
variable [RawKit] [Kit] [Strip.Seed] [Cargo] [Voyage] [Shot] [Span] [CargoOn]

lemma half_bound [LocalGeoAPI]
    (p : Hy ESU) (hp : Ev (p ∈ ESU.phys))
    (l : Hy (List (Fin 4))) (hl : Ev (l.length ≤ D - 8)) :
    ‖Ederivs l (tailPert actual) p‖ ≲[coarse] 1 := by
  obtain ⟨s,x,hx,rfl⟩ := Hour.cover @p
  have cm : Ev (CmAt ESU ((D-8:ℕ) : ℕ∞ω) (tailPert actual) (s.pt x)) :=
    CargoOn.taper.mono fun h => h.1.cmAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have j := patch_jet hx cm (fun w hw => CargoOn.jets w hw _ (hp.mono fun h => le_of_lt h))
  obtain ⟨C,h⟩ := Patch.jnorm_pt (E := Phase) (D-8)
  have e : Ev (‖Ederivs l (tailPert actual) (s.pt x)‖ ≤
      C * jnorm (D-8) (fun y => tailPert actual (s.pt y)) x) := by
    filter_upwards [cm,hx,hl] with i c x l using (h _ _ x _ c).2 _ l
  aprice [j.bound,e]

variable [HalfTheory]

lemma layer_stock [LocalGeoAPI] : Stock (D-8) layer := by
  apply Stock.of_bound
  · exact CargoOn.taper.mono fun h => halfExt_period (fun p _ => h.2 p)
  · exact CargoOn.taper.mono fun h => cm_halfExt le_rfl h.1.cmOn
  obtain ⟨C,cost,pos,h⟩ := coarse.uniform
    (fun z : ESU × List (Fin 4) => z.1 ∈ ESU.phys ∧ z.2.length ≤ D-8)
    (fun z => ‖Ederivs z.2 (tailPert actual) z.1‖) (fun _ => 1)
    (fun z hz => half_bound _ hz.left _ hz.right)
  intro l hl p
  have e : Ev (‖Ederivs l layer p‖ ≤ extCost (D-8) * C) := by
    filter_upwards [CargoOn.taper,pos,h] with i t pos h
    have cm := t.1.cmOn (s := ESU.half)
    refine dSup_halfExt (cm.of_le (WithTop.coe_le_coe.mpr le_top)) pos.le ?_
      l hl p (Set.mem_univ _)
    intro l hl p hp
    simpa using h (p,l) ⟨hp,hl⟩
  aprice [cost,e]

open scoped Years.TimePrice in
set_option backward.isDefEq.respectTransparency.types false in
lemma layer_small [Sparse] (p : Hy ESU) : ‖(layer p).a‖ ≺ 1 := by
  let e := Pack.one Pack.alg
  let L := e.symm.toLinearMap.toContinuousLinearMap
  have s : Ev (‖(layer p).a‖ ≤ extCost 0 * (‖L‖ * N ^ (-0.9 * kap))) := by
    filter_upwards [CargoOn.taper,CargoOn.pointwise] with i t h
    have u := Real.rpow_nonneg N_pos.le (-0.9 * kap)
    have w : DSup 0 (fun x => (tailPert actual x).a) ESU.phys (‖L‖ * N ^ (-0.9 * kap)) := by
      intro l hl x hx
      simp only [Nat.le_zero, List.length_eq_zero_iff] at hl; subst l
      change ‖(tailPert actual x).a‖ ≤ _
      have d : ‖e (tailPert actual x).a‖ ≤ N ^ (-0.9 * kap) := by
        refine (pi_norm_le_iff_of_nonneg u).mpr fun j => ?_
        have a := (h x).2 j
        rw [tailValues,Function.comp_apply,doublePhase,doubled,ite_eq_left (le_of_lt hx),
          Pack.enc_apply,Complex.norm_real] at a
        exact a
      exact (congrArg norm (e.symm_apply_apply _).symm).le.trans (L.le_of_opNorm_le_of_le le_rfl d)
    have q := dSup_halfExt ((t.1.postcomp fstA.contDiff).cmOn.of_le (by simp))
      (mul_nonneg (norm_nonneg _) u) w [] le_rfl p (Set.mem_univ _)
    have r := halfExt_map_slice (p := p) (f := tailPert actual) (fun _ => fstA.toLinearMap)
    exact (congrArg norm r.symm).le.trans q
  price [s]

end

section
omit [Dial] [Fleet] [Vessel] [Pace]

open scoped Years.TimePrice

omit [Scene] [Stage] in
lemma depth : 100 ≤ D - 8 := by price []

variable [StageOK] [Sparse]

lemma pump_small (p : Hy ESU) : ‖pump p‖ ≺ 1 := by
  have h : Ev (‖pump p‖ ≤ M ^ (0.483:ℝ)) := (StageOK.small []).all p
  price [h]

lemma pump_stock [LocalGeoAPI] (k : ℕ) : Stock k pump := by
  refine Stock.of_bound (StageOK.background.mono fun h => h.per)
    (StageOK.background.mono fun h => h.smooth) ?_
  intro l _ p
  price [(StageOK.small l).all p]
end

section
variable [RawKit] [Kit] [Strip.Seed] [Cargo] [Voyage] [Shot] [Span] [CargoOn]

lemma contact : Ev (Set.EqOn coat actual (iSlab warm)) := by
  filter_upwards [CargoOn.physical] with i e p hp
  have hw : p.1 ∈ warm := hp.1
  have hz : 0 ≤ ESU.z p := hp.2
  specialize e (show p ∈ Slab _ from
    ⟨by linarith only [hw.1,L_pos], by linarith only [hw.2,L_pos]⟩)
  simp only [tailState,doubleState,doubled,ite_eq_left hz] at e
  have k : layer p = (phV p).vals := (layer_half hp.2).trans (congrArg Action.State.vals e)
  exact congrArg (pump p + ·) k

variable [Sparse] [StageOK] [HalfTheory] [LocalGeoAPI]

lemma coat_stock : Stock (D-8) coat :=
  (pump_stock _).add layer_stock

variable [ReflectionAPI] [PairingAPI] [CovarianceAPI]

lemma coat_uniform : Uniform coat := by
  refine (fun x => ⟨x.1, x.2⟩) (uniform (coat_stock.lower depth) ?_)
  intro p
  change ‖(pump p).a + (layer p).a‖ ≺ 1
  have h : Ev (‖(pump p).a‖ ≤ ‖pump p‖) := .of_forall (le_max_left ..)
  hprice [pump_small p,h,layer_small p]

lemma coat_fitted : Fitted coat where
  low b := (coat_uniform.stock b).low le_rfl
  contact := contact
  small ε h := ev_forall.mpr fun p => ev_forall.mpr fun b => ev_imp.mpr fun _ =>
    (coat_uniform.near b p).ev <| by
      filter_upwards [Metric.closedBall_mem_nhds (1 : Mat 4 4) h] with z hz
      rwa [Metric.mem_closedBall,dist_eq_norm] at hz

end

end

/-! ## Faced coefficients -/

variable [Request] [Design] [Scene]

/-- Piecewise smooth, with extensions. -/
def Blend (k : ℕ) (f : Hy (ESU → E)) : Prop :=
  ∃ a : Hy (Bool → ESU → E), (∀ b, Stock k (a b)) ∧ Ev (∀ p, f p = a (face p) p)

lemma Stock.blend {k : ℕ} {f : Hy (ESU → E)} (hf : Stock k f) : Blend k f :=
  ⟨fun _ => f,fun _ => hf,.of_forall (fun _ => rfl)⟩

namespace Blend
variable {k : ℕ} {f g : Hy (ESU → E)}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma lower (hf : Blend k f) {n} (hn : n ≤ k) : Blend n f :=
  let ⟨a,u,e⟩ := hf
  ⟨a,fun b => (u b).lower hn,e⟩

lemma congr (hf : Blend k f) (e : Ev (g = f)) : Blend k g :=
  let ⟨a,u,d⟩ := hf
  ⟨a,u,(e.and d).mono fun h p => (congrFun h.1 p).trans (h.2 p)⟩

lemma add (hf : Blend k f) (hg : Blend k g) : Blend k (fun p => f p + g p) :=
  let ⟨_,u,d⟩ := hf
  let ⟨_,v,e⟩ := hg
  ⟨_,fun b => (u b).add (v b),(d.and e).mono fun h p => congrArg₂ _ (h.1 p) (h.2 p)⟩

lemma mul {f g : Hy (ESU → ℂ)} (hf : Blend k f) (hg : Blend k g) :
    Blend k (fun p => f p * g p) :=
  let ⟨_,u,d⟩ := hf
  let ⟨_,v,e⟩ := hg
  ⟨_,fun b => (u b).mul (v b),(d.and e).mono fun h p => congrArg₂ _ (h.1 p) (h.2 p)⟩

lemma const (a : E) : Blend k (fun _ => a) := (Stock.const a).blend

lemma scale {f : Hy (ESU → ℂ)} (hf : Blend k f) (c : ℂ) :
    Blend k (fun p => c * f p) := (const c).mul hf

lemma div {f : Hy (ESU → ℂ)} (hf : Blend k f) (c : ℂ) :
    Blend k (fun p => f p / c) := by
  simpa [div_eq_mul_inv] using hf.mul (const c⁻¹)

lemma sum {f : Hy (ESU → I → E)} (hf : ∀ i, Blend k (fun p => f p i)) :
    Blend k (fun p => ∑ i, f p i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using const (k := k) (0:E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

lemma apply {f : Hy (ESU → I → E)} (hf : Blend k f) (i : I) :
    Blend k (fun p => f p i) :=
  let ⟨_,u,d⟩ := hf
  ⟨_,fun b => (u b).apply i,d.mono fun h p => congrFun (h p) i⟩

lemma pi {f : Hy (ESU → I → E)} (hf : ∀ i, Blend k (fun p => f p i)) : Blend k f := by
  choose a u e using hf
  refine ⟨fun b p i => a i b p, fun b => Stock.pi (fun i => u i b),?_⟩
  have v : Ev (∀ i p, f p i = a i (face p) p) := eventually_all.mpr e
  exact v.mono fun h p => funext fun i => h i p

lemma entries {a : Hy (ESU → Matrix I J E)} :
    Blend k a ↔ ∀ i j, Blend k (fun p => a p i j) :=
  ⟨fun h i j => ((show Blend k (fun p => fun i j => a p i j) from h).apply i).apply j,
   fun h => show Blend k (fun p => fun i j => a p i j) from pi fun i => pi (h i)⟩

lemma mat_mul {a : Hy (ESU → Matrix I J ℂ)} {b : Hy (ESU → Matrix J K ℂ)}
    (ha : Blend k a) (hb : Blend k b) : Blend k (fun p => a p * b p) :=
  entries.mpr fun i j => sum fun l => (entries.mp ha i l).mul (entries.mp hb l j)

end Blend

/-! ## Raw cells -/

lemma key_stock [LocalGeoAPI] (k : ℕ) :
    Stock k (fun p => insignia p.2) := Stock.static insignia_cm

lemma board_stock [LocalGeoAPI] [Pencil.API] (k : ℕ) :
    Stock k (fun p => Pencil.main p.2) :=
  Stock.static (insignia_cm.postcomp Pencil.API.main_smooth)

lemma coat_values [Dial] [Fleet] [Vessel] [Stage]
    [Pace] [Strip.Seed] [RawKit] [Kit] [Cargo] [Voyage] [Shot] [Span] [CargoOn]
    [HalfTheory] [ReflectionAPI] [LocalGeoAPI] :
    Blend (D-8) (tailValues actual) := by
  exact ⟨_,fun b => (copy_stock layer_stock b).map (Pack.enc Pack.phase).toContinuousLinearMap,
    .of_forall (fun p => (congrFun values_layer p).trans
      (congrArg (Pack.enc Pack.phase) (double_eq _ _)))⟩

variable [RawKit] [RawBasic]

lemma quart_stock [LocalGeoAPI] [Pencil.API] (k : ℕ) (a b i j) :
    Stock k (fun p => quartCoeff p a b i j) :=
  let s := Stock.static (k := k) (insignia_cm.postcomp Pencil.API.quartCell_smooth)
  ((((s.apply a).apply b).apply i).apply j).congr
    (.of_forall (funext fun _ => RawBasic.quartCoeff_eq ..))

variable [Stage] [Sparse] [StageOK] [LocalGeoAPI] [ReflectionAPI]

def flank (b : Bool) : ℝ := if b then 1 else -1

omit [Request] [Design] [Scene] [Stage] [Sparse] [StageOK]
  [LocalGeoAPI] [ReflectionAPI] [RawKit] [RawBasic] in
lemma flank_face (p : ESU) : flank (face p) = sideSign p := by simp [flank,face,sideSign]

lemma tri_stock [Pencil.API] [PairingAPI] [CovarianceAPI] (k : ℕ) (a i j) :
    Blend k (fun p => triCoeff p a i j) := by
  have sm (p : Hy ESU) : ‖(pump p).a‖ ≺ 1 := by
    have e : Ev (‖(pump p).a‖ ≤ ‖pump p‖) := .of_forall (le_max_left ..)
    aprice [pump_small p,e]
  obtain ⟨s,h⟩ := uniform (pump_stock k) sm
  refine ⟨fun b p => flank b * triCell p.2 (mast pump b p) a i j,fun b => ?_,?_⟩
  · have m := ((key_stock k).prod (s b)).smooth Pencil.API.triCell_smooth
      (fun p => by
        simp only [Prod.norm_def]
        aprice [Hour.bounded_near (h b p),globe_size insignia_cm.continuous p.2])
    exact (Stock.const _).mul (((m.apply a).apply i).apply j)
  · filter_upwards [StageOK.background] with _ bg p
    rw [flank_face,mast_face bg.per,RawBasic.triCoeff_eq]

omit [RawKit] [RawBasic] [LocalGeoAPI] in
lemma copy_bound (b : Bool) (p : Hy ESU) :
    ‖copy pump b p‖ ≲ 1 := by
  cases b
  · let q : Hy S3 := p.2
    let x : Hy Phase := pump (Reflection.wall.map p)
    change ‖viaPhase .wall q x‖ ≲ 1
    have hx : ‖x‖ ≲ 1 := by unfold x; aprice [pump_small (Reflection.wall.map p)]
    have ht := ReflectionAPI.viaPhase_unit .wall
    exact turn_bound ht.toTurns q hx
  · change ‖pump p‖ ≲ 1
    aprice [pump_small p]

lemma base_stock (k : ℕ) : Blend k baseMatrix := by
  refine ⟨fun b p => baseCell (flank b • copy pump b p) p,fun b => ?_,?_⟩
  · have s := (Stock.const (flank b)).smul (copy_stock (pump_stock k) b)
    exact ((key_stock k).prod s).smooth RawBasic.baseCell_smooth (fun p => by
      simp only [Prod.norm_def,norm_smul]
      aprice [globe_size insignia_cm.continuous p.2,copy_bound b p])
  · exact .of_forall (fun p => by dsimp only; rw [baseMatrix,double_eq,flank_face])

end

/-!
# Differentiating the equation: physical calculus

We use a two-order high-jet tracking rule
to extract the subleading term as well as the leading term.
A convenient encoding is a tangent-valued polynomial calculus.
-/

@[expose] public section

/-! ## Tangent rule

Fix a line and a point `t` on it. Costs:
* coarse budget 1 up to D−8;
* coarse budget `r` (at least 1) up to D;
* for D+1 and D+2 associate a "tangent" h along the line,
  giving an approximation, again at cost `r`.
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma lowerCd {f : ℝ → E} (hf : ContDiff ℝ ∞ f) {n : ℕ} {t : ℝ} :
    ContDiffAt ℝ n f t := hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma iter_smooth {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

lemma iter_der {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((iter_smooth hf n).differentiable (by simp) t).hasDerivAt

lemma iter_map {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (L.hasFDerivAt.comp_hasDerivAt _ (iter_der hf n t)).deriv

section
variable [Request] [Design] [Scene]

def preamble (t : ℝ) (f h : ℝ → E) := iteratedDeriv (D+1) f t - h t

def finale (t : ℝ) (f h : ℝ → E) :=
  iteratedDeriv (D+2) f t - ((D : ℝ)+2) • deriv h t

structure Track (t r : Hy ℝ) (f h : Hy (ℝ → E)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  diff : Ev (DifferentiableAt ℝ h t)
  low (n : ℕ) (hn : n ≤ D-8) : ‖iteratedDeriv n f t‖ ≲[coarse] 1
  mid (n : ℕ) (hn : n ≤ D) : ‖iteratedDeriv n f t‖ ≲[coarse] r
  pre : ‖preamble t f h‖ ≲[coarse] r
  fin : ‖finale t f h‖ ≲[coarse] r

namespace Track

variable {t r : Hy ℝ}

section
variable {f g h k : Hy (ℝ → E)} (F₁ : Track t r f h)
include F₁

lemma val : ‖f t‖ ≲[coarse] 1 := by simpa using F₁.low 0 (Nat.zero_le _)

lemma dx : ‖deriv f t‖ ≲[coarse] 1 := by
  simpa using F₁.low 1 (depth.trans' (by decide))

lemma add (F₂ : Track t r g k) : Track t r (fun s => f s + g s) (fun s => h s + k s) := by
  change Track t r (f+g) (h+k)
  have z (n : ℕ) : Ev (iteratedDeriv n (f+g) t = iteratedDeriv n f t + iteratedDeriv n g t) :=
    (F₁.smooth.and F₂.smooth).mono fun p => iteratedDeriv_add (lowerCd p.1) (lowerCd p.2)
  refine ⟨(F₁.smooth.and F₂.smooth).mono fun p => p.1.add p.2,
    (F₁.diff.and F₂.diff).mono fun p => p.1.add p.2,
    fun n hn => by hprice [Hour.sz (z n),F₁.low n hn,F₂.low n hn],
    fun n hn => by hprice [Hour.sz (z n),F₁.mid n hn,F₂.mid n hn],?_,?_⟩
  · have e : Ev (preamble t (f+g) (h+k) = preamble t f h + preamble t g k) :=
      (z (D+1)).mono fun w => by rw [preamble,preamble,preamble,w,Pi.add_apply]; abel
    hprice [Hour.sz e,F₁.pre,F₂.pre]
  · have e : Ev (finale t (f+g) (h+k) = finale t f h + finale t g k) := by
      filter_upwards [z (D+2),F₁.diff,F₂.diff] with i w p q
      rw [finale,finale,finale,w,deriv_add p q,smul_add]
      abel
    hprice [Hour.sz e,F₁.fin,F₂.fin]
end

lemma flat (rr : 1 ≲[coarse] r) {f : Hy (ℝ → E)} (hf : Ev (ContDiff ℝ ∞ f))
    (b : ∀ n ≤ D+2, ‖iteratedDeriv n f t‖ ≲[coarse] 1) :
    Track t r f (fun _ => 0) where
  smooth := hf
  diff := .of_forall (differentiableAt_const _)
  low n h := b n (by omega)
  mid n h := (b n (by omega)).trans rr
  pre := by simpa only [preamble,sub_zero] using (b (D+1) (by omega)).trans rr
  fin := by simpa [finale] using (b _ le_rfl).trans rr

lemma zero : Track t r (fun _ => (0:E)) (fun _ => 0) where
  smooth := .of_forall contDiff_const
  diff := .of_forall (differentiableAt_const _)
  low n _ := by simp; aprice []
  mid n _ := by simp; aprice []
  pre := by simp [preamble]; aprice []
  fin := by simp [finale]; aprice []

lemma sum {I : Type} [Fintype I] {f h : Hy (ℝ → I → E)}
    (a : ∀ i, Track t r (fun s => f s i) (fun s => h s i)) :
    Track t r (fun s => ∑ i, f s i) (fun s => ∑ i, h s i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using zero (t := t) (r := r) (E := E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (a i).add ih

lemma map {f h : Hy (ℝ → E)} (hf : Track t r f h) (L : E →L[ℝ] F) :
    Track t r (fun s => L (f s)) (fun s => L (h s)) := by
  have z (n : ℕ) : Ev (iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t)) :=
    hf.smooth.mono fun p => iter_map p L _ _
  refine ⟨hf.smooth.mono fun p => L.contDiff.comp p,
    hf.diff.mono fun p => L.differentiableAt.comp _ p,
    fun n hn => by hprice [Hour.sz (z n),hf.low n hn],
    fun n hn => by hprice [Hour.sz (z n),hf.mid n hn],?_,?_⟩
  · have e : Ev (preamble t (fun s => L (f s)) (fun s => L (h s)) = L (preamble t f h)) :=
      (z (D+1)).mono fun p => by rw [preamble,preamble,p,map_sub]
    hprice [Hour.sz e,hf.pre]
  · have e : Ev (finale t (fun s => L (f s)) (fun s => L (h s)) = L (finale t f h)) := by
      filter_upwards [z (D+2),hf.diff] with i w p
      have v : deriv (fun s => L (h s)) t = L (deriv h t) :=
        (L.hasFDerivAt.comp_hasDerivAt _ p.hasDerivAt).deriv
      rw [finale,finale,w,map_sub,map_smul,v]
    hprice [Hour.sz e,hf.fin]

lemma apply {I : Type} [Fintype I] {f h : Hy (ℝ → I → E)}
    (hf : Track t r f h) (i : I) :
    Track t r (fun s => f s i) (fun s => h s i) :=
  hf.map (ContinuousLinearMap.proj i)

lemma pi {I : Type} [Fintype I] {f h : Hy (ℝ → I → E)}
    (hf : ∀ i, Track t r (fun s => f s i) (fun s => h s i)) :
    Track t r f h := by
  classical
  have u (g : I → E) : ∑ i, (Pi.single i (g i) : I → E) = g := by
    funext j; simp [Pi.single_apply]
  simpa [u] using sum (fun i => (hf i).map (ContinuousLinearMap.single ℝ (fun _ => E) i))

section
omit [Request] [Design] [Scene]

def term (n : ℕ) (f g : ℝ → ℂ) (x : ℝ) (i : ℕ) :=
  n.choose i * iteratedDeriv i f x * iteratedDeriv (n-i) g x

lemma expand {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (f*g) x = ∑ i ∈ Finset.range (n+1), term n f g x i :=
  iteratedDeriv_mul (lowerCd hf) (lowerCd hg)

lemma once {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n+1) (f*g) x = (∑ i ∈ Finset.range n, term (n+1) f g x (i+1)) +
      f x * iteratedDeriv (n+1) g x + iteratedDeriv (n+1) f x * g x := by
  rw [expand hf hg,Finset.sum_range_succ,Finset.sum_range_succ']
  simp [term]

lemma twice {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (hn : 1 ≤ n)
    (x : ℝ) :
    iteratedDeriv (n+2) (f*g) x = (∑ i ∈ Finset.range (n-1), term (n+2) f g x (i+2)) +
      (n+2 : ℂ) * deriv f x * iteratedDeriv (n+1) g x +
      (n+2 : ℂ) * iteratedDeriv (n+1) f x * deriv g x +
      f x * iteratedDeriv (n+2) g x + iteratedDeriv (n+2) f x * g x := by
  rcases n with _ | n
  · omega
  rw [once hf hg,Finset.sum_range_succ,Finset.sum_range_succ' _ n]
  simp [term]
  rw [add_right_comm (n : ℂ) 2 1]
end

omit [NormedSpace ℝ E] in
lemma cost_sum {I : Type} {a : Hy (I → E)} {s : Finset I} {c : Hy ℝ}
    (h : ∀ i ∈ s, ‖a i‖ ≲[coarse] c) : ‖∑ i ∈ s, a i‖ ≲[coarse] c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; aprice []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    hprice [ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)),h i (Finset.mem_insert_self ..)]

section
variable {f g h k : Hy (ℝ → ℂ)} (F₁ : Track t r f h) (F₂ : Track t r g k)
include F₁ F₂

lemma mid_term {n : ℕ} (hn : n ≤ D+2) (i : ℕ) (hi : i ≤ D) (hj : n-i ≤ D) :
    ‖term n f g t i‖ ≲[coarse] r := by
  unfold term
  by_cases s : i ≤ D-8
  · hprice [F₁.low i s,F₂.mid _ hj]
  have z : n-i ≤ D-8 := by have := depth; omega
  hprice [F₁.mid i hi,F₂.low _ z]

lemma it_cost {n : ℕ} {c : Hy ℝ} (z : ∀ i ≤ n, ‖term n f g t i‖ ≲[coarse] c) :
    ‖iteratedDeriv n (f*g) t‖ ≲[coarse] c := by
  have v : Ev (iteratedDeriv n (f*g) t = ∑ i ∈ Finset.range (n+1), term n f g t i) :=
    (F₁.smooth.and F₂.smooth).mono fun p => expand p.1 p.2 _ _
  have w := cost_sum (s := Finset.range (n+1))
    (fun i hi => z i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  aprice [w,Hour.sz v]

lemma pre_mul : ‖preamble t (f*g) (h*g+f*k)‖ ≲[coarse] r := by
  let a : Hy ℂ := ∑ i ∈ Finset.range D, term (D+1) f g t (i+1)
  have w : ‖a‖ ≲[coarse] r :=
    cost_sum fun i hi => mid_term F₁ F₂ (by omega) _ (Finset.mem_range.mp hi) (by omega)
  have e : Ev (preamble t (f*g) (h*g+f*k) =
      a + f t * preamble t g k + preamble t f h * g t) := by
    filter_upwards [F₁.smooth,F₂.smooth] with i p q
    rw [preamble,preamble,preamble,once p q,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,
      sub_mul,mul_sub]
    unfold a; abel
  hprice [Hour.sz e,w,F₁.val,F₂.val,F₁.pre,F₂.pre]

lemma fin_mul : ‖finale t (f*g) (h*g+f*k)‖ ≲[coarse] r := by
  let a : Hy ℂ := ∑ i ∈ Finset.range (D-1), term (D+2) f g t (i+2)
  have w : ‖a‖ ≲[coarse] r := by
    refine cost_sum fun i hi => mid_term F₁ F₂ le_rfl _ ?_ (by omega)
    rw [Finset.mem_range] at hi; omega
  have e : Ev (finale t (f*g) (h*g+f*k) =
      a + ((D : ℂ)+2) * deriv f t * preamble t g k +
      ((D : ℂ)+2) * preamble t f h * deriv g t +
      f t * finale t g k + finale t f h * g t) := by
    filter_upwards [F₁.smooth,F₂.smooth,F₁.diff,F₂.diff] with i p q x y
    have b := p.differentiable (by simp) t
    have c := q.differentiable (by simp) t
    rw [finale,finale,finale,twice p q D (by have := depth; omega),
      deriv_add (x.mul c) (b.mul y),deriv_mul x c,deriv_mul b y]
    simp only [preamble,Complex.real_smul,a,Complex.ofReal_add,Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  hprice [Hour.sz e,w,F₁.val,F₂.val,F₁.dx,F₂.dx,F₁.pre,F₂.pre,F₁.fin,F₂.fin]

lemma mul : Track t r (fun s => f s * g s) (fun s => h s * g s + f s * k s) where
  smooth := (F₁.smooth.and F₂.smooth).mono fun p => p.1.mul p.2
  diff := by
    filter_upwards [F₁.smooth,F₂.smooth,F₁.diff,F₂.diff] with i p q x y
    exact (x.mul (q.differentiable (by simp) _)).add ((p.differentiable (by simp) _).mul y)
  low n hn := by
    refine it_cost F₁ F₂ fun i hi => ?_
    unfold term
    hprice [F₁.low i (hi.trans hn),F₂.low (n-i) (by omega)]
  mid n hn := it_cost F₁ F₂ fun i hi =>
    mid_term F₁ F₂ (by omega) _ (hi.trans hn) (by omega)
  pre := pre_mul F₁ F₂
  fin := fin_mul F₁ F₂

end

variable {f h : Hy (ℝ → ℂ)}

lemma div (u : Track t r f h) (c : ℂ) :
    Track t r (fun s => f s / c) (fun s => h s / c) :=
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => z/c
      map_add' := fun _ _ => add_div ..
      map_smul' := fun _ _ => smul_div_assoc .. }
  u.map L.toContinuousLinearMap

end Track

end

/-! ## Line jets on the cylinder and their Fourier coefficients -/

variable {I J : Type} [Fintype I] [Fintype J]
open MeasureTheory

def row (f : ESU → E) (q : S3) (s : ℝ) := f (s,q)

def td (n : ℕ) (f : ESU → E) (p : ESU) := iteratedDeriv n (row f p.2) p.1

lemma td_zero (f : ESU → E) : td 0 f = f := by
  ext; simp [td,row]

section
variable [Period]

structure Thread (f : ESU → E) : Prop where
  smooth (q : S3) : ContDiff ℝ ∞ (row f q)
  per (n : ℕ) : Per (td n f)
  mem (n : ℕ) {p : ENNReal} : MemLp (td n f) p cylVol

lemma td_halves {a : Bool → ESU → E} (h : Halves a) (n : ℕ) :
    td n (faceJet a 0) = faceJet a n := by
  induction n with
  | zero => exact td_zero _
  | succ n ih =>
    funext p
    rw [td,iteratedDeriv_succ]
    change deriv (row (td n _) p.2) p.1 = _
    rw [ih]
    exact (h.deriv ..).deriv

lemma thread_halves [BaseAPI] {a : Bool → ESU → E} (h : Halves a) :
    Thread (faceJet a 0) where
  smooth q := by
    refine contDiff_of_differentiable_iteratedDeriv fun n _ t => ?_
    change DifferentiableAt ℝ (row (td n _) q) t
    rw [td_halves h]
    exact (h.deriv ..).differentiableAt
  per n := by rw [td_halves h]; exact h.jetPer _
  mem n := by rw [td_halves h]; exact h.memLp _

namespace Thread
variable {f : ESU → E} {x : ESU → Arr I} {A : ESU → Matrix I J ℂ}

lemma basic (hf : Thread f) : Per f := td_zero f ▸ hf.per 0

lemma lp (hf : Thread f) {p : ENNReal} : MemLp f p cylVol := td_zero f ▸ hf.mem 0

lemma next (hf : Thread f) (n : ℕ) (q : S3) (t : ℝ) :
    HasDerivAt (row (td n f) q) (td (n+1) f (t,q)) t :=
  iter_der (hf.smooth q) n t

lemma first (hf : Thread f) (q : S3) (t : ℝ) :
    HasDerivAt (row f q) (td 1 f (t,q)) t := by
  simpa only [td_zero] using hf.next 0 q t

lemma rep (hx : Thread x) : CRep (coeff x) x :=
  ⟨hx.basic,hx.lp,rfl⟩

lemma int (hf : Thread f) (n : ℕ) : Integrable (td n f) cylVol :=
  (hf.mem n).integrable le_top

variable [BaseAPI]

lemma time (hx : Thread x) (n : ℕ) : CRep (timeOp n (coeff x)) (td n x) := by
  refine ⟨hx.per _, hx.mem _, ?_⟩
  induction n with
  | zero => rw [td_zero,timeOp_zero_ap]
  | succ n ih =>
    rw [timeOp_succ_ap,← ih]
    exact (frameOp_zero_coeff (hx.per _) (hx.int _) (hx.int _)
      (.of_forall (hx.next _))).symm

lemma comm (h : Thread A) : frameOp 0 ⊚ matrixOp A - matrixOp A ⊚ frameOp 0 =
    matrixOp (td 1 A) :=
  comm_frameOp_zero_matrixOp h.basic (h.lp.integrable le_top) (h.int _) (.of_forall h.first)

end Thread
end

section
variable [Request] [Design] [Scene]

namespace Blend

variable {k : ℕ} {f : Hy (ESU → E)}

lemma halves {a : Hy (Bool → ESU → E)} (h : ∀ b, Stock k (a b)) : Ev (Halves a) := by
  have s : Ev (∀ b, Cm ESU ∞ (a b)) := eventually_all.mpr fun b => (h b).cm
  have p : Ev (∀ b, Per (a b)) := eventually_all.mpr fun b => (h b).per
  exact (p.and s).mono fun u => ⟨u.1,u.2⟩

lemma thread [BaseAPI] (hf : Blend k f) : Ev (Thread f) := by
  obtain ⟨a,w,e⟩ := hf
  filter_upwards [halves w,e] with i h e
  rw [funext e]
  exact thread_halves h

lemma jet [LocalGeoAPI] (hf : Blend k f) (n : ℕ) (hn : n ≤ k) (p : Hy ESU) :
    ‖td n f p‖ ≲[coarse] 1 := by
  obtain ⟨a,w,e⟩ := hf
  obtain ⟨b,hb⟩ := one_value (face p)
  have z : Ev (td n f p = Ederivs (List.replicate n 0) (a b) p) := by
    filter_upwards [halves w,e,hb] with i h e hb
    rw [show f = faceJet a 0 from funext e,td_halves h,faceJet,hb]
  aprice [Hour.sz z,(w b).bound (List.replicate n 0) (by simpa) p]

variable {A : Hy (ESU → Matrix I J ℂ)} [LocalGeoAPI] [BaseAPI]

lemma flat {r : Hy ℝ} (hf : Blend (D+2) f) (rr : 1 ≲[coarse] r) (p : Hy ESU) :
    Track p.1 r (row f p.2) (fun _ => 0) :=
  .flat rr (hf.thread.mono fun u => u.smooth _) (fun n hn => hf.jet n hn p)

lemma flight_td [RoughAPI] (ha : Blend k A) (hk : 100 ≤ k) (n : ℕ) (hn : n ≤ 94) :
    Flight 0 0 (matrixOp (td n A)) := by
  obtain ⟨a,w,e⟩ := ha
  have z := LowCoeff.flight (fun b => (w b).low hk) n hn
  refine z.congr ?_
  filter_upwards [halves w,e] with i h e
  rw [show A = faceJet a 0 from funext e,td_halves h]

lemma flight [RoughAPI] (ha : Blend k A) (hk : 100 ≤ k) : Flight 0 0 (matrixOp A) := by
  simpa only [td_zero] using ha.flight_td hk 0 (by decide)
end Blend

lemma nimble_thread [BaseAPI] {x : Hy (ESU → Arr I)} (hx : Ev (Thread x)) :
    Nimble (coeff x) :=
  nimble_time fun n => hx.mono fun u => (u.time n).fits

/-! ## An L² cost majorant -/

structure Tame (g : Hy (ESU → ℝ)) : Prop where
  mem : Ev (MemLp g 2 cylVol)
  cost : lpNorm g 2 cylVol ≲[coarse] 1

lemma Tame.add {f g : Hy (ESU → ℝ)} (hf : Tame f) (hg : Tame g) :
    Tame (fun p => f p + g p) where
  mem := (hf.mem.and hg.mem).mono fun u => u.1.add u.2
  cost := by
    have v : Ev (lpNorm (f+g) 2 cylVol ≤ lpNorm f 2 cylVol + lpNorm g 2 cylVol) :=
      hf.mem.mono fun u => lpNorm_add_le u (by norm_num)
    change lpNorm (f+g) 2 cylVol ≲[_] 1
    aprice [v,hf.cost,hg.cost,Ev.of_forall (lpNorm_nonneg (f := f+g) (p := 2) (μ := cylVol))]

open scoped Years.TimePrice in
lemma volume_bound [Sparse] : cylVol.real Set.univ ≲[coarse] 1 := by
  have v : Ev (cylVol.real Set.univ = Yperiod * area3.real Set.univ) := by
    refine .of_forall ?_
    intro
    rw [cylVol_eq,Measure.real,Measure.restrict_apply_univ,volESU,Measure.prod_prod,
      ENNReal.toReal_mul,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal Period.len_pos.le]
    rfl
  have k : Yperiod ≲[faint] 1 := by price [Yperiod_bounds,Hour.faint_M]
  have m : Yperiod ≲[coarse] 1 := k.mono (Budget.subpow_le_poly ..)
  aprice [m,v]

lemma Tame.one [Sparse] : Tame (fun _ => 1) where
  mem := .of_forall (memLp_const _)
  cost := by
    simp only [lpNorm_const' (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num),
      ENNReal.toReal_ofNat]
    aprice [volume_bound,Ev.of_forall (measureReal_nonneg (μ := cylVol) (s := Set.univ))]

lemma tier_cost [BaseAPI] {x : Hy (CField I)} {f : Hy (ESU → Arr I)} (h : Ev (CRep x f))
    (hx : Tier 0 x) : Tame (fun p => ‖f p‖) where
  mem := h.mono fun u => u.memLp.norm
  cost := by
    have a : Ev (lpNorm (fun p => ‖f p‖) 2 cylVol ≤ wnorm 1 x) := by
      filter_upwards [h] with i u
      rw [lpNorm_norm u.memLp.aestronglyMeasurable,← u.coeff_eq]
      exact lpNorm_le_wnorm_coeff u.memLp
    have b : Ev (0 ≤ lpNorm (fun p => ‖f p‖) 2 cylVol) := .of_forall lpNorm_nonneg
    aprice [a,b,(tier0.mp hx).norm]

lemma tier_of_cost [BaseAPI] {x : Hy (CField I)} {f : Hy (ESU → Arr I)} (h : Ev (CRep x f))
    {g : Hy (ESU → ℝ)} (hg : Tame g)
    (b : ∀ p : Hy ESU, ‖f p‖ ≲[coarse] g p) : Tier 0 x := by
  obtain ⟨C,ok,pos,u⟩ := coarse.uniform (fun _ => True) (fun p => ‖f p‖) g (fun p _ => b p)
  have a : Ev (lpNorm f 2 cylVol ≤ ‖C‖ * lpNorm g 2 cylVol) := by
    filter_upwards [hg.mem,u] with i m u
    have s : lpNorm f 2 cylVol ≤ lpNorm (C • fun p => ‖g p‖) 2 cylVol :=
      lpNorm_mono_real (m.norm.const_smul C) fun p => (le_abs_self _).trans (u p trivial)
    rwa [lpNorm_const_smul,lpNorm_norm m.aestronglyMeasurable] at s
  apply tier0.mpr
  have z : Ev (wnorm 1 x ≤ √(Fintype.card I) * lpNorm f 2 cylVol) := by
    filter_upwards [h] with i v
    rw [← v.coeff_eq]
    exact wnorm_coeff_le v.memLp
  have nn : Ev (0 ≤ lpNorm f 2 cylVol) := .of_forall lpNorm_nonneg
  have nw : Ev (0 ≤ wnorm 1 x) := .of_forall (wnorm_nonneg ..)
  exact RBall.iff.mpr ⟨h.mono fun v => v.fits,by aprice [z,a,ok,hg.cost,nn,nw]⟩

def major (x : ESU → E) (p : ESU) : ℝ :=
  1 + ∑ n ∈ Finset.range (D+1), ‖td n x p‖

lemma major_one (x : Hy (ESU → E)) (p : Hy ESU) :
    1 ≲[coarse] major x p := by
  have e : Ev (1 ≤ major x p) := .of_forall (le_add_of_nonneg_right (by positivity))
  aprice [e]

lemma major_td (x : Hy (ESU → E)) (p : Hy ESU) (n : ℕ) (hn : n ≤ D) :
    ‖td n x p‖ ≲[coarse] major x p := by
  have e : Ev (‖td n x p‖ ≤ major x p) := .of_forall
    (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun n => ‖td n x p‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))
  aprice [e]

lemma major_tame [Sparse] [BaseAPI] {x : Hy (ESU → Arr I)} (h : Ev (Thread x))
    (hx : Tier D (coeff x)) : Tame (major x) := by
  suffices ∀ n ≤ D+1, Tame (fun p => 1 + ∑ j ∈ Finset.range n, ‖td j x p‖)
    from this _ le_rfl
  intro n hn
  induction n with
  | zero => simpa using Tame.one
  | succ n ih =>
    have b : (0 : ℝ) + n ≤ D := by simpa using (Nat.succ_le_succ_iff.mp hn)
    simp only [Finset.sum_range_succ,← add_assoc]
    exact (ih (by omega)).add (tier_cost (h.mono fun u => u.time n)
      (Tier.ap (Cost.time n 0) (hx.mono b)))

/-! ## Exact tangent for the input; readout -/

def shadow (x : ESU → E) (p : ESU) (s : ℝ) : E :=
  td (D+1) x p + (s-p.1) • (((D:ℝ)+2)⁻¹ • td (D+2) x p)

omit [Scene] in
lemma shadow_at (x : ESU → E) (p : ESU) : shadow x p p.1 = td (D+1) x p := by
  simp [shadow]

omit [Scene] in
lemma shadow_der (x : ESU → E) (p : ESU) :
    HasDerivAt (shadow x p) (((D:ℝ)+2)⁻¹ • td (D+2) x p) p.1 := by
  simpa only [one_smul] using! (((hasDerivAt_id' p.1).sub_const p.1).smul_const
    (((D:ℝ)+2)⁻¹ • td (D+2) x p)).const_add (td (D+1) x p)

lemma shadow_track [BaseAPI] [LocalGeoAPI] {x : Hy (ESU → E)}
    (hx : Blend (D-8) x) (p : Hy ESU) :
    Track p.1 (major x p) (row x p.2) (shadow x p) where
  smooth := hx.thread.mono fun u => u.smooth _
  diff := .of_forall (shadow_der x p).differentiableAt
  low n hn := hx.jet n hn p
  mid := major_td x p
  pre := by simp only [preamble,shadow_at,td,sub_self,norm_zero]; aprice []
  fin := by
    simp only [finale,(shadow_der _ _).deriv,
      smul_inv_smul₀ (by positivity : (D : ℝ)+2 ≠ 0),td,sub_self,norm_zero]
    aprice []

end

lemma apply_der {A : ℝ → Matrix I J ℂ} {v : ℝ → Arr J} {t a b}
    (ha : HasDerivAt A a t) (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => A s *ᵥ v s) (A t *ᵥ b + a *ᵥ v t) t :=
  ContinuousLinearMap.hasDerivAt_of_bilinear (B := Reed.b_vec.toContinuousLinearMap)
    (fun _ => ha) (fun _ => hv)

variable [Request] [Design]

section

variable [Period]
variable (g : ESU → Arr I) (A : ESU → Matrix I J ℂ) (x : ESU → Arr J)

/-- Physical high differentiated error and its derivative. -/
def flaw (p : ESU) :=
  td (D+1) g p - A p *ᵥ td (D+1) x p -
    ((D : ℂ)+1) • (td 1 A p *ᵥ td D x p)

def flaw' (p : ESU) :=
  td (D+2) g p - A p *ᵥ td (D+2) x p -
    ((D : ℂ)+2) • (td 1 A p *ᵥ td (D+1) x p) -
    ((D : ℂ)+1) • (td 2 A p *ᵥ td D x p)

def castShadow (p : ESU) (s : ℝ) :=
  row A p.2 s *ᵥ shadow x p s

omit [Period] in
lemma pre_eq (p : ESU) :
    flaw g A x p =
      preamble p.1 (row g p.2) (castShadow A x p) -
      ((D : ℂ)+1) • (td 1 A p *ᵥ td D x p) := by
  rw [flaw,preamble,castShadow,shadow_at]; rfl

variable {A}

lemma fin_eq (ha : Thread A) (p : ESU) :
    flaw' g A x p =
      finale p.1 (row g p.2) (castShadow A x p) -
      ((D : ℂ)+1) • (td 2 A p *ᵥ td D x p) := by
  have u := (apply_der (ha.first p.2 p.1) (shadow_der x p)).deriv
  rw [shadow_at,mulVec_smul] at u
  unfold castShadow
  rw [flaw',finale,u,smul_add,
    smul_inv_smul₀ (by positivity : (D : ℝ)+2 ≠ 0),sub_add_eq_sub_sub,
    ← Complex.coe_smul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_ofNat]
  rfl

variable {g x}

lemma flaw_der (hg : Thread g) (ha : Thread A) (hx : Thread x) (q : S3) (t : ℝ) :
    HasDerivAt (row (flaw g A x) q) (flaw' g A x (t,q)) t := by
  have h := ((hg.next (D+1) q t).sub (apply_der (ha.first q t) (hx.next (D+1) q t))).sub
    ((apply_der (ha.next 1 q t) (hx.next D q t)).const_smul ((D : ℂ)+1))
  rw [smul_add,sub_add_eq_sub_sub,sub_add_eq_sub_sub] at h
  rw [flaw',show (D : ℂ)+2 = 1+(D+1) by ring, add_smul,one_smul,sub_add_eq_sub_sub]
  exact h

variable [BaseAPI]

/-- Fourier high differentiated error. -/
def bumpError (g : ESU → Arr I) (A : ESU → Matrix I J ℂ) (x : ESU → Arr J) :=
  timeOp (D+1) (coeff g) - matrixOp A (timeOp (D+1) (coeff x)) -
    ((D : ℂ)+1) • matrixOp (td 1 A) (timeOp D (coeff x))

lemma bump_rep (hg : Thread g) (ha : Thread A) (hx : Thread x) :
    CRep (bumpError g A x) (flaw g A x) :=
  ((hg.time (D+1)).sub ((hx.time (D+1)).mat ha.basic ha.lp)).sub
    (((hx.time D).mat (ha.per 1) (ha.mem 1)).smul _)

lemma bump_frame (hg : Thread g) (ha : Thread A) (hx : Thread x) :
    CRep (frameOp 0 (bumpError g A x)) (flaw' g A x) := by
  have f := bump_rep hg ha hx
  have d : CRep _ (flaw' g A x) :=
    (((hg.time (D+2)).sub ((hx.time (D+2)).mat ha.basic ha.lp)).sub
      (((hx.time (D+1)).mat (ha.per 1) (ha.mem 1)).smul _)).sub
      (((hx.time D).mat (ha.per 2) (ha.mem 2)).smul _)
  refine ⟨d.per,d.memLp,?_⟩
  rw [← f.coeff_eq]
  exact (frameOp_zero_coeff f.per (f.memLp.integrable (by norm_num))
    (d.memLp.integrable (by norm_num)) (.of_forall (flaw_der hg ha hx))).symm

end

lemma last_cost [Scene] {Y W : Hy (I → ℂ)} {A : Hy (Matrix I J ℂ)}
    {X : Hy (J → ℂ)} {r : Hy ℝ} {c : ℂ}
    (e : Ev (W = Y - c • (A *ᵥ X))) (hy : ‖Y‖ ≲[coarse] r)
    (ha : ‖A‖ ≲[coarse] 1) (hx : ‖X‖ ≲[coarse] r) : ‖W‖ ≲[coarse] r := by
  have z : ‖A *ᵥ X‖ ≲[coarse] r := by
    change ‖Reed.b_vec.toContinuousLinearMap A X‖ ≲[_] _
    hprice [ha,hx]
  hprice [Hour.sz e,z,hy]

/-- Cost of the error from the tangent rule. -/
theorem bump_tier [Scene] [Sparse] [BaseAPI] [LocalGeoAPI]
    {g : Hy (ESU → Arr I)} {A : Hy (ESU → Matrix I J ℂ)} {x : Hy (ESU → Arr J)}
    (hg : Ev (Thread g)) (ha : Blend (D-8) A) (hx : Ev (Thread x))
    (h : Tier D (coeff x))
    (u : ∀ p : Hy ESU, Track p.1 (major x p) (row g p.2) (castShadow A x p)) :
    Tier 1 (bumpError g A x) := by
  have cost := major_tame hx h
  rw [← zero_add (1:ℝ)]
  refine Tier.step (tier_of_cost (f := flaw g A x) ?_ cost ?_)
    (tier_of_cost (f := flaw' g A x) ?_ cost ?_)
  · exact (hg.and (ha.thread.and hx)).mono fun v => bump_rep v.1 v.2.1 v.2.2
  · intro p
    exact last_cost (.of_forall (pre_eq ..)) (u p).pre
      (ha.jet 1 (depth.trans' (by decide)) p) (major_td x p D le_rfl)
  · exact (hg.and (ha.thread.and hx)).mono fun v => bump_frame v.1 v.2.1 v.2.2
  · intro p
    have e : Ev (flaw' g A x p = finale p.1 (row g p.2) (castShadow A x p) -
        ((D : ℂ)+1) • (td 2 A p *ᵥ td D x p)) :=
      ha.thread.mono fun t => fin_eq _ _ t _
    exact last_cost e (u p).fin (ha.jet 2 (depth.trans' (by decide)) p)
      (major_td x p D le_rfl)

end

/-! ## Application to the action polynomial -/

@[expose] public section

section
variable {I : Type} [Fintype I]

lemma unit_dot (v : Arr I) (i : I) : unit i ⬝ᵥ v = v i := by
  classical
  simp [dotProduct,unit_apply]

lemma bill {f : Arr I → ℂ} (hf : Laws f) (v : Arr I) :
    (∑ i, v i * f (unit i)) = f v := by
  classical
  have e : ∑ i, v i • unit i = v := funext fun i => by simp [unit_apply,Finset.sum_apply]
  simpa only [hf.map_sum,hf.map_smul,smul_eq_mul] using congrArg f e

variable [Request] [Design] [Scene] {t r : Hy ℝ}

lemma Track.like {a b c d : Hy (ℝ → ℂ)} (h : Track t r a b)
    (h₁ : ∀ [UIdx] (s : ℝ), a s = c s) (h₂ : ∀ [UIdx] (s : ℝ), b s = d s) :
    Track t r c d := by
  have f : @a = @c := by funext _ _; apply h₁
  have g : @b = @d := by funext _ _; apply h₂
  rwa [← f,← g]

/-- Fill one more slot of a multilinear expression. -/
lemma Track.pay {x y : Hy (ℝ → Arr I)} (hx : Track t r x y)
    (f g : Hy (ℝ → Arr I → ℂ))
    (hf : ∀ [UIdx] (s : ℝ), Laws (f s)) (hg : ∀ [UIdx] (s : ℝ), Laws (g s))
    (h : ∀ i, Track t r (fun s => f s (unit i)) (fun s => g s (unit i))) :
    Track t r (fun s => f s (x s)) (fun s => f s (y s) + g s (x s)) := by
  refine (Track.sum fun i => (hx.apply i).mul (h i)).like (fun s => bill (hf s) _) ?_
  intro i s
  rw [Finset.sum_add_distrib, bill (hf s), bill (hg s)]

lemma Track.opening {x y : Hy (ℝ → Arr I)} (hx : Track t r x y)
    (f : Hy (ℝ → Arr I → ℂ))
    (hf : ∀ [UIdx] (s : ℝ), Laws (f s))
    (h : ∀ i, Track t r (fun s => f s (unit i)) (fun _ => 0)) :
    Track t r (fun s => f s (x s)) (fun s => f s (y s)) := by
  refine (Track.sum fun i => (hx.apply i).mul (h i)).like (fun s => bill (hf s) _) ?_
  intro i s
  simp only [mul_zero,add_zero]
  exact bill (hf s) _

end

variable [RawKit]

section
variable [StagePt]

def cube (p : ESU) := triShuffle (triAt p)
def fourth (p : ESU) := quartShuffle (quartAt p)

lemma cube_law {p : ESU} : Laws₃ (cube p) := linear_triAt.shuffle

omit [StagePt] in
lemma fourth_law {p : ESU} : Laws₄ (fourth p) := linear_quartAt.shuffle

variable (X : ESU → Arr Ix.Phase)

/-- Hessian multiplication coefficient. -/
def stiff (p : ESU) := baseMatrix p + powMatrix p (X p)

/-- Gradient multiplication coefficient. -/
def press (p : ESU) := baseMatrix p + (1/6 : ℂ) • powMatrix p (X p)
  + (2/3 : ℂ) • powMatrix p ((1/2:ℂ) • X p)

/-- Gradient perturbation at point. -/
def push (p : ESU) := press X p *ᵥ X p

lemma pow_row (p : ESU) (x y : Arr Ix.Phase) (i : Ix.Phase) :
    (powMatrix p x *ᵥ y) i =
      cube p (unit i) y x + fourth p (unit i) y x x / 2 := by
  rw [← unit_dot (powMatrix p x *ᵥ y) i,powMatrix_dot]
  rfl

lemma stiff_row (p : ESU) (y : Arr Ix.Phase) (i : Ix.Phase) :
    (stiff X p *ᵥ y) i =
      (baseMatrix p *ᵥ y) i + cube p (unit i) y (X p) +
        fourth p (unit i) y (X p) (X p) / 2 := by
  rw [stiff,add_mulVec,Pi.add_apply,pow_row,add_assoc]

lemma push_row (p : ESU) (i : Ix.Phase) :
    push X p i =
      (baseMatrix p *ᵥ X p) i + cube p (unit i) (X p) (X p) / 2 +
        fourth p (unit i) (X p) (X p) (X p) / 6 := by
  simp only [push,press,add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,pow_row,
    cube_law.three.map_smul,fourth_law.three.map_smul,fourth_law.four.map_smul,smul_eq_mul]
  ring

variable [RawBasic]

lemma cube_change (p : ESU) (u x y : Arr Ix.Phase) :
    (cube p u y x + cube p u x y) / 2 = cube p u y x := by
  rw [cube,triShuffle_swap12 (triAt_swap p) u x y]
  ring

omit [StagePt] in
lemma fourth_change (p : ESU) (u x y : Arr Ix.Phase) :
    (fourth p u y x x + (fourth p u x y x + fourth p u x x y)) / 6 =
      fourth p u y x x / 2 := by
  rw [fourth, quartShuffle_swap23 (quartAt_swap_left p) (quartAt_swap_right p) u x x y,
      quartShuffle_swap12 (quartAt_swap_left p) (quartAt_swap_right p) u x y x]
  ring

set_option backward.isDefEq.respectTransparency.types false in
lemma stiff_herm (p : ESU) (hx : ∀ i, star (X p i) = X p i) :
    (stiff X p)ᴴ = stiff X p := by
  have c {u v w : Arr Ix.Phase} (hu : ∀ i, star (u i) = u i)
      (hv : ∀ i, star (v i) = v i) (hw : ∀ i, star (w i) = w i) :
      star (triAt p u v w) = triAt p u v w := by
    simp only [triAt,star_sum,star_mul',hu,hv,hw,RawBasic.tri_real]
  have q {u v w z : Arr Ix.Phase} (hu : ∀ i, star (u i) = u i)
      (hv : ∀ i, star (v i) = v i) (hw : ∀ i, star (w i) = w i)
      (hz : ∀ i, star (z i) = z i) :
      star (quartAt p u v w z) = quartAt p u v w z := by
    simp only [quartAt,star_sum,star_mul',hu,hv,hw,hz,RawBasic.quart_real]
  have k (i j : Ix.Phase) : star (unit i j) = unit i j := by
    classical
    simp [unit_apply]
  rw [stiff,conjTranspose_add,baseMatrix,RawBasic.baseCell_adj]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  rw [conjTranspose_apply,powMatrix_swap,powMatrix,of_apply,star_add,star_div₀,star_ofNat]
  simp only [triShuffle,quartShuffle,star_add, c (k i) (k j) hx,c (k j) hx (k i),c hx (k i) (k j),
    q (k i) (k j) hx hx,q (k i) hx (k j) hx,q (k j) hx (k i) hx,q hx hx (k i) (k j)]
end

variable [Request] [Design] [Scene]

section
omit [RawKit]

lemma Blend.vector_scale {I : Type} [Fintype I] {x : Hy (ESU → Arr I)}
    {k : ℕ} (hx : Blend k x) (c : ℂ) : Blend k (c • x) :=
  .pi fun i => (hx.apply i).scale _

lemma Blend.matrix_scale {I J : Type} [Fintype I] [Fintype J]
    {A : Hy (ESU → Matrix I J ℂ)} {k : ℕ}
    (h : Blend k A) (c : ℂ) : Blend k (fun p => c • A p) :=
  entries.mpr fun i j => (entries.mp h i j).scale _
end

variable [Stage]

structure Shelves : Prop where
  base (k : ℕ) : Blend k baseMatrix
  tri (k : ℕ) (a i j) : Blend k (fun p => triCoeff p a i j)
  quart (k : ℕ) (a b i j) : Blend k (fun p => quartCoeff p a b i j)

lemma shelves [Sparse] [StageOK] [RawBasic] [LocalGeoAPI] [ReflectionAPI]
    [PairingAPI] [CovarianceAPI] [Pencil.API] : Shelves :=
  ⟨base_stock,tri_stock,fun k a b i j => (quart_stock k a b i j).blend⟩

variable (shelf : Shelves)
include shelf

section
variable {x y z w : Hy (ESU → Arr Ix.Phase)} {k : ℕ}

lemma tri_blend (hx : Blend k x) (hy : Blend k y) (hz : Blend k z) :
    Blend k (fun p => triAt p (x p) (y p) (z p)) := by
  unfold triAt
  exact .sum fun a => .sum fun i => .sum fun j =>
    (((shelf.tri _ a i j).mul (hx.apply _)).mul (hy.apply _)).mul (hz.apply _)

lemma cube_blend (hx : Blend k x) (hy : Blend k y) (hz : Blend k z) :
    Blend k (fun p => cube p (x p) (y p) (z p)) :=
  ((tri_blend shelf hx hy hz).add (tri_blend shelf hy hz hx)).add (tri_blend shelf hz hx hy)

lemma quart_blend (hx : Blend k x) (hy : Blend k y) (hz : Blend k z) (hw : Blend k w) :
    Blend k (fun p => quartAt p (x p) (y p) (z p) (w p)) := by
  unfold quartAt
  exact .sum fun a => .sum fun b => .sum fun i => .sum fun j =>
    ((((shelf.quart _ a b i j).mul (hx.apply _)).mul (hy.apply _)).mul (hz.apply _)).mul
      (hw.apply _)

lemma fourth_blend (hx : Blend k x) (hy : Blend k y) (hz : Blend k z) (hw : Blend k w) :
    Blend k (fun p => fourth p (x p) (y p) (z p) (w p)) := by
  unfold fourth quartShuffle
  iterate 5 refine .add ?_ ?_
  all_goals apply quart_blend shelf <;> assumption

lemma pow_blend (hx : Blend k x) : Blend k (fun p => powMatrix p (x p)) :=
  Blend.entries.mpr fun _ _ => (cube_blend shelf (.const _) (.const _) hx).add
    ((fourth_blend shelf (.const _) (.const _) hx hx).div _)

lemma stiff_blend (hx : Blend k x) : Blend k (stiff x) :=
  (shelf.base _).add (pow_blend shelf hx)

lemma press_blend (hx : Blend k x) : Blend k (press x) :=
  ((shelf.base _).add ((pow_blend shelf hx).matrix_scale _)).add
    ((pow_blend shelf (hx.vector_scale _)).matrix_scale _)

lemma push_blend (hx : Blend k x) : Blend k (push x) :=
  .pi fun i => .sum fun j => (Blend.entries.mp (press_blend shelf hx) i j).mul (hx.apply j)
end

variable [BaseAPI] [LocalGeoAPI]

section
variable (p : Hy ESU) {r : Hy ℝ} (rr : 1 ≲[coarse] r)
variable {x y : Hy (ℝ → Arr Ix.Phase)} (hx : Track p.1 r x y)
include rr hx

lemma cube_track (u : Arr Ix.Phase) :
    Track p.1 r (fun s => cube (s,p.2) u (x s) (x s))
      (fun s => cube (s,p.2) u (y s) (x s) + cube (s,p.2) u (x s) (y s)) := by
  refine hx.pay _ _ (fun _ => cube_law.two) (fun _ => cube_law.two) (fun i => ?_)
  refine hx.opening _ (fun _ => cube_law.three) (fun j => ?_)
  exact (cube_blend shelf (.const _) (.const _) (.const _)).flat rr p

lemma fourth_track (u : Arr Ix.Phase) :
    Track p.1 r (fun s => fourth (s,p.2) u (x s) (x s) (x s))
      (fun s => fourth (s,p.2) u (y s) (x s) (x s) +
        (fourth (s,p.2) u (x s) (y s) (x s) + fourth (s,p.2) u (x s) (x s) (y s))) := by
  refine hx.pay _ _ (fun _ => fourth_law.two)
    (fun _ => fourth_law.two.add fourth_law.two) (fun i => ?_)
  refine hx.pay _ _ (fun _ => fourth_law.three) (fun _ => fourth_law.three) (fun j => ?_)
  refine hx.opening _ (fun _ => fourth_law.four) (fun k => ?_)
  exact (fourth_blend shelf (.const _) (.const _) (.const _) (.const _)).flat rr p

lemma base_track (i : Ix.Phase) :
    Track p.1 r (fun s => (baseMatrix (s,p.2) *ᵥ x s) i)
      (fun s => (baseMatrix (s,p.2) *ᵥ y s) i) := by
  unfold mulVec dotProduct
  refine Track.sum fun j => ?_
  simpa only [zero_mul,zero_add] using!
    ((Blend.entries.mp (shelf.base _) i j).flat rr p).mul (hx.apply j)
end

variable [RawBasic]

lemma push_track {x : Hy (ESU → Arr Ix.Phase)} (hx : Blend (D-8) x) (p : Hy ESU) :
    Track p.1 (major x p) (row (push x) p.2) (castShadow (stiff x) x p) := by
  have r := major_one x p
  have h := shadow_track hx p
  refine .pi fun i => ?_
  refine (((base_track shelf p r h i).add ((cube_track shelf p r h (unit i)).div 2)).add
    ((fourth_track shelf p r h (unit i)).div 6)).like
    (fun s => (push_row ..).symm) ?_
  intro j s
  rw [cube_change,fourth_change,castShadow,row,row,stiff_row]

theorem push_tier [Sparse] {x : Hy (ESU → Arr Ix.Phase)} (hx : Blend (D-8) x)
    (h : Tier D (coeff x)) :
    Tier 1 (bumpError (push x) (stiff x) x) :=
  bump_tier (push_blend shelf hx).thread (stiff_blend shelf hx) hx.thread h
    (push_track shelf hx)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Desk
