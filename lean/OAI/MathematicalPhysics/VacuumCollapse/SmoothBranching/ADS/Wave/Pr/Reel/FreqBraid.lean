module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqTip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Positive site tapes

We synthesize phase fields from single-site positive frequencies (here
"positive" just requires short, nonzero, no opposite pairs per site).
Reduction of the quadratic source to packet sources will use Parseval
for a general **real** bilinear output on such a phase field.

`Fleet` is a tape of free complex metrics. Show:
* it synthesizes a real, free site field (jets commute by regularity);
* the phase average of the real field's quadratic stress equals the
  ticket integral of the individual complex stresses;
* in a neutral core, zero Weyl for every phase entails zero Weyl for
  each ticket.

Finally `Parade` specializes to pulse metrics. Individual metrics
also vanish in the neutral core (temporal primitive).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Reel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Mist
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory] [LinChangeTheory]
  [WAction.Theory] [FG.Theory] [Ward.KStripTheory]
  [ZoomTheory] [KmanTheory]
  [SiteTheory] [TorusTheory]
  [Request] [Design] [Block] [Loom]

/-! ## Labels, tapes, synthesis -/

open Phase (single render Input haar)

abbrev Label := Site × Word

abbrev labels : Set Label := {s | IntWord s.2}

abbrev track : MeasureZ Label := siteZ.prod readZ

/-- Support with no opposite labels. -/
structure Seal where
  keys : Set Label
  short : ∀ s ∈ keys, Short s.2
  apart : ∀ s ∈ keys, (s.1,-s.2) ∉ keys

variable {A R B S : Type} [Reps A R] [Reps B S] {σ : Seal} {s : Label}

structure Tape [Zero A] (σ : Seal) (b : Label → A) : Prop where
  lifts : LiftsOn b labels
  zero : ∀ s ∈ labels, s ∉ σ.keys → b s = 0

theorem Seal.label (h : s ∈ σ.keys) : s ∈ labels := (σ.short _ h).int

theorem Seal.not_zero (σ : Seal) (i : Site) : (i,0) ∉ σ.keys := by
  intro h
  simpa [h] using σ.apart _ h

theorem track_label : track.set ⊆ labels := fun _ h => int_readZ h.2

theorem Tape.short [Zero A] {b : Label → A} (h : Tape σ b)
    (m : s ∈ labels) (n : b s ≠ 0) : Short s.2 :=
  σ.short _ (by by_contra a; exact n (h.zero _ m a))

theorem Tape.input [Zero A] {b : Label → A} (h : Tape σ b) :
    Input (Function.curry b) where
  lifts := h.lifts
  zero i := h.zero _ IntWord.zero (σ.not_zero i)
  bound i w m n := (h.short (s:=(i,w)) m n).price

abbrev hum (p : Phase × Label) := (single p.2.1 p.2.2).wave p.1

theorem hum_lifts : Lifts hum :=
  Phase.lifts_wave.comp
    ((Phase.lifts_single.comp (.snd .id) (fun _ _ => trivial)).pair (.fst .id))
    (fun _ _ => trivial)

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] {b : Label → A}

theorem Tape.sum (h : Tape σ b) :
    (∫ᶻ i, (∫ᶻ w, b (i,w) ∂gridZ) ∂siteZ) = integralZ track b := by
  rw [track, integralZ_prod]
  exact integralZ_congr fun i _ => gridZ_eq_readZ
    (h.lifts.comp (.pair (.const i) .id) (fun _ hw => hw))
    (fun w hw => h.short (s:=(i,w)) hw)

theorem Tape.int (h : Tape σ b) : IntegrableZ b track :=
  (h.lifts.mono track_label).integrableZ

theorem Tape.map (h : Tape σ b) (L : A →ₗ[K] B) : Tape σ (fun s => L (b s)) where
  lifts := h.lifts.linear L
  zero s m n := by rw [h.zero s m n,map_zero]

variable [Module KC A] [IsScalarTower K KC A]

abbrev play (b : Label → A) := render (Function.curry b)

theorem Tape.modulate (h : Tape σ b) (θ : Phase) :
    Tape σ (fun s => hum (θ,s) • b s) where
  lifts := (hum_lifts.comp (.pair (.const θ) .id) (fun _ _ => trivial)).csmul h.lifts
  zero s m n := by rw [h.zero s m n,smul_zero]

theorem Tape.play_eq (h : Tape σ b) (θ : Phase) :
    play b θ = ∫ᶻ s, hum (θ,s) • b s ∂track :=
  (h.modulate θ).sum

theorem play_map [Module KC B] [IsScalarTower K KC B]
    (L : A →ₗ[KC] B) (b : Label → A) (θ) :
    L (play b θ) = play (fun s => L (b s)) θ := by
  change (L.restrictScalars K) _ = _
  unfold play render
  simp_rw [map_integralZ,LinearMap.restrictScalars_apply,map_smul]
  rfl

theorem tape_congr (h : Tape σ b) {c : Label → A}
    (eq : ∀ s ∈ labels, b s = c s) : Tape σ c where
  lifts := h.lifts.congr eq
  zero _ m n := (eq _ m).symm.trans (h.zero _ m n)

theorem play_congr {c : Label → A} (eq : ∀ s ∈ labels, b s = c s) (θ) :
    play b θ = play c θ :=
  integralZ_congr (fun i _ => integralZ_congr fun w hw =>
    congrArg (_ • ·) (eq (i,w) (gridZ_word.mp hw)))

theorem play_zero (θ : Phase) : play (0 : Label → A) θ = 0 := by
  simp [play,render,Function.curry]

theorem Tape.coeff_neg (h : Tape σ b) (m : s ∈ σ.keys) :
    Phase.coeff (play b) (-(single s.1 s.2)) = 0 := by
  rw [← Phase.single_neg, play, h.input.coeff_render_single _ (σ.short _ m).int.neg]
  exact h.zero _ (σ.short _ m).int.neg (σ.apart _ m)

/-! ## Parseval -/

include S
theorem Tape.circular (h : Tape σ b) (e : A →ₗ[K] A →ₗ[K] B)
    (bal : ∀ (c : KC) x y, e (c • x) y = e x (c • y)) :
    (∫ᶻ θ, e (play b θ) (play b θ) ∂haar) = 0 := by
  rw [play,h.input.pair_render h.input.lifts_render e bal]
  rw [← integralZ_zero siteZ]
  refine integralZ_congr fun i _ => ?_
  rw [← integralZ_zero (gridZ (A:=Word))]
  refine integralZ_congr fun w hw => ?_
  change e (b (i,w)) (Phase.coeff (play b) (-(single i w))) = 0
  by_cases m : (i,w) ∈ σ.keys
  · rw [h.coeff_neg m, map_zero]
  · rw [h.zero _ (gridZ_word.mp hw) m,map_zero,LinearMap.zero_apply]

theorem Tape.hermitian (h : Tape σ b) (e : A →ₗ[K] A →ₗ[K] B)
    (bal : ∀ (c : KC) x y, e (c • x) y = e x (conj c • y)) :
    (∫ᶻ θ, e (play b θ) (play b θ) ∂haar) = ∫ᶻ s, e (b s) (b s) ∂track := by
  have t : Tape σ (fun s => e (b s) (b s)) :=
    ⟨h.lifts.bilinear h.lifts e,
     fun s m n => by rw [h.zero _ m n,map_zero]⟩
  rw [play,h.input.pair_render_conj h.input.lifts_render e bal,← t.sum]
  refine integralZ_congr fun i _ => integralZ_congr fun w hw => ?_
  rw [h.input.coeff_render_single _ (gridZ_word.mp hw)]
  rfl

omit S in
theorem complex_smul (c : KC) (x : A) :
    c • x = c.re • x + c.im • KC.I • x := by
  conv_lhs => rw [← c.re_add_im,add_smul,mul_smul]
  exact congrArg₂ (·+·) (IsScalarTower.algebraMap_smul KC _ _)
    (IsScalarTower.algebraMap_smul KC _ _)

theorem Tape.parseval (h : Tape σ b) (e : A →ₗ[K] A →ₗ[K] B) :
    (∫ᶻ θ, (2 : K) • e (play b θ) (play b θ) ∂haar) =
    ∫ᶻ s, e (b s) (b s) + e (KC.I • b s) (KC.I • b s) ∂track := by
  let i : A →ₗ[K] A := KC.I • LinearMap.id
  let p := e + e.compl₁₂ i i
  let q := e - e.compl₁₂ i i
  have bp (c : KC) (x y) : p (c • x) y = p x (conj c • y) := by
    have a : p (KC.I • x) y = - p x (KC.I • y) := by
      change e _ _ + e (KC.I • _) (KC.I • _) = -(e _ _ + e (KC.I • _) (KC.I • _))
      simp [smul_smul]
    rw [complex_smul c,complex_smul (conj c)]
    simp [a]
  have bq (c : KC) (x y) : q (c • x) y = q x (c • y) := by
    have a : q (KC.I • x) y = q x (KC.I • y) := by
      change e _ _ - e (KC.I • _) (KC.I • _) = e _ _ - e (KC.I • _) (KC.I • _)
      simp [smul_smul,add_comm]
    rw [complex_smul c,complex_smul c]
    simp [a]
  change _ = ∫ᶻ s, p (b s) (b s) ∂track
  rw [← h.hermitian p bp]
  conv_rhs => rw [← add_zero (integralZ _ _), ← h.circular q bq, ← integralZ_add]
  refine integralZ_congr fun _ _ => ?_
  rw [two_smul]
  simp only [p,q, LinearMap.add_apply,LinearMap.sub_apply]
  abel

end

theorem Tape.inject {b : Label → KC} (h : Tape σ b)
    (f : ∀ θ, (play b θ).re = 0) (m : s ∈ labels) : b s = 0 := by
  by_cases n : s ∈ σ.keys
  · have a : play b = fun θ => -conj (play b θ) := by
      funext θ
      ext <;> simp [f]
    change (Function.curry b) s.1 s.2 = 0
    rw [← h.input.coeff_render_single _ m, ← play,a, Phase.coeff_neg,
        Phase.coeff_conj,h.coeff_neg n,map_zero,neg_zero]
  · exact h.zero _ m n

/-! ## Spectral families

We pass compact metric jets through synthesis by differentiating a
family equality, using the uniform width.
-/

structure Note [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Module KC A] (σ : Seal) (b : Label → A) (g : Phase → A) : Prop where
  tape : Tape σ b
  play (θ) : g θ = Reel.play b θ

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Module KC A] [IsScalarTower K KC A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] [Module KC B] [IsScalarTower K KC B]
  {b : Label → A} {g : Phase → A}

theorem Note.map (h : Note σ b g) (L : A →ₗ[KC] B) :
    Note σ (fun s => L (b s)) (fun θ => L (g θ)) :=
  ⟨h.tape.map (L.restrictScalars K), fun θ => by rw [h.play,play_map]⟩

theorem Note.zero (h : Note σ b g) (e : ∀ s ∈ labels, b s = 0) (θ) : g θ = 0 := by
  rw [h.play,play_congr (c:=0) e,play_zero]

theorem Note.congr (h : Note σ b g) {b' g'}
    (e : ∀ s ∈ labels, b s = b' s) (f : ∀ θ, g θ = g' θ) :
    Note σ b' g' :=
  ⟨tape_congr h.tape e, fun θ => by rw [← f,h.play,play_congr e]⟩

theorem projected {L : A →ₗ[KC] B} (h : Note σ (fun s => L (b s)) (fun θ => L (g θ))) (θ) :
    L (g θ) = L (play b θ) := by rw [play_map]; exact h.play θ

theorem Note.prod {b : Label → A × B} {g : Phase → A × B}
    (h : Note σ (fun s => (b s).1) (fun θ => (g θ).1))
    (k : Note σ (fun s => (b s).2) (fun θ => (g θ).2)) :
    Note σ b g :=
  ⟨⟨h.tape.lifts.pair k.tape.lifts,
    fun _ m n => Prod.ext (h.tape.zero _ m n) (k.tape.zero _ m n)⟩,
   fun θ => Prod.ext (projected (L:=LinearMap.fst KC A B) h θ)
     (projected (L:=LinearMap.snd KC A B) k θ)⟩

variable {ι κ : Type} [Finite ι] [Finite κ]
theorem Note.pi {b : Label → ι → A} {g : Phase → ι → A}
    (h : ∀ i, Note σ (fun s => b s i) (fun θ => g θ i)) : Note σ b g :=
  ⟨⟨.pi (fun i => (h i).tape.lifts),
    fun _ m n => funext fun i => (h i).tape.zero _ m n⟩,
   fun θ => funext fun i => projected (L:=LinearMap.proj (φ:=fun _ => A) i) (h i) θ⟩

theorem Note.matrix {b : Label → Matrix ι κ A} {g : Phase → Matrix ι κ A}
    (h : ∀ i j, Note σ (fun s => b s i j) (fun θ => g θ i j)) : Note σ b g :=
  ⟨⟨.matrix (fun i j => (h i j).tape.lifts),
    fun _ m n => Matrix.ext fun i j => (h i j).tape.zero _ m n⟩,
   fun θ => Matrix.ext fun i j =>
     projected (L:=Matrix.entryLinearMap KC A i j) (h i j) θ⟩

theorem Note.matching {c : Label → A} {k : Phase → A}
    (h : Note σ b g) (hh : Note σ c k)
    (e : ∀ s ∈ labels, b s = c s) (θ) : g θ = k θ := by
  rw [h.play,hh.play,play_congr e]

end

variable {r : ℝ}

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Module KC A] [IsScalarTower K KC A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] [Module KC B] [IsScalarTower K KC B]

structure Tune (σ : Seal) (r : ℝ) (b : Label → KV 4 → A) (g : Phase → KV 4 → A) : Prop where
  batch : Batch r labels deck b
  note {x} (h : x ∈ kThick r deck) : Note σ (fun s => b s x) (fun θ => g θ x)

namespace Tune
variable {b : Label → KV 4 → A} {g : Phase → KV 4 → A}

theorem map (h : Tune σ r b g) (L : A →ₗ[KC] B) :
    Tune σ r (fun s x => L (b s x)) (fun θ x => L (g θ x)) :=
  ⟨⟨fun s m => (h.batch.reg s m).linear (L.restrictScalars K),
    h.batch.lifts.linear (L.restrictScalars K)⟩,
   fun m => (h.note m).map L⟩

abbrev boost (θ : Phase) (s : Label) : A →ₗ[K] A := hum (θ,s) • LinearMap.id

abbrev field (b : Label → KV 4 → A) (θ : Phase) (s : Label) (x) :=
  hum (θ,s) • b s x

theorem band (h : Tune σ r b g) (θ : Phase) : Batch r track.set deck (field b θ) :=
  Batch.mono
    ⟨fun s m => (h.batch.reg s m).linear (boost θ s),
     (hum_lifts.comp (.pair (.const θ) (.fst .id)) (fun _ _ => trivial)).csmul h.batch.lifts⟩
    track_label

theorem play (h : Tune σ r b g) (θ) {x} (m : x ∈ kThick r deck) :
    g θ x = ∫ᶻ s, field b θ s x ∂track :=
  ((h.note m).play θ).trans ((h.note m).tape.play_eq θ)

theorem near {x} (m : x ∈ kThick r deck) : ∀ᶠ y in nhdsZ x, y ∈ kThick r deck :=
  Filter.mem_of_superset (disc_mem_nhdsZ r) (by
    change kBall r x ⊆ _
    simpa using (kBall_subset_kThick (r:=r) m))

theorem diff (h : Tune σ r b g) (v : KV 4) :
    Tune σ r (fun s x => difZ (b s) x v) (fun θ x => difZ (g θ) x v) := by
  have k := h.batch.diff v
  refine ⟨k,fun {x} m => ?_⟩
  have t : Tape σ (fun s => difZ (b s) x v) :=
    ⟨k.at_pt m, fun s ms n => by
      have e : b s =ᶠ[nhdsZ x] fun _ => 0 :=
        (near m).mono fun _ h' => (h.note h').tape.zero s ms n
      rw [difZ_congr e,difZ_const]⟩
  refine ⟨t,fun θ => ?_⟩
  have e : g θ =ᶠ[nhdsZ x] fun y => ∫ᶻ s, field b θ s y ∂track :=
    (near m).mono fun _ h' => h.play θ h'
  rw [t.play_eq,difZ_congr e,(h.band θ).thick.commute m]
  refine integralZ_congr fun s ms => ?_
  have z : HolAt (b s) x := ⟨r,(h.batch.thick.reg s (track_label ms)).hol x m⟩
  exact ((z.hasDifZ v).linear (boost θ s)).difZ

theorem phase (h : Tune σ r b g) : Batch r Set.univ deck g := by
  refine ⟨fun θ _ => (h.band θ).integrate.congr (fun x m => (h.play θ m).symm), ?_⟩
  have k : LiftsOn (fun p : (Phase × KV 4) × Label => field b p.1.1 p.2 p.1.2)
      ((Set.univ ×ˢ kThick r deck) ×ˢ track.set) :=
    (hum_lifts.comp (.pair (.fst (.fst .id)) (.snd .id)) (fun _ _ => trivial)).csmul
      (h.batch.lifts.comp (.pair (.snd .id) (.snd (.fst .id)))
        (fun _ m => ⟨track_label m.2,m.1.2⟩))
  exact (LiftsOn.integralZ_finite (f:=fun p s => field b p.1 s p.2) k).congr
    (fun _ m => (h.play _ m.2).symm)

end Tune
end

abbrev Stack := Raw.MJ (Fin 4) KC

theorem Tune.jet {b : Label → Disk K KC} {g : Phase → Disk K KC}
    (h : Tune σ r b g) {x} (m : x ∈ kThick r deck) :
    Note σ (fun s => jet (b s) x) (fun θ => jet (g θ) x) := by
  have e (a b : Fin 4) := h.map (Matrix.entryLinearMap KC KC a b)
  refine Note.prod (h.note m) (.prod (.pi ?_) (.pi ?_))
  · intro i
    exact .matrix fun a b => ((e a b).diff (Pi.single i 1)).note m
  · intro i
    exact .pi fun j => .matrix fun a b =>
      (((e a b).diff (Pi.single j 1)).diff (Pi.single i 1)).note m

/-! ## Synthesizing packets -/

def weightJ (E : Type) [Field E] [Algebra K E] [Spots K E]
    (y : KV 4) : Raw.MJ (Fin 4) E →ₗ[E] Raw.MJ (Fin 4) E :=
  IsLinearMap.mk' _ (Raw.weight_linear (algebraMap K E (z y)) (dz E z y) (ddz E z y))

def einstein (y : KV 4) : Stack →ₗ[KC] M4 KC :=
  (IsLinearMap.mk' _ (Raw.dT_linear .ein (data z 0 shore y))).comp (weightJ KC y)

def weyl (y : KV 4) : Stack →ₗ[KC] R4 KC where
  toFun j := EE.linWeyl (shore y) (shore y)⁻¹ (jet shore y).2.1 (jet shore y).2.2 j.1 j.2.1 j.2.2
  map_add' _ _ := (EE.linWeyl_linear ..).add ..
  map_smul' _ _ := (EE.linWeyl_linear ..).smul ..

def window (y : KV 4) : R4 KC →ₗ[KC] R4 KC :=
  (z y) • (⟨⟨WCart.disk y,disk_add y⟩,disk_smul y⟩ : R4 KC →ₗ[KC] R4 KC)

def radius (y : KV 4) : M4 KC →ₗ[KC] V4 KC where
  toFun h := h *ᵥ (cc ∘ put 0 (tail y))
  map_add' _ _ := Matrix.add_mulVec ..
  map_smul' _ _ := Matrix.smul_mulVec ..

abbrev rise (b : Label → Disk K KC) (θ : Phase) (y : KV 4) := play (fun s => b s y) θ
abbrev summit (w : Label → Weave) (θ : Phase) (y : KV 4) := play (fun s => w s y) θ

structure Fleet (σ : Seal) (r : ℝ) (w : Label → Weave) (b : Label → Disk K KC) : Prop where
  rate : 0 ≤ r
  field : Batch r labels deck b
  hull : ∀ s ∈ labels, Hull r (w s) (b s)
  zero : ∀ s ∈ labels, s ∉ σ.keys → b s = 0

variable {w : Label → Weave} {b : Label → Disk K KC} {y : KV 4}

namespace Fleet
variable (f : Fleet σ r w b)
include f

theorem tune : Tune σ r b (rise b) :=
  ⟨f.field,fun m => ⟨⟨f.field.at_pt m, fun s ms n => congrFun (f.zero s ms n) _⟩,fun _ => rfl⟩⟩

theorem light (d : y ∈ deck) :
    Note σ (fun s => curvature (b s) y) (fun θ => curvature (rise b θ) y) := by
  have h := (f.tune.jet (subset_kThick d)).map (weyl y)
  exact h

theorem aggregate (θ) : Hull r (summit w θ) (rise b θ) where
  reg := f.tune.phase.reg θ trivial
  symm x := by
    let tr := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) KC KC).toLinearMap
    change tr (play _ θ) = _
    rw [play_map]
    exact play_congr (fun s m => (f.hull s m).symm x) θ
  eqn {x} d := by
    have h := (f.tune.jet (subset_kThick (subset_kThick d))).map (einstein x)
    exact h.zero (fun s m => (f.hull s m).eqn d) θ
  weyl {x} d := by
    rw [(f.light (subset_kThick d)).play]
    change _ = window x (play _ θ)
    rw [play_map]
    exact play_congr (fun s m => (f.hull s m).weyl d) θ
  wall t _ n := by
    rw [rise, play_congr (c:=0) (fun s m => (f.hull s m).wall t n), play_zero]
  rad {x} d h := by
    have a := (f.tune.note (subset_kThick d)).map (radius x)
    exact a.zero (fun s m => (f.hull s m).rad d h) θ

end Fleet

/-! ## Stress energy identity -/

abbrev DeckJet := Raw.MJ (Fin 4) K

def wrap (j : DeckJet) : Stack :=
  (see j.1, fun i => see (j.2.1 i), fun i k => see (j.2.2 i k))

abbrev body (h : Disk K K) (y) := EE.Spot.linWeyl kBg h y

theorem sky_jet {h y} (a : niceM h y) : jet (dress h) y = wrap (jet h y) :=
  Prod.ext rfl (Prod.ext (prism.dm_map a) (prism.ddm_map a))

theorem sky_weyl {h y} (a : niceM h y) :
    curvature (dress h) y = fun i j k l => cc (body h y i j k l) := by
  funext i j k l
  exact prism.linWeyl_map (metric y).nice a i j k l

def matting : Stack →ₗ[K] DeckJet where
  toFun j := (real j.1, fun i => real (j.2.1 i), fun i k => real (j.2.2 i k))
  map_add' _ _ := by simp; exact ⟨rfl,rfl⟩
  map_smul' _ _ := by simp; exact ⟨rfl,rfl⟩

theorem m_split (a b : DeckJet) : matting (wrap a + KC.I • wrap b) = a := by
  exact Prod.ext (decode_face ..) (Prod.ext (funext fun _ => decode_face ..)
    (funext fun _ => funext fun _ => decode_face ..))

theorem m_i (a b : DeckJet) :
    matting (KC.I • (wrap a + KC.I • wrap b)) = -b := by
  rw [smul_add,smul_smul,KC.I_mul_I,neg_one_smul,add_comm]
  have h : wrap (-b) = -wrap b := by simp [wrap]; exact ⟨rfl,rfl⟩
  rw [← h,m_split]

section
variable {W : Weave} {h : Disk K KC}

theorem j_split (a : Hull r W h) (d : y ∈ deck) :
    jet h y = wrap (jet (face h) y) + KC.I • wrap (jet (coin h) y) := by
  have f := dress_nice (a.fnice d)
  have g := dress_nice (a.inice d)
  have i : niceM (KC.I • dress (coin h)) y := g.smul (nice_const _)
  rw [← sky_jet (a.fnice d), ← sky_jet (a.inice d),
      ← (jet_slot y).smul _ g, ← (jet_slot y).add f i, unfold_parts]

theorem c_split (a : Hull r W h) (d : y ∈ deck) (i j k l) :
    body (face h) y i j k l = (curvature h y i j k l).re := by
  change _ = ((weyl y (jet h y)) i j k l).re
  rw [j_split a d, ← sky_jet (a.fnice d), ← sky_jet (a.inice d),
      map_add,map_smul]
  change _ = (curvature _ _ _ _ _ _ + KC.I * curvature _ _ _ _ _ _).re
  rw [sky_weyl (a.fnice d),sky_weyl (a.inice d)]
  simp

def secondRaw (y : KV 4) : DeckJet →ₗ[K] DeckJet →ₗ[K] M4 K :=
  let u := data z 0 kBg y
  let m := Raw.d2T_linear1 .ein u
  let n := Raw.d2T_linear2 .ein u
  (LinearMap.mk₂ K (Raw.d2T .ein u)
    (fun _ _ _ => (m _).map_add ..) (fun _ _ _ => (m _).map_smul ..)
    (fun _ _ _ => (n _).map_add ..) (fun _ _ _ => (n _).map_smul ..)).compl₁₂
    (weightJ K y) (weightJ K y)

def shadow (y : KV 4) := -(secondRaw y).compl₁₂ matting matting

theorem shadow_apply (y : KV 4) (x : Stack) :
    shadow y x x = -secondRaw y (matting x) (matting x) := rfl

theorem crest_apply (y : KV 4) (h) :
    crest .ein h y = secondRaw y (jet h y) (jet h y) := rfl
theorem spark (a : Hull r W h) (d : y ∈ deck) :
    shadow y (jet h y) (jet h y) = -crest .ein (face h) y := by
  rw [shadow_apply, j_split a d,m_split,crest_apply]

theorem twinkle (a : Hull r W h) (d : y ∈ deck) :
    shadow y (jet h y) (jet h y) + shadow y (KC.I • jet h y) (KC.I • jet h y) = breath h y := by
  rw [spark a d, a.breath_eq d, neg_add]
  rw [shadow_apply,j_split a d,m_i,map_neg,map_neg,LinearMap.neg_apply,neg_neg, ←crest_apply]

abbrev double (h : Disk K KC) := (2 : K) • face h

abbrev trough (h : Disk K K) := (-(1/2) : K) • crest .ein h

theorem glimmer (a : Hull r W h) (d : y ∈ deck) :
    trough (double h) y = (2 : K) • shadow y (jet h y) (jet h y) := by
  rw [spark a d]
  rw [trough,double,Pi.smul_apply,crest_apply,crest_apply]
  rw [(jet_slot y).smul _ (a.fnice d),map_smul,map_smul,LinearMap.smul_apply,
      smul_smul,smul_smul,smul_neg,←neg_smul]
  norm_num

abbrev fan (b : Label → Disk K KC) (θ : Phase) := double (rise b θ)

/-- Phase averaging the compact quadratic source. -/
theorem Fleet.energy (f : Fleet σ r w b) (d : y ∈ deck) :
    (∫ᶻ θ, trough (fan b θ) y ∂haar) = ∫ᶻ s, breath (b s) y ∂track := by
  have n := f.tune.jet (subset_kThick d)
  refine Eq.trans ?_ ((n.tape.parseval (shadow y)).trans ?_)
  · exact integralZ_congr fun θ _ => by rw [fan,glimmer (f.aggregate θ) d,n.play]
  · exact integralZ_congr fun _ m => twinkle (f.hull _ (track_label m)) d

/-! ## Densities after division by the weight -/

theorem double_keel (a : Hull r W h) : Keel r (double h) where
  reg := (RegularZ.const (2:K)).smul a.face_reg
  symm x d := (a.heads.symm x d).smul (2:K)
  eqn y t := by
    rw [double,(dB_slot z kBg y).smul _ (a.fnice (subset_kThick t)),a.heads.eqn y t,smul_zero]
  wall t w := by rw [double,Pi.smul_apply,a.heads.wall t w,smul_zero]
  rad d n := by rw [double,FG.RadialVar,Pi.smul_apply,Matrix.smul_mulVec,a.heads.rad d n,smul_zero]

theorem body_double (a : Hull r W h) (d : y ∈ deck) (i j k l) :
    body (double h) y i j k l = 2 * (curvature h y i j k l).re := by
  have e : body (double h) y = (2 : K) • body (face h) y :=
    (EE.Spot.linWeyl_linear kBg).smul 2 (a.fnice d)
  rw [e,← c_split a d]
  rfl

theorem drop_factor {F} (a : Cargo F) (y) :
    drop4 F y = (z y ^ 4)⁻¹ • F y := by
  by_cases n : z y = 0
  · rw [(a.two y (boundary_mem n)).eq_zero n (by decide),n]
    simp
  · exact FG.stripM_of_ne n

abbrev fuel (h : Disk K K) := drop4 (trough h)

namespace Fleet
variable (f : Fleet σ r w b)
include f

theorem keel (θ) : Keel r (fan b θ) := double_keel (f.aggregate θ)

theorem cargo (θ) : Cargo (trough (fan b θ)) := (f.keel θ).cargo.smul _

theorem gas : Batch r Set.univ kTube (fun θ => fuel (fan b θ)) := by
  let := isolated Phase
  let := discrete Phase
  have h := (f.tune.phase.joint).linear ((2:K) • real)
  have k := crest_family (h:=fan b) f.rate .ein h
  have j := cargo_family f.rate (F:=fun θ => trough (fan b θ))
    ((RegularZ.const (-(1/2):K)).smul k) (fun θ _ => f.cargo θ)
  exact Batch.of_joint j

theorem source (θ) : PulseSource (fuel (fan b θ)) :=
  (f.cargo θ).source ⟨r,f.gas.reg θ trivial⟩

theorem sea : Batch r labels kTube (fun s => swell (b s)) := by
  let := isolated Label
  let := discrete Label
  have h := swell_family f.rate (H:=b) f.field.joint (by
    rw [isolated_thick]; exact fun s m => ⟨_,f.hull s m⟩)
  exact Batch.of_joint h

theorem torque (d : y ∈ deck) :
    (∫ᶻ θ, fuel (fan b θ) y ∂haar) = ∫ᶻ s, swell (b s) y ∂track := by
  have k := congrArg ((z y ^ 4)⁻¹ • ·) (f.energy d)
  rw [← integralZ_smul, ← integralZ_smul] at k
  exact (integralZ_congr (fun θ _ => drop_factor (f.cargo θ) y)).trans
    (k.trans (integralZ_congr (fun s m => (drop_factor (f.hull s (track_label m)).cargo y).symm)))

end Fleet

def lightmeter (i j k l : Fin 4) : R4 KC →ₗ[KC] KC where
  toFun x := x i j k l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- In a neutral core the superposed Weyl is zero; individual Weyl
packets vanish there. -/
theorem Fleet.still (f : Fleet σ r w b) (d : y ∈ kTube) (n : z y ≠ 0)
    (e : ∀ θ, body (fan b θ) y = 0) (m : s ∈ labels) :
    w s y = 0 := by
  have d' := subset_kThick (r:=0) d
  have h : curvature (b s) y = 0 := by
    funext i j k l
    have a := (f.light d').map (lightmeter i j k l)
    refine a.tape.inject (fun θ => ?_) m
    rw [← a.play]
    have p := body_double (f.aggregate θ) d' i j k l
    rw [← fan,e] at p
    exact (mul_eq_zero.mp p.symm).resolve_left (by norm_num)
  rw [(f.hull _ m).weyl d] at h
  have a := (smul_eq_zero.mp h).resolve_left n
  rw [← frameR_disk y (w s y),a]
  simp [frameR]

end

/-! ## A fleet of pulses -/

structure Convoy where
  q : Label → K
  u : Label → K
  x : Label → Rad

structure Parade (σ : Seal) (p r : ℝ) (c : Convoy) : Prop where
  pos : 0 < p
  rate : 0 ≤ r
  gust : ∀ s ∈ labels, ∃ U, width U p ≤ r ∧ Gust U p (c.u s) (c.x s)
  zero : ∀ s ∈ labels, s ∉ σ.keys → c.x s = 0
  q : LiftsOn c.q labels
  u : LiftsOn c.u labels
  x : LiftPacket c.x labels

namespace Convoy
abbrev mast (c : Convoy) (s : Label) := vane (c.q s) (c.u s) (c.x s)
abbrev boat (c : Convoy) (s : Label) := wavePacket (c.q s) (c.u s) (c.x s)
abbrev stress (c : Convoy) (s : Label) := stressH (c.q s) (c.u s) (c.x s)
abbrev flag (c : Convoy) := fan c.boat
end Convoy

variable {p : ℝ} {c : Convoy}

theorem Parade.fleet (h : Parade σ p r c) : Fleet σ r c.mast c.boat where
  rate := h.rate
  field := by
    let := isolated Label
    let := discrete Label
    have k := (isolated_crew h.pos h.rate h.gust h.q h.u h.x).packet
    exact Batch.of_joint k
  hull s m := let ⟨_,w,g⟩ := h.gust _ m; g.hull _ w
  zero s m n := by rw [Convoy.boat,h.zero s m n,packet_zero]

theorem Parade.depth (h : Parade σ p r c) (d : y ∈ kTube) (z0 : z y ≠ 0)
    (near : High 0 (tail y))
    (e : ∀ θ t, body (c.flag θ) (y + slide t) = 0)
    (θ) : c.flag θ y = 0 := by
  have a (s) (m : s ∈ labels) : c.boat s y = 0 := by
    obtain ⟨_,_,g⟩ := h.gust s m
    exact draft_center g.large g.scale (W:=c.mast s) (subset_kThick d) near
      (fun t => h.fleet.still (slide_tube d t) (by rwa [←transform_one,Hyp.z_transform (by simp)]) (fun _ => e _ t) m)
  change (2 : K) • real (play _ θ) = _
  rw [play_congr (c:=0) a, play_zero,map_zero,smul_zero]

def turntable : M4 KC →ₗ[KC] M4 KC where
  toFun x := (rim (-1))ᵀ * x * rim (-1)
  map_add' _ _ := by rw [mul_add,add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem border_inversion : Collar.border (-1) = Ward.invMat := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Ward.invMat,Matrix.diagonal_apply, Collar.border,Collar.block,put,
      Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
  split <;> simp

theorem rotary (x : M4 KC) :
    real (turntable x) = Ward.invMat * real x * Ward.invMat := by
  have e := spun_real 0 (-1) (fun _ => x) 0
  rw [spun_eq, Collar.border_transpose,Matrix.transpose_neg, Matrix.transpose_one,
      border_inversion] at e
  exact e

namespace Parade
variable (h : Parade σ p r c)
include h

theorem invert (d : y ∈ kTube) (θ) :
    c.flag θ (rev y) = Ward.invMat * c.flag θ y * Ward.invMat := by
  have v : rev y ∈ kTube := moves_tube (Q:= -1) (by simp) 0 d
  have e : rise c.boat θ (rev y) = turntable (rise c.boat θ y) := by
    rw [rise,rise,play_map]
    refine play_congr (fun s m => ?_) θ
    obtain ⟨_,_,g⟩ := h.gust s m
    rw [Convoy.boat,g.packet_reverse _ (subset_kThick v),rev_rev]
    rfl
  change (2:K) • real (rise _ _ _) = _ * ((2:K) • real (rise _ _ _)) * _
  rw [e,rotary,Matrix.mul_smul,Matrix.smul_mul]

theorem negate (d : y ∈ kTube) (θ) : c.flag θ (y + slide K.pi) = -c.flag θ y := by
  have e : rise c.boat θ (y + slide K.pi) = -rise c.boat θ y := by
    change play _ _ = (-LinearMap.id : _ →ₗ[KC] _) (play _ _)
    rw [play_map]
    refine play_congr (fun s m => ?_) θ
    obtain ⟨_,_,g⟩ := h.gust s m
    exact g.packet_pi _ (subset_kThick d)
  change (2:K) • real (rise _ _ _) = _
  rw [e,map_neg,smul_neg]; rfl

omit h in
theorem ktx_tube (t) {x} (d : x ∈ kDisk) : ktx t x ∈ kTube := by
  change ksp (ktx t x) ∈ kDisk; rwa [ksp_ktx]

omit h in
theorem rev_ktx (t x) : rev (ktx t x) = ktx t (-x) := by
  rw [rev_eq]
  change put t (-ksp _) = _
  rw [ksp_ktx]
  rfl

theorem inv (θ) : Ward.InvK (c.flag θ) := by
  intro t x d
  rw [← rev_ktx, h.invert (ktx_tube t d)]

theorem odd (θ) : Ward.OddK (c.flag θ) := by
  intro t x d
  have d' := ktx_tube t d
  have v : rev (ktx t x) ∈ kTube := moves_tube (Q:= -1) (by simp) 0 d'
  have e : ktx (t+K.pi) (-x) = rev (ktx t x) + slide K.pi := by
    rw [rev_ktx]
    funext i
    fin_cases i
    · rfl
    all_goals rw [Pi.add_apply,show slide K.pi _ = 0 from rfl,add_zero]; rfl
  rw [e,h.negate v,h.invert d']

end Parade

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Reel
