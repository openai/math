module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Order
import Mathlib.Analysis.Normed.Lp.lpSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strong
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCvJetIntegral

/-!
# Quiet differences

Internal to proof of Cubes. It is convenient to *renormalize the step*
of our difference quotients. By increasing the nominal step (while
keeping it infinitesimal), we can often arrange that all nonconstant
differences tend to zero, not just grow polynomially.

* `Chime`: convergence of a cube, including this vanishing.
* `Chord`: spatial smoothness too.

The elementary calculus of these classes is conveniently handled by
smooth extension: interpolate the cube (as value table at small
parameters), apply ordinary jet stability, recover estimates on corner
differences. This can cost derivatives; we do not optimize.

* `Rest`: enlargements leaving an arbitrary negligible ratio in
  between, to which we can apply this stability. Polynomial bounds
  are detected by testing all such enlargements.
* `Whisper`: testing weakly against smooth vanishing chords. Used to
  obtain `CubeWPoly`.
* `Powers.vanish`: a chime in a Banach algebra with power-decaying
  limit still chimes under large powers (with new limit zero).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube

set_option autoImplicit false
open Filter Set
open scoped Topology

@[expose] public section
noncomputable section

open scoped Dominance Est

open Beat Function
open scoped Accelerate FastAdditive

/-! ## Definitions -/

/-- Nominal infinitesimal step. -/
structure Gap where
  ε : ℋ ℝ
  ne : Ev (ε ≠ 0)
  cv : Cv ε 0

/-- Central entry only. -/
def base {α : Type} [Zero α] (x : α) : Cube α
  | none, none => x
  | _, _ => 0

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Central convergence with vanishing normalized differences. -/
def Chime (τ : Gap) (u : ℋ (Cube F)) (a : F) : Prop :=
  ∀ i j, Cv (Cube.diff τ.ε u i j) (base a i j)

/-- Monad of smooth convergence. -/
def Burst (k : ℕ∞) (u : ℋ (E → F)) (x : E) (f : E → F) : Prop :=
  ∀ y : ℋ E, Cv y x → CvJet k u y f x

/-- Chime, with smooth convergence in the spatial parameter.
All differences have jets converging to zero, except that in the
central slot we have convergence to the indicated jet. -/
def Chord (τ : Gap) (k : ℕ∞) (u : ℋ (Cube (E → F))) (x : E) (f : E → F) : Prop :=
  ∀ i j, Burst k (Cube.diff τ.ε u i j) x (base f i j)

section
open scoped EO
variable {τ : Gap} {k l : ℕ∞} {x : E} {f : E → F} {g : E → G}

/-! ## Elementary linear relations -/

lemma cubeAll {p : ℋ (Cube Prop)}
    (h : ∀ i j, Ev (p i j)) : Ev (∀ i j, p i j) :=
  eventually_all.mpr fun i => eventually_all.mpr (h i)

lemma base_zero {A : Type} [Zero A] (i j) : base (0 : A) i j = 0 := by
  cases i <;> cases j <;> rfl

lemma base_off {A : Type} [Zero A] (x : A) {i j} (h : i ≠ none ∨ j ≠ none) :
    base x i j = 0 := by
  cases i <;> cases j
  · simp at h
  all_goals rfl

/-- Linear relation preserved by differences. -/
lemma diff_rel {A B : Type} [Sub A] [SMul ℝ A] [Sub B] [SMul ℝ B]
    (r : A → B → Prop) {t : ℝ} {u : Cube A} {v : Cube B}
    (hs : ∀ {a b x y}, r a x → r b y → ∀ c : ℝ, r (c • (a-b)) (c • (x-y)))
    (h : ∀ i j, r (u i j) (v i j)) (i j) :
    r (Cube.diff t u i j) (Cube.diff t v i j) := by
  have hx p : r (Cube.diff1 t (u p) j) (Cube.diff1 t (v p) j) := by
    cases j
    · exact h p _
    · exact hs (h p _) (h p _) _
  cases i
  · exact hx _
  · exact hs (hx _) (hx _) _

lemma diff_clm (t : ℝ) (L : F →L[ℝ] G) (z : Cube F) (i j) :
    Cube.diff t (fun p q => L (z p q)) i j = L (Cube.diff t z i j) :=
  (Cube.map_diff ..).symm

omit [NormedSpace ℝ F] in
lemma base_eval {A : Type} (f : A → F) (x : A) (i j) : base f i j x = base (f x) i j := by
  cases i <;> cases j <;> rfl

lemma diff_const {A : Type} [AddCommGroup A] [Module ℝ A] (t : ℝ) (x : A) (i j) :
    Cube.diff t (fun _ _ => x) i j = base x i j := by
  rw [Cube.diff_const]; cases i <;> cases j <;> rfl

/-! ## Starting rules -/

namespace Burst
variable {u : ℋ (E → F)} {v : ℋ (E → G)}

lemma lower (h : Burst k u x f) (hle : l ≤ k) : Burst l u x f :=
  fun _ hy => (h _ hy).lower hle

lemma reg (h : Burst k u x f) : CAt k f x := (h _ cv_const).reg

lemma fixed (h : CAt k f x) : Burst k f x f := fun _ => CvJet.fixed h

lemma const {b : ℋ F} {a : F} (h : Cv b a) :
    Burst k (fun _ => b) x (fun _ => a) := fun _ _ => .const h

lemma id : Burst k (fun z => z) x (fun z => z) := fun _ => CvJet.id

lemma prod (h : Burst k u x f) (hv : Burst k v x g) :
    Burst k (fun z => (u z, v z)) x (fun z => (f z, g z)) :=
  fun _ hy => (h _ hy).prodMk (hv _ hy)

lemma cong {v : ℋ (E → F)} {g : E → F} (h : Burst k u x f)
    (he : ∀ y : ℋ E, Cv y x → Ev (v =ᶠ[𝓝 y] u)) (hr : g =ᶠ[𝓝 x] f) :
    Burst k v x g :=
  fun _ hy => (h _ hy).congr (he _ hy) hr

lemma post {g : F → G} (h : Burst k u x f) (hg : CAt k g (f x)) :
    Burst k (g ∘ u) x (g ∘ f) :=
  fun _ hy => (h _ hy).smooth hg

lemma seq [Axes F κ] [Fintype κ] {v : ℋ (F → G)} {g : F → G}
    (h : Burst k u x f) (hv : Burst k v (f x) g) :
    Burst k (v ∘ u) x (g ∘ f) :=
  fun _ hy => CvJet.comp (hv _ (h _ hy).val) (h _ hy)

end Burst

variable {u : ℋ (Cube (E → F))} {v : ℋ (Cube (E → G))}

namespace Chord

lemma lower (h : Chord τ k u x f) (hle : l ≤ k) : Chord τ l u x f :=
  fun i j => (h i j).lower hle

lemma ref {g : E → F} (h : Chord τ k u x f) (hr : g =ᶠ[𝓝 x] f) :
    Chord τ k u x g := by
  intro i j
  refine (h i j).cong (fun _ _ => Ev.all .rfl) ?_
  cases i <;> cases j
  · exact hr
  all_goals exact .rfl

lemma congr {v : ℋ (Cube (E → F))} (h : Chord τ k u x f)
    (he : ∀ y : ℋ E, Cv y x → ∀ i j, Ev (v i j y = u i j y)) :
    Chord τ k v x f := by
  intro i j
  refine (h i j).cong (fun y hy => Spillover.germ ?_ hy) .rfl
  intro z hz
  evt [cubeAll (he _ hz)] with H
  rw [← Cube.diff_apply, ← Cube.diff_apply,
    show (fun i j => v i j z) = _ from funext fun i => funext (H i)]

lemma prod (h : Chord τ k u x f) (hv : Chord τ k v x g) :
    Chord τ k (fun i j y => (u i j y, v i j y)) x (fun y => (f y, g y)) := by
  intro i j
  have p := (h i j).prod (hv i j)
  cases i <;> cases j <;> exact p

lemma flat {f' : ℋ (E → F)} (h : Burst k f' x f) :
    Chord τ k (fun _ _ => f') x f := by
  intro i j
  simp only [diff_const]
  cases i <;> cases j
  · exact h
  all_goals exact Burst.const cv_const

lemma fixed (h : CAt k f x) : Chord τ k (fun _ _ => f) x f := flat (.fixed h)

lemma id : Chord τ k (fun _ _ z => z) x (fun z => z) := flat .id

lemma const {a : ℋ (Cube F)} {b : F} (ha : Chime τ a b) :
    Chord τ k (fun i j _ => a i j) x (fun _ => b) := by
  intro i j
  have p := Burst.const (x := x) (k := k) (ha i j)
  cases i <;> cases j <;> exact p

lemma eval (h : Chord τ k u x f) {y : ℋ E} (hy : Cv y x) :
    Chime τ (fun i j => u i j y) (f x) := by
  intro i j
  simpa only [← Cube.diff_apply, base_eval] using (h i j _ hy).val

end Chord

/-! ## The interpolant

Each slot samples at zero or a coordinate offset by the step (`buttons`
for the pair of slots). The interpolant `sheet` is separately affine
in the two parameters; its coefficients are exactly the differences.
Thus a chord gives convergence of the sheet and its derivatives. -/

abbrev Pitch := Bool → ℝ
abbrev Keys := Pitch × Pitch

def finger : Slot → Pitch
  | none => 0
  | some i => Pi.single i 1

def buttons (t : ℝ) (i j : Slot) : Keys := t • (finger i, finger j)

def tooth : Slot → Pitch → ℝ
  | none, _ => 1
  | some i, b => b i

lemma sum_tooth {t : ℝ} (ht : t ≠ 0) (u : Slot → F) (k : Slot) :
    ∑ i, tooth i (t • finger k) • Cube.diff1 t u i = u k := by
  rw [Fintype.sum_option]
  cases k with
  | none => simp [tooth, Cube.diff1, finger]
  | some k =>
    rw [Finset.sum_eq_single k]
    · simp [tooth, Cube.diff1, finger, smul_smul, ht]
    · intro i _ h; simp [tooth, finger, h]
    · simp

def sheet {A : Type} (t : ℝ) (u : Cube (A → F)) (w : Keys × A) : F :=
  ∑ j, tooth j w.1.2 • (∑ i, tooth i w.1.1 • Cube.diff t u i j w.2)

lemma sheet_eval {A : Type} {t : ℝ} (ht : t ≠ 0) (u : Cube (A → F)) (i j) (x) :
    sheet t u (buttons t i j, x) = u i j x := by
  simp only [sheet, ← Cube.diff_apply, buttons, Prod.smul_fst, Prod.smul_snd]
  simp only [Cube.diff, sum_tooth ht]

lemma Gap.cv_buttons (τ : Gap) (i j) : Cv (buttons τ.ε i j) 0 := by
  simpa only [zero_smul] using! τ.cv.smul (cv_const (a := (finger i, finger j)))

lemma Chord.interpolates [Fintype ι] (h : Chord τ k u x f) :
    Burst k (sheet τ.ε u) (0, x) (fun w => f w.2) := by
  intro y hy
  have ht (i) (b) : CAt k (tooth i) b := by
    cases i with
    | none => exact contDiffAt_const
    | some i => change CAt k (fun y => y i) b; est
  have lim :
      (fun w : Keys × E => ∑ j, tooth j w.1.2 • ∑ i, tooth i w.1.1 • base f i j w.2)
      = (fun w => f w.2) := by
    funext w
    simp [Fintype.sum_option, base, tooth]
  rw [← lim]
  refine CvJet.sum _ fun j _ =>
    .smul ((CvJet.id hy).fst.snd.smooth (ht _ _)) (CvJet.sum _ fun i _ => ?_)
  exact .smul ((CvJet.id hy).fst.fst.smooth (ht _ _))
    (CvJet.comp (h i j _ hy.snd_nhds) (CvJet.id hy).snd)

/-! ## Reverse direction: samples -/

section
open Extensions
variable [Fintype ι]

/-- Sample a difference in any direction not affecting the limit.
Each spatial derivative of the difference converges to zero by
comparing the two secants (of the derivative and its limit). -/
lemma Burst.slide (τ : Gap) {h : ℋ (E → F)}
    (H : Burst k h x f) (d : E) (hd : ∀ y t, f (y + (t : ℝ) • d) = f y)
    (hl : l+1 ≤ k) :
    Burst l (τ.ε⁻¹ • fun y => h (y + τ.ε • d) - h y) x 0 := by
  intro y hy
  have hz : Cv (y + τ.ε • d) x := by simpa using hy.add (τ.cv.smul (cv_const (a := d)))
  have hs (n : ℕ) (hn : (n : ℕ∞) ≤ l) :
      Ev (CAt n (fun v => h (v + τ.ε • d)) y ∧ CAt n h y) := by
    have lt : (n : ℕ∞) ≤ k := by enat_omega
    evt [(H _ hz).uc n lt, (H _ hy).uc n lt] with a b
    exact ⟨a.comp y (contDiffAt_id.add contDiffAt_const), b⟩
  refine ⟨fun n hn => (hs n hn).mono fun h => contDiffAt_const.smul (h.1.sub h.2),
    contDiffAt_const, fun w hw => ?_⟩
  have lt : 1 + (w.length : ℕ∞) ≤ k := by enat_omega
  have hm : Cv (τ.ε⁻¹ • ((y + τ.ε • d)-y)) d :=
    cv_const.congr_ev (τ.ne.mono fun h => by simp [smul_smul, h])
  have a := CvJet.secant (fun _ hu => (H _ hu).pds w lt) hy hz hm
  have b := CvJet.secant (fun _ hu => CvJet.fixed (H.reg.pds w lt) hu) hy hz hm
  rw [show pds w (0 : E → F) x = 0 from pds_zero _, ← sub_self (fderiv ℝ (pds w f) x d)]
  refine Cv.congr_ev (a.sub b) ((hs _ hw).mono fun reg => ?_)
  have t : Periodic f (τ.ε • d) := fun y => hd y _
  rw [pds_const_real_smul, Pi.smul_apply, pds_sub w reg.1 reg.2, pds_comp_add_right,
    t.pds w y, sub_self, smul_zero, sub_zero]

private lemma Burst.row (τ : Gap) {h : ℋ (Pitch × E → F)}
    (H : Burst k h (0, x) (fun w => f w.2)) (hl : l+1 ≤ k) (j) :
    Burst l (fun y => Cube.diff1 τ.ε (fun q => h (τ.ε • finger q, y)) j) x
      (fun y => base (f y) none j) := by
  have b := (Burst.const (x := x) (k := l) (cv_const (a := (0 : Pitch)))).prod .id
  cases j with
  | none =>
    simp only [Cube.diff1, finger, smul_zero]
    exact b.seq (H.lower ((by simp : l ≤ l+1).trans hl))
  | some j =>
    have c := H.slide τ (finger (some j), 0) (by simp) hl
    refine (b.seq c).cong ?_ .rfl
    exact fun _ _ => Ev.all (Eventually.of_forall fun y => by simp [Cube.diff1, finger])

/-- If a family converges smoothly to a function independent of the extra
parameters, sampling it at our small parameter corners gives chords.
Difference estimates come from derivative convergence, losing two orders. -/
lemma Burst.sample (τ : Gap) {h : ℋ (Keys × E → F)}
    (H : Burst k h (0, x) (fun w => f w.2)) (hl : l+2 ≤ k) :
    Chord τ l (fun i j y => h (buttons τ.ε i j, y)) x f := by
  intro i j
  let f' (w : Pitch × E) := f w.2
  let twist (w : Pitch × Pitch × E) := ((w.2.1, w.1), w.2.2)
  have b : Burst k (h ∘ twist) (0, 0, x) (fun w => f' w.2) :=
    (Burst.fixed (f := twist) (x := (0, 0, x)) (by unfold twist; est)).seq H
  have c := b.row τ (l := l+1) (by enat_omega) j
  refine (c.row (f := fun y => base (f y) none j) τ le_rfl i).cong ?_ ?_
  · exact fun _ _ => Ev.all (Eventually.of_forall fun _ => (Cube.diff_apply ..).symm)
  · exact Eventually.of_forall fun _ => by cases i <;> cases j <;> rfl

end

/-! ## Applications, including nonlinear composition -/

namespace Chord

variable [Fintype ι]

lemma corner (h : Chord τ k u x f) (i j) : Burst k (u i j) x f := by
  have a := h.interpolates
  have b := Burst.prod (x := x) (k := k) (.const (τ.cv_buttons i j)) Burst.id
  exact (b.seq a).cong (fun _ _ => by
    evt [τ.ne] with ht; exact Eventually.of_forall fun y => (sheet_eval ht _ i j y).symm) .rfl

lemma post {g : F → G} (h : Chord τ (l+2) u x f) (hg : CAt (l+2) g (f x)) :
    Chord τ l (fun i j => g ∘ u i j) x (g ∘ f) :=
  ((h.interpolates.post hg).sample τ le_rfl).congr fun _ _ i j => by
    evt [τ.ne] with ht; simp [sheet_eval ht]

/-- Composition preserves chords, with a loss of two derivatives. -/
lemma seq [Axes F κ] [Fintype κ] {v : ℋ (Cube (F → G))} {g : F → G}
    (h : Chord τ (l+2) u x f) (hv : Chord τ (l+2) v (f x) g) :
    Chord τ l (fun i j => v i j ∘ u i j) x (g ∘ f) := by
  have a := Burst.prod (Burst.fixed (f := Prod.fst) (by est)) h.interpolates
  have b := a.seq hv.interpolates
  exact (b.sample τ le_rfl).congr fun _ _ i j => by
    evt [τ.ne] with ht; simp [sheet_eval ht]

end Chord

namespace Chime
variable {a : ℋ (Cube F)} {b : F} {a' : ℋ (Cube G)} {b' : G}

lemma center (ha : Chime τ a b) : Cv (a none none) b := ha none none

lemma flat {z : ℋ F} (h : Cv z b) : Chime τ (fun _ _ => z) b :=
  Chord.eval (x := (0 : ℝ)) (k := 0) (.flat (.const h)) cv_const

lemma prod (ha : Chime τ a b) (ha' : Chime τ a' b') :
    Chime τ (fun i j => (a i j, a' i j)) (b, b') :=
  Chord.eval (x := (0 : ℝ)) (k := 0) (.prod (.const ha) (.const ha')) cv_const

lemma post {g : F → G} (ha : Chime τ a b) (hg : CAt 2 g b) :
    Chime τ (fun i j => g (a i j)) (g b) :=
  ((Chord.const (x := (0 : ℝ)) ha).post (l := 0) (g := g)
    (by simpa using hg)).eval cv_const

lemma clm (ha : Chime τ a b) (L : F →L[ℝ] G) :
    Chime τ (fun i j => L (a i j)) (L b) := ha.post L.contDiff.contDiffAt

lemma corner (ha : Chime τ a b) (i j) : Cv (a i j) b :=
  ((Chord.const (x := (0 : ℝ)) (k := 0) ha).corner i j _ cv_const).val

lemma congr {y : ℋ (Cube F)} (ha : Chime τ a b)
    (he : ∀ i j, Ev (y i j = a i j)) :
    Chime τ y b :=
  fun i j => (ha i j).congr_ev ((cubeAll he).mono fun h =>
    congrArg (fun c => Cube.diff τ.ε c i j) (funext fun i => funext fun j => (h i j).symm))

lemma fixed (z : F) : Chime τ (fun _ _ => z) z := flat cv_const

lemma add {a' : ℋ (Cube F)} {b' : F} (ha : Chime τ a b) (ha' : Chime τ a' b') :
    Chime τ (fun i j => a i j + a' i j) (b+b') :=
  (post (g := fun z : F × F => z.1 + z.2) (ha.prod ha') (by est) :)

lemma smul {r : ℋ (Cube ℝ)} {r₀ : ℝ} (hr : Chime τ r r₀) (ha : Chime τ a b) :
    Chime τ (fun i j => r i j • a i j) (r₀ • b) :=
  (post (g := fun z : ℝ × F => z.1 • z.2) (hr.prod ha) (by est) :)

lemma apply {m : ℋ (Cube (F →L[ℝ] G))} {m₀ : F →L[ℝ] G}
    (hm : Chime τ m m₀) (ha : Chime τ a b) :
    Chime τ (fun i j => m i j (a i j)) (m₀ b) :=
  (post (g := fun z : (F →L[ℝ] G) × F => z.1 z.2) (hm.prod ha) (by est) :)

variable {c : ℋ (Cube (F × G))} {z : F × G}

lemma fst (h : Chime τ c z) : Chime τ (fun i j => (c i j).1) z.1 :=
  h.clm (ContinuousLinearMap.fst ℝ _ _)

lemma snd (h : Chime τ c z) : Chime τ (fun i j => (c i j).2) z.2 :=
  h.clm (ContinuousLinearMap.snd ℝ _ _)

lemma pi {A : Type} [Fintype A] {v : ℋ (Cube (A → F))} {y : A → F}
    (h : ∀ x, Chime τ (fun i j => v i j x) (y x)) :
    Chime τ v y := by
  intro i j
  refine tendsto_pi_nhds.mpr fun x => ?_
  simpa only [← Cube.diff_apply, base_eval] using h x i j

/-- Sample by a varying bounded operator (unit bound suffices for us).
As the samples vary, only need them to converge at the limiting value `b`. -/
lemma sample (h : Chime τ a b) (L : ℋ (F →L[ℝ] G))
    (hl : Ev (∀ x, ‖L x‖ ≤ ‖x‖)) {y} (hy : Cv (L b) y) :
    Chime τ (fun i j => L (a i j)) y := by
  intro i j
  have hv : Cv (L (base b i j)) (base y i j) := by
    cases i <;> cases j
    · exact hy
    all_goals simp only [base, map_zero]; exact cv_const
  simp only [diff_clm]
  apply hv.congr_dist
  have h0 : Cv (dist (base b i j) (Cube.diff τ.ε a i j)) 0 := by
    simpa using (cv_const (a := base b i j)).dist (h i j)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  evt [hl]
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hl _

end Chime

/-! ## Component derivatives -/

omit [Axes E ι] in
lemma diff_fderiv (t : ℝ) {a : Cube (E → F)}
    (h : ∀ i j, DifferentiableAt ℝ (a i j) x) (i j) :
    HasFDerivAt (Cube.diff t a i j)
      (Cube.diff t (fun i j => fderiv ℝ (a i j) x) i j) x :=
  diff_rel (fun f d => HasFDerivAt f d x)
    (fun ha hb c => (ha.sub hb).const_smul c)
    (fun i j => (h i j).hasFDerivAt) i j

lemma diff_pds {a : Cube (E → F)} (t : ℝ) (w : List ι)
    (h : ∀ i j, CAt w.length (a i j) x) (i j) :
    CAt w.length (Cube.diff t a i j) x ∧
      pds w (Cube.diff t a i j) x = Cube.diff t (fun p q => pds w (a p q) x) i j := by
  refine diff_rel (fun f y => CAt w.length f x ∧ pds w f x = y) ?_
    (fun i j => ⟨h i j, rfl⟩) i j
  rintro a b _ _ ⟨ha, rfl⟩ ⟨hb, rfl⟩ c
  refine ⟨contDiffAt_const.smul (ha.sub hb), ?_⟩
  change pds w (c • fun z => a z - b z) x = _
  rw [pds_const_real_smul, Pi.smul_apply, pds_sub w ha hb]

lemma diff_reg {a : Cube (E → F)} (t : ℝ) (h : ∀ i j, CAt k (a i j) x) (i j) :
    CAt k (Cube.diff t a i j) x :=
  diff_rel (v := a) (fun f _ => CAt k f x)
    (fun ha hb _ => contDiffAt_const.smul (ha.sub hb)) h i j

lemma base_pds (w : List ι) (i j) :
    pds w (base f i j) x = base (pds w f x) i j := by
  cases i <;> cases j
  · rfl
  all_goals exact pds_zero w

namespace Chord

/-- To obtain a chord, besides regularity, it suffices that all the
spatial derivatives are chimes, throughout the monad. -/
lemma of_pds (hr : CAt k f x)
    (hu : ∀ y : ℋ E, Cv y x → ∀ i j, UCAt k (u i j) y)
    (hc : ∀ y : ℋ E, Cv y x → ∀ w : List ι, w.length ≤ k →
      Chime τ (fun i j => pds w (u i j) y) (pds w f x)) :
    Chord τ k u x f := by
  intro i j y hy
  have all (n : ℕ) (hn : n ≤ k) : Ev (∀ i j, CAt n (u i j) y) :=
    cubeAll fun i j => hu y hy i j n hn
  refine ⟨fun n hn => (all n hn).mono fun h => diff_reg _ h i j, ?_, ?_⟩
  · cases i <;> cases j
    · exact hr
    all_goals exact contDiffAt_const
  · intro w hw
    rw [base_pds]
    exact (hc y hy w hw i j).congr_ev ((all _ hw).mono fun h => (diff_pds _ _ h i j).2.symm)

lemma reg (h : Chord τ k u x f) : CAt k f x := (h none none).reg

lemma clm (h : Chord τ k u x f) (L : F →L[ℝ] G) :
    Chord τ k (fun p q => L ∘ u p q) x (L ∘ f) := by
  intro i j y hy
  refine ((h i j y hy).clm L).congr (Ev.all (Eventually.of_forall fun z => ?_))
    (Eventually.of_forall fun z => ?_)
  · simp only [← Cube.diff_apply, comp_apply, diff_clm]
  · cases i <;> cases j <;> simp [base]

lemma fst {v : ℋ (Cube (E → F × G))} {g : E → F × G} (h : Chord τ k v x g) :
    Chord τ k (fun i j y => (v i j y).1) x (fun y => (g y).1) :=
  h.clm (ContinuousLinearMap.fst ℝ _ _)

lemma snd {v : ℋ (Cube (E → F × G))} {g : E → F × G} (h : Chord τ k v x g) :
    Chord τ k (fun i j y => (v i j y).2) x (fun y => (g y).2) :=
  h.clm (ContinuousLinearMap.snd ℝ _ _)

variable [Fintype ι]

lemma apply {m : ℋ (Cube (E → F →L[ℝ] G))} {m₀ : E → F →L[ℝ] G}
    (hm : Chord τ (k+2) m x m₀) (h : Chord τ (k+2) u x f) :
    Chord τ k (fun i j y => m i j y (u i j y)) x (fun y => m₀ y (f y)) :=
  ((hm.prod h).post (g := fun z => z.1 z.2) (by est) :)

lemma fderiv' (h : Chord τ k u x f) (hl : l+1 ≤ k) :
    Chord τ l (fun p q => fderiv ℝ (u p q)) x (fderiv ℝ f) := by
  intro i j y hy
  refine ((h i j y hy).fderivJet hl).congr (Spillover.germ ?_ hy) ?_
  · intro z hz
    evt [cubeAll fun i j => (h.corner i j z hz).uc.diff (by enat_omega)] with H
    symm; rw [← Cube.diff_apply]
    exact (diff_fderiv _ H i j).fderiv
  · cases i <;> cases j <;> simp [base]

lemma pd' (h : Chord τ k u x f) (i : ι) (hl : l+1 ≤ k) :
    Chord τ l (fun p q => pd i (u p q)) x (pd i f) :=
  (h.fderiv' hl).clm (ContinuousLinearMap.apply ℝ F (axis E i))

end Chord

section Hamilton
open Ray
variable {n : ℕ}

/-- Linear map turning the derivative into a slice Hamiltonian vector field. -/
def curl : (ℝ × Phase n →L[ℝ] ℝ) →L[ℝ] Phase n :=
  let test i := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), axis (Phase n) i)
  .prod (.pi fun i => test (.inr i)) (.pi fun i => -test (.inl i))

variable {φ : ℝ × Phase n → ℝ} {z : ℝ × Phase n}

lemma curl_eq (h : DifferentiableAt ℝ φ z) :
    hamil (fun p => φ (z.1, p)) z.2 = curl (fderiv ℝ φ z) := by
  apply Prod.ext
  · exact funext fun i => fderiv_right h _
  · exact funext fun i => congrArg Neg.neg (fderiv_right h _)

lemma Chord.hamilton {a : ℋ (Cube (ℝ × Phase n → ℝ))}
    (h : Chord τ k a z φ) (hl : l+1 ≤ k) :
    Chord τ l (fun i j y => hamil (fun p => a i j (y.1, p)) y.2) z
      (fun y => hamil (fun p => φ (y.1, p)) y.2) := by
  have hb : 1 ≤ k := le_add_self.trans hl
  have hv := (h.fderiv' hl).clm curl
  refine (hv.ref ?_).congr (fun y hy i j =>
    ((h.corner i j y hy).uc.diff hb).mono curl_eq)
  exact ((h.reg.lower hb).eventually (by simp)).mono fun _ g => curl_eq (CAt.diff g le_rfl)

end Hamilton

/-! ## Stability of flows -/

section
open Ode
variable [Fintype ι] {a b : ℝ} {w : ℝ → E → E}

/-- Specialization of ODE smooth stability. -/
lemma follow {v : ℋ (ℝ → E → E)}
    (hk : 1 ≤ k) (hw : Flows w a b x)
    (h : ∀ r ∈ uIcc a b, Burst k (uncurry v) (r, flow w a r x) (uncurry w)) :
    (∀ z : ℋ (ℝ × ℝ × E), Cv z (a, b, x) → Ev (Flows v z.1 z.2.1 z.2.2)) ∧
    Burst k (fun z => flow v z.1 z.2.1 z.2.2) (a, b, x)
      (fun z => flow w z.1 z.2.1 z.2.2) := by
  have H (z : ℋ (ℝ × ℝ × E)) (hz : Cv z (a, b, x)) :=
    cvJet_flow_of_family (v := v) hk hw hz.fst_nhds hz.snd_nhds.fst_nhds hz.snd_nhds.snd_nhds
      (fun _ _ _ hr ht _ hx => h _ hr _ (ht.prodMk_nhds hx))
  exact ⟨fun z hz => (H z hz).1, fun z hz => (H z hz).2⟩

omit [Fintype ι] [Axes E ι] in
lemma follow_aux {v : ℝ → Keys × E → Keys × E} {p : Keys}
    (h : ∀ t y, v t (p, y) = (0, w t y))
    (hw : Flows w a b x) (hv : Flows v a b (p, x)) :
    flow v a b (p, x) = (p, flow w a b x) := by
  refine hv.flow_of_sol (z := fun t => (p, flow w a t x)) (fun r hr => ?_) (by simp)
  rw [h]; exact (hasDerivWithinAt_const ..).prodMk (hw.sol _ hr).2

/-- Chords for flows on compact arcs. Interpolate the velocities; we
get jet convergence in the auxiliary parameters too. Flow on the
enlarged phase space (auxiliary parameters constant). Ordinary smooth
stability applies there; sampling in those parameters recovers the
original flows by uniqueness. -/
theorem ride [CompleteSpace E] {v : ℋ (Cube (ℝ → E → E))} (hw : Flows w a b x)
    (h : ∀ r ∈ uIcc a b,
      Chord τ (k+2) (fun i j => uncurry (v i j)) (r, flow w a r x) (uncurry w)) :
    Chord τ k (fun i j z => flow (v i j) z.1 z.2.1 z.2.2)
      (a, b, x) (fun z => flow w z.1 z.2.1 z.2.2) := by
  let W : ℝ → Keys × E → Keys × E := fun t z => (0, w t z.2)
  let V : ℋ (ℝ → Keys × E → Keys × E) :=
    fun t z => (0, sheet τ.ε (fun i j => uncurry (v i j)) (z.1, t, z.2))
  have H (r) (hr : r ∈ uIcc a b) :
      Burst (k+2) (uncurry V) (r, 0, flow w a r x) (uncurry W) := by
    have h0 : CAt (k+2) (fun z => (z.2.1, z.1, z.2.2))
        (r, (0 : Keys), flow w a r x) := by est
    exact (Burst.const cv_const).prod ((Burst.fixed h0).seq (h r hr).interpolates)
  have hk : 1 ≤ k+2 := by enat_omega
  have hw' : Flows W a b (0, x) :=
    ⟨fun r => (0, flow w a r x),
     fun _ hr => ⟨regular_of_contDiffAt ((H _ hr).reg.lower hk) (by norm_num),
       (hasDerivWithinAt_const ..).prodMk (hw.sol _ hr).2⟩, by simp⟩
  obtain ⟨ex, hd⟩ := follow hk hw' (fun r hr => by
    rw [follow_aux (fun _ _ => rfl) (hw.mono hr) (hw'.mono hr)]
    exact H r hr)
  let lift (z : Keys × ℝ × ℝ × E) := (z.2.1, z.2.2.1, z.1, z.2.2.2)
  have hl : CAt (k+2) lift (0, a, b, x) := by unfold lift; est
  have hb : Burst (k+2)
      (fun z => (flow V z.2.1 z.2.2.1 (z.1, z.2.2.2)).2)
      (0, a, b, x) (fun z => flow w z.2.1 z.2.2.1 z.2.2.2) := by
    refine (((Burst.fixed hl).seq hd).post (g := Prod.snd) (by est)).cong
      (fun _ _ => Ev.all .rfl) ?_
    filter_upwards [hl.continuousAt.eventually hw'.eventually,
      (continuous_snd.continuousAt (x := ((0 : Keys), a, b, x))).eventually hw.eventually]
      with z h1 h2
    exact (congrArg Prod.snd (follow_aux (fun _ _ => rfl) h2 h1)).symm
  refine (hb.sample τ le_rfl).congr fun z hz i j => ?_
  have hh := (follow hk hw (fun _ hr => (h _ hr).corner i j)).1 z hz
  evt [τ.ne, hh, ex _ (Cv.post ((τ.cv_buttons i j).prodMk_nhds hz) hl.continuousAt)] with ne hw hv
  exact (congrArg Prod.snd (follow_aux (fun _ _ => by simp [V, sheet_eval ne]) hw hv)).symm

end

/-! ## Integration -/

section
open MeasureTheory

lemma diff_integral {A : Type} [MeasurableSpace A] {μ : Measure A}
    {u : Cube (A → F)} (h : ∀ i j, Integrable (u i j) μ) (t : ℝ) (i j) :
    Integrable (Cube.diff t u i j) μ ∧
      Cube.diff t (fun p q => ∫ x, u p q x ∂μ) i j = ∫ x, Cube.diff t u i j x ∂μ := by
  refine diff_rel (fun f a => Integrable f μ ∧ a = ∫ x, f x ∂μ)
    ?_ (fun p q => ⟨h p q, rfl⟩) i j
  rintro a b _ _ ⟨ha, rfl⟩ ⟨hb, rfl⟩ c
  refine ⟨(ha.sub hb).smul c, ?_⟩
  simp only [Pi.smul_apply, Pi.sub_apply, integral_smul, integral_sub ha hb]

lemma chime_integral {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {S : Set A} (hS : ∀ᵐ z ∂μ, z ∈ S) {u : ℋ (Cube (A → F))}
    (hu : Ev (∀ i j, Integrable (u i j) μ))
    (h : ∀ z : ℋ A, Ev (z ∈ S) → Chime τ (fun i j => u i j z) 0) :
    Chime τ (fun i j => ∫ z, u i j z ∂μ) 0 := by
  intro i j
  rw [base_zero, ← integral_zero (μ := μ) (G := F)]
  refine Cv.congr_ev ?_ (hu.mono fun h => (diff_integral h _ i j).2.symm)
  apply cv_integral_finite_of_close hS (hu.mono fun h => (diff_integral h _ i j).1)
    (integrable_zero ..)
  intro z hz
  simpa only [base_zero, ← Cube.diff_apply, Pi.zero_apply, sub_zero] using h z hz i j

variable [Fintype ι] [CompleteSpace F] [Axes G κ] [Fintype κ]
  [MeasurableSpace G] [BorelSpace G]

/-- Integrate a chord over a compact auxiliary parameter set. -/
lemma Chord.integral {S : Set G} (hS : IsCompact S)
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {u : ℋ (Cube (E × G → F))} {f : E × G → F}
    (h : ∀ z ∈ S, Chord τ k u (x, z) f) :
    Chord τ k (fun i j y => ∫ z in S, u i j (y, z) ∂μ) x (fun y => ∫ z in S, f (y, z) ∂μ) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have ae := ae_restrict_mem (μ := μ) hS.measurableSet
  have hint (y : ℋ E) (hy : Cv y x) :
      Ev (∀ i j, IntegrableOn (fun z => u i j (y, z)) S μ) :=
    cubeAll fun i j => (cvJet_integral_compact (f₀ := Function.curry f)
      (f := Function.curry (u i j)) hS ae
      fun z hz _ _ hp => (h z hz).corner i j _ (hy.prodMk_nhds hp)).1
  intro i j y hy
  refine (cvJet_integral_compact (f₀ := Function.curry (base f i j))
    (f := Function.curry (Cube.diff τ.ε u i j)) hS ae
    (fun z hz _ _ hp => h z hz i j _ (hy.prodMk_nhds hp))).2.congr (Spillover.germ ?_ hy) ?_
  · intro y hy
    evt [hint y hy] with hu
    rw [← Cube.diff_apply, (diff_integral hu τ.ε i j).2]
    simp only [Function.curry, ← Cube.diff_apply]
  · exact Eventually.of_forall fun _ => by cases i <;> cases j <;> simp [base]

lemma Chord.integrate_zero {S : Set G} (hS : IsCompact S)
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {u : ℋ (Cube (E × G → F))}
    (h : ∀ z ∈ S, Chord τ k u (x, z) 0) :
    Chord τ k (fun i j y => ∫ z in S, u i j (y, z) ∂μ) x 0 := by
  exact (integral hS h).ref (Eventually.of_forall fun _ => by simp)

end

/-! ## Stable powers

On the unit ball, all powers together are a smooth function into
`ℓ¹` (given directly by a convergent power series). Thus these
sequences of powers inherit the chime property. Sampling at an
infinite index now automatically gives limits zero, even for the
differences. For general stable elements, group into blocks.
-/

namespace Powers
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma powers_lp :
    ∃ f : A → lp (fun _ : ℕ => A) 1, ∀ x, ‖x‖ < 1 → CAt 2 f x ∧ ∀ n, f x n = x^n := by
  let p : FormalMultilinearSeries ℝ A (lp (fun _ : ℕ => A) 1) := fun n =>
    (lp.singleContinuousLinearMap ℝ (fun _ => A) 1 n).compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A)
  have hr : 1 ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) (max 1 ‖(1 : A)‖) fun n => ?_
    rw [NNReal.coe_one, one_pow, mul_one]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        ContinuousMultilinearMap.norm_mkPiAlgebraFin_le)
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simp [lp.norm_single]
  refine ⟨p.sum, fun x hx => ?_⟩
  have hm : x ∈ Metric.eball 0 p.radius := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_one.mpr hx).trans_le hr
  refine ⟨(p.analyticOnNhd x hm).contDiffAt, fun n => ?_⟩
  have h := (lp.evalCLM ℝ (fun _ => A) 1 n).hasSum (p.hasSum hm)
  refine h.tsum_eq.symm.trans ?_
  change ∑' k, p k (fun _ => x) n = x^n
  simp [p, lp.single_apply, Pi.single_apply]

private lemma contract {a : ℋ (Cube A)} {b : A}
    (ha : Chime τ a b) (hb : ‖b‖ < 1)
    {n : ℋ ℕ} (hn : Follows n atTop) :
    Chime τ (fun i j => a i j ^ n) 0 := by
  obtain ⟨f, hf⟩ := powers_lp (A := A)
  have hv := ha.post (hf b hb).1
  have hy : Cv (f b n) 0 := (lp.memℓp (f b)).summable_of_one.tendsto_atTop_zero.comp hn
  have c := hv.sample (lp.evalCLM ℝ _ 1 n) (.all fun _ => lp.norm_apply_le_norm one_ne_zero ..) hy
  refine c.congr fun i j => ?_
  evt [(ha.corner i j).norm.eventually (gt_mem_nhds hb)] with h
  exact ((hf _ h).2 n).symm

/-- Powers with exponent going to infinity, for a chime whose standard
limit has decaying powers. -/
theorem vanish {a : ℋ (Cube A)} {b : A}
    (ha : Chime τ a b) (hb : ∃ k : ℕ, 0 < k ∧ ‖b^k‖ < 1)
    {n : ℋ ℕ} (hn : Follows n atTop) :
    Chime τ (fun i j => a i j ^ n) 0 := by
  obtain ⟨k, hk, hb⟩ := hb
  have dn : Follows (n/k) atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    exact (hn.eventually (eventually_ge_atTop (m*k))).mono fun _ hi =>
      (Nat.le_div_iff_mul_le hk).mpr hi
  obtain ⟨r, _, cr⟩ := Ev.exists_mem_const (finite_lt_nat k) (.all (Nat.mod_lt n hk))
  have pow (k : ℕ) : Chime τ (fun i j => a i j ^ k) (b^k) :=
    (ha.post (g := fun z => z ^ k) (contDiffAt_id.pow k) :)
  have hd := ((contract (pow k) hb dn).prod (pow r)).post (g := fun z => z.1*z.2) (by est)
  simp only [zero_mul] at hd
  refine hd.congr fun i j => ?_
  evt [cr]
  rw [← cr, ← pow_mul, ← pow_add, Nat.div_add_mod]

end Powers

end

/-! ## Changing the step -/

/-- Difference order. -/
def count (i j : Slot) : ℕ :=
  match i, j with
  | none, none => 0
  | some _, some _ => 2
  | _, _ => 1

lemma count_le (i j) : count i j ≤ 2 := by cases i <;> cases j <;> simp [count]

lemma count_pos {i j} (h : i ≠ none ∨ j ≠ none) : 1 ≤ count i j := by
  cases i <;> cases j
  · simp at h
  all_goals simp [count]

lemma diff_resize {A : Type} [AddCommGroup A] [Module ℝ A]
    (t r : ℝ) (a : Cube A) (i j) :
    Cube.diff (t/r) a i j = r ^ (count i j) • Cube.diff t a i j := by
  cases i <;> cases j <;>
    simp only [Cube.diff, Cube.diff1, count, show (t/r)⁻¹ = r * t⁻¹ by rw [inv_div, div_eq_mul_inv],
      pow_zero, one_smul, pow_one, sq, ← smul_sub, smul_smul]
  rw [mul_mul_mul_comm]

variable {K : Scale} {δ : ℋ ℝ}

/-- A slow step-inflation test. -/
structure Rest (K : Scale) (δ : ℋ ℝ) where
  ρ : ℋ ℝ
  tiny : K.Negl ρ
  ne : Ev (δ / ρ ≠ 0)
  cv : Cv (δ / ρ) 0

def Rest.τ (r : Rest K δ) : Gap := ⟨_, r.ne, r.cv⟩

/-- There are such tests with ratio vanishing as slowly as desired,
even cubed (we absorb up to two differences and one more factor). -/
lemma exists_rest (hs : IsStep K δ) {a : ℋ ℝ} (ha : K.Negl a) :
    ∃ r : Rest K δ, ordinary.Dom a (r.ρ ^ 3) := by
  let ρ : ℋ ℝ := (max δ |a|) ^ (1/3 : ℝ)
  have ht : K.Negl ρ := by unfold ρ; dominance only [ha, hs.negl, hs.positive]
  have ne : Ev (δ / ρ ≠ 0) := by evt [hs.positive]; unfold ρ; positivity
  have cv : Cv (δ / ρ) 0 := cv_zero_iff.mpr (by unfold ρ; dominance only [ha, hs.negl, hs.positive])
  have dom : ordinary.Dom a (ρ ^ 3) := by unfold ρ; dominance only [hs.positive]
  exact ⟨⟨ρ, ht, ne, cv⟩, dom⟩

lemma resting (hs : IsStep K δ) : Nonempty (Rest K δ) := by
  obtain ⟨r, _⟩ := exists_rest hs hs.negl
  exact ⟨r⟩

/-- Detect polynomial bounds by testing arbitrary rests. If a difference
were super-polynomial, choose one with a sufficiently slow ratio. -/
lemma cube_of_rest (hs : IsStep K δ) {z : ℋ (Cube F)}
    (h : ∀ r : Rest K δ, Chime r.τ (fun i j => r.ρ • z i j) 0) :
    CubeModt K δ z := by
  intro i j
  change K.Modt (Cube.diff δ z i j)
  by_contra hn
  have ht : K.Negl ‖Cube.diff δ z i j‖⁻¹ := by dominance only [hn]
  obtain ⟨r, hr⟩ := exists_rest hs ht
  have c := h r i j
  simp only [base_zero, Cube.diff_smul, Rest.τ, diff_resize, cv_zero_iff] at c
  dominance only [c, hn, hr, r.tiny, count_le i j]

lemma Rest.chime (r : Rest K δ) {z : ℋ (Cube F)} {a : F}
    (h : CubeModt K δ z) (hc : Cv (z none none) a) :
    Chime r.τ z a := by
  intro i j
  by_cases ho : i ≠ none ∨ j ≠ none
  · have hi : K.Modt (Cube.diff δ z i j) := h i j
    simp only [base_off _ ho, τ, diff_resize, cv_zero_iff]
    dominance only [r.tiny, hi, count_pos ho]
  · push Not at ho; obtain ⟨rfl, rfl⟩ := ho
    exact hc

/-- For finitely many inputs we may take an enlargement which itself is
polynomial, uniform for all later operations on their Chimes. -/
def inflate (hs : IsStep K δ) (a : ℝ) : Gap where
  ε := δ / K.val ^ (-a)
  ne := by evt [hs.positive]; exact div_ne_zero (by positivity) (Real.rpow_pos_of_pos K.pos _).ne'
  cv := cv_zero_iff.mpr (by dominance only [hs.negl])

lemma inflatable (hs : IsStep K δ) {z : ℋ (Cube F)} {b : F}
    (h : CubeModt K δ z) (hc : Cv (z none none) b) :
    ∀ᶠ a in atTop, Chime (inflate hs a) z b := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases ho : i ≠ none ∨ j ≠ none
  · obtain ⟨d, hd : K.Bd d (Cube.diff δ z i j)⟩ := h i j
    filter_upwards [eventually_gt_atTop d, eventually_gt_atTop 0] with a ha ha'
    simp only [base_off _ ho, inflate, diff_resize, cv_zero_iff]
    dominance only [hd, ha, ha', count_pos ho]
  · push Not at ho; obtain ⟨rfl, rfl⟩ := ho
    exact Eventually.of_forall fun _ => hc

variable {x : E} {f : E → F} {u : ℋ (Cube (E → F))}

lemma tiny_burst {U : Set E} {g : ℋ (E → F)} {r : ℋ ℝ}
    (hr : K.Negl r) (h : Poly K U g) (hx : U ∈ 𝓝 x) :
    Burst ⊤ (r • g) x 0 := by
  obtain ⟨b, h⟩ := h
  intro y hy
  refine ⟨fun n hn => ((h.sym _ (hy.ev hx)).uc n hn).mono fun h => contDiffAt_const.smul h,
    contDiffAt_const, fun w _ => ?_⟩
  simp only [pds_const_real_smul, Pi.smul_apply, show pds w (0 : E → F) x = 0 from pds_zero w]
  exact cv_zero_iff.mpr (by dominance only [hr, (h.pds w).val (hy.ev hx)])

/-- Given cube-polynomial bounds and central agreement, we automatically
have chords at inflated step (negligible ratio `ρ`). -/
lemma Rest.chord (r : Rest K δ) (h : ∀ᶠ U in patches x, CubePoly K δ U u)
    (e : Ev (u none none = f)) :
    Chord r.τ ⊤ u x f := by
  obtain ⟨U, ho, hx, h⟩ := get_patch h
  intro i j
  have hi := h i j
  by_cases ho' : i ≠ none ∨ j ≠ none
  · simp only [base_off _ ho', τ, diff_resize]
    exact tiny_burst (by dominance only [r.tiny, count_pos ho']) hi (ho.mem_nhds hx)
  · push Not at ho'; obtain ⟨rfl, rfl⟩ := ho'
    obtain ⟨_, hb⟩ := hi
    have cf : CAt ⊤ f x := Ev.const_iff.mp (by
      evt [e, hb.smooth] with e h
      simpa only [← e] using! h x hx)
    exact (Burst.fixed cf).cong (fun _ _ => e.mono fun e => by rw [← e]; exact .rfl) .rfl

/-! ## Weak estimates

To control cube differences of distributions against varying-frequency
tests, we use an auxiliary class testing on *vanishing* chords.
-/

open MeasureTheory Weak

/-- Vanishing tests, with fixed compact support inside U. -/
structure Brush (τ : Gap) (U : Set E) (φ : ℋ (Cube (E → F))) : Prop where
  compact : ∃ S, IsCompact S ∧ S ⊆ U ∧ Ev (∀ i j, Test S (φ i j))
  chord (x : E) : Chord τ ⊤ φ x 0

/-- Vanishing against any brush, as a chime. Stable under differential
operators with chording smooth coefficients. -/
structure Whisper [MeasureSpace E] (τ : Gap) (U : Set E) (v : ℋ (𝒲 (Cube (E → F)))) : Prop where
  valid : Ev (∀ i j, Valid U (v i j))
  chime {φ : ℋ (Cube (E → ℝ))} :
    Brush τ U φ → Chime τ (fun i j => pair (v i j) (φ i j)) 0

variable {τ : Gap} {U S : Set E}

section
open scoped Sat.Tactic
namespace Brush
variable {φ : ℋ (Cube (E → F))}

lemma test (h : Brush τ U φ) : Ev (∀ i j, Test U (φ i j)) :=
  let ⟨_, _, hs, ht⟩ := h.compact
  ht.mono fun h i j => (h i j).mono hs

lemma mono (h : Brush τ S φ) (hs : S ⊆ U) : Brush τ U φ :=
  let ⟨_, hc, ht, hg⟩ := h.compact
  ⟨⟨_, hc, ht.trans hs, hg⟩, h.chord⟩

lemma make (hc : IsCompact S) (hs : S ⊆ U) (ht : Ev (∀ i j, Test S (φ i j)))
    (h : ∀ x ∈ S, Chord τ ⊤ φ x 0) :
    Brush τ U φ := by
  refine ⟨⟨_, hc, hs, ht⟩, fun x => ?_⟩
  by_cases hx : x ∈ S
  · exact h x hx
  refine (Chord.const (x := x) (Chime.fixed 0)).congr (fun y hy i j => ?_)
  evt [ht, hy.ev (hc.isClosed.isOpen_compl.mem_nhds hx)] with ht hy
  exact not_not.mp (mt (ht i j).mem hy)

lemma pd' [Fintype ι] (h : Brush τ U φ) (d : ι) : Brush τ U (fun i j => pd d (φ i j)) :=
  let ⟨_, hc, hs, ht⟩ := h.compact
  ⟨⟨_, hc, hs, ht.mono fun h i j => (h i j).pd d⟩,
    fun x => ((h.chord x).pd' d le_top).ref (Eventually.of_forall fun _ => by simp [pd])⟩

end Brush

/-- Admissible smooth coefficients: chords and also eventual smoothness. -/
structure Gloss (τ : Gap) (U : Set E) (u : ℋ (Cube (E → F))) (f : E → F) : Prop where
  smooth : Ev (∀ i j, COn ⊤ (u i j) U)
  chord (x : E) : x ∈ U → Chord τ ⊤ u x f

lemma Gloss.mono (h : Gloss τ U u f) (hs : S ⊆ U) : Gloss τ S u f :=
  ⟨h.smooth.mono (fun h i j x hx => h i j x (hs hx)), fun x hx => h.chord x (hs hx)⟩

private lemma Gloss.clm (h : Gloss τ U u f) (L : F →L[ℝ] G) :
    Gloss τ U (fun i j => L ∘ u i j) (L ∘ f) :=
  ⟨h.smooth.mono (fun h i j x hx => L.contDiff.contDiffAt.comp x (h i j x hx)),
    fun x hx => (h.chord x hx).clm L⟩

lemma Brush.smul [Fintype ι] {φ : ℋ (Cube (E → F))} (h : Brush τ U φ)
    {r : ℋ (Cube (E → ℝ))} {r₀} (hr : Gloss τ U r r₀) :
    Brush τ U (fun i j y => r i j y • φ i j y) := by
  obtain ⟨S, hc, hs, ht⟩ := h.compact
  refine make hc hs ?_ (fun x hx => ?_)
  · evt [ht, (hr.mono hs).smooth] with ht hr
    exact fun i j => (ht i j).smul (hr i j)
  · have p := (hr.chord x (hs hx)).prod (h.chord x)
    refine (p.post (l := ⊤) (g := fun z => z.1 • z.2) (by est)).ref ?_
    exact Eventually.of_forall fun y => by simp

variable [FDReal E] [Fintype ι] [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
  [FDReal F] [FDReal G]
  {w : ℋ (𝒲 (Cube (E → F)))}

namespace Whisper
variable {v' : ℋ (𝒲 (Cube (E → F)))}

lemma mono (h : Whisper τ U w) (hs : S ⊆ U) : Whisper τ S w :=
  ⟨h.valid.mono (fun h i j => (h i j).mono hs), fun ht => h.chime (ht.mono hs)⟩

lemma clm (h : Whisper τ U w) (L : F →L[ℝ] G) :
    Whisper τ U (fun i j y => L (w i j y)) where
  valid := h.valid.mono fun h i j => (h i j).clm L
  chime ht := by
    have c := (h.chime ht).clm L
    rw [map_zero] at c
    refine c.congr fun i j => ?_
    evt [h.valid, ht.test] with hv ht
    exact (hv i j).pair_clm L (ht i j)

lemma add (h : Whisper τ U w) (g : Whisper τ U v') :
    Whisper τ U (fun i j => w i j + v' i j) where
  valid := by
    evt [h.valid, g.valid] with hv gv
    exact fun i j => (hv i j).add (gv i j)
  chime ht := by
    have c := (h.chime ht).add (g.chime ht)
    rw [add_zero] at c
    refine c.congr fun i j => ?_
    evt [h.valid, g.valid, ht.test] with hv gv ht
    exact (hv i j).pair_add (gv i j) (ht i j)

lemma smul (h : Whisper τ U w) {r : ℋ (Cube (E → ℝ))} {r₀} (hr : Gloss τ U r r₀) :
    Whisper τ U (fun i j y => r i j y • w i j y) where
  valid := by
    evt [h.valid, hr.smooth] with hv hr
    exact fun i j => (hv i j).smul (hr i j)
  chime ht := by
    refine (h.chime (ht.smul hr)).congr fun i j => ?_
    evt [h.valid, hr.smooth, ht.test] with hv hr ht
    exact (hv i j).pair_smul (hr i j) (ht i j)

lemma congr (h : Whisper τ U w) (hu : IsOpen U)
    (he : Ev (∀ i j [Tick], EqOn (w i j) (v' i j) U)) :
    Whisper τ U v' where
  valid := by
    evt [h.valid, he] with h he
    exact fun i j => (h i j).congr fun x hx => (he i j).eventuallyEq_of_mem (hu.mem_nhds hx)
  chime ht := by
    refine (h.chime ht).congr fun i j => ?_
    evt [ht.test, he] with ht he
    symm; exact pair_congr (@he i j) (ht i j)

/-- Apply a chording coefficient, via a basis expansion in operator space. -/
lemma act (h : Whisper τ U w) {a : ℋ (Cube (E → F →L[ℝ] G))} {f₀} (ha : Gloss τ U a f₀) :
    Whisper τ U (fun i j x => a i j x (w i j x)) := by
  let := Axes.ofBasis (Module.finBasis ℝ (F →L[ℝ] G))
  let b := axis (F →L[ℝ] G)
  let v k : ℋ (𝒲 (Cube (E → G))) := fun i j x => Axes.coord k (a i j x) • b k (w i j x)
  have hs := Finset.sum_induction (s := Finset.univ) v (Whisper τ U)
    (fun _ _ => add) (h.clm 0) (fun k _ => (h.clm (b k)).smul (ha.clm (Axes.coord k)))
  convert hs using 1
  funext _ _ i j x
  simp only [Finset.sum_apply]
  conv_lhs => rw [← Axes.expansion (a i j x), _root_.sum_apply]
  rfl

lemma neg (h : Whisper τ U w) :
    Whisper τ U (fun i j => -(w i j)) :=
  h.clm (-ContinuousLinearMap.id ℝ F)

lemma sub (h : Whisper τ U w) (g : Whisper τ U v') :
    Whisper τ U (fun i j => w i j - v' i j) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

lemma pd' (h : Whisper τ U w) (d : ι) : Whisper τ U (fun i j => pd d (w i j)) where
  valid := h.valid.mono fun h i j => (h i j).pd d
  chime ht := by
    have c := (h.chime (ht.pd' d)).clm (-ContinuousLinearMap.id ℝ F)
    rw [map_zero] at c
    refine c.congr fun i j => ?_
    evt [h.valid, ht.test] with hv ht
    exact (hv i j).pair_pd d (ht i j)

lemma actual [IsFiniteMeasureOnCompacts (volume (α := E))] (hu : Ev (∀ i j, COn ⊤ (u i j) U))
    (hc : ∀ y : ℋ E, ∀ x ∈ U, Cv y x → ∃ b, Chime τ (fun i j => u i j y) b) :
    Whisper τ U (fun i j => u i j) where
  valid := hu.mono fun h i j => valid_fixed (h i j)
  chime {φ} ht := by
    obtain ⟨S, hcS, hs, hφ⟩ := ht.compact
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hcS.measure_lt_top (μ := volume)⟩
    have a : Ev (∀ i j, Integrable (fun y => φ i j y • u i j y) (volume.restrict S)) := by
      evt [hu, ht.test] with h ht
      exact fun i j => ((ht i j).smul_right (h i j)).integrable.integrableOn
    have b := chime_integral (τ := τ) (ae_restrict_mem hcS.measurableSet) a
      (fun y hy => by
        obtain ⟨x, hx, h⟩ := exists_cv_mem hcS hy
        obtain ⟨b, hb⟩ := hc y x (hs hx) h
        simpa using ((ht.chord x).eval h).smul hb)
    refine b.congr fun i j => ?_
    evt [hφ] with hφ
    rw [pair_fixed]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [not_not.mp (mt (hφ i j).mem hy), zero_smul])).symm

lemma fst [Axes G κ] [Fintype κ] [MeasureSpace G] [BorelSpace G] [IsAxesVolume G]
    [IsFiniteMeasureOnCompacts (volume (α := G))]
    (h : Whisper τ U w) :
    Whisper τ (U ×ˢ (univ : Set G)) (fun i j z => w i j z.1) where
  valid := h.valid.mono fun h i j => (h i j).fst
  chime {φ} ht := by
    obtain ⟨S, hc, hs, hφ⟩ := ht.compact
    have hb : Brush τ U (fun i j x => ∫ y, φ i j (x, y)) := by
      constructor
      · refine ⟨_, hc.image continuous_fst, image_subset_iff.mpr (fun _ h => (hs h).1), ?_⟩
        evt [hφ] with h
        have sub : S ⊆ (Prod.fst '' S) ×ˢ univ := fun _ hx => ⟨mem_image_of_mem _ hx, trivial⟩
        exact fun i j => ((h i j).mono sub).integral
      intro x
      have c := Chord.integrate_zero (k := ⊤) (μ := volume) (x := x)
        (hc.image continuous_snd) (fun y _ => ht.chord (x, y))
      refine c.congr fun x _ i j => ?_
      evt [hφ] with hp
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => not_not.mp <| mt (hp i j).mem (fun hxy => hy (mem_image_of_mem _ hxy)))).symm
    refine (h.chime hb).congr fun i j => ?_
    evt [h.valid, ht.test] with hw ht
    exact (hw i j).pair_fst (ht i j)

end Whisper

include ι in
lemma weak_diff {a : 𝒲 (Cube (E → F))} (ha : ∀ i j, Valid U (a i j))
    {φ} (ht : Test U φ) (t : ℝ) (i j) :
    Valid U (Cube.diff t a i j) ∧
      pair (Cube.diff t a i j) φ = Cube.diff t (fun i j => pair (a i j) φ) i j := by
  let b : Cube (Tick → E → F) := fun i j t => @a t i j
  have h := diff_rel (t := t) (u := b) (v := fun i j => pair (a i j) φ)
    (fun (f : Tick → E → F) (y : F) => Valid U @f ∧ pair @f φ = y) ?_ (fun i j => ⟨ha i j, rfl⟩) i j
  · have e : Cube.diff t b i j = (fun n => Cube.diff t (@a n) i j) := by
      cases i <;> cases j <;> rfl
    rw [e] at h; exact h
  · rintro x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩ c
    let L : F →L[ℝ] F := c • ContinuousLinearMap.id ℝ F
    exact ⟨(hx.sub hy).clm L,
      (((hx.sub hy).pair_clm L ht).trans (congrArg L (hx.pair_sub hy ht)) :)⟩

/-- Whisper tests every polynomial test family. Here we express the
growth condition in terms of arbitrary negligible ratios: the
test multiplied by any such `ρ` must converge to zero with all
derivatives. -/
lemma whisper_pair (hs : IsStep K δ)
    (h : ∀ r : Rest K δ, Whisper r.τ U w)
    {φ : ℋ (E → ℝ)}
    (ht : ∃ S, IsCompact S ∧ S ⊆ U ∧ Ev (Test S φ))
    (hb : ∀ r : Rest K δ, ∀ x ∈ U, Burst ⊤ (r.ρ • φ) x 0) :
    CubeModt K δ (fun i j => pair (w i j) φ) := by
  obtain ⟨S, hc, hi, ht⟩ := ht
  refine cube_of_rest hs fun r => ?_
  have p : Brush r.τ U (fun _ _ => r.ρ • φ) :=
    .make hc hi (ht.mono fun h _ _ => h.const_smul _) fun _ hx => .flat (hb r _ (hi hx))
  refine ((h r).chime p).congr fun i j => ?_
  evt [(h r).valid, ht] with hv ht
  exact ((hv i j).pair_linear.smul (ht.mono hi) _).symm

/-- Whisper for every rest implies cube-polynomial distributional
bounds on compacts. For a uniform polynomial estimate on tests at
the given frequency and size cap, isolate the class of normalized
tests (size exponent zero). This class admits saturation; hence
polynomial bounds against such tests can be made uniform in the test. -/
lemma whisper_poly (hs : IsStep K δ)
    (h : ∀ r : Rest K δ, Whisper r.τ U w)
    (hc : IsCompact S) (hi : S ⊆ U) :
    CubeWPoly K δ S w := by
  intro i j
  let v : ℋ (𝒲 (E → F)) := Cube.diff δ w i j
  have hu := (h (resting hs).some).valid
  have hv : Ev (Valid U v) := hu.mono fun h => (weak_diff h .zero _ i j).1
  let P (φ : ℋ (E → ℝ)) := Ev (Test S φ) ∧
    ∀ y : ℋ E, K.g.Sym ⊤ φ y (fun _ => K.val ^ (1 : ℝ)) (K.val ^ (0 : ℝ))
  have sat : Sat P := by unfold P; sati
  have H (φ : ℋ (E → ℝ)) (hp : P φ) : K.Modt (pair v φ) := by
    have hb : Bound K univ 1 0 φ :=
      ⟨hp.1.mono fun t _ _ => t.smooth.contDiffAt, fun y _ => hp.2 y⟩
    have p := whisper_pair hs h ⟨_, hc, hi, hp.1⟩
      (fun r _ _ => tiny_burst r.tiny ⟨_, hb⟩ univ_mem) i j
    refine p.congr ?_
    evt [hu, hp.1] with hu ht
    exact (weak_diff hu (ht.mono hi) δ i j).2.symm
  obtain ⟨a, ha⟩ := Scale.Modt.uniform (f := fun φ => pair v φ) sat H
  change WPoly K S v
  refine ⟨a, hv.mono (fun h => h.mono hi), ?_⟩
  intro b φ ht hb
  let c : ℋ ℝ := K.val ^ (-b)
  have hp : P (c • φ) := by
    have h0 : Bound K univ 1 0 (c • φ) := by
      rw [← neg_add_cancel b]
      exact (Bound.const (Scale.Bd.of_dom .refl)).smul hb
    exact ⟨ht.mono (fun h => h.const_smul _), fun y => h0.sym y (.all trivial)⟩
  have hz : Ev (‖K.val ^ (-b) • pair v φ‖ ≤ K.val ^ a) := by
    evt [ha _ hp, ht, hv] with e t h
    rwa [h.pair_linear.smul (t.mono hi)] at e
  change K.Bd (a+b) (pair v φ)
  dominance only [hz]

lemma whisper_patches (hs : IsStep K δ)
    (h : ∀ r : Rest K δ, Whisper r.τ U w) (hu : U ∈ 𝓝 x) :
    ∀ᶠ S in patches x, CubeWPoly K δ S w := by
  have : LocallyCompactSpace E := inferInstance
  obtain ⟨O, hO, ho, hx⟩ := mem_nhds_iff.mp hu
  obtain ⟨S, hc, hx, hi⟩ := exists_compact_subset ho hx
  filter_upwards [patches_subset (mem_interior_iff_mem_nhds.mp hx)] with T hT
  exact fun i j => (whisper_poly hs h hc (hi.trans hO) i j).mono hT

lemma whisper_test (hs : IsStep K δ)
    (h : ∀ r : Rest K δ, Whisper r.τ U w)
    {φ} (ht : Test U φ) :
    CubeModt K δ (fun i j => pair (w i j) φ) := by
  refine whisper_pair hs h ⟨_, ht.compact, ht.supp, Ev.all ⟨ht.smooth, ht.compact, Subset.rfl⟩⟩
    (fun r x _ => ?_)
  have cv : Cv r.ρ 0 := cv_zero_iff.mpr (by dominance only [r.tiny])
  intro y hy
  have c := CvJet.smul (CvJet.const cv) (.fixed (k := ⊤) ht.smooth.contDiffAt hy)
  simpa only [zero_smul] using! c

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube
