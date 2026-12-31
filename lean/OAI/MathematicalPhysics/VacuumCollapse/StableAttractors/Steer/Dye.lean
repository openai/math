module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Form
import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Spin

/-!
# Components of complexified runs

Real and imaginary parts on finite-dimensional spaces (`Dye`);
twisted fields in components (`Hue`); compatibility with run
projection (`part`) and slot velocity.

For ray steering, see also the operator identities in `Jet`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open PBH

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Realification of a complex space. -/
structure Dye (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SMul ℂ E] where
  part : Bool → E →L[ℝ] F
  both : (Bool → F) →L[ℝ] E
  unpack (x : E) : both (fun i => part i x) = x
  read (i : Bool) (a : Bool → F) : part i (both a) = a i
  smul (z : ℂ) (x : E) (i : Bool) :
    part i (z • x) = row z i false • part false x + row z i true • part true x

open ContinuousLinearMap

def scalar : Dye ℂ ℝ where
  part i := if i then Complex.imCLM else Complex.reCLM
  both := Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((proj false).prod (proj true))
  unpack _ := rfl
  read i _ := by cases i <;> rfl
  smul z x i := by
    cases i
    · change (z*x).re = z.re * x.re + -z.im * x.im
      rw [Complex.mul_re, neg_mul]; rfl
    · change (z*x).im = z.im * x.re + z.re * x.im
      rw [Complex.mul_im, add_comm]

namespace Dye

variable [SMul ℂ E] [SMul ℂ G] (D : Dye E F)

lemma ext {x y : E} (h : ∀ i, D.part i x = D.part i y) : x = y := by
  rw [← D.unpack x, ← D.unpack y, funext h]

def prod (R : Dye G H) : Dye (E × G) (F × H) where
  part i := (D.part i).prodMap (R.part i)
  both := (D.both.comp (piMap fun _ => fst _ _ _)).prod
    (R.both.comp (piMap fun _ => snd _ _ _))
  unpack x := Prod.ext (D.unpack x.1) (R.unpack x.2)
  read i a := Prod.ext (D.read i fun j => (a j).1) (R.read i fun j => (a j).2)
  smul z x i := Prod.ext (D.smul z x.1 i) (R.smul z x.2 i)

def rows (ι : Type) [Fintype ι] : Dye (ι → E) (ι → F) where
  part i := piMap fun _ => D.part i
  both := ContinuousLinearMap.pi fun j => D.both.comp (piMap fun _ => proj j)
  unpack x := funext fun j => D.unpack (x j)
  read i a := funext fun j => D.read i (fun i => a i j)
  smul z x i := funext fun j => D.smul z (x j) i

lemma contDiff {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {f : T → E} :
    ContDiff ℝ ∞ f ↔ ∀ i, ContDiff ℝ ∞ (D.part i ∘ f) := by
  refine ⟨fun h i => (D.part i).contDiff.comp h, fun h => ?_⟩
  rw [show f = fun t => D.both (fun i => D.part i (f t)) from
    funext fun t => (D.unpack _).symm]
  exact D.both.contDiff.comp (contDiff_pi.mpr h)

end Dye

lemma dye_der [SMul ℂ E] (D : Dye E F) {x : ℝ → E} {y : E} {t : ℝ} :
    HasDerivAt x y t ↔ ∀ i, HasDerivAt (D.part i ∘ x) (D.part i y) t := by
  refine ⟨fun h i => (D.part i).hasFDerivAt.comp_hasDerivAt _ h, fun h => ?_⟩
  rw [show x = D.both ∘ fun t i => D.part i (x t) from funext fun _ => (D.unpack _).symm,
    ← D.unpack y]
  exact D.both.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.mpr h)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma SmoothTw.comp [SMul ℂ E] {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {u : U} {v : T} {z : ℂ} {f : T → E} {p : U → T}
    (hf : SmoothTw v z f) (hp : ContDiff ℝ ∞ p) (hs : ∀ x, p (x+u) = p x + v) :
    SmoothTw u z (f ∘ p) :=
  ⟨hf.cd.comp hp, fun x => by simp only [Function.comp_apply, hs, hf.shift]⟩

/-- SmoothTw in components. -/
structure Hue (L : T) (z : ℂ) (f : Bool → T → F) : Prop where
  cd : ∀ i, ContDiff ℝ ∞ (f i)
  shift : ∀ i t, f i (t+L) = spin z (fun j => f j t) i

variable {z : ℂ} {L : T}

lemma SmoothTw.hue [SMul ℂ E] {f : T → E}
    (hf : SmoothTw L z f) (D : Dye E F) :
    Hue L z (fun i => D.part i ∘ f) :=
  ⟨D.contDiff.mp hf.cd, fun i t => by
    rw [Function.comp_apply, hf.shift]
    exact D.smul ..⟩

lemma Dye.smoothTw [SMul ℂ E] (D : Dye E F) {f : T → E}
    (hf : Hue L z (fun i => D.part i ∘ f)) :
    SmoothTw L z f :=
  ⟨D.contDiff.mpr hf.cd, fun t => D.ext fun i => (hf.shift i t).trans (D.smul ..).symm⟩

namespace Hue
variable {f g : Bool → T → F}

lemma both [SMul ℂ E] (hf : Hue L z f) (D : Dye E F) :
    SmoothTw L z (fun t => D.both fun i => f i t) := by
  apply D.smoothTw
  simp only [Function.comp_def, D.read]
  exact hf

lemma app {A : T → F →L[ℝ] G} (hf : Hue L z f) (hA : ContDiff ℝ ∞ A)
    (hp : Function.Periodic A L) :
    Hue L z (fun i t => A t (f i t)) :=
  ⟨fun i => hA.clm_apply (hf.cd i),
    fun i t => by rw [hp, hf.shift, map_spin]⟩

lemma clm (hf : Hue L z f) (A : F →L[ℝ] G) :
    Hue L z (fun i t => A (f i t)) := hf.app contDiff_const fun _ => rfl

lemma add (hf : Hue L z f) (hg : Hue L z g) :
    Hue L z (fun i t => f i t + g i t) :=
  ⟨fun i => (hf.cd i).add (hg.cd i),
    fun i t => by rw [hf.shift, hg.shift, spin_add]⟩

lemma sub (hf : Hue L z f) (hg : Hue L z g) :
    Hue L z (fun i t => f i t - g i t) :=
  ⟨fun i => (hf.cd i).sub (hg.cd i),
    fun i t => by rw [hf.shift, hg.shift, spin_sub]⟩

end Hue

open Aug ER

def ten : Dye (Ten ℂ) (Ten ℝ) := scalar.rows IdS
def vec : Dye (Fin 4 → ℂ) (X 4) := scalar.rows _

def desk (c : Source.Config) : Dye (Desk c ℂ) (Desk c ℝ) :=
  ((scalar.rows (Source.Key c)).prod scalar).prod (scalar.rows (Source.Tone c))

variable {c : Source.Config}

def part (i : Bool) (x : Run c ℂ) : Run c ℝ :=
  (ten.part i ∘ x.g, (desk c).part i ∘ x.slots)

lemma desk_read (i : Bool) (x y : Desk c ℝ) :
    (desk c).part i (Desk.ofReal x + Complex.I • Desk.ofReal y) = if i then y else x := by
  have ofReal j (z : Desk c ℝ) :
      (desk c).part j (Desk.ofReal z) = if j then 0 else z := by cases j <;> rfl
  rw [map_add, Dye.smul]
  cases i <;> simp [ofReal, row]

lemma velocity_part (p : Play c) (x : Run c ℂ) (i) (t) :
    (desk c).part i (velocity p x t) = p.linVelocity 0 (part i x) t := by
  rw [velocity, desk_read]; cases i <;> rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer
