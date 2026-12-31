module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.Analysis.AsymptoticField.Integer
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Trigonometric fields

In coupling the ends of a toroidal layer to a center calculation
(Paper II, A16) we need to switch representations of angular
dependence. In physical field calculations keep an auxiliary
`TrigonometricField.Trig` invariant: closure of sums of **standard** Fourier modes.
It is stable under rotations, derivatives, convergent iterations, etc.
A continuous equivariant linear operation can be checked just on single modes.

See `TrigExtract` for re-expression in packet form.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.TrigonometricField

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Tile X} {b : Tile Y}

/-- A standard Fourier mode along shifts in direction `v`. -/
def Mode (v : X) (f : TrigonometricField a) (k : ℤ) : Prop :=
  ∀ x ∈ a.dom, ∀ t : 𝓡, x + t • v ∈ a.dom →
    f (x + t • v) = wave (k * t) * f x

/-- Closed sum of modes in direction `v`. -/
def Trig (v : X) (f : TrigonometricField a) : Prop :=
  ∀ p : TrigonometricField a → Prop, (∀ g k, Mode v g k → p g) →
    (∀ g h, p g → p h → p (g + h)) → IsClosed {g | p g} → p f

variable {v : X} {w : Y} {f g : TrigonometricField a} {k l : ℤ}

lemma Mode.trig (h : Mode v f k) : Trig v f := fun _ m _ _ => m _ _ h

namespace Mode

lemma zero : Mode v (0 : TrigonometricField a) k := by intros x hx t ht; simp

lemma const (z : 𝓒) : Mode v (const z : TrigonometricField a) 0 := by intros x hx t ht; simp

lemma one : Mode v (1 : TrigonometricField a) 0 := by intros x hx t ht; simp

lemma add (hf : Mode v f k) (hg : Mode v g k) : Mode v (f + g) k := by
  intro x hx t ht; rw [add_apply, add_apply, hf x hx t ht, hg x hx t ht, mul_add]

lemma neg (hf : Mode v f k) : Mode v (-f) k := by
  intro x hx t ht; rw [neg_apply, neg_apply, hf x hx t ht, mul_neg]

lemma star (hf : Mode v f k) : Mode v (star f) (-k) := by
  intro x hx t ht; rw [star_apply, star_apply, hf x hx t ht]
  rw [star_mul', star_wave, Int.cast_neg, neg_mul]

lemma smul (hf : Mode v f k) (z : 𝓒) : Mode v (z • f) k := by
  intro x hx t ht
  rw [smul_apply, smul_apply, hf x hx t ht, mul_smul_comm]

lemma mul (hf : Mode v f k) (hg : Mode v g l) : Mode v (f * g) (k + l) := by
  intro x hx t ht
  rw [mul_apply, mul_apply, hf x hx t ht, hg x hx t ht, mul_mul_mul_comm,
    ← wave_add, Int.cast_add, add_mul]

end Mode

lemma isClosed_trig (v : X) : IsClosed {f : TrigonometricField a | Trig v f} := by
  simp_rw [Trig, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun h => h

namespace Trig

lemma add (hf : Trig v f) (hg : Trig v g) : Trig v (f + g) :=
  fun p m a c => a _ _ (hf p m a c) (hg p m a c)

/-- For induction by eigenfunctions. Typical conclusion is another Trig
predicate, e.g. an equivariant linear operator preserves Trig:
apply induction; `mode` by equivariance, `add` by linearity,
`closed` by continuity. -/
lemma induction (hf : Trig v f) {p : TrigonometricField a → Prop}
    (mode : ∀ g k, Mode v g k → p g)
    (add : ∀ g h, p g → p h → p (g + h))
    (closed : IsClosed {g | p g}) : p f :=
  hf p mode add closed

lemma zero : Trig v (0 : TrigonometricField a) := (Mode.zero (k := 0)).trig

lemma const (z : 𝓒) : Trig v (const z : TrigonometricField a) := (Mode.const z).trig

lemma one : Trig v (1 : TrigonometricField a) := Mode.one.trig

lemma map (hf : Trig v f) (F : TrigonometricField a → TrigonometricField b)
    (m : ∀ g k, Mode v g k → Trig w (F g))
    (a : ∀ g h, F (g + h) = F g + F h)
    (c : Continuous F) : Trig w (F f) :=
  hf.induction (p := fun g => Trig w (F g)) m (fun g h x y => a g h ▸ x.add y)
    ((isClosed_trig w).preimage c)

lemma mapL (hf : Trig v f) (L : TrigonometricField a →L[𝓒] TrigonometricField b)
    (m : ∀ g k, Mode v g k → Mode w (L g) k) : Trig w (L f) :=
  hf.map L (fun g k hg => (m g k hg).trig) (map_add L) L.continuous

lemma neg (hf : Trig v f) : Trig v (-f) :=
  hf.map _ (fun _ _ h => h.neg.trig) neg_add continuous_neg

lemma sub (hf : Trig v f) (hg : Trig v g) : Trig v (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma star (hf : Trig v f) : Trig v (star f) :=
  hf.map _ (fun _ _ h => h.star.trig) star_add continuous_star

lemma smul (hf : Trig v f) (z : 𝓒) : Trig v (z • f) :=
  hf.map _ (fun _ _ h => (h.smul z).trig) (smul_add z) (continuous_const_smul z)

lemma real_smul (hf : Trig v f) (z : 𝓡) : Trig v (z • f) := by
  simpa only [algebraMap_smul] using hf.smul (algebraMap 𝓡 𝓒 z)

lemma mul (hf : Trig v f) (hg : Trig v g) : Trig v (f * g) := by
  refine hf.map (· * g) ?_ (fun x y => add_mul x y g) (continuous_id.mul continuous_const)
  intro x k h
  exact hg.map _ (fun _ _ m => (h.mul m).trig) (mul_add x) (continuous_const.mul continuous_id)

lemma pow (hf : Trig v f) (n : ℕ) : Trig v (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) (F : ι → TrigonometricField a)
    (h : ∀ i ∈ s, Trig v (F i)) : Trig v (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma tsum {ι : Type*} {F : ι → TrigonometricField a} (h : ∀ i, Trig v (F i)) :
    Trig v (∑' i, F i) := by
  by_cases s : Summable F
  · exact (isClosed_trig _).mem_of_tendsto s.hasSum
      (.of_forall fun s => sum s _ fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable s]; exact .zero

end Trig

lemma Mode.pd (hf : Mode v f k) (u : X) : Mode v (pd u f) k := by
  intro x hx t hy
  have hs := ((continuous_id.add continuous_const).tendsto x) (a.isOpen.mem_nhds hy)
  have h : (fun y => f (y + t • v)) =ᶠ[𝓝 x] ⇑(wave (k * t) • f) := by
    filter_upwards [a.isOpen.mem_nhds hx, hs] with y hy hy' using hf y hy t hy'
  rw [← smul_eq_mul, ← smul_apply, ← map_smul, pd_apply _ _ hy, pd_apply _ _ hx]
  simp only [dirDerivWithin, fderivWithin_univ]
  rw [← h.fderiv_eq, fderiv_comp_add_right]

lemma Trig.pd (hf : Trig v f) (u : X) : Trig v (pd u f) :=
  hf.mapL _ fun _ _ h => h.pd u

lemma Mode.pull {φ : Y → X} (hf : Mode v f k) (h : b.Maps a φ)
    (ha : ∀ y ∈ b.dom, ∀ t : 𝓡, y + t • w ∈ b.dom → φ (y + t • w) = φ y + t • v) :
    Mode w (pull h f) k := by
  intro y hy t ht
  have hm := h.mapsTo ht
  rw [pull_apply _ _ ht, pull_apply _ _ hy]
  rw [ha y hy t ht] at hm ⊢
  exact hf _ (h.mapsTo hy) _ hm

lemma Trig.pull {φ : Y → X} (hf : Trig v f) (h : b.Maps a φ)
    (ha : ∀ y ∈ b.dom, ∀ t : 𝓡, y + t • w ∈ b.dom → φ (y + t • w) = φ y + t • v) :
    Trig w (pull h f) :=
  hf.mapL _ fun _ _ h' => h'.pull h ha

lemma Trig.fst (hf : Trig v f) : Trig (v, w) (fst (b := b) f) :=
  hf.pull .fst fun _ _ _ _ => rfl

lemma Trig.snd (hf : Trig v f) : Trig (w, v) (snd (a := b) f) :=
  hf.pull .snd fun _ _ _ _ => rfl

lemma trig_of_const (h : ∀ x ∈ a.dom, ∀ t : 𝓡, x + t • v ∈ a.dom →
    f (x + t • v) = f x) : Trig v f :=
  Mode.trig (k := 0) fun x hx t ht => by simp [h x hx t ht]

lemma trig_zero_dir : Trig 0 f := trig_of_const (by simp)

lemma Trig.periodic (hf : Trig v f) {x : X} (hx : x ∈ a.dom)
    {t : 𝓡} (ht : x + t • v ∈ a.dom) (he : wave t = 1) : f (x + t • v) = f x :=
  hf.induction (p := fun g => g (x + t • v) = g x)
    (fun g k h => by
      have : wave (k * t) = wave 0 := by
        rw [← wave_zero, wave_eq_wave, sub_zero] at he
        rw [wave_eq_wave, sub_zero, mul_div_assoc]
        exact mul_mem (intCast_mem _ _) he
      rw [h x hx t ht, this, wave_zero, one_mul])
    (fun f g h h' => by rw [add_apply, add_apply, h, h'])
    (isClosed_eq (continuous_apply _) (continuous_apply _))

end HarmonicTransfer.TrigonometricField

end

end OAI.MathematicalPhysics.NavierStokes
