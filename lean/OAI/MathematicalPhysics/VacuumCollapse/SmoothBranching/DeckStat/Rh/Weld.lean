module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Potential
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Repair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# The statistical weld by profiles

Two parts: profile calculus; linear compensation and abstract weld.
See `Film.weld` at bottom.

## Profile calculus

Here we build the low and high variables for wielding the signal
algebra in Rh. This also tracks mean values.

* **Low** variables are smooth fields whose fluctuation is at order -1:
  after applying the order-one Bessel multiplier we have a ray
  (prepared signal with profiles). These have real amplitudes.
* **High** variables have order-zero fluctuations (also a ray),
  now with purely imaginary amplitudes.
* **Hot** variables have a mean and an active size; their centered
  fluctuation, after smoothing once, is mist.
* Arbitrary smooth operations on lows; derivatives of lows become
  highs. Low times high is high; high times high is hot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat _root_.Filter

local notation "N" => Freq.N

-- Internal calculus; intentionally absorb our standing assumptions
-- (e.g. finite dimensionality, torus estimates).

set_option linter.unusedSectionVars false

attribute [local irreducible] GBound
attribute [local instance 1003] Pi.addCommGroup Pi.addCommMonoid Pi.module

/-- Real continuous linear maps (abbreviation for elaboration speed). -/
abbrev Line (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :=
  E →L[ℝ] G

local infixr:25 " ⟶ᵣ " => Line

-- Additional instance shortcuts, also used with concrete matrix types.

namespace QuickFinite

variable {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

scoped instance (priority := 1005) : FiniteDimensional ℝ (E × G) :=
  inferInstance

scoped instance (priority := 1005) : FiniteDimensional ℝ (E ⟶ᵣ G) :=
  inferInstance

scoped instance (priority := 1005) {ι : Type} [Fintype ι] :
    FiniteDimensional ℝ (ι → E) :=
  inferInstance

scoped instance (priority := 1005) : FiniteDimensional ℝ ℝ :=
  inferInstance

scoped instance (priority := 1005) {m n : Type} [Fintype m] [Fintype n] :
    FiniteDimensional ℝ (Matrix m n E) :=
  inferInstance

end QuickFinite

open scoped QuickFinite

section Tone

open ContinuousLinearMap

variable {E G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {ι : Type} {t : Finset ι}

namespace Film

/-! ## Bilinear operations -/

def simple (p : E ⟶ᵣ ℝ) (q : G ⟶ᵣ ℝ) (v : ℝ ⟶ᵣ H) :
    E ⟶ᵣ G ⟶ᵣ H :=
  ((compL ℝ G ℝ H) v).comp ((mul ℝ ℝ).bilinearComp p q)

lemma simple_apply (p : E ⟶ᵣ ℝ) (q : G ⟶ᵣ ℝ) (v : ℝ ⟶ᵣ H) (x : E) (y : G) :
    simple p q v x y = v (p x * q y) := rfl

@[elab_as_elim]
lemma bilinear_induction {motive : (E ⟶ᵣ G ⟶ᵣ H) → Prop}
    (add : ∀ L M, motive L → motive M → motive (L+M))
    (atom : ∀ p q v, motive (simple p q v))
    (B) : motive B := by
  have hzero : motive 0 := by
    have h := atom 0 0 0
    have h0 : simple 0 0 0 = (0 : E ⟶ᵣ G ⟶ᵣ H) := by ext; rfl
    exact h0 ▸ h
  let b i j := B (unitVec E i) (unitVec G j)
  let v i j := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i j)
  have e : B = ∑ i, ∑ j, simple (get E i) (get G j) (v i j) := by
    ext x y
    simp only [sum_apply, simple_apply]
    change B x y = ∑ i, ∑ j, (get E i x * get G j y) • B (unitVec E i) (unitVec G j)
    simp_rw [mul_smul, ← Finset.smul_sum, eval]
    exact (eval E _ (B.flip y)).symm
  rw [e]
  exact Finset.sum_induction _ _ add hzero fun _ _ =>
    Finset.sum_induction _ _ add hzero fun _ _ => atom ..

end Film

variable [Freq] [Later] [TorBoxAPI] [Harmony]
variable {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]

section
variable {u : Stage E} {v : Stage G}

lemma Session.half (S : Session) : 1 / 2 < S.s := lt_trans (by norm_num) S.lower

lemma Session.one (S : Session) : S.s < 1 := S.upper.trans_lt (by norm_num)

lemma Macro.payment (h : Macro u N⁻¹) (s : ℝ) : Paid s u :=
  ⟨h.active.trans (by fgrow [Freq.large]), h.sob _⟩

lemma Macro.both (h : Macro u 1) (k : Macro v 1) (L : E ⟶ᵣ G ⟶ᵣ H) :
    Macro (fun x => L (u x) (v x)) 1 := by
  simpa only [mul_one] using h.bilin k L

lemma Wide.both (h : Wide u 1) (k : Wide v 1) (L : E ⟶ᵣ G ⟶ᵣ H) :
    Wide (fun x => L (u x) (v x)) 1 := by
  simpa only [mul_one] using h.bilin k L

end

namespace Film

variable {F : Film c I J}
variable {y y' : Shot E} {z z' : Shot G}
variable {a a' : Stage E} {b b' : Stage G}
variable {A A' : Amp J E} {B B' : Amp J G}

/-! ## Ray and mist -/

lemma wide_hp {r : Hy ℝ}
    (h : ∀ L : E ⟶ᵣ ℝ, ∀ᶠ ω in S.hp, Wide (fun x => L (y ω x)) r) :
    ∀ᶠ ω in S.hp, Wide (y ω) r := by
  filter_upwards [eventually_all.mpr fun i => h (get E i)] with ω hw
  refine (Wide.sum (t := .univ) fun i _ => (hw i).map (put E i)).congr
    (.of_forall (funext fun _ => ?_))
  rw [Finset.sum_apply]; exact restore ..

lemma Ray.wide (h : F.Ray y A A') : ∀ᶠ ω in S.hp, Wide (y ω) 1 :=
  wide_hp fun L => (h L).wide.mono fun _ => And.left

lemma Ray.smooth (h : F.Ray y A A') : ∀ᶠ ω in S.hp, Smooth (y ω) :=
  h.wide.mono fun _ hw => hw.active.smooth

lemma Ray.small (h : F.Ray y A A') : ∀ᶠ ω in S.hp, Wide (lighter (y ω)) N⁻¹ :=
  wide_hp fun L => (h L).wide.mono fun _ hw =>
    hw.2.congr (.of_forall (lighter_map ..))

lemma Mist.of_paid (h : ∀ᶠ ω in S.hp, Paid S.s (y ω)) : F.Mist y :=
  fun L => F.rules.paid (h.mono fun _ hp => hp.map L)

lemma Mist.thin (h : F.Mist y) : ∀ᶠ ω in S.hp, Paid (S.s - 1) (y ω) := by
  filter_upwards [eventually_all.mpr fun i => F.rules.thin (h (get E i))] with ω hp
  refine (Paid.sum (t := .univ) fun i _ => (hp i).map (put E i)).congr
    (.of_forall (funext fun _ => ?_))
  rw [Finset.sum_apply]; exact restore ..

lemma Ray.face {d : Stage (E ⟶ᵣ G)} (h : F.Ray y A A') (hd : Macro d 1) :
    F.Ray (fun ω => fun x => d x (y ω x))
      (fun p => d p.x (A p)) (fun p => d p.x (A' p)) :=
  h.mulCLM fun v L => hd.map (L.comp (apply ℝ G v))

lemma Mist.face {d : Stage (E ⟶ᵣ G)} (h : F.Mist y) (hd : Macro d 1) :
    F.Mist (fun ω => fun x => d x (y ω x)) :=
  h.mulCLM fun v L => hd.map (L.comp (apply ℝ G v))

lemma Ray.payment (h : F.Ray y A A') (k : F.Mist z) (L : E ⟶ᵣ G ⟶ᵣ H) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (fun x => L (y ω x) (z ω x)) := by
  induction L using bilinear_induction with
  | add L M h k => exact (h.and k).mono fun _ hh => hh.1.add hh.2
  | atom p q v => exact ((h p).paidProduct (k q)).mono fun _ hp => hp.map v

lemma Ray.light (h : F.Ray y A A') : F.Mist (fun ω => lighter (y ω)) :=
  fun L => F.blur_congr (h L).light (always fun _ _ => lighter_map ..)

lemma Ray.in_light (h : F.Ray y A A') (k : F.Ray z B B') (L : E ⟶ᵣ G ⟶ᵣ H) :
    F.Mist (fun ω => fun x => L (y ω x) (lighter (z ω) x)) := by
  induction L using bilinear_induction with
  | add L M h k => exact h.add k
  | atom p q v =>
    have h0 := mist_of_blur (F := F) ((h p).in_light (k q))
    refine (h0.map v).congr (always fun _ _ => funext fun _ => ?_)
    simp only [Function.comp_def, Pi.mul_apply, lighter_map, simple_apply]

lemma pass_pd (hs : ∀ᶠ ω in S.hp, Smooth (y ω)) (L : E ⟶ᵣ G) (i) :
    ∀ᶠ ω in S.hp, Ev (pd i (lighter (L ∘ y ω)) = L ∘ pd i (lighter (y ω))) := by
  simp only [Function.comp_def, lighter_map]
  exact hs.mono fun _ h => h.lighter.pd_map i L

lemma Ray.grad (h : F.Ray y A A') (i) :
    F.Ray (fun ω => pd i (lighter (y ω)))
      (fun p => -((p.η i / eucl p.η) • A' p))
      (fun p => (p.η i / eucl p.η) • A p) := by
  intro L
  refine ((h L).grad i).congr (pass_pd h.smooth L i) (.of_forall fun _ _ => ?_)
  simp only [Function.comp_apply, map_neg, map_smul, smul_eq_mul, and_self]

lemma Mist.grad (h : F.Mist y) (i) :
    F.Mist (fun ω => pd i (lighter (y ω))) :=
  fun L => F.rules.blur.mp (F.rules.congr (F.rules.grad (F.rules.blur.mpr (h L)) i)
    (pass_pd h.ray.smooth L i) (.of_forall (funext fun _ => smul_zero _)))

/-- Reconstruct mist in a potential from mist in all first derivatives. -/
lemma Mist.recover (h : F.Mist y) (hd : ∀ i, F.Mist (fun ω => pd i (y ω))) :
    F.Mist (fun ω => heavier (y ω)) :=
  (h.ray.light.sub (Mist.sum (t := .univ) fun i _ => (hd i).grad i)).congr
    (h.ray.smooth.mono fun _ hs => hs.recover.mono fun h => h.symm)

/-! ## Degree two -/

variable (F)

/-- Order 1, a weaker condition than mist. -/
def Spray (y : Shot E) : Prop :=
  F.Mist (fun ω => lighter (y ω))

/-- A field with specified mean. Like mist, doesn't depend essentially
on the film (given the codec). -/
structure Hot (y : Shot E) (a : Stage E) : Prop where
  bulk : Macro a 1
  active : ∀ᶠ ω in S.hp, Active (y ω) 1
  spray : F.Spray (fun ω => y ω - a)

variable {F}

lemma Ray.spray (h : F.Ray y A A') : F.Spray y :=
  h.light

lemma Mist.spray (h : F.Mist y) : F.Spray y :=
  h.ray.spray

lemma Mist.diff (h : F.Mist y) (i) : F.Spray (fun ω => pd i (y ω)) :=
  (h.grad i).congr (h.ray.smooth.mono fun _ hs => (hs.lighter_pd i).mono fun he => he.symm)

namespace Spray

lemma mist (h : F.Spray y) : F.Mist (fun ω => lighter (y ω)) := h

lemma congr (h : F.Spray y) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω)) :
    F.Spray y' :=
  h.mist.congr (he.mono fun _ he => he.mono fun he => congrArg lighter he)

lemma add (h : F.Spray y) (k : F.Spray y') :
    F.Spray (fun ω => y ω + y' ω) :=
  (h.mist.add k.mist).congr (always fun _ _ => (map_add ..).symm)

lemma map (h : F.Spray y) (L : E ⟶ᵣ G) :
    F.Spray (fun ω => L ∘ y ω) :=
  (h.mist.map L).congr (always fun _ _ => (lighter_map ..).symm)

lemma neg (h : F.Spray y) :
    F.Spray (fun ω => -y ω) :=
  h.map (-(ContinuousLinearMap.id ℝ E))

lemma sub (h : F.Spray y) (k : F.Spray y') :
    F.Spray (fun ω => y ω - y' ω) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma sum {ys : ι → Shot E} (h : ∀ i ∈ t, F.Spray (ys i)) :
    F.Spray (fun ω => ∑ i ∈ t, ys i ω) :=
  (Mist.sum fun i hi => (h i hi).mist).congr (always fun _ _ => (map_sum ..).symm)

private lemma face_pd {d : Stage (E ⟶ᵣ G)}
    (h : F.Mist y) (hd : Macro d 1) (i) :
    F.Spray (fun ω => fun x => d x (pd i (y ω) x)) := by
  refine (((h.face hd).diff i).sub (h.face (hd.pd i)).spray).congr ?_
  filter_upwards [h.ray.smooth] with ω hs
  filter_upwards [hd.smooth.diff, hs.diff] with _ hd' hy
  funext x
  rw [Pi.sub_apply, pd_clm_apply (hd' x) (hy x), add_sub_cancel_left]

lemma face {d : Stage (E ⟶ᵣ G)}
    (h : F.Spray y) (hs : ∀ᶠ ω in S.hp, Smooth (y ω)) (hd : Macro d 1) :
    F.Spray (fun ω => fun x => d x (y ω x)) := by
  -- y = Λ⁻² y - ∑ ∂ᵢ ∂ᵢ Λ⁻² y
  refine ((h.mist.ray.light.face hd).spray.sub
    (sum (t := .univ) fun i _ => face_pd (h.mist.grad i) hd i)).congr ?_
  filter_upwards [hs] with ω hs
  filter_upwards [hs.heavier_lighter, hs.lighter.heavier_lighter,
    hs.lighter.lighter.heavier_heavier] with _ e e' elap
  rw [e', e] at elap
  funext x
  simp only [Pi.sub_apply, Finset.sum_apply, ← map_sum, ← map_sub]
  exact congrArg (fun f => d x (f x)) elap.symm

lemma of_paid (h : ∀ᶠ ω in S.hp, Paid (S.s - 1) (y ω)) : F.Spray y :=
  Mist.of_paid (h.mono fun _ hp => by simpa only [sub_add_cancel] using hp.lighter)

end Spray

namespace Hot

lemma congr (h : F.Hot y a) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω)) (ha : Ev (a = a')) :
    F.Hot y' a' :=
  ⟨h.bulk.congr ha,
    (h.active.and he).mono fun _ h => h.1.congr h.2,
    h.spray.congr (he.mono fun _ he => (he.and ha).mono fun h => congrArg₂ _ h.1 h.2)⟩

lemma change_field (h : F.Hot y a) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω)) : F.Hot y' a :=
  h.congr he (.of_forall rfl)

lemma change_base (h : F.Hot y a) (ha : Ev (a = a')) : F.Hot y a' :=
  h.congr (always fun _ _ => rfl) ha

lemma fixed (h : Macro a 1) : F.Hot (fun _ => a) a :=
  ⟨h, .of_forall fun _ => h.active,
    Mist.zero.spray.congr (always fun _ _ => (sub_self _).symm)⟩

lemma center (h : F.Hot y 0) : F.Spray y :=
  h.spray.congr (always fun _ _ => sub_zero _)

lemma of_center (h : F.Spray y) (ha : ∀ᶠ ω in S.hp, Active (y ω) 1) :
    F.Hot y 0 :=
  ⟨.zero, ha, h.congr (always fun _ _ => (sub_zero _).symm)⟩

lemma of_paid (h : ∀ᶠ ω in S.hp, Paid (S.s - 1) (y ω)) : F.Hot y 0 :=
  of_center (.of_paid h) (h.mono fun _ hp => hp.active)

lemma add (h : F.Hot y a) (k : F.Hot y' a') :
    F.Hot (fun ω => y ω + y' ω) (a + a') :=
  ⟨h.bulk.add k.bulk, (h.active.and k.active).mono fun _ hk => hk.1.add hk.2,
    (h.spray.add k.spray).congr (always fun _ _ => sub_add_sub_comm ..)⟩

lemma map (h : F.Hot y a) (L : E ⟶ᵣ G) :
    F.Hot (fun ω => L ∘ y ω) (L ∘ a) :=
  ⟨h.bulk.map L, h.active.mono fun _ ha => ha.map L,
    (h.spray.map L).congr (always fun _ _ => funext fun _ => map_sub ..)⟩

lemma neg (h : F.Hot y a) : F.Hot (fun ω => -y ω) (-a) :=
  h.map (-(ContinuousLinearMap.id ℝ E))

lemma sub (h : F.Hot y a) (k : F.Hot y' a') :
    F.Hot (fun ω => y ω - y' ω) (a - a') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma rebase (h : F.Hot y a) (ha : Macro a' 1) (he : Paid (S.s - 1) (a-a')) :
    F.Hot y a' :=
  ⟨ha, h.active, (h.spray.add (Spray.of_paid (.of_forall fun _ => he))).congr
    (always fun _ _ => sub_add_sub_cancel ..)⟩

lemma cool (h : F.Hot y a) (ha : ∀ x : Hy (V 3), ‖a x‖ ≲[sharp] N⁻¹) :
    F.Hot y 0 := by
  refine h.rebase .zero ?_
  simp only [sub_zero]
  exact Paid.of_bound_sharp h.bulk.active (sub_nonpos.mpr S.one.le) ha

lemma face {d : Stage (E ⟶ᵣ G)}
    (h : F.Hot y a) (hd : Macro d 1) :
    F.Hot (fun ω => fun x => d x (y ω x)) (fun x => d x (a x)) :=
  ⟨h.bulk.both hd (apply ℝ G), h.active.mono fun _ ha => by
      simpa only [mul_one] using! ha.bilin_macro hd (apply ℝ G),
    (h.spray.face (h.active.mono fun _ ha => (ha.sub h.bulk.active).smooth) hd).congr
      (always fun _ _ => funext fun _ => map_sub ..)⟩

lemma smul {d : Stage ℝ} (h : F.Hot y a) (hd : Macro d 1) :
    F.Hot (fun ω => fun x => d x • y ω x) (fun x => d x • a x) :=
  h.face (hd.map (lsmul ℝ ℝ))

/-- Weak convergence to the mean, in negative regularity. -/
lemma weak (h : F.Hot y a) :
    ∀ᶠ ω in S.hp, Sob subpow.Little (S.s - 1) (y ω - a) 1 := by
  filter_upwards [h.active, h.spray.mist.thin] with ω ha hp
  have hu := ha.sub h.bulk.active
  have hl : Sob sharp.Bound (S.s - 1 - 1) (y ω - a) N⁻¹ :=
    (hp.bill.heavier hp.active.smooth).congr hu.smooth.heavier_lighter
  refine Sob.raise (s := S.s - 1 - 1) ?_ hu.sob_zero (sub_neg.mpr S.one)
  exact (hl.mono sharp_le).trans_rel (R := subpow.Little) (.inr (by fgrow [Freq.large]))

lemma zero_weak (h : F.Hot y 0) :
    ∀ᶠ ω in S.hp, Sob subpow.Little (S.s - 1) (y ω) 1 := by
  simpa only [sub_zero] using h.weak

end Hot

lemma Ray.hot (h : F.Ray y A A') : F.Hot y 0 :=
  .of_center h.spray (h.wide.mono fun _ hw => hw.active)

lemma Mist.hot (h : F.Mist y) : F.Hot y 0 :=
  h.ray.hot

lemma Ray.pair (h : F.Ray y 0 A) (k : F.Ray z 0 B)
    (L : E ⟶ᵣ G ⟶ᵣ H) :
    ∃ m : Stage H, F.Mass (fun p => L (A p) (B p)) m ∧
      F.Hot (fun ω => fun x => L (y ω x) (z ω x)) m := by
  induction L using bilinear_induction with
  | add L M h k =>
    obtain ⟨_, hm, hh⟩ := h
    obtain ⟨_, km, kh⟩ := k
    exact ⟨_, hm.add km, hh.add kh⟩
  | atom p q v =>
    obtain ⟨d, hm, hd, hb⟩ := (h p).mean (k q)
    simp only [Function.comp_apply, Pi.zero_apply, map_zero, zero_mul, zero_add] at hm
    have hh : F.Hot (fun ω => fun x => p (y ω x) * q (z ω x)) d :=
      ⟨hd, (h.wide.and k.wide).mono fun _ hw =>
        ((hw.1.map p).both (hw.2.map q) (mul ℝ ℝ)).active, mist_of_blur hb⟩
    exact ⟨_, hm.map (fun _ => v), hh.map v⟩

/-! ## High variables -/

structure High (F : Film c I J) (y : Shot E) (a : Stage E) (A : Amp J E) : Prop where
  bulk : Macro a 1
  ray : F.Ray (fun ω => y ω - a) 0 A

namespace High

lemma wide (h : F.High y a A) : ∀ᶠ ω in S.hp, Wide (y ω) 1 :=
  h.ray.wide.mono fun _ hw => (hw.add h.bulk.wide).congr (.of_forall (sub_add_cancel ..))

lemma smooth (h : F.High y a A) : ∀ᶠ ω in S.hp, Smooth (y ω) :=
  h.wide.mono fun _ hw => hw.active.smooth

lemma hot (h : F.High y a A) : F.Hot y a :=
  ⟨h.bulk, h.wide.mono fun _ hw => hw.active, h.ray.spray⟩

lemma of_ray (h : F.Ray y 0 A) : F.High y 0 A :=
  ⟨.zero, h.change_field (always fun _ _ => (sub_zero _).symm)⟩

lemma center (h : F.High y 0 A) : F.Ray y 0 A :=
  h.ray.change_field (always fun _ _ => sub_zero _)

lemma fixed (h : Macro a 1) : F.High (fun _ => a) a 0 :=
  ⟨h, Ray.zero.change_field (always fun _ _ => (sub_self _).symm)⟩

lemma add (h : F.High y a A) (k : F.High y' a' A') :
    F.High (fun ω => y ω + y' ω) (a+a') (A+A') :=
  ⟨h.bulk.add k.bulk,
    (h.ray.add k.ray).congr (always fun _ _ => sub_add_sub_comm ..)
      (.of_forall fun _ _ => ⟨add_zero _,rfl⟩)⟩

lemma map (h : F.High y a A) (L : E ⟶ᵣ G) :
    F.High (fun ω => L ∘ y ω) (L ∘ a) (L ∘ A) :=
  ⟨h.bulk.map L, (h.ray.map L).congr
    (always fun _ _ => funext fun _ => map_sub ..)
    (.of_forall fun _ _ => ⟨map_zero _,rfl⟩)⟩

lemma congr (h : F.High y a A) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω))
    (ha : Ev (a = a')) (hc : Ev (∀ p, F.w p ≠ 0 → A p = A' p)) :
    F.High y' a' A' :=
  ⟨h.bulk.congr ha,
    h.ray.congr (he.mono fun _ he => (he.and ha).mono fun h => congrArg₂ _ h.1 h.2)
      (hc.mono fun hc p hp => ⟨rfl, hc p hp⟩)⟩

lemma change_field (h : F.High y a A) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω)) :
    F.High y' a A :=
  h.congr he (.of_forall rfl) (.of_forall fun _ _ => rfl)

lemma change_base (h : F.High y a A) (ha : Ev (a = a')) : F.High y a' A :=
  h.congr (always fun _ _ => rfl) ha (.of_forall fun _ _ => rfl)

lemma change_amp (h : F.High y a A) (hc : Ev (∀ p, F.w p ≠ 0 → A p = A' p)) :
    F.High y a A' :=
  h.congr (always fun _ _ => rfl) (.of_forall rfl) hc

lemma zero : F.High (E := E) (fun _ => 0) 0 0 :=
  fixed .zero

lemma neg (h : F.High y a A) : F.High (fun ω => -y ω) (-a) (-A) :=
  h.map (-(ContinuousLinearMap.id ℝ E))

lemma sub (h : F.High y a A) (k : F.High y' a' A') :
    F.High (fun ω => y ω - y' ω) (a-a') (A-A') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma fluct (h : F.High y a A) : F.High (fun ω => y ω - a) 0 A := by
  simpa only [sub_self, sub_zero] using h.sub (fixed h.bulk)

lemma sum {ys : ι → Shot E} {bs : ι → Stage E} {As : ι → Amp J E}
    (h : ∀ i ∈ t, F.High (ys i) (bs i) (As i)) :
    F.High (fun ω => ∑ i ∈ t, ys i ω) (∑ i ∈ t, bs i) (∑ i ∈ t, As i) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod (h : F.High y a A) (k : F.High z b B) :
    F.High (fun ω => fun x => (y ω x,z ω x)) (fun x => (a x,b x))
      (fun p => (A p,B p)) := by
  refine ((h.map (.inl ℝ E G)).add (k.map (.inr ℝ E G))).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall (funext fun _ => ?_))
    (.of_forall fun _ _ => ?_)
  all_goals exact Prod.ext (add_zero _) (zero_add _)

section
variable {w : Shot (E × G)} {d : Stage (E × G)} {D : Amp J (E × G)}

lemma fst (h : F.High w d D) :
    F.High (fun ω => fun x => (w ω x).1) (fun x => (d x).1) (fun p => (D p).1) :=
  h.map (.fst ℝ E G)

lemma snd (h : F.High w d D) :
    F.High (fun ω => fun x => (w ω x).2) (fun x => (d x).2) (fun p => (D p).2) :=
  h.map (.snd ℝ E G)

end

section
variable [Fintype ι] {w : Shot (ι → E)} {d : Stage (ι → E)} {D : Amp J (ι → E)}

lemma proj (h : F.High w d D) (i : ι) :
    F.High (fun ω => fun x => w ω x i) (fun x => d x i) (fun p => D p i) :=
  h.map (.proj i)

lemma pi (h : ∀ i, F.High (fun ω => fun x => w ω x i)
    (fun x => d x i) (fun p => D p i)) : F.High w d D := by
  classical
  refine (sum (t := .univ) fun i _ => (h i).map (.single ℝ (fun _ => E) i)).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall (funext fun _ => ?_))
    (.of_forall fun _ _ => ?_)
  all_goals rw [Finset.sum_apply]; exact Finset.univ_sum_single _

end

lemma change (h : F.High y a A) (hm : F.Mist (fun ω => y' ω - y ω)) :
    F.High y' a A :=
  ⟨h.bulk, h.ray.change (hm.congr (always fun _ _ => (sub_sub_sub_cancel_right ..).symm))⟩

lemma face {d : Stage (E ⟶ᵣ G)} (h : F.High y a A) (hd : Macro d 1) :
    F.High (fun ω => fun x => d x (y ω x))
      (fun x => d x (a x)) (fun p => d p.x (A p)) :=
  ⟨h.bulk.both hd (apply ℝ G), (h.ray.face hd).congr
    (always fun _ _ => funext fun _ => map_sub ..)
    (.of_forall fun _ _ => ⟨map_zero _,rfl⟩)⟩

lemma smul {d : Stage ℝ} (h : F.High y a A) (hd : Macro d 1) :
    F.High (fun ω => fun x => d x • y ω x)
      (fun x => d x • a x) (fun p => d p.x • A p) :=
  h.face (hd.map (lsmul ℝ ℝ))

/-- High times high. The mean is background product plus a defect
(the film integral over profile products). -/
theorem pair (h : F.High y a A) (k : F.High z b B) (L : E ⟶ᵣ G ⟶ᵣ H) :
    ∃ m : Stage H, F.Mass (fun p => L (A p) (B p)) m ∧
      F.Hot (fun ω => fun x => L (y ω x) (z ω x)) (fun x => L (a x) (b x) + m x) := by
  obtain ⟨_, hm, ht⟩ := h.ray.pair k.ray L
  have hr := h.hot.face (k.bulk.map L.flip)
  have hs := (k.ray.face (h.bulk.map L)).hot
  refine ⟨_, hm, (hr.add (hs.add ht)).congr (always fun _ _ => funext fun _ => ?_)
    (.of_forall (funext fun _ => ?_))⟩
  · simp only [Pi.add_apply, Pi.sub_apply, flip_apply, ← add_apply,
      ← map_add, add_sub_cancel]
  · rw [Pi.add_apply, zero_add]
    rfl

lemma payment (h : F.High y a A) (k : F.Mist z) (L : E ⟶ᵣ G ⟶ᵣ H) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (fun x => L (y ω x) (z ω x)) := by
  filter_upwards [h.ray.payment k L, (k.face (h.bulk.map L)).thin] with ω h₁ h₂
  exact (h₁.add h₂).congr (.of_forall (funext fun _ => by
    rw [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply, sub_add_cancel]))

lemma diff (h : F.High y a A) (k : F.High z' b' B')
    (hy : F.Mist (fun ω => y ω - y' ω)) (hz : F.Mist (fun ω => z ω - z' ω))
    (L : E ⟶ᵣ G ⟶ᵣ H) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1)
      (fun x => L (y ω x) (z ω x) - L (y' ω x) (z' ω x)) := by
  filter_upwards [h.payment hz L, k.payment hy L.flip] with ω h₁ h₂
  exact (h₁.add h₂).congr (.of_forall (funext fun _ => by
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, map_sub, map_sub,
      flip_apply, flip_apply, sub_add_sub_cancel]))

end High

/-! ## Low variables -/

structure Low (F : Film c I J) (y : Shot E) (a : Stage E) (A : Amp J E) : Prop where
  bulk : Macro a 1
  smooth : ∀ᶠ ω in S.hp, Smooth (y ω)
  ray : F.Ray (fun ω => heavier (y ω - a)) (fun p => eucl p.η • A p) 0

lemma eucl_nz {η : V 3} (h : η ≠ 0) : eucl η ≠ 0 :=
  ((norm_pos_iff.mpr h).trans_le (norm_le_eucl _)).ne'

namespace Low

lemma of_center (hs : ∀ᶠ ω in S.hp, Smooth (y ω))
    (h : F.Ray (fun ω => heavier (y ω)) (fun p => eucl p.η • A p) 0) :
    F.Low y 0 A :=
  ⟨.zero, hs, by simpa only [sub_zero] using h⟩

lemma center (h : F.Low y 0 A) :
    F.Ray (fun ω => heavier (y ω)) (fun p => eucl p.η • A p) 0 := by
  simpa only [sub_zero] using h.ray

lemma fixed (h : Macro a 1) : F.Low (fun _ => a) a 0 :=
  ⟨h, .of_forall fun _ => h.smooth, by
    simp only [sub_self, map_zero, Pi.zero_apply, smul_zero]
    exact .zero⟩

lemma add (h : F.Low y a A) (k : F.Low y' a' A') :
    F.Low (fun ω => y ω + y' ω) (a+a') (A+A') :=
  ⟨h.bulk.add k.bulk, (h.smooth.and k.smooth).mono fun _ hk => hk.1.add hk.2,
    (h.ray.add k.ray).congr
      (always fun _ _ => by rw [← map_add, sub_add_sub_comm])
      (.of_forall fun _ _ => ⟨(smul_add ..).symm, add_zero _⟩)⟩

lemma map (h : F.Low y a A) (L : E ⟶ᵣ G) :
    F.Low (fun ω => L ∘ y ω) (L ∘ a) (L ∘ A) :=
  ⟨h.bulk.map L, h.smooth.mono fun _ hs => hs.map L, (h.ray.map L).congr
    (always fun _ _ => (heavier_map ..).symm.trans (congrArg heavier
      (funext fun _ => map_sub ..)))
    (.of_forall fun _ _ => ⟨L.map_smul .., map_zero _⟩)⟩

lemma congr (h : F.Low y a A) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω))
    (ha : Ev (a = a')) (hc : Ev (∀ p, F.w p ≠ 0 → A p = A' p)) :
    F.Low y' a' A' :=
  ⟨h.bulk.congr ha, (h.smooth.and he).mono fun _ h => h.1.congr h.2,
    h.ray.congr (he.mono fun _ he => (he.and ha).mono fun h =>
      congrArg heavier (congrArg₂ _ h.1 h.2))
      (hc.mono fun hc p hp => ⟨congrArg _ (hc p hp), rfl⟩)⟩

lemma change_field (h : F.Low y a A) (he : ∀ᶠ ω in S.hp, Ev (y ω = y' ω)) :
    F.Low y' a A :=
  h.congr he (.of_forall rfl) (.of_forall fun _ _ => rfl)

lemma change_base (h : F.Low y a A) (ha : Ev (a = a')) : F.Low y a' A :=
  h.congr (always fun _ _ => rfl) ha (.of_forall fun _ _ => rfl)

lemma change_amp (h : F.Low y a A) (hc : Ev (∀ p, F.w p ≠ 0 → A p = A' p)) :
    F.Low y a A' :=
  h.congr (always fun _ _ => rfl) (.of_forall rfl) hc

lemma zero : F.Low (E := E) (fun _ => 0) 0 0 :=
  fixed .zero

lemma neg (h : F.Low y a A) : F.Low (fun ω => -y ω) (-a) (-A) :=
  h.map (-(ContinuousLinearMap.id ℝ E))

lemma sub (h : F.Low y a A) (k : F.Low y' a' A') :
    F.Low (fun ω => y ω - y' ω) (a-a') (A-A') := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma fluct (h : F.Low y a A) : F.Low (fun ω => y ω - a) 0 A := by
  simpa only [sub_self, sub_zero] using h.sub (fixed h.bulk)

lemma sum {ys : ι → Shot E} {bs : ι → Stage E} {As : ι → Amp J E}
    (h : ∀ i ∈ t, F.Low (ys i) (bs i) (As i)) :
    F.Low (fun ω => ∑ i ∈ t, ys i ω) (∑ i ∈ t, bs i) (∑ i ∈ t, As i) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma prod (h : F.Low y a A) (k : F.Low z b B) :
    F.Low (fun ω => fun x => (y ω x,z ω x)) (fun x => (a x,b x))
      (fun p => (A p,B p)) := by
  refine ((h.map (.inl ℝ E G)).add (k.map (.inr ℝ E G))).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall (funext fun _ => ?_))
    (.of_forall fun _ _ => ?_)
  all_goals exact Prod.ext (add_zero _) (zero_add _)

section
variable {w : Shot (E × G)} {d : Stage (E × G)} {D : Amp J (E × G)}

lemma fst (h : F.Low w d D) :
    F.Low (fun ω => fun x => (w ω x).1) (fun x => (d x).1) (fun p => (D p).1) :=
  h.map (.fst ℝ E G)

lemma snd (h : F.Low w d D) :
    F.Low (fun ω => fun x => (w ω x).2) (fun x => (d x).2) (fun p => (D p).2) :=
  h.map (.snd ℝ E G)

end

section
variable [Fintype ι] {w : Shot (ι → E)} {d : Stage (ι → E)} {D : Amp J (ι → E)}

lemma proj (h : F.Low w d D) (i : ι) :
    F.Low (fun ω => fun x => w ω x i) (fun x => d x i) (fun p => D p i) :=
  h.map (.proj i)

lemma pi (h : ∀ i, F.Low (fun ω => fun x => w ω x i)
    (fun x => d x i) (fun p => D p i)) : F.Low w d D := by
  classical
  refine (sum (t := .univ) fun i _ => (h i).map (.single ℝ (fun _ => E) i)).congr
    (always fun _ _ => funext fun _ => ?_) (.of_forall (funext fun _ => ?_))
    (.of_forall fun _ _ => ?_)
  all_goals rw [Finset.sum_apply]; exact Finset.univ_sum_single _

end

lemma pull (h : F.Low y a A) :
    ∀ᶠ ω in S.hp, Ev (lighter (heavier (y ω - a)) = y ω - a) :=
  h.fluct.smooth.mono fun _ hs => hs.lighter_heavier

lemma small (h : F.Low y a A) : ∀ᶠ ω in S.hp, Wide (y ω - a) N⁻¹ :=
  (h.ray.small.and h.pull).mono fun _ h => h.1.congr h.2

lemma wide (h : F.Low y a A) : ∀ᶠ ω in S.hp, Wide (y ω) 1 :=
  h.small.mono fun _ => h.bulk.wide.of_pair

lemma faint (h : F.Low y a A) :
    ∀ᶠ ω in S.hp, ∀ x : Hy (V 3), ‖y ω x - a x‖ ≺ₛ 1 :=
  h.small.mono fun ω hw x => by
    change ‖(y ω - a) x‖ ≺ₛ 1
    fgrow [hw.bound x, Freq.large]

lemma mist (h : F.Low y a A) : F.Mist (fun ω => y ω - a) :=
  h.ray.light.congr h.pull

lemma high (h : F.Low y a A) : F.High y a 0 :=
  ⟨h.bulk, h.mist.ray⟩

lemma pull_pd (h : F.Low y a A) (i) :
    ∀ᶠ ω in S.hp, Ev (pd i (lighter (heavier (y ω - a))) = pd i (y ω) - pd i a) :=
  (h.pull.and h.smooth).mono fun _ hs =>
    (hs.1.and (hs.2.pd_sub h.bulk.smooth i)).mono fun h => (congrArg (pd i) h.1).trans h.2

protected theorem pd (h : F.Low y a A) (i) :
    F.High (fun ω => pd i (y ω)) (pd i a) (fun p => p.η i • A p) := by
  refine ⟨h.bulk.pd i, (h.ray.grad i).congr (h.pull_pd i) ?_⟩
  filter_upwards [F.far] with _ hf p hp
  rw [Pi.zero_apply, smul_zero, neg_zero, smul_smul,
    div_mul_cancel₀ _ (eucl_nz (hf p hp).1)]
  exact ⟨rfl,rfl⟩

/-- Reconstruct from mist in the fluctuation and ray in its gradient. -/
theorem of_pd (ha : Macro a 1) (hm : F.Mist (fun ω => y ω - a))
    (hd : ∀ i, F.High (fun ω => pd i (y ω)) (pd i a) (fun p => p.η i • A p)) :
    F.Low y a A := by
  have hs' := hm.ray.smooth
  have hs := (show F.High y a 0 from ⟨ha,hm.ray⟩).smooth
  have hr (i) : F.Ray (fun ω => pd i (y ω - a)) 0 (fun p => p.η i • A p) :=
    (hd i).ray.change_field (hs.mono fun _ h => (h.pd_sub ha.smooth i).mono fun he => he.symm)
  refine ⟨ha, hs, (hm.ray.light.ray.sub (Ray.sum (t := .univ) fun i _ => (hr i).grad i)).congr
    (hs'.mono fun _ h => h.recover.mono fun he => he.symm) ?_⟩
  filter_upwards [F.far] with _ hf p hp
  simp only [Pi.zero_apply, Pi.sub_apply, Finset.sum_apply, smul_zero, Finset.sum_const_zero,
    sub_zero, zero_sub, Finset.sum_neg_distrib, neg_neg, and_true]
  simp only [smul_smul, div_mul_eq_mul_div, ← Finset.sum_smul, ← Finset.sum_div, ← sq,
    ← eucl_sq]
  rw [sq, mul_div_cancel_right₀ _ (eucl_nz (hf p hp).1)]

end Low

lemma Ray.low (h : F.Ray y (fun p => eucl p.η • A p) 0) :
    F.Low (fun ω => lighter (y ω)) 0 A :=
  Low.of_center (h.smooth.mono fun _ hs => hs.lighter)
    (h.change_field (h.smooth.mono fun _ hs => hs.heavier_lighter.mono fun he => he.symm))

/-! ## Low times high -/

namespace Low

lemma mixed (h : F.Low y a A) (k : F.High z b B) (L : E ⟶ᵣ G ⟶ᵣ H) :
    F.Mist (fun ω => fun x => L (y ω x - a x) (z ω x)) := by
  have hh := k.ray.in_light h.ray L.flip
  have hh' := h.mist.face (k.bulk.map L.flip)
  refine (hh.add hh').congr ?_
  filter_upwards [h.pull] with ω he
  filter_upwards [he] with _ he
  funext x
  rw [Pi.add_apply, he, flip_apply, flip_apply, ← map_add, Pi.sub_apply,
    Pi.sub_apply, sub_add_cancel]

theorem mul_high (h : F.Low y a A) (k : F.High z b B) (L : E ⟶ᵣ G ⟶ᵣ H) :
    F.High (fun ω => fun x => L (y ω x) (z ω x))
      (fun x => L (a x) (b x)) (fun p => L (a p.x) (B p)) :=
  (k.face (h.bulk.map L)).change ((h.mixed k L).congr
    (always fun _ _ => funext fun _ => by rw [map_sub]; rfl))

lemma mix_diff (h : F.Low y a A) (h' : F.Low y' a A')
    (k : F.High z b B) (k' : F.High z' b' B') (hd : F.Mist (fun ω => z ω - z' ω))
    (L : E ⟶ᵣ G ⟶ᵣ H) :
    F.Mist (fun ω => fun x => L (y ω x) (z ω x) - L (y' ω x) (z' ω x)) := by
  refine (((h.mixed k L).add (hd.face (h.bulk.map L))).sub (h'.mixed k' L)).congr
    (always fun _ _ => funext fun _ => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, map_sub, sub_apply, sub_add_sub_cancel,
    sub_sub_sub_cancel_right]

end Low

/-! ## Composition on lows -/

namespace Low

lemma rest {φ : Hy (E → G)} (h : F.Low y a A) (hp : Plush φ a) :
    ∀ᶠ ω in S.hp, Wide (fun x => tangentRest φ (a x) (y ω x)) (N⁻¹ * N⁻¹) :=
  h.small.mono fun _ => hp.rest h.bulk.wide

lemma mist_plush {φ : Hy (E → G)} (h : F.Low y a A) (hp : Plush φ a) :
    F.Mist (fun ω => fun x => φ (y ω x) - φ (a x)) :=
  ((Mist.of_paid ((h.rest hp).mono fun _ hw => hw.pay S.one)).add
    (h.mist.face (h.bulk.plush hp.deriv))).congr
      (always fun _ _ => funext fun _ => sub_add_cancel ..)

lemma acted {φ : Hy (E → G ⟶ᵣ H)}
    (h : F.Low y a A) (hp : Plush φ a) (k : F.High z b B) :
    F.High (fun ω => fun x => φ (y ω x) (z ω x))
      (fun x => φ (a x) (b x)) (fun p => φ (a p.x) (B p)) := by
  apply (k.face (h.bulk.plush hp)).change
  have he : F.Mist (fun ω => fun x => tangentRest φ (a x) (y ω x) (z ω x)) := by
    apply Mist.of_paid
    filter_upwards [h.rest hp, k.wide] with ω hw hz
    apply Wide.pay _ S.one
    simpa only [one_mul] using! hz.bilin hw (apply ℝ H)
  have hd : Macro (fun x => (fderiv ℝ φ (a x)).flip) 1 :=
    (h.bulk.plush hp.deriv).map (flipₗᵢ ℝ E G H).toLinearIsometry.toContinuousLinearMap
  refine (he.add (h.mixed (k.face hd) (apply ℝ H))).congr
    (always fun ω _ => funext fun x => ?_)
  rw [Pi.add_apply, tangentRest, sub_apply]
  exact sub_add_cancel _ ((fderiv ℝ φ (a x)) (y ω x - a x) (z ω x))

theorem plush {φ : Hy (E → G)} (h : F.Low y a A) (hp : Plush φ a) :
    F.Low (fun ω => φ ∘ y ω) (φ ∘ a)
      (fun p => fderiv ℝ φ (a p.x) (A p)) := by
  refine of_pd (h.bulk.plush hp) (h.mist_plush hp) fun i =>
    (h.acted hp.deriv (h.pd i)).congr ?_
      ((hp.chain h.bulk.smooth i).mono fun he => he.symm)
      (.of_forall fun _ _ => map_smul ..)
  filter_upwards [h.small, h.smooth] with ω hw hs
  exact ((hp.shift hw).chain hs i).mono fun he => he.symm

end Low

namespace Low

lemma halo {s : Set E} (h : F.Low y a A) (ha : ∀ x : Hy (V 3), Halo 2 s (a x)) :
    ∀ᶠ ω in S.hp, ∀ x : Hy (V 3), Halo 2 s (y ω x) :=
  h.small.mono fun _ hw x => (ha x).perturb_norm (hw.faint x)

theorem chart {s : Set E} {φ : E → G} (h : F.Low y a A)
    (hc : ∀ e ∈ s, ContDiffAt ℝ (⊤ : ℕ∞) φ e) (ha : ∀ x : Hy (V 3), Halo 2 s (a x)) :
    F.Low (fun ω => φ ∘ y ω) (φ ∘ a)
      (fun p => fderiv ℝ φ (a p.x) (A p)) :=
  h.plush (fun x _ hz => ((ha x).perturb_norm hz).allJetAt hc)

theorem comp {φ : E → G} (h : F.Low y a A) (hc : ContDiff ℝ (⊤ : ℕ∞) φ) :
    F.Low (fun ω => φ ∘ y ω) (φ ∘ a)
      (fun p => fderiv ℝ φ (a p.x) (A p)) :=
  h.chart (fun _ _ => hc.contDiffAt) (fun x => .univ_of_norm (h.bulk.bound x))

theorem bilin (h : F.Low y a A) (k : F.Low z b B) (L : E ⟶ᵣ G ⟶ᵣ H) :
    F.Low (fun ω => fun x => L (y ω x) (z ω x))
      (fun x => L (a x) (b x))
      (fun p => L (a p.x) (B p) + L (A p) (b p.x)) := by
  let D := L.comp (ContinuousLinearMap.fst ℝ E G)
  refine ((h.prod k).comp (D.contDiff.clm_apply contDiff_snd)).change_amp
    (.of_forall fun _ _ => ?_)
  rw [(D.hasFDerivAt.clm_apply hasFDerivAt_snd).fderiv]
  rfl

lemma face {d : Stage (E ⟶ᵣ G)} (h : F.Low y a A) (hd : Macro d 1) :
    F.Low (fun ω => fun x => d x (y ω x))
      (fun x => d x (a x)) (fun p => d p.x (A p)) :=
  (h.bilin (fixed hd) (apply ℝ G)).change_amp
    (.of_forall fun _ _ => zero_add _)

lemma smul {d : Stage ℝ} (h : F.Low y a A) (hd : Macro d 1) :
    F.Low (fun ω => fun x => d x • y ω x)
      (fun x => d x • a x) (fun p => d p.x • A p) :=
  h.face (hd.map (lsmul ℝ ℝ))

end Low

lemma Mist.high (h : F.Mist y) : F.High y 0 0 :=
  .of_ray h.ray

lemma Mist.low (h : F.Mist y) (hd : ∀ i, F.Mist (fun ω => pd i (y ω))) : F.Low y 0 0 :=
  .of_center h.ray.smooth ((h.recover hd).ray.change_amp
    (.of_forall fun _ _ => ⟨(smul_zero _).symm,rfl⟩))

lemma Mist.of_small (h : ∀ᶠ ω in S.hp, Macro (y ω) N⁻¹) : F.Mist y :=
  .of_paid (h.mono fun _ hm => hm.payment S.s)

lemma Low.of_small (h : ∀ᶠ ω in S.hp, Macro (y ω) N⁻¹) : F.Low y 0 0 :=
  (Mist.of_small h).low (fun i => .of_small (h.mono fun _ hm => hm.pd i))

lemma Low.mixed_zero (h : F.Low y 0 A) (k : F.High z b B) (L : E ⟶ᵣ G ⟶ᵣ H) :
    F.Mist (fun ω => fun x => L (y ω x) (z ω x)) := by
  simpa only [Pi.zero_apply, sub_zero] using h.mixed k L

/-! ## Supplement for local quadratic nonlinearities

`Press` stands for the quadratic lower-order nonlinearity
$C(π u) u u$ in the equations. Here we produce the estimates we'll use.
In particular these give facts about the linearized coefficients even
though we use no formula for their mean in the solver. We do calculate
the response to an oscillatory variation.
-/

lemma Hot.sum {ys : ι → Shot E} {as' : ι → Stage E}
    (h : ∀ i ∈ t, F.Hot (ys i) (as' i)) :
    F.Hot (fun ω => ∑ i ∈ t, ys i ω) (∑ i ∈ t, as' i) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .fixed .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma hot_clm {T : Shot (E ⟶ᵣ G)}
    (h : ∀ e, ∃ b : Stage G, F.Hot (fun ω => fun x => T ω x e) b) :
    ∃ d : Stage (E ⟶ᵣ G), F.Hot T d := by
  choose b hb using h
  refine ⟨_, (Hot.sum (t := .univ) fun i _ =>
    (hb (unitVec E i)).map (smulRightL ℝ E G (get E i))).change_field
      (always fun _ _ => funext fun _ => ?_)⟩
  ext
  rw [Finset.sum_apply, sum_apply]
  exact eval ..

section

lemma Low.touch {C : Shot (E ⟶ᵣ G)} {d : Stage (E ⟶ᵣ G)} {D : Amp J (E ⟶ᵣ G)}
    (h : F.Low C d D) (k : F.High y a A) :
    F.High (fun ω => fun x => C ω x (y ω x))
      (fun x => d x (a x)) (fun p => d p.x (A p)) :=
  h.mul_high k (.id ℝ _)

variable {C C' : Shot (E ⟶ᵣ G ⟶ᵣ H)} {d : Stage (E ⟶ᵣ G ⟶ᵣ H)}
  {D D' : Amp J (E ⟶ᵣ G ⟶ᵣ H)}

lemma Low.pair (h : F.Low C d D) (k : F.High y a A) (l : F.High z b B) :
    ∃ m : Stage H, F.Mass (fun p => d p.x (A p) (B p)) m ∧
      F.Hot (fun ω => fun x => C ω x (y ω x) (z ω x))
        (fun x => d x (a x) (b x) + m x) :=
  (h.touch k).pair l (.id ℝ _)

lemma Low.diff (h : F.Low C d D) (h' : F.Low C' d D')
    (k : F.High y a A) (k' : F.High y' a' A') (l' : F.High z' b' B')
    (hy : F.Mist (fun ω => y ω - y' ω)) (hz : F.Mist (fun ω => z ω - z' ω)) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1)
      (fun x => C ω x (y ω x) (z ω x) - C' ω x (y' ω x) (z' ω x)) :=
  (h.touch k).diff l' (h.mix_diff h' k k' hy (.id ℝ _)) hz (.id ℝ _)

end

end Film

structure Press (E G H : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] where
  head : E ⟶ᵣ G
  C : G → E ⟶ᵣ E ⟶ᵣ H
  domain : Set G
  cd : ∀ g ∈ domain, ContDiffAt ℝ (⊤ : ℕ∞) C g

namespace Press

open Film

variable (P : Press E G H)

def push (e : E) : H :=
  P.C (P.head e) e e

def burst (g : G) (u : E) : H :=
  P.C g u u

def mix (g : G) (u v : E) : H :=
  P.C g u v + P.C g v u

def turn (g k : G) (u v : E) : H :=
  P.mix g u v + fderiv ℝ P.C g k u u

lemma turn_zero (g : G) (u v : E) : P.turn g 0 u v = P.mix g u v := by
  simp [turn]

lemma turn_zero_zero (g : G) (u : E) : P.turn g 0 u 0 = 0 := by
  simp [turn_zero, mix]

lemma fderiv_apply {e : E} (h : DifferentiableAt ℝ P.C (P.head e)) (d : E) :
    fderiv ℝ P.push e d = P.turn (P.head e) (P.head d) e d := by
  have hc := h.hasFDerivAt.comp e P.head.hasFDerivAt
  change fderiv ℝ (fun e => (P.C ∘ P.head) e (_root_.id e) (_root_.id e)) e d = _
  rw [((hc.clm_apply (hasFDerivAt_id e)).clm_apply (hasFDerivAt_id e)).fderiv]
  exact (add_assoc (P.C (P.head e) e d) (P.C (P.head e) d e) _).symm

variable {F : Film c I J}
variable {y y' : Shot E} {a a' : Stage E}
variable {A A' : Amp J E} {B B' : Amp J G}

def Inside (a : Stage E) : Prop :=
  ∀ x : Hy (V 3), Halo 2 P.domain (P.head (a x))

variable {P}

lemma Inside.plush (ha : P.Inside a) : Plush P.C (P.head ∘ a) :=
  fun x _ hz => ((ha x).perturb_norm hz).allJetAt P.cd

lemma pair (ha : P.Inside a) (h : F.High y a A)
    (l : F.Low (fun ω => P.head ∘ y ω) (P.head ∘ a) B) :
    ∃ m : Stage H, F.Mass (fun p => P.burst (P.head (a p.x)) (A p)) m ∧
      F.Hot (fun ω => P.push ∘ y ω) (fun x => P.push (a x) + m x) :=
  (l.plush ha.plush).pair h h

lemma diff (ha : P.Inside a) (h : F.High y a A) (h' : F.High y' a A')
    (l : F.Low (fun ω => P.head ∘ y ω) (P.head ∘ a) B)
    (l' : F.Low (fun ω => P.head ∘ y' ω) (P.head ∘ a) B')
    (hy : F.Mist (fun ω => y ω - y' ω)) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (P.push ∘ y ω - P.push ∘ y' ω) :=
  (l.plush ha.plush).diff (l'.plush ha.plush) h h' h' hy hy

lemma turn_pair (ha : P.Inside a) (h : F.High y a A) (h' : F.High y' a' A')
    (l : F.Low (fun ω => P.head ∘ y ω) (P.head ∘ a) B)
    (l' : F.Low (fun ω => P.head ∘ y' ω) (P.head ∘ a') B') :
    ∃ m : Stage H, F.Mass (fun p =>
      P.turn (P.head (a p.x)) (P.head (a' p.x)) (A p) (A' p)) m ∧
      F.Hot (fun ω => fun x => fderiv ℝ P.push (y ω x) (y' ω x))
        (fun x => P.turn (P.head (a x)) (P.head (a' x)) (a x) (a' x) + m x) := by
  have hc := l.plush ha.plush
  have hd := (l.plush ha.plush.deriv).bilin l' (.id ℝ _)
  obtain ⟨_, h₁, k₁⟩ := hc.pair h h'
  obtain ⟨_, h₂, k₂⟩ := hc.pair h' h
  obtain ⟨_, h₃, k₃⟩ := hd.pair h h
  refine ⟨_, (h₁.add h₂).add h₃, ((k₁.add k₂).add k₃).congr ?_ (.of_forall (funext fun x => ?_))⟩
  · filter_upwards [l.small] with ω hw
    simp only [funext_iff, ev_forall]
    intro x
    filter_upwards [((ha.plush.shift hw).jet x 1).cd] with _ hcd using
      (P.fderiv_apply (hcd.differentiableAt (by simp)) _).symm
  · rw [Pi.add_apply, Pi.add_apply]
    conv_lhs => lhs; rw [add_add_add_comm]
    exact add_add_add_comm ..

/-- Linearized coefficients also have means. -/
theorem linearization (ha : P.Inside a) (h : F.High y a A)
    (l : F.Low (fun ω => P.head ∘ y ω) (P.head ∘ a) B) :
    ∃ T : Stage (E ⟶ᵣ H), F.Hot (fun ω => fderiv ℝ P.push ∘ y ω) T := by
  apply hot_clm
  intro e
  have he : Macro (fun _ => e) 1 := Macro.const (.const _)
  obtain ⟨_, _, k⟩ := turn_pair ha h (.fixed he) l (.fixed (he.map P.head))
  exact ⟨_, k⟩

/-- Response in the linearization to a centered oscillatory variation. -/
theorem response (ha : P.Inside a) (h : F.High y a A) (h' : F.High y' 0 A')
    (l : F.Low (fun ω => P.head ∘ y ω) (P.head ∘ a) B)
    (l' : F.Low (fun ω => P.head ∘ y' ω) (P.head ∘ 0) B') :
    ∃ m : Stage H, F.Mass (fun p => P.mix (P.head (a p.x)) (A p) (A' p)) m ∧
      F.Hot (fun ω => fun x => fderiv ℝ P.push (y ω x) (y' ω x)) m := by
  obtain ⟨m, hm, k⟩ := turn_pair ha h h' l l'
  simp only [Pi.zero_apply, map_zero, turn_zero] at hm
  simp only [Pi.zero_apply, map_zero, turn_zero_zero, zero_add] at k
  exact ⟨m, hm, k⟩

end Press

end Tone

/-!
# Linear compensation and profiled fields of pairs

We weld in the cofactor variables. Here we treat a key device of
Rh: preliminary constraint repair, by an order-minus-one operator
(order-minus-two on the metric). It leaves a much smaller error for
the final, nonlinear solver. See the correction with $P$ in Rh3
and the related construction of the fresh packets.

Here we can use a constant-coefficient approximate right inverse
of the principal part. Consider it on two classes of errors.

* If the constraint error is centered hot, the resulting correction
  (at jet level) is mist; this is for the preliminary repair.
* If it results from applying the principal part to profiled waves
  (in its symbol kernel), the correction is at least profiled with
  zero amplitudes. This is for passing from raw to better fresh
  packets. NB zero profile doesn't imply mist.

The last part of the file gives the final weld in profile terms,
invoking the deterministic solver (in particular it covers a matter
of support: the chosen correction is supported together with all its
pieces).

We calculate cutoff variations and include the abstract procedure for
the preliminary repair and for producing these better waves.
-/

open Constraint Constraint.Change
local notation "M" => Mat 3 3

abbrev Stack := M × M
abbrev Bill := ℝ × V 3

/-! ## Constant coefficient compensation -/

namespace Inverter

/-- Map from potentials to metric part. -/
def block : Bill ⟶ᵣ M :=
  (ContinuousLinearMap.fst ℝ ℝ (V 3)).smulRight (-1)

/-- Map from first derivatives of potentials to momentum part. -/
def sweep : (Fin 3 → Bill) ⟶ᵣ M :=
  LinearMap.toContinuousLinearMap {
    toFun g := Matrix.of fun i j =>
      (if i = j then ∑ k, (g k).2 k else 0) - (g i).2 j - (g j).2 i
    map_add' g h := by
      ext i j
      simp only [Matrix.of_apply, Pi.add_apply, Prod.snd_add, Matrix.add_apply,
        Finset.sum_add_distrib, sub_add_sub_comm]
      split <;> simp only [add_zero]
    map_smul' c g := by
      ext i j
      simp only [Matrix.of_apply, Pi.smul_apply, Prod.smul_snd, Matrix.smul_apply,
        RingHom.id_apply, smul_sub, ← Finset.smul_sum]
      split <;> simp only [smul_zero]
  }

lemma block_apply (g i j) :
    block g i j = if i = j then -g.1 else 0 := by
  change (g.1 • (-1 : M)) i j = _
  by_cases h : i = j <;> simp [h]

lemma sweep_apply (g i j) :
    sweep g i j = (if i = j then ∑ k, (g k).2 k else 0) - (g i).2 j - (g j).2 i := rfl

def lift (f : Source) : Pair :=
  fun x => (block (f x), sweep (fun i => pd i f x))

lemma symm (f : Source) : IsSymm (lift f) := by
  intro x
  constructor <;> ext i j
  · simp only [lift, Matrix.transpose_apply, block_apply, eq_comm]
  · simp only [lift, Matrix.transpose_apply, sweep_apply, eq_comm]
    exact sub_right_comm ..

lemma lap {f : Source} (hf : ContDiff ℝ 2 f) :
    L (lift f) = -(∑ i, pd i (pd i f)) := by
  funext x
  have hd := hf.differentiable (by decide)
  have hd' (i) := (hf.pd i (m := 1) (by decide)).differentiable one_ne_zero x
  have he (i j) : pd i (pd j (fst (lift f))) x = block (pd i (pd j f) x) := by
    rw [show pd j (fst (lift f)) = fun y => block (pd j f y)
      from funext fun _ => pd_clm_comp _ (hd _)]
    exact pd_clm_comp _ (hd' j)
  have he' (i) : pd i (snd (lift f)) x = sweep (fun j => pd i (pd j f) x) :=
    (pd_clm_comp sweep (differentiableAt_pi.mpr hd')).trans (congrArg _ (pd_pi hd'))
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [L, he, block_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_neg_distrib, Pi.neg_apply, Finset.sum_apply, Prod.fst_neg, Prod.fst_sum]
  · simp only [L, he', sweep_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Pi.neg_apply, Finset.sum_apply, Prod.snd_neg,
      Prod.snd_sum]
    conv_lhs => lhs; lhs; arg 2; ext k; rw [pd_comm hf.contDiffAt i k]
    rw [sub_self, zero_sub]

end Inverter

/-- Approximate right inverse of the principal part. -/
def compensate (f : Source) : Pair :=
  Inverter.lift (lighter (lighter f))

lemma compensate_symm (f) : IsSymm (compensate f) :=
  Inverter.symm _

lemma L_compensate [TorBoxAPI] [Harmony] {f : Stage Bill} (hf : Smooth f) :
    Ev (L (compensate f) = f - lighter (lighter f)) := by
  filter_upwards [hf.lighter.lighter.cd 2, hf.lighter.lighter.heavier_heavier,
    hf.lighter.heavier_lighter, hf.heavier_lighter] with _ hd he e₁ e₂
  rw [e₁, e₂] at he
  rw [compensate, Inverter.lap (by simpa using hd)]
  conv_rhs => lhs; rw [he]
  rw [sub_right_comm, sub_self, zero_sub]

/-! ## Pair bookkeeping -/

section

variable {u : Stage Stack}

/-- Smoothness of a jet. -/
lemma jet_sm (h : Smooth u) : Smooth (jet u) :=
  h.prod (Smooth.pi fun i => (h.map (.fst ℝ M M)).pd i)

lemma pair_reg (h : Smooth u) : Ev (Reg u) :=
  (jet_sm h).diff

lemma L_flux_ev (h : Smooth u) :
    Ev (L u = ∑ i, (flux i) ∘ (pd i (jet u))) :=
  (pair_reg h).mono fun hr => funext fun x => by rw [Finset.sum_apply]; exact hr.L_flux x

lemma L_sm (h : Smooth u) : Smooth (L u) :=
  (Smooth.sum (s := .univ) fun i _ => ((jet_sm h).pd i).map (flux i)).congr
    ((L_flux_ev h).mono fun h => h.symm)

variable [TorBoxAPI]

lemma jet_macro (h : Macro u 1) : Macro (jet u) 1 :=
  h.prod (Macro.pi fun i => (h.map (.fst ℝ M M)).pd i)

lemma L_macro (h : Macro u 1) : Macro (L u) 1 :=
  (Macro.sum (t := .univ) fun i _ => ((jet_macro h).pd i).map (flux i)).congr
    ((L_flux_ev h.smooth).mono fun h => h.symm)

lemma grad_macro {u : Stage ℝ} {c : Hy ℝ} (h : Macro u c) : Macro (grad u) c :=
  Macro.pi h.pd

lemma cut_macro {u : Stage ℝ} {c : Hy ℝ} (h : Macro u c) : Macro (cutJet u) c :=
  (grad_macro h).prod (.pi (grad_macro h).pd)

end

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## Supplementary internal regularity

Most arguments here use `Smooth` (all standard orders). When genuine
smoothness is required on data passing through the solver, track that
as a separate condition. The solver below preserves it. -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual smoothness of a shot. Periodicity is tracked separately. -/
def Velvet [Freq] (S : Session) (y : Shot E) : Prop :=
  ∀ᶠ ω in S.hp, Ev (ContDiff ℝ ∞ (y ω))

section
variable [Freq] {S : Session} {y z : Shot E}

lemma Velvet.zero : Velvet S (fun _ => (0 : Stage E)) :=
  .of_forall fun _ => .of_forall contDiff_const

lemma Velvet.add (h : Velvet S y) (k : Velvet S z) : Velvet S (fun ω => y ω + z ω) :=
  (h.and k).mono fun _ p => (p.1.and p.2).mono fun g => g.1.add g.2

lemma Velvet.sub (h : Velvet S y) (k : Velvet S z) : Velvet S (fun ω => y ω - z ω) :=
  (h.and k).mono fun _ p => (p.1.and p.2).mono fun g => g.1.sub g.2

end

lemma smooth_const {u : V 3 → E} : Smooth u ↔ TPer u ∧ ContDiff ℝ ∞ u := by
  rw [contDiff_infty]
  exact
    ⟨fun h => ⟨ev_const.mp h.per, fun k => ev_const.mp (h.cd k)⟩,
     fun h => ⟨.of_forall h.1, fun k => .of_forall (h.2 k)⟩⟩

end

lemma cd_compensate [TorBoxAPI] [Harmony] {u : Source} (hp : TPer u)
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (compensate u) := by
  have h := (smooth_const.mp (smooth_const.mpr ⟨hp,hu⟩).lighter.lighter).2
  exact (Inverter.block.contDiff.comp h).prodMk
    (Inverter.sweep.contDiff.comp (contDiff_pi.mpr fun i => h.pd i (by decide)))

/-! ## Waves in pairs -/

def tip (η : V 3) (x : Stack) : Jet :=
  ((0,x.2), fun i => η i • x.1)

/-- The principal symbol kills the wave. -/
def Silent (η : V 3) (x : Stack) : Prop :=
  ∑ i, flux i (η i • tip η x) = 0

lemma silent_zero (η : V 3) : Silent η 0 := by
  simp only [Silent, tip, Prod.fst_zero, smul_zero, Prod.snd_zero]
  change (∑ i, flux i (η i • 0)) = 0
  simp

lemma tip_smul (η : V 3) (r : ℝ) (x : Stack) :
    tip η (r • x) = r • tip η x :=
  Prod.ext (Prod.ext (smul_zero _).symm rfl) (funext fun _ => smul_comm ..)

lemma Silent.smul {η : V 3} {x : Stack} (h : Silent η x) (r : ℝ) :
    Silent η (r • x) := by
  simp only [Silent, tip_smul, smul_comm _ r, map_smul _ r, ← Finset.smul_sum]
  rw [h, smul_zero]

variable [TorBoxAPI] [Harmony] [Freq] [Later]
variable {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]

namespace Film

structure Stave (F : Film c I J) (y : Shot Stack) (a : Stage Stack) (A : Amp J Stack) : Prop where
  low : F.Low (fun ω => fst (y ω)) (fst a) (fun p => (A p).1)
  high : F.High (fun ω => snd (y ω)) (snd a) (fun p => (A p).2)

variable {F : Film c I J}
variable {y z : Shot Stack} {a b : Stage Stack} {A B : Amp J Stack}

namespace Stave

lemma bulk (h : F.Stave y a A) : Macro a 1 :=
  h.low.bulk.prod h.high.bulk

protected lemma jet (h : F.Stave y a A) :
    F.High (fun ω => jet (y ω)) (jet a) (fun p => tip p.η (A p)) :=
  (h.low.high.prod h.high).prod (.pi h.low.pd)

lemma smooth (h : F.Stave y a A) : ∀ᶠ ω in S.hp, Smooth (y ω) :=
  h.jet.fst.smooth

lemma reg (h : F.Stave y a A) : ∀ᶠ ω in S.hp, Ev (Reg (y ω)) :=
  h.smooth.mono fun _ => pair_reg

lemma congr (h : F.Stave y a A) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω))
    (ha : Ev (a = b)) (hc : Ev (∀ p, F.w p ≠ 0 → A p = B p)) :
    F.Stave z b B :=
  ⟨h.low.congr (he.mono fun _ he => he.mono (congrArg fst)) (ha.mono (congrArg fst))
      (hc.mono fun hc p hp => congrArg Prod.fst (hc p hp)),
    h.high.congr (he.mono fun _ he => he.mono (congrArg snd)) (ha.mono (congrArg snd))
      (hc.mono fun hc p hp => congrArg Prod.snd (hc p hp))⟩

lemma change_field (h : F.Stave y a A) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    F.Stave z a A :=
  h.congr he (.of_forall rfl) (.of_forall fun _ _ => rfl)

lemma change_amp (h : F.Stave y a A) (hc : Ev (∀ p, F.w p ≠ 0 → A p = B p)) :
    F.Stave y a B :=
  h.congr (always fun _ _ => rfl) (.of_forall rfl) hc

lemma fixed (h : Macro a 1) : F.Stave (fun _ => a) a 0 :=
  ⟨.fixed (h.map (.fst ℝ M M)), .fixed (h.map (.snd ℝ M M))⟩

lemma zero : F.Stave (fun _ => 0) 0 0 :=
  fixed .zero

lemma add (h : F.Stave y a A) (k : F.Stave z b B) :
    F.Stave (fun ω => y ω + z ω) (a+b) (A+B) :=
  ⟨h.low.add k.low, h.high.add k.high⟩

lemma neg (h : F.Stave y a A) :
    F.Stave (fun ω => -y ω) (-a) (-A) :=
  ⟨h.low.neg, h.high.neg⟩

lemma sub (h : F.Stave y a A) (k : F.Stave z b B) :
    F.Stave (fun ω => y ω - z ω) (a-b) (A-B) :=
  ⟨h.low.sub k.low, h.high.sub k.high⟩

lemma smul {d : Stage ℝ} (h : F.Stave y a A) (hd : Macro d 1) :
    F.Stave (fun ω => d • y ω) (d • a) (fun p => d p.x • A p) :=
  ⟨h.low.smul hd, h.high.smul hd⟩

lemma cut {d : Stage ℝ} (h : F.Stave y 0 A) (hd : Macro d 1) :
    F.Stave (fun ω => d • y ω) 0 (fun p => d p.x • A p) := by
  simpa only [smul_zero] using h.smul hd

lemma fluct (h : F.Stave y a A) : F.Stave (fun ω => y ω - a) 0 A :=
  ⟨h.low.fluct, h.high.fluct⟩

lemma jet_center (h : F.Stave y 0 A) :
    F.High (fun ω => jet (y ω)) 0 (fun p => tip p.η (A p)) := by
  simpa only [jet_zero] using h.jet

end Stave

/-! ## Veils (jet-level mist)

We use definitional transfer of these across two films.
-/

def Veil (F : Film c I J) (y : Shot Stack) : Prop :=
  F.Mist (fun ω => jet (y ω))

namespace Veil

lemma mist (h : F.Veil y) : F.Mist (fun ω => jet (y ω)) := h

lemma congr (h : F.Veil y) (he : ∀ᶠ ω in S.hp, Ev (y ω = z ω)) :
    F.Veil z :=
  h.mist.congr (he.mono fun _ he => he.mono (congrArg jet))

lemma low (h : F.Veil y) :
    F.Mist (fun ω => fst (y ω)) := by
  exact (h.mist.map (.fst ℝ _ _)).map (.fst ℝ M M)

lemma stave (h : F.Veil y) : F.Stave y 0 0 :=
  ⟨h.low.low (fun i => (h.mist.map (.snd ℝ _ _)).map (.proj i)), h.mist.high.fst.snd⟩

lemma reg (h : F.Veil y) : ∀ᶠ ω in S.hp, Ev (Reg (y ω)) :=
  h.stave.reg

lemma add (h : F.Veil y) (k : F.Veil z) :
    F.Veil (fun ω => y ω + z ω) := by
  refine (h.mist.add k.mist).congr ?_
  filter_upwards [h.reg, k.reg] with ω hr kr
  exact (hr.and kr).mono fun h => (h.1.jet_add h.2).symm

lemma neg (h : F.Veil y) :
    F.Veil (fun ω => -y ω) :=
  h.mist.neg.congr (always fun _ _ => (jet_neg _).symm)

lemma of_paid (h : ∀ᶠ ω in S.hp, Paid S.s (jet (y ω))) : F.Veil y :=
  Mist.of_paid h

lemma zero : F.Veil (fun _ => 0) :=
  Mist.zero.congr (always fun _ _ => jet_zero.symm)

lemma sum {ι : Type} {ys : ι → Shot Stack} {t : Finset ι}
    (h : ∀ i ∈ t, F.Veil (ys i)) :
    F.Veil (fun ω => ∑ i ∈ t, ys i ω) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma cut {d : Stage ℝ} (h : F.Veil y) (hd : Macro d 1) :
    F.Veil (fun ω => d • y ω) := by
  refine ((h.mist.smul hd).add (h.low.face ((grad_macro hd).map jcomm))).congr ?_
  filter_upwards [h.reg] with ω hr
  filter_upwards [hr, hd.smooth.cd 2] with _ hr hc using (hr.jet_mul (by simpa using hc)).symm

end Veil

lemma Stave.adjust (h : F.Stave y a A) (k : F.Veil z) :
    F.Stave (fun ω => y ω + z ω) a A := by
  simpa only [add_zero] using h.add k.stave

lemma Stave.modulate {e : Shot ℝ} (h : F.Stave y a A)
    (he : ∀ᶠ ω in S.hp, Macro (e ω) N⁻¹) :
    F.Veil (fun ω => e ω • y ω) := by
  refine (((Low.of_small he).mixed_zero h.jet (.lsmul ℝ ℝ)).add
    ((Low.of_small (he.mono fun _ he => grad_macro he)).mixed_zero h.low.high jcomm)).congr ?_
  filter_upwards [h.reg, he] with ω hr he
  filter_upwards [hr, he.smooth.cd 2] with _ hr hc using (hr.jet_mul (by simpa using hc)).symm

/-! ## Compensating the principal part -/

open Inverter

variable {f : Shot Bill}

lemma compensate_stave (h : F.Ray (fun ω => lighter (f ω)) 0 0) :
    F.Stave (fun ω => compensate (f ω)) 0 0 := by
  have k : F.Low (fun ω => lighter (lighter (f ω))) 0 0 :=
    Ray.low (h.change_amp (.of_forall fun _ _ => ⟨(smul_zero _).symm,rfl⟩))
  refine ⟨(k.map block).congr (always fun _ _ => rfl)
    (.of_forall (funext fun _ => map_zero _)) (.of_forall fun _ _ => map_zero _), ?_⟩
  have hd : F.High (fun ω => fun x i => pd i (lighter (lighter (f ω))) x) 0 0 :=
    .pi fun i => (k.pd i).congr (always fun _ _ => rfl)
      (.of_forall (funext fun _ => pd_zero)) (.of_forall fun _ _ => smul_zero _)
  exact (hd.map sweep).congr (always fun _ _ => rfl)
    (.of_forall (funext fun _ => map_zero _)) (.of_forall fun _ _ => map_zero _)

lemma compensate_veil (h : F.Spray f) :
    F.Veil (fun ω => compensate (f ω)) := by
  have hd : F.Mist (fun ω => fun x i => pd i (lighter (lighter (f ω))) x) :=
    .pi h.mist.grad
  refine ((h.mist.ray.light.map block).prod (hd.map sweep)).prod (.pi fun i =>
    ((h.mist.grad i).map block).congr ?_)
  exact h.mist.ray.light.ray.smooth.mono fun _ hs =>
    (hs.pd_map i block).mono fun he => he.symm

lemma Stave.quiet (h : F.Stave y 0 A) (hq : Ev (∀ p, F.w p ≠ 0 → Silent p.η (A p))) :
    F.Ray (fun ω => lighter (L (y ω))) 0 0 := by
  refine (Ray.sum (t := .univ) fun i _ => (h.jet_center.center.grad i).map (flux i)).congr ?_ ?_
  · filter_upwards [h.smooth] with ω hs
    filter_upwards [L_flux_ev hs, eventually_all.mpr (jet_sm hs).lighter_pd] with _ hf hd
    rw [hf, map_sum]
    simp only [Function.comp_def, lighter_map, hd]
  · filter_upwards [hq] with _ hq p hp
    simp only [Pi.zero_apply, smul_zero, Finset.sum_apply, Function.comp_apply, map_zero,
      Finset.sum_const_zero, and_true, div_eq_inv_mul, mul_smul, map_neg,
      map_smul _ (eucl _)⁻¹, Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [hq p hp, smul_zero, neg_zero]

end Film

/-- Projection used on raw fresh waves. -/
def project (y : Pair) : Pair :=
  y - compensate (L y)

lemma project_symm {y : Pair} (h : IsSymm y) : IsSymm (project y) :=
  h.sub (compensate_symm _)

namespace Film
variable {F : Film c I J}
variable {y z : Shot Stack} {a b : Stage Stack} {A B : Amp J Stack}

/-- An improved wave: the principal constraint output is centered hot.
One also wants symmetry of the matrices and support conditions on
the physical patch; these are separate. -/
structure Fresh (F : Film c I J) (y : Shot Stack) (A : Amp J Stack) : Prop where
  stave : F.Stave y 0 A
  flat : F.Hot (fun ω => L (y ω)) 0

protected theorem Stave.project (h : F.Stave y 0 A)
    (hq : Ev (∀ p, F.w p ≠ 0 → Silent p.η (A p))) :
    F.Fresh (fun ω => project (y ω)) A := by
  have hf := h.quiet hq
  have hc := compensate_stave hf
  refine ⟨?_, hf.light.hot.change_field ?_⟩
  · simpa only [project, sub_zero] using h.sub hc
  filter_upwards [h.smooth, hc.reg] with ω hs hr
  filter_upwards [pair_reg hs, hr, L_compensate (L_sm hs)] with _ hy hc he
  rw [project, hy.L_sub hc, he, sub_sub_cancel]

lemma Stave.cut_L {d : Stage ℝ} (h : F.Stave y 0 A) (hd : Macro d 1) :
    F.Hot (fun ω => L (d • y ω) - d • L (y ω)) 0 := by
  refine (h.jet_center.center.face ((cut_macro hd).map lcomm)).hot.change_field ?_
  filter_upwards [h.reg] with ω hr
  filter_upwards [hr, hd.smooth.cd 2] with _ hr hc
  rw [hr.L_mul (by simpa using hc), add_sub_cancel_left]

lemma Fresh.cut {d : Stage ℝ} (h : F.Fresh y A) (hd : Macro d 1) :
    F.Fresh (fun ω => d • y ω) (fun p => d p.x • A p) :=
  ⟨h.stave.cut hd, ((h.stave.cut_L hd).add (h.flat.smul hd)).congr
    (always fun _ _ => sub_add_cancel ..)
    (.of_forall (funext fun _ => (zero_add _).trans (smul_zero _)))⟩

lemma Fresh.change_amp (h : F.Fresh y A)
    (hc : Ev (∀ p, F.w p ≠ 0 → A p = B p)) : F.Fresh y B :=
  ⟨h.stave.change_amp hc,h.flat⟩

end Film

/-! ## Abstract correction for a quadratic constraint -/

open Function

structure Mill extends Press Jet M Bill where
  seat (j : Jet) : head j = j.1.1

def Mill.lower (P : Mill) (y : Pair) : Source :=
  P.push ∘ jet y

def Mill.demand (P : Mill) (y : Pair) : Source :=
  L y + P.lower y

lemma Mill.locality (P : Mill) {y z : Pair} {x : V 3} (h : y =ᶠ[𝓝 x] z) :
    P.demand y x = P.demand z x := by
  simp only [demand, Pi.add_apply, lower, Function.comp_apply, L_congr h, jet_congr h]

omit [TorBoxAPI] [Harmony] [Freq] [Later] in
lemma Mill.cd_push (P : Mill) {j : Jet} (hj : P.head j ∈ P.domain) :
    ContDiffAt ℝ ∞ P.push j :=
  (((P.cd _ hj).comp j P.head.contDiff.contDiffAt).clm_apply contDiffAt_id).clm_apply
    contDiffAt_id

omit [TorBoxAPI] [Harmony] [Freq] [Later] in
lemma Mill.cd_demand (P : Mill) {y : Pair} (hy : ContDiff ℝ ∞ y)
    (hh : ∀ x, P.head (jet y x) ∈ P.domain) :
    ContDiff ℝ ∞ (P.demand y) :=
  (Repair.cd_L hy).add (contDiff_iff_contDiffAt.mpr fun x =>
    (P.cd_push (hh x)).comp x (Repair.cd_jet hy).contDiffAt)

def Mill.Anchor (P : Mill) (a : Stage Stack) : Prop :=
  ∀ x : Hy (V 3), Halo 2 P.domain (fst a x)

lemma Mill.Anchor.inside {P : Mill} {a : Stage Stack} (ha : P.Anchor a) :
    P.Inside (jet a) := by
  intro x
  simp only [P.seat]
  exact ha x

def Mill.spark (P : Mill) (a : Stage Stack) (A : Amp J Stack) : Amp J Bill :=
  fun p => P.burst (fst a p.x) (tip p.η (A p))

def Mill.responseAmp (P : Mill) (a : Stage Stack) (A B : Amp J Stack) : Amp J Bill :=
  fun p => P.mix (fst a p.x) (tip p.η (A p)) (tip p.η (B p))

namespace Film
variable {F : Film c I J} {P : Mill}
variable {y z : Shot Stack} {a : Stage Stack} {A B : Amp J Stack}

namespace Stave

lemma seat (h : F.Stave y a A) (P : Mill) :
    F.Low (fun ω => P.head ∘ jet (y ω)) (P.head ∘ jet a) (fun p => (A p).1) := by
  simp only [Function.comp_def, P.seat]
  exact h.low

lemma regular (h : F.Stave y a A) (ha : P.Anchor a) :
    ∀ᶠ ω in S.hp, Repair.Regular P.push (jet (y ω)) := by
  filter_upwards [h.jet.wide, (h.seat P).halo ha.inside] with ω hw hh
  exact Repair.Regular.quad P.head (.id ℝ Jet) P.cd hw hh

lemma velvet_demand (h : F.Stave y a A) (ha : P.Anchor a) (op : IsOpen P.domain)
    (hy : Velvet S y) : Velvet S (fun ω => P.demand (y ω)) := by
  filter_upwards [hy, (h.seat P).halo ha.inside] with ω hy hh
  have hd : Ev (∀ x, P.head (jet (y ω) x) ∈ P.domain) :=
    ev_forall.mpr fun x => (hh x).mem op
  exact (hy.and hd).mono fun g => P.cd_demand g.1 g.2

lemma pair (h : F.Stave y a A) (ha : P.Anchor a) :
    ∃ m : Stage Bill, F.Mass (P.spark a A) m ∧
      F.Hot (fun ω => P.lower (y ω)) (P.lower a + m) := by
  have ht := Press.pair ha.inside h.jet (h.seat P)
  simp only [P.seat] at ht
  exact ht

lemma macro_lower (h : F.Stave y a A) (ha : P.Anchor a) : Macro (P.lower a) 1 := by
  have hj := jet_macro h.bulk
  have hc := (hj.map P.head).plush ha.inside.plush
  exact (hc.both hj (.id ℝ _)).both hj (.id ℝ _)

lemma turn (h : F.Stave y a A) (ha : P.Anchor a) (k : F.Stave z 0 B) :
    F.Hot (fun ω => Column.lower (fderiv ℝ P.push ∘ jet (y ω)) (z ω))
      (F.pulse (P.responseAmp a A B)) := by
  obtain ⟨_, hm, kh⟩ := Press.response ha.inside h.jet k.jet_center (h.seat P)
    (by simpa only [jet_zero] using k.seat P)
  simp only [P.seat] at hm
  exact kh.change_base (hm.pulse.mono fun e => e.symm)

lemma vary (h : F.Stave y a A) (ha : P.Anchor a) (k : F.Veil z) :
    ∀ᶠ ω in S.hp, Paid (S.s - 1) (P.lower (y ω + z ω) - P.lower (y ω)) := by
  have h' := h.adjust k
  refine Press.diff ha.inside h'.jet h.jet (h'.seat P) (h.seat P) (k.mist.congr ?_)
  filter_upwards [h.reg, k.reg] with ω hr kr
  filter_upwards [hr, kr] with _ hr kr
  rw [hr.jet_add kr, add_sub_cancel_left]

end Stave

/-! ### Support conventions -/

end Film

/-- A symmetric supported variation. -/
structure Snip (D : Set (V 3)) (z : Pair) : Prop where
  symm : IsSymm z
  supp : support z ⊆ D

lemma snip_zero (D) : Snip D 0 :=
  ⟨.zero, by simp⟩

lemma Snip.add {D} {y z : Pair} (h : Snip D y) (k : Snip D z) : Snip D (y+z) :=
  ⟨h.symm.add k.symm, (support_add ..).trans (Set.union_subset h.supp k.supp)⟩

lemma Snip.neg {D} {y : Pair} (h : Snip D y) : Snip D (-y) :=
  ⟨h.symm.neg, by simpa only [support_neg] using h.supp⟩

lemma cut_symm (d : V 3 → ℝ) {y : Pair} (h : IsSymm y) : IsSymm (d • y) :=
  fun x => ⟨(h x).1.smul _,(h x).2.smul _⟩

lemma snip_cut {D} {d : V 3 → ℝ} {y : Pair}
    (hd : support d ⊆ D) (h : IsSymm y) : Snip D (d • y) := by
  refine ⟨cut_symm d h, fun x hx => hd ?_⟩
  exact fun he => hx (by rw [Pi.smul_apply', he, zero_smul])

lemma after_supp {P : Mill} {D} {y z : Pair} {τ : Source}
    (hD : IsClosed D) (h : support (P.demand y - τ) ⊆ D) (k : Snip D z) :
    support (P.demand (y+z) - τ) ⊆ D := by
  intro x hx
  by_contra hn
  have he : y+z =ᶠ[𝓝 x] y :=
    (hD.isOpen_compl.eventually_mem hn).mono fun t ht => by
      have ez : z t = 0 := not_ne_iff.mp fun ez => ht (k.supp ez)
      rw [Pi.add_apply, ez, add_zero]
  apply hn; apply h
  exact fun e => hx (by rw [Pi.sub_apply, P.locality he]; exact e)

namespace Film

variable {F : Film c I J} {P : Mill}
variable {y z : Shot Stack} {a : Stage Stack} {A B : Amp J Stack}
variable {τ : Shot Bill}

/-! ### Responding to paid errors -/

variable {ι : Type}

/-- A rig for the correction problem at a given set of profiles.
The columns concern the linearized response; surjectivity is assumed
only on a patch. -/
structure Rig (F : Film c I J) (P : Mill) (a : Stage Stack) (A : Amp J Stack)
    (D : Hy (Set (V 3))) (ι : Type) [Fintype ι] where
  U : Hy (Set (V 3))
  shell : Ev (Column.Shell D)
  patch : Ev (Column.Patch D U)
  closed : Ev (IsClosed D)
  stdD : Std 2 D
  stdU : Std 2 U
  G : ι → Shot Stack
  B : ι → Amp J Stack
  R : ι → Stage (Bill ⟶ᵣ ℝ)
  fresh (i) : F.Fresh (G i) (B i)
  symm (i) : ∀ᶠ ω in S.hp, Ev (IsSymm (G i ω))
  smooth (i) : Macro (R i) 1
  rank : Ev (∀ x ∈ D ∩ U, ∀ b : Bill,
    ∑ i, R i x b • F.pulse (P.responseAmp a A (B i)) x = b)

variable [Fintype ι] {D : Hy (Set (V 3))}

namespace Rig

variable (W : F.Rig P a A D ι)

def response (i : ι) : Stage Bill :=
  F.pulse (P.responseAmp a A (W.B i))

def problem (u : Stage Stack) (t : Stage Bill) (T : Hy Column.Lower) (ω : Toss) :
    Hy (Repair.Problem ι) where
  D := D
  U := W.U
  F := P.push
  u := jet u
  f := P.demand u - t
  T := T
  G i := W.G i ω
  J i := W.response i
  R i := W.R i

lemma works (ha : P.Anchor a) (h : F.Stave y a A)
    (hf : ∀ᶠ ω in S.hp, Paid (S.s - 1) (P.demand (y ω) - τ ω))
    (hs : ∀ᶠ ω in S.hp, Ev (support (P.demand (y ω) - τ ω) ⊆ D)) :
    ∃ T : Hy Column.Lower, ∀ᶠ ω in S.hp, Repair.Good S.s (W.problem (y ω) (τ ω) T ω) := by
  obtain ⟨T, hT⟩ := Press.linearization ha.inside h.jet (h.seat P)
  have hr (i) := h.turn ha (W.fresh i).stave
  have hsml (i) : ∀ᶠ ω in S.hp, ∀ x : Hy (V 3), ‖fst (W.G i ω) x‖ ≺ₛ 1 :=
    (W.fresh i).stave.low.faint.mono fun _ h x => by
      simpa only [fst, Pi.zero_apply, Prod.fst_zero, sub_zero] using h x
  refine ⟨T, ?_⟩
  filter_upwards [h.regular ha, h.jet.wide, hf, hs, hT.weak,
    eventually_all.mpr (fun i => (W.fresh i).stave.jet.wide),
    eventually_all.mpr (fun i => (W.fresh i).stave.jet_center.hot.zero_weak),
    eventually_all.mpr hsml,
    eventually_all.mpr (fun i => (W.fresh i).flat.active),
    eventually_all.mpr (fun i => (W.fresh i).flat.zero_weak),
    eventually_all.mpr (fun i => (hr i).weak)]
    with ω reg wide error supp mean color oscill small flat fweak resp
  exact ⟨S.half, S.one, W.shell, W.patch, W.stdD, W.stdU, reg, wide, error, supp,
    hT.bulk, mean, color, oscill, small, flat, fweak,
    fun i => (hr i).bulk, resp, W.smooth, W.rank⟩

def shift (r : Stage Stack) (e : Hy (ι → V 3 → ℝ)) (ω : Toss) : Stage Stack :=
  r + ∑ i, e i • W.G i ω

lemma shift_snip (ω : Toss) (hs : Ev (∀ i, IsSymm (W.G i ω)))
    {r : Stage Stack} {e : Hy (ι → V 3 → ℝ)}
    (hr : Ev (IsSymm r ∧ support r ⊆ D)) (he : Ev (∀ i, support (e i) ⊆ D ∩ W.U)) :
    Ev (Snip D (W.shift r e ω)) := by
  filter_upwards [hs, hr, he] with _ hs hr he
  refine Snip.add ⟨hr.1,hr.2⟩
    (Finset.sum_induction _ _ (fun _ _ => Snip.add) (snip_zero _) fun i _ =>
      snip_cut ((he i).trans Set.inter_subset_left) (hs i))

lemma shift_veil {r : Shot Stack} {e : Toss → Hy (ι → V 3 → ℝ)}
    (hr : ∀ᶠ ω in S.hp, Paid S.s (jet (r ω)))
    (he : ∀ᶠ ω in S.hp, ∀ i, Macro (e ω i) N⁻¹) :
    F.Veil (fun ω => W.shift (r ω) (e ω) ω) :=
  (Veil.of_paid hr).add (Veil.sum fun i _ => (W.fresh i).stave.modulate
    (e := fun ω => e ω i) (he.mono fun _ h => h i))

lemma of_target {u z : Stage Stack} {t : Stage Bill} {T : Hy Column.Lower} {ω : Toss}
    (ht : Ev ((W.problem u t T ω).Target z))
    (hu : Ev (Reg u)) (hz : Ev (Reg z)) :
    Ev (P.demand (u + z) = t) := by
  filter_upwards [ht, hu, hz] with _ ht hu hz
  funext x
  rw [Mill.demand, Mill.lower, Pi.add_apply, Function.comp_apply, hu.jet_add hz,
    hu.L_add hz, Pi.add_apply, Pi.add_apply]
  have he : L u x + P.push (jet u x) - t x + L z x +
      (P.push (jet u x + jet z x) - P.push (jet u x)) = 0 := ht x
  rw [← sub_eq_zero, ← he]
  abel

/-- Additional rig regularity for actual smoothness of the corrected data. -/
structure Soft : Prop where
  op : IsOpen P.domain
  G (i) : Velvet S (W.G i)
  R : Ev (∀ i, ContDiff ℝ ∞ (W.R i))

lemma soft_problem (ha : P.Anchor a) (h : F.Stave y a A) (hw : W.Soft)
    (hy : Velvet S y) (ht : Velvet S τ) (T : Hy Column.Lower) :
    ∀ᶠ ω in S.hp, Repair.Soft (W.problem (y ω) (τ ω) T ω) := by
  filter_upwards [hy, (h.velvet_demand ha hw.op hy).sub ht,
    eventually_all.mpr hw.G, (h.seat P).halo ha.inside] with ω hy he hG hh
  refine ⟨hy.mono (fun h => Repair.cd_jet h), he, eventually_all.mpr hG, hw.R,
    fun x d hd => ?_⟩
  have hm : Halo 2 P.domain (P.head (jet (y ω) x + d)) := by
    refine (hh x).perturb_norm ?_
    simp only [map_add, Function.comp_apply, add_sub_cancel_left]
    have : ‖P.head d‖ ≺ₛ 1 := by
      fgrow [hd, Ev.of_forall (P.head.le_opNorm d)]
    exact fun g => this (g.mono sharp_le)
  exact (hm.mem hw.op).mono fun h => P.cd_push h

variable [Repair.SolveAPI]

theorem solve_paid (ha : P.Anchor a) (h : F.Stave y a A)
    (hf : ∀ᶠ ω in S.hp, Paid (S.s - 1) (P.demand (y ω) - τ ω))
    (hs : ∀ᶠ ω in S.hp, Ev (support (P.demand (y ω) - τ ω) ⊆ D)) :
    ∃ z : Shot Stack, F.Veil z ∧ (∀ᶠ ω in S.hp, Ev (Snip D (z ω))) ∧
      (∀ᶠ ω in S.hp, Ev (P.demand (y ω + z ω) = τ ω)) ∧
      (W.Soft → Velvet S y → Velvet S τ → Velvet S z) := by
  obtain ⟨T, hp⟩ := W.works ha h hf hs
  obtain ⟨s, hs, hi⟩ := eventually_iff_exists_mem.mp hp
  have hok ω hw := Repair.SolveAPI.solve (hi ω hw)
  unfold Repair.Repaired at hok
  choose! r e hpay hr he hcut ht hsoft using hok
  have hy := W.shift_veil ((eventually_mem_set.mpr hs).mono hpay)
    ((eventually_mem_set.mpr hs).mono he)
  refine ⟨_, hy, ?_, ?_, ?_⟩
  · filter_upwards [hs, eventually_all.mpr W.symm] with ω hw hg
    exact W.shift_snip ω (eventually_all.mpr hg) (hr ω hw) (hcut ω hw)
  · filter_upwards [hs, h.reg, hy.reg] with ω hw h₁ h₂
    exact W.of_target (ht ω hw) h₁ h₂
  · intro hw hc hτ
    filter_upwards [hs, W.soft_problem ha h hw hc hτ T] with ω hw g
    filter_upwards [hsoft ω hw g, g.G] with _ hg hG
    exact hg.1.add (Finset.sum_induction _ _ (fun _ _ => ContDiff.add)
      contDiff_const fun i _ => (hg.2 i).smul (hG i))

end Rig

/-! ### Preliminary repair -/

variable {f : Shot Bill} {d : Stage ℝ}

lemma Veil.cut_L (h : F.Veil y) (hd : Macro d 1) :
    F.Mist (fun ω => L (d • y ω) - d • L (y ω)) := by
  refine (h.mist.face ((cut_macro hd).map lcomm)).congr ?_
  filter_upwards [h.reg] with ω hr
  filter_upwards [hr, hd.smooth.cd 2] with _ hr hc
  rw [hr.L_mul (by simpa using hc), add_sub_cancel_left]

lemma prelude (h : F.Spray f) (hg : ∀ᶠ ω in S.hp, Smooth (f ω)) (hd : Macro d 1)
    (hs : Ev (support d ⊆ D)) (he : ∀ᶠ ω in S.hp, Ev (d • f ω = f ω)) :
    ∃ z : Shot Stack, F.Veil z ∧ (∀ᶠ ω in S.hp, Ev (Snip D (z ω))) ∧
      F.Mist (fun ω => f ω + L (z ω)) ∧
      (Ev (ContDiff ℝ ∞ d) → Velvet S f → Velvet S z) := by
  have hv := compensate_veil h
  refine ⟨_, (hv.cut hd).neg,
    .of_forall fun _ => hs.mono fun hs => (snip_cut hs (compensate_symm _)).neg, ?_, ?_⟩
  · refine ((h.mist.ray.light.smul hd).sub (hv.cut_L hd)).congr ?_
    filter_upwards [hg, he] with ω ha he
    filter_upwards [L_compensate ha, he] with _ hc he
    change (d • lighter (lighter (f ω))) - _ = _
    rw [hc, smul_sub, he, L_neg, sub_sub_eq_add_sub, add_sub_cancel,
      sub_eq_add_neg]
  · intro hc hf
    filter_upwards [hg,hf] with ω ha hf
    filter_upwards [hc,ha.per,hf] with _ hc hp hf using (hc.smul (cd_compensate hp hf)).neg

variable [Repair.SolveAPI]

theorem Rig.solve (W : F.Rig P a A D ι)
    (ha : P.Anchor a) (h : F.Stave y a A)
    (hf : F.Spray (fun ω => P.demand (y ω) - τ ω))
    (hg : ∀ᶠ ω in S.hp, Smooth (P.demand (y ω) - τ ω))
    (hd : Macro d 1) (hs : Ev (support d ⊆ D))
    (he : ∀ᶠ ω in S.hp, Ev (d • (P.demand (y ω) - τ ω) = P.demand (y ω) - τ ω)) :
    ∃ z : Shot Stack, F.Veil z ∧ (∀ᶠ ω in S.hp, Ev (Snip D (z ω))) ∧
      (∀ᶠ ω in S.hp, Ev (P.demand (y ω + z ω) = τ ω)) ∧
      (W.Soft → Ev (ContDiff ℝ ∞ d) → Velvet S y → Velvet S τ → Velvet S z) := by
  obtain ⟨z, hv, hz, hlin, hc'⟩ := prelude hf hg hd hs he
  have hp : ∀ᶠ ω in S.hp, Paid (S.s - 1) (P.demand (y ω + z ω) - τ ω) := by
    filter_upwards [hlin.thin, h.vary ha hv, h.reg, hv.reg] with ω hl hv' hr hr'
    refine (hl.add hv').congr ?_
    filter_upwards [hr,hr'] with _ hr hr'
    rw [Mill.demand, Mill.demand, hr.L_add hr']
    abel
  have hs' : ∀ᶠ ω in S.hp, Ev (support (P.demand (y ω + z ω) - τ ω) ⊆ D) := by
    filter_upwards [he, hz] with ω he hz
    filter_upwards [W.closed, hs, he, hz] with _ hc hs he hz
    refine after_supp hc ?_ hz
    rw [← he]
    exact fun _ hx => hs <| fun hd => hx (by rw [Pi.smul_apply', hd, zero_smul])
  obtain ⟨z', hv', hz', ht, hc''⟩ := W.solve_paid ha (h.adjust hv) hp hs'
  refine ⟨_, hv.add hv', ?_, ?_, ?_⟩
  · filter_upwards [hz,hz'] with ω hk hk'
    exact (hk.and hk').mono fun hk => hk.1.add hk.2
  · simpa only [add_assoc] using ht
  · intro hw hc hy hτ
    have hz := hc' hc ((h.velvet_demand ha hw.op hy).sub hτ)
    exact hz.add (hc'' hw (hy.add hz) hτ)

end Film

/-! ## Weld in profile terms

Disk field $y$, base $a$, fresh field $z$. The demand target splices
the constraint values of $y$ and $a$ using the disk mask $χ$ and an
outer mask $ψ$; in our application both pieces of that target will
vanish in the weld annulus. Thus we need not arrange a global exterior
solution. To apply `Rig.solve`, it's enough to verify the expected
balance (to sharp inverse-frequency error).
-/

def splice (χ : V 3 → ℝ) (a y z : Pair) : Pair :=
  a + χ • (y - a) + z

def join (χ : Stage ℝ) (A B : Amp J Stack) : Amp J Stack :=
  fun p => χ p.x • A p + B p

def Mill.target (P : Mill) (χ ψ : V 3 → ℝ) (a y : Pair) : Source :=
  χ • P.demand y + ψ • P.demand a

lemma splice_symm {a y z : Pair} (χ)
    (ha : IsSymm a) (hy : IsSymm y) (hz : IsSymm z) :
    IsSymm (splice χ a y z) :=
  (ha.add (cut_symm _ (hy.sub ha))).add hz

/-- The splice region lies in the plateau `d = 1`. -/
def WithinCut (d χ ψ : V 3 → ℝ) (z : Pair) : Prop :=
  ∀ x, d x ≠ 1 → z =ᶠ[𝓝 x] 0 ∧
    ((χ =ᶠ[𝓝 x] 1 ∧ ψ x = 0) ∨ (χ =ᶠ[𝓝 x] 0 ∧ ψ x = 1))

lemma WithinCut.correct {d χ ψ : V 3 → ℝ} {z : Pair}
    (h : WithinCut d χ ψ z) (P : Mill) (a y : Pair) :
    d • (P.demand (splice χ a y z) - P.target χ ψ a y) =
      P.demand (splice χ a y z) - P.target χ ψ a y := by
  funext x
  rw [Pi.smul_apply']
  by_cases hd : d x = 1
  · rw [hd, one_smul]
  simp only [Pi.sub_apply, Mill.target, Pi.add_apply, Pi.smul_apply']
  rcases h x hd with ⟨hz, ⟨hc,hp⟩ | ⟨hc,hp⟩⟩
  · have he : splice χ a y z =ᶠ[𝓝 x] y := by
      filter_upwards [hz,hc] with t hz hc
      simp [splice, hz, hc]
    rw [P.locality he, hc.eq_of_nhds, hp]
    simp
  · have he : splice χ a y z =ᶠ[𝓝 x] a := by
      filter_upwards [hz,hc] with t hz hc
      simp [splice, hz, hc]
    rw [P.locality he, hc.eq_of_nhds, hp]
    simp

namespace Film

variable {F : Film c I J} {P : Mill}
variable {y z : Shot Stack} {a : Stage Stack} {A B : Amp J Stack}
variable {χ ψ d : Stage ℝ}

protected lemma Stave.splice (h : F.Stave y a A) (k : F.Stave z 0 B)
    (hc : Macro χ 1) :
    F.Stave (fun ω => splice χ a (y ω) (z ω)) a (join χ A B) :=
  (((Stave.fixed h.bulk).add (h.fluct.cut hc)).add k).congr
    (always fun _ _ => rfl)
    (.of_forall (by intro; simp only [add_zero]))
    (.of_forall fun _ _ => by rw [zero_add]; rfl)

lemma Stave.excess (h : F.Stave y a A) (ha : P.Anchor a) :
    F.Hot (fun ω => P.demand (y ω) - P.demand a - L (y ω - a))
      (F.pulse (P.spark a A)) := by
  obtain ⟨_, hm, k⟩ := h.pair ha
  refine (k.sub (.fixed (h.macro_lower ha))).congr ?_ ?_
  · filter_upwards [h.reg] with ω hr
    filter_upwards [hr, pair_reg h.bulk.smooth] with _ hr hr'
    rw [Mill.demand, Mill.demand, hr.L_sub hr']
    abel
  · exact hm.pulse.mono fun e => by rw [e, add_sub_cancel_left]

/-- Mean residual in the splice. -/
def toll (F : Film c I J) (P : Mill) (χ ψ : Stage ℝ) (a : Stage Stack)
    (A B : Amp J Stack) : Stage Bill :=
  F.pulse (P.spark a (join χ A B)) - χ • F.pulse (P.spark a A) +
    (1 - χ - ψ) • P.demand a

lemma splice_hot (ha : P.Anchor a) (h : F.Stave y a A) (k : F.Fresh z B)
    (hc : Macro χ 1) (hp : Macro ψ 1) :
    F.Hot (fun ω => P.demand (splice χ a (y ω) (z ω)) - P.target χ ψ a (y ω))
      (F.toll P χ ψ a A B) := by
  have hD : Macro (P.demand a) 1 := (L_macro h.bulk).add (h.macro_lower ha)
  have hm : Macro ((1 - χ - ψ) • P.demand a) 1 :=
    (((F.const_macro 1).sub hc).sub hp).both hD (.lsmul ℝ ℝ)
  have h₁ := ((h.splice k.stave hc).excess ha).sub ((h.excess ha).smul hc)
  refine (((h₁.add (.fixed hm)).add (h.fluct.cut_L hc)).add k.flat).congr ?_
    (.of_forall (by intro; rw [add_zero, add_zero]; rfl))
  filter_upwards [(h.fluct.cut hc).reg, k.stave.reg] with ω h k
  filter_upwards [h,k] with _ h k
  rw [show splice χ a (y ω) (z ω) - a = χ • (y ω - a) + z ω by
    rw [splice, add_assoc, add_sub_cancel_left], h.L_add k]
  funext x
  simp only [Mill.target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply',
    smul_sub, sub_smul, one_smul]
  abel

variable [Repair.SolveAPI] {ι : Type} [Fintype ι] {D : Hy (Set (V 3))}

/-- Weld. This gives a symmetric correction; symmetry and/or metric
positivity of the actual fields can be dealt with separately. Each of
two films may reuse this correction. -/
theorem weld (W : F.Rig P a (join χ A B) D ι)
    (ha : P.Anchor a) (h : F.Stave y a A) (k : F.Fresh z B)
    (hc : Macro χ 1) (hp : Macro ψ 1)
    (hd : Macro d 1) (hs : Ev (support d ⊆ D))
    (hw : ∀ᶠ ω in S.hp, Ev (WithinCut d χ ψ (z ω)))
    (he : ∀ x : Hy (V 3), ‖F.toll P χ ψ a A B x‖ ≲[sharp] N⁻¹) :
    ∃ v : Shot Stack, F.Veil v ∧ (∀ᶠ ω in S.hp, Ev (Snip D (v ω))) ∧
      ∀ᶠ ω in S.hp, Ev (P.demand (splice χ a (y ω) (z ω) + v ω) =
        P.target χ ψ a (y ω)) := by
  have hf := (splice_hot ha h k hc hp).cool he
  obtain ⟨v,hv,hs',ht,-⟩ := W.solve ha (h.splice k.stave hc) hf.center
    (hf.active.mono fun _ h => h.smooth) hd hs (hw.mono fun _ hw =>
      hw.mono fun hw => hw.correct ..)
  exact ⟨v,hv,hs',ht⟩

end Film

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
