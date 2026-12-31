module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Lens
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindowAndAmplitudeBounds

/-!
# Angle prefixes, slot averaging and support invariants
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Phase independence and slot averaging -/

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

section
variable {w : World I} {J : ℕ}

namespace World.OK
variable (hw : w.OK)
include hw

theorem eq_of_indep {f : w.Sym} {p} (hp : p ∈ w.S) {θ : I → 𝓡}
    (h : ∀ k, θ k ≠ p.2.2 k → A.Indep k f) :
    f (w.here (p.1, p.2.1, θ)) = f (w.here p) :=
  A.eq_of_indep (hw.here_mem.mpr hp) (z := w.da * θ) fun k hk =>
    h k fun e => hk (congrArg (w.da k * ·) e)

theorem indep_iff {f : w.Sym} {k} :
    A.Indep k f ↔ ∀ p ∈ w.S, ∀ t : 𝓡, f (w.here (p + t • ea k)) = f (w.here p) := by
  refine ⟨fun hf p hp t => ?_, fun h => hw.ext fun p hp => ?_⟩
  · rw [hw.here_shift]
    exact hf.shift (hw.here_mem.mpr hp) _
  · simp [hw.avg k f hp, h p hp, intervalIntegral_const]

theorem early_iff {s : Score w J} {n} {f : w.Sym} :
    s.Early n f ↔ ∀ p ∈ w.S, ∀ θ, (∀ k, (s.slot k).castSucc < n → θ k = p.2.2 k) →
      f (w.here (p.1, p.2.1, θ)) = f (w.here p) := by
  refine ⟨fun hf _ hp _ he => hw.eq_of_indep hp fun k hk =>
    hf k (not_lt.mp (mt (he k) hk)), ?_⟩
  intro h k hk
  rw [hw.indep_iff]
  rintro ⟨t, x, θ⟩ hp r
  simpa [ea] using h _ hp (θ + r • Pi.single k 1) (fun i hi => by
    have : i ≠ k := by rintro rfl; exact hk.not_gt hi
    simp [this])

end World.OK

namespace World
variable (w)

@[simp] theorem avgList_nil (f : w.Sym) : w.avgList [] f = f := rfl

@[simp] theorem avgList_cons (k) (l) (f : w.Sym) :
    w.avgList (k :: l) f = A.avg k (w.avgList l f) := rfl

theorem commute_avgList {F : w.Sym → w.Sym} {l : List I}
    (h : ∀ k ∈ l, Function.Commute F (A.avg k)) :
    Function.Commute F (w.avgList l) := by
  intro f
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [avgList_cons, h.1, avgList_cons, ih h.2]

/-- Apply the averaging invariant successively, from right to left. -/
theorem avgList_induction {P : w.Sym → Prop} {l : List I}
    (h : ∀ k ∈ l, ∀ ⦃g⦄, P g → P (A.avg k g))
    {f} (hf : P f) : P (w.avgList l f) := by
  induction l with
  | nil => exact hf
  | cons k l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact h.1 (ih h.2)

theorem indep_avgList {k} {l : List I} (hk : k ∈ l) (f) : A.Indep k (w.avgList l f) := by
  induction l with
  | nil => simp at hk
  | cons i l ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · exact A.indep_avg ..
    · exact (ih hk).avg i

theorem avgList_eq_self {l} {f : w.Sym} :
    w.avgList l f = f ↔ ∀ k ∈ l, A.Indep k f :=
  ⟨fun h k hk => h ▸ w.indep_avgList hk f,
    fun h => w.avgList_induction (P := (· = f)) (by rintro k hk g rfl; exact h k hk) rfl⟩

theorem avgList_mul {l} {f : w.Sym} (h : ∀ k ∈ l, A.Indep k f) (g) :
    w.avgList l (f * g) = f * w.avgList l g :=
  (w.commute_avgList (F := (f * ·)) (fun k hk x => ((h k hk).avg_mul x).symm) g).symm

end World

namespace Score

variable {s : Score w J} {i : Fin (J + 1)} {n m : Fin (J + 2)} {k : I} {f g : w.Sym}

@[simp] theorem mem_angles : k ∈ s.angles i ↔ s.slot k = i := by simp [angles]

theorem avg_eq (s : Score w J) (i) : (s.cell i).avg = w.avgList (s.angles i).toList := rfl

theorem indep_avg (hk : s.slot k = i) (f) : A.Indep k ((s.cell i).avg f) :=
  w.indep_avgList (by simp [hk]) f

theorem slow_iff : (s.cell i).slow f ↔ ∀ k, s.slot k = i → A.Indep k f := by
  unfold Cell.slow
  rw [s.avg_eq, w.avgList_eq_self]
  simp

theorem slow_avg (s : Score w J) (i f) : (s.cell i).slow ((s.cell i).avg f) :=
  slow_iff.mpr fun _ hk => indep_avg hk _

theorem avg_mul (hf : (s.cell i).slow f) (g) :
    (s.cell i).avg (f * g) = f * (s.cell i).avg g :=
  w.avgList_mul (by simpa using slow_iff.mp hf) g

theorem commute_avg {F : w.Sym → w.Sym}
    (h : ∀ k, s.slot k = i → Function.Commute F (A.avg k)) :
    Function.Commute F (s.cell i).avg :=
  w.commute_avgList (by simpa using h)

theorem avg_induction {P : w.Sym → Prop} (h : ∀ k, s.slot k = i → ∀ ⦃g⦄, P g → P (A.avg k g))
    (hf : P f) : P ((s.cell i).avg f) :=
  w.avgList_induction (by simpa using h) hf

/-- Where a field is unchanged by individual phase shifts in a slot,
the slot average recovers it. -/
theorem avg_local (hw : w.OK) (i) {f : w.Sym} {O : Set AsymptoticVector3}
    (h : ∀ p ∈ w.S, p.2.1 ∈ O → ∀ k, s.slot k = i →
      ∀ t : 𝓡, f (w.here (p + t • ea k)) = f (w.here p)) :
    ∀ p ∈ w.S, p.2.1 ∈ O → (s.cell i).avg f (w.here p) = f (w.here p) := by
  refine avg_induction (P := fun g =>
    ∀ p ∈ w.S, p.2.1 ∈ O → g (w.here p) = f (w.here p)) ?_ (fun _ _ _ => rfl)
  intro k hk g hg p hp hO
  have e (t : 𝓡) : g (w.here (p + t • ea k)) = f (w.here p) :=
    (hg _ (by simpa [World.S, ea] using hp) (by simpa [ea])).trans (h _ hp hO k hk t)
  simp [hw.avg k g hp, e, intervalIntegral_const]

theorem shift_avg (s : Score w J) (a i f) :
    w.shift a ((s.cell i).avg f) = (s.cell i).avg (w.shift a f) :=
  commute_avg (fun k _ => w.shift_avg a k) f

theorem Early.mono (hf : s.Early n f) (h : n ≤ m) : s.Early m f :=
  fun k hk => hf k (h.trans hk)

theorem Early.slow (hf : s.Early i.castSucc f) : (s.cell i).slow f :=
  slow_iff.mpr fun k hk => hf k (by rw [hk])

theorem early_step : s.Early i.castSucc f ↔ s.Early i.succ f ∧ (s.cell i).slow f := by
  refine ⟨fun h => ⟨h.mono (Nat.le_succ i.val), h.slow⟩, ?_⟩
  rintro ⟨hf, hs⟩ k hk
  rcases eq_or_ne (s.slot k) i with he | he
  · exact slow_iff.mp hs k he
  · exact hf k (show i < s.slot k from lt_of_le_of_ne hk he.symm)

theorem early_last (s : Score w J) (f) : s.Early (Fin.last _) f := by
  intro k hk
  exact False.elim ((s.slot k).isLt.not_ge hk)

theorem early_const (s : Score w J) (n c) : s.Early n (A.const c) :=
  fun _ _ => A.indep_const ..

theorem Early.add (hf : s.Early n f) (hg : s.Early n g) : s.Early n (f + g) :=
  fun k h => (hf k h).add (hg k h)

theorem Early.neg (hf : s.Early n f) : s.Early n (-f) :=
  fun k h => (hf k h).neg

theorem Early.mul (hf : s.Early n f) (hg : s.Early n g) : s.Early n (f * g) :=
  fun k h => (hf k h).mul (hg k h)

theorem Early.deriv (hf : s.Early n f) (v) : s.Early n (A.deriv v f) :=
  fun k h => (hf k h).deriv v

theorem Early.avg (hf : s.Early n f) (k) : s.Early n (A.avg k f) :=
  fun j h => (hf j h).avg k

theorem Early.anti (hf : s.Early n f) (k) : s.Early n (w.anti k f) :=
  fun j h => (A.indep_const j _).mul ((hf j h).anti k)

theorem Early.start (hf : s.Early n f) : s.Early n (A.start f) :=
  fun k h => (hf k h).start

theorem Early.prim (hf : s.Early n f) : s.Early n (A.prim f) :=
  fun k h => (hf k h).prim

theorem Early.shift (hf : s.Early n f) (a) : s.Early n (w.shift a f) :=
  fun k h => (w.shift_avg a k f).symm.trans (congrArg _ (hf k h))

theorem early_sum {ι : Type*} {S : Finset ι} {g : ι → w.Sym}
    (h : ∀ i ∈ S, s.Early n (g i)) : s.Early n (∑ i ∈ S, g i) :=
  fun k hk => A.indep_sum fun i hi => h i hi k hk

theorem isClosed_early : IsClosed {f | s.Early n f} := by
  simp only [Early, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => A.isClosed_indep _

end Score

end

/-! ## Local coincidence and gates -/

variable {w : World I} {J : ℕ} {s : Score w J}
variable {i j : Fin (J + 1)} {n : Fin (J + 2)} {k : I} {f g : w.Sym}

namespace World

/-- Two symbols coincide at all times on a region in label-angle space. -/
def Meet (w : World I) (D : Set (AsymptoticVector3 × (I → 𝓡))) (f g : w.Sym) : Prop :=
  ∀ p ∈ w.S, p.2 ∈ D → f (w.here p) = g (w.here p)

namespace Meet

variable {D : Set (AsymptoticVector3 × (I → 𝓡))} (hw : w.OK) (h : w.Meet D f g)
include hw h

theorem deriv (hD : IsOpen (D ∩ (w.W ×ˢ univ))) (v) :
    w.Meet D (A.deriv v f) (A.deriv v g) := by
  intro p hp hx
  have he : (fun q => f (w.here q)) =ᶠ[nhds p] fun q => g (w.here q) :=
    Filter.eventually_of_mem ((hw.open_U.prod hD).mem_nhds (show p ∈ _ from ⟨hp.1, hx, hp.2⟩))
      fun q hq => h q ⟨hq.1, hq.2.2⟩ hq.2.1
  rw [← hw.aim_back v, hw.deriv _ _ hp, hw.deriv _ _ hp]
  exact dirDerivWithin_congr_near he _

theorem start : w.Meet D (A.start f) (A.start g) := by
  intro p hp hx
  rw [hw.initial _ hp, hw.initial _ hp]
  exact h _ ⟨hw.start, hp.2⟩ hx

theorem prim : w.Meet D (A.prim f) (A.prim g) := by
  intro p hp hx
  rw [hw.prim _ hp, hw.prim _ hp]
  exact intervalIntegral_congr fun _ ht => h _ ⟨hw.ord.uIcc_subset hw.start hp.1 ht, hp.2⟩ hx

theorem shift (a) (ha : ∀ x ∈ w.W, ∀ θ, (x, θ) ∈ D → (x, θ + a) ∈ D) :
    w.Meet D (w.shift a f) (w.shift a g) := by
  intro p hp hx
  rw [hw.shift_apply _ _ hp, hw.shift_apply _ _ hp]
  exact h _ ⟨hp.1, hp.2.1, trivial⟩ (ha _ hp.2.1 _ hx)

variable (hc : ∀ x ∈ w.W, ∀ θ θ', (x, θ) ∈ D → (∀ i, i ≠ k → θ' i = θ i) → (x, θ') ∈ D)
include hc

omit hw in
private theorem along {p} (hp : p ∈ w.S) (hx : p.2 ∈ D) (t : 𝓡) :
    f (w.here (p + t • ea k)) = g (w.here (p + t • ea k)) := by
  apply h _ (by simpa [ea] using hp)
  rcases p with ⟨_, _, _⟩
  simp [ea]
  exact hc _ hp.2.1 _ _ hx fun _ hi => by simp [hi]

theorem avg : w.Meet D (A.avg k f) (A.avg k g) := by
  intro p hp hx
  rw [hw.avg _ _ hp, hw.avg _ _ hp]
  exact intervalIntegral_congr fun t _ => h.along hc hp hx t

theorem anti : w.Meet D (w.anti k f) (w.anti k g) := by
  intro p hp hx
  simp only [hw.anti _ _ hp, h.along hc hp hx]

end Meet
end World

namespace Score

/-! ## Algebra -/

theorem Seal.add (hf : s.Seal f) (hg : s.Seal g) : s.Seal (f + g) :=
  fun _ hp hx => by simp [hf _ hp hx, hg _ hp hx]

theorem Seal.neg (hf : s.Seal f) : s.Seal (-f) :=
  fun _ hp hx => by simp [hf _ hp hx]

theorem Seal.mul (g : w.Sym) (hf : s.Seal f) : s.Seal (g * f) :=
  fun _ hp hx => by simp [hf _ hp hx]

theorem seal_zero (s : Score w J) : s.Seal 0 := fun _ _ _ => rfl

theorem Gated.add (hf : s.Gated f) (hg : s.Gated g) : s.Gated (f + g) :=
  fun _ hp i a hx => congrArg₂ (· + ·) (hf _ hp i a hx) (hg _ hp i a hx)

theorem Gated.neg (hf : s.Gated f) : s.Gated (-f) :=
  fun _ hp i a hx => congrArg (-·) (hf _ hp i a hx)

theorem Gated.mul (hf : s.Gated f) (hg : s.Gated g) : s.Gated (f * g) :=
  fun _ hp i a hx => congrArg₂ (· * ·) (hf _ hp i a hx) (hg _ hp i a hx)

theorem gated_const (s : Score w J) (c) : s.Gated (A.const c) := fun _ _ _ _ _ => rfl

theorem gated_sum {ι : Type*} {S : Finset ι} {g : ι → w.Sym}
    (h : ∀ i ∈ S, s.Gated (g i)) : s.Gated (∑ i ∈ S, g i) := by
  intro _ hp j a hx
  rw [A.sum_apply, A.sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi _ hp j a hx

theorem isClosed_seal : IsClosed {f | s.Seal f} := by
  simp only [Seal, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (A.continuous_apply _) continuous_const

theorem isClosed_gated : IsClosed {f | s.Gated f} := by
  simp only [Gated, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (A.continuous_apply _) (A.continuous_apply _)

/-! ## Core support -/

namespace Seal

theorem meet (hf : s.Seal f) : w.Meet {z | z.1 ∉ s.core} f 0 := hf

variable (hs : s.OK) (hf : s.Seal f)
include hs hf

theorem deriv (v) : s.Seal (A.deriv v f) := by
  have ho : IsOpen ({z : AsymptoticVector3 × (I → 𝓡) | z.1 ∉ s.core} ∩ (w.W ×ˢ univ)) := by
    convert hs.core.prod (isOpen_univ (X := I → 𝓡)) using 1
    ext; simp [and_comm]
  have h := hf.meet.deriv hs.world ho v
  rw [map_zero] at h; exact h

theorem start : s.Seal (A.start f) := by
  have h := hf.meet.start hs.world
  rw [map_zero] at h; exact h

theorem prim : s.Seal (A.prim f) := by
  have h := hf.meet.prim hs.world
  rw [map_zero] at h; exact h

theorem shift (a) : s.Seal (w.shift a f) := by
  have h := hf.meet.shift hs.world a (fun _ _ _ hx => hx)
  rw [map_zero] at h; exact h

theorem avg (k) : s.Seal (A.avg k f) := by
  have h := hf.meet.avg hs.world (k := k) (fun _ _ _ _ hx _ => hx)
  rw [map_zero] at h; exact h

theorem anti (k) : s.Seal (w.anti k f) := by
  have h := hf.meet.anti hs.world (k := k) (fun _ _ _ _ hx _ => hx)
  rw [map_zero] at h; exact h

theorem avgSlot (i) : s.Seal ((s.cell i).avg f) :=
  avg_induction (fun k _ _ hg => hg.avg hs k) hf

end Seal

/-! ## Gating -/

variable (hs : s.OK)
include hs

theorem OK.gated_iff :
    s.Gated f ↔ ∀ i a, w.Meet (s.gate i a) (w.shift a f) f := by
  refine ⟨fun h i a p hp hx => (hs.world.shift_apply _ _ hp).trans (h _ hp i a hx),
    fun h p hp i a hx => (hs.world.shift_apply _ _ hp).symm.trans (h i a _ hp hx)⟩

namespace Gated
variable (hf : s.Gated f)
include hf

theorem meet (i a) : w.Meet (s.gate i a) (w.shift a f) f := hs.gated_iff.mp hf _ _

theorem deriv (v) : s.Gated (A.deriv v f) := by
  apply hs.gated_iff.mpr
  intro i a
  rw [w.shift_deriv]
  exact (hf.meet hs i a).deriv hs.world (hs.gate i a) v

theorem start : s.Gated (A.start f) := by
  apply hs.gated_iff.mpr
  intro i a
  rw [w.shift_start]
  exact (hf.meet hs i a).start hs.world

theorem prim : s.Gated (A.prim f) := by
  apply hs.gated_iff.mpr
  intro i a
  rw [w.shift_prim]
  exact (hf.meet hs i a).prim hs.world

end Gated

theorem OK.gated_of_early (hf : s.Early n f)
    (h : ∀ i, i.castSucc < n → ∀ a, w.Meet (s.gate i a) (w.shift a f) f) : s.Gated f := by
  apply hs.gated_iff.mpr
  intro i a
  by_cases hi : i.castSucc < n
  · exact h _ hi a
  intro p hp hx
  rw [hs.world.shift_apply _ _ hp]
  refine hs.world.early_iff.mp hf p hp _ fun k hk => ?_
  have hki : s.slot k ≠ i := by rintro rfl; exact hi hk
  simp [hs.shift hp.2.1 hx k hki]

theorem Early.pref_zero (hf : s.Early 0 f) : s.stack.pref 0 f :=
  ⟨hf, hs.gated_of_early hf fun _ hi => (Fin.not_lt_zero _ hi).elim⟩

theorem OK.pref_zero_iff : s.stack.pref 0 f ↔ s.Early 0 f :=
  ⟨And.left, fun hf => hf.pref_zero hs⟩

namespace OK

theorem cyl_one (hi : i ≤ s.slot k) (a) :
    ∀ x ∈ w.W, ∀ θ θ', (x, θ) ∈ s.gate i a →
      (∀ l, l ≠ k → θ' l = θ l) → (x, θ') ∈ s.gate i a :=
  fun _ hx _ _ hm he => hs.cylinder hx hm fun l hl => he l (by rintro rfl; exact hi.not_gt hl)

theorem pref_shift_of (hf : s.stack.pref n f) (a)
    (ha : ∀ i, i.castSucc < n → ∀ b, ∀ x ∈ w.W, ∀ θ, (x, θ) ∈ s.gate i b →
      (x, θ + a) ∈ s.gate i b) :
    s.stack.pref n (w.shift a f) := by
  have he := hf.1.shift a
  refine ⟨he, hs.gated_of_early he (fun i hi b => ?_)⟩
  rw [w.shift_shift, add_comm, ← w.shift_shift]
  exact (hf.2.meet hs i b).shift hs.world a (ha i hi b)

theorem pref_shift (hf : s.stack.pref i.succ f) (a)
    (ha : ∀ k, s.slot k < i → a k = 0) : s.stack.pref i.succ (w.shift a f) := by
  refine hs.pref_shift_of hf a fun j hj b x hx θ hm =>
    hs.cylinder hx hm fun k hk => ?_
  simp [ha k (lt_of_lt_of_le hk (Nat.le_of_lt_succ hj))]

theorem pref_avg (hf : s.stack.pref n f) (hk : n ≤ (s.slot k).succ) :
    s.stack.pref n (A.avg k f) := by
  have he := hf.1.avg k
  refine ⟨he, hs.gated_of_early he (fun i hi a => ?_)⟩
  rw [w.shift_avg]
  exact (hf.2.meet hs i a).avg hs.world (hs.cyl_one (Nat.le_of_lt_succ (hi.trans_le hk)) a)

theorem pref_anti (hf : s.stack.pref n f) (hk : n ≤ (s.slot k).succ) :
    s.stack.pref n (w.anti k f) := by
  have he := hf.1.anti k
  refine ⟨he, hs.gated_of_early he (fun i hi a => ?_)⟩
  rw [w.shift_anti]
  exact (hf.2.meet hs i a).anti hs.world (hs.cyl_one (Nat.le_of_lt_succ (hi.trans_le hk)) a)

theorem pref_avgSlot (hf : s.stack.pref n f) (hi : n ≤ i.succ) :
    s.stack.pref n ((s.cell i).avg f) :=
  avg_induction (fun _ hk _ hg => hs.pref_avg hg (hk.symm ▸ hi)) hf

theorem pref_deriv (hf : s.stack.pref n f) (v) : s.stack.pref n (A.deriv v f) :=
  ⟨hf.1.deriv v, hf.2.deriv hs v⟩

theorem pref_start (hf : s.stack.pref n f) : s.stack.pref n (A.start f) :=
  ⟨hf.1.start, hf.2.start hs⟩

theorem pref_prim (hf : s.stack.pref n f) : s.stack.pref n (A.prim f) :=
  ⟨hf.1.prim, hf.2.prim hs⟩

end OK

omit hs

theorem pref_add (hf : s.stack.pref n f) (hg : s.stack.pref n g) :
    s.stack.pref n (f + g) := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem pref_neg (hf : s.stack.pref n f) : s.stack.pref n (-f) := ⟨hf.1.neg, hf.2.neg⟩

theorem pref_mul (hf : s.stack.pref n f) (hg : s.stack.pref n g) :
    s.stack.pref n (f * g) := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

theorem pref_const (s : Score w J) (n c) : s.stack.pref n (A.const c) :=
  ⟨s.early_const n c, s.gated_const c⟩

theorem pref_sum {ι : Type*} {S : Finset ι} {g : ι → w.Sym}
    (h : ∀ i ∈ S, s.stack.pref n (g i)) : s.stack.pref n (∑ i ∈ S, g i) :=
  ⟨early_sum (fun i hi => (h i hi).1), gated_sum (fun i hi => (h i hi).2)⟩

theorem pref_mono (hf : s.stack.pref n f) {m} (h : n ≤ m) : s.stack.pref m f :=
  ⟨hf.1.mono h, hf.2⟩

theorem pref_step :
    s.stack.pref i.castSucc f ↔ s.stack.pref i.succ f ∧ (s.cell i).slow f := by
  change (s.Early _ _ ∧ _) ↔ (_ ∧ _) ∧ _
  rw [early_step, and_right_comm]

theorem parent_eq {F} (hf : DifferentialLayer.DPred (s.stack.pref i.castSucc) F) :
    (s.cell i).parent F = F :=
  Prod.ext (Matrix.ext fun j k => (pref_step.mp (hf.1 j k)).2)
    (Matrix.ext fun j k => (pref_step.mp (hf.2 j k)).2)

theorem isClosed_pref : IsClosed {f | s.stack.pref n f} :=
  isClosed_early.inter isClosed_gated

end Score

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
