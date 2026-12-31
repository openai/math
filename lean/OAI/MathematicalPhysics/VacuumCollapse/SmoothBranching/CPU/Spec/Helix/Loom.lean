module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Shine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Loom: exact polarization algebra

Here we specify the exact planning formulas (tilt recipes, tags, and
gate join coefficients). Then we prove the main *algebraic* identities
in the proof of synthesis: contraction against tags, polarized transmission,
factorization over alternatives. These formulas do not yet take into
account errors in the kernel data or changes of annual ticket.

The ideal synthesis identity has two relevant features:

* both spin blocks are retained; even a polarized input block cannot
  anticipate which spin will emerge from a gate. And we need to describe
  transmission of non-flagged inputs as well.
* There are two serial polarizers clearing one spin. Even if this clearing
  is slightly corrupted by phase shifts, we amplify the precision of
  clearing by getting a product of two such errors.

See Co, in particular the dark calculation Co3.

## Estimate bookkeeping (for subsequent proofs)

A few tools for implicitly budget-bounded hyperobjects (`Cap`, `Peg`),
and implicitly bounded comparisons at some cost (`Kin`).

Helper file sufficient also for products over long routes. Product
preservation will follow by external induction at level YY.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Ultra.Grow Ultra.LocalTactic

open Ultra Param Matrix
open scoped Matrix.Norms.Elementwise

abbrev small : Budget := Budget.level YY

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Budget-bounded. -/
def Cap (x : Hy E) : Prop := ‖x‖ ≲[small] 1

/-- Budget-bounded above and below. -/
def Peg (x : Hy E) : Prop := ‖x‖ ≐[small] 1

theorem Cap.cost [Scale] {x : Hy E} (h : Cap x) : Cost 0 x :=
  .of_one (Budget.Bound.mono h level_le_sub)

theorem Peg.cap {x : Hy E} (h : Peg x) : Cap x := h.1

theorem Peg.ne {x : Hy E} (h : Peg x) : Ev (x ≠ 0) := by
  unfold Peg at h
  have hv : Ev (‖x‖ ≠ 0) := by ugrow [h]
  exact hv.mono norm_ne_zero_iff.mp

namespace Cap

theorem const (x : E) : Cap x := Budget.Bound.const _

theorem zero : Cap (0 : Hy E) := const 0

theorem std {x : Hy E} (h : Std YY x) : Cap x :=
  (h.map norm).level_bound

theorem congr {x y : Hy E} (h : Cap x) (e : Ev (x = y)) : Cap y :=
  Budget.Bound.trans (.of_ev_eq (e.mono fun h => congrArg norm h.symm)) h

theorem add {x y : Hy E} (h : Cap x) (g : Cap y) : Cap (x+y) :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le _ _)))
    (.add h g)

theorem neg {x : Hy E} (h : Cap x) : Cap (-x) :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (norm_neg _))) h

theorem sub {x y : Hy E} (h : Cap x) (g : Cap y) : Cap (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

variable {K : Type} [NormedField K]

theorem smul [NormedSpace K E] {x : Hy K} {y : Hy E}
    (h : Cap x) (g : Cap y) : Cap (x • y) :=
  Budget.Bound.trans (.of_ev_eq (.of_forall (norm_smul _ _))) (.mul_left h g)

theorem mul {x y : Hy K} (h : Cap x) (g : Cap y) : Cap (x*y) :=
  h.smul g

end Cap

namespace Peg

theorem congr {x y : Hy E} (h : Peg x) (e : Ev (x = y)) : Peg y :=
  ⟨h.cap.congr e, h.2.trans (.of_ev_eq (e.mono (congrArg norm)))⟩

theorem std {x : Hy E} (h : Std YY x) (hx : Ev (x ≠ 0)) : Peg x := by
  have hnorm := h.map norm
  unfold Peg
  ugrow [hnorm.level_bound, (hnorm.map Inv.inv).level_bound, hx.mono norm_ne_zero_iff.mpr]

theorem const (x : E) (hx : x ≠ 0) : Peg x := by
  have hv : Ev (‖x‖ ≠ 0) := .of_forall (norm_ne_zero_iff.mpr hx)
  unfold Peg
  ugrow [Budget.Bound.const (b := small) ‖x‖, Budget.Bound.const (b := small) ‖x‖⁻¹, hv]

variable {K : Type} [NormedField K]

theorem mul {x y : Hy K} (h : Peg x) (g : Peg y) : Peg (x*y) := by
  have e : Ev (‖x*y‖ = ‖x‖ * ‖y‖) := .of_forall (norm_mul _ _)
  unfold Peg at *
  ugrow [e, h, g]

theorem inv {x : Hy K} (h : Peg x) : Peg x⁻¹ := by
  have e : Ev (‖x⁻¹‖ = ‖x‖⁻¹) := .of_forall (norm_inv _)
  unfold Peg at *
  ugrow [e, h]

theorem ofReal {x : Hy ℝ} (h : Peg x) : Peg (Complex.ofReal x) := by
  unfold Peg
  simp_rw [Complex.norm_real]
  exact h

end Peg

theorem Cap.div {K : Type} [NormedField K] {x y : Hy K}
    (h : Cap x) (g : Peg y) : Cap (x/y) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul g.inv.cap

section
variable {I : Type} [Fintype I]

private theorem piBound [Nonempty I] {b : Budget} {r : Hy ℝ} {x : Hy (I → E)}
    (h : ∀ i : Hy I, ‖x i‖ ≲[b] r) : ‖x‖ ≲[b] r := by
  have e : Ev (∃ i, ‖x‖ ≤ ‖x i‖) := .of_forall (by
    intro
    obtain ⟨i,_,he⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => he j (Finset.mem_univ _)⟩)
  obtain ⟨i, e⟩ := ev_exists.mp e
  exact Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) e) (h i)

theorem Cap.pi [Nonempty I] {x : Hy (I → E)} (h : ∀ i : Hy I, Cap (x i)) : Cap x :=
  piBound h

theorem Cap.app {x : Hy (I → E)} (h : Cap x) (i : Hy I) : Cap (x i) :=
  Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm x i))) h

theorem Cap.sum {x : Hy (I → E)} (h : ∀ i : Hy I, Cap (x i)) : Cap (∑ i, x i) :=
  Budget.Bound.norm_sum_of_card (.const _) (fun i _ => h i)

variable {J K : Type} [Fintype J] [Fintype K]

theorem Cap.entry {x : Hy (Matrix I J ℂ)}
    (h : Cap x) (i : Hy I) (j : Hy J) : Cap (x i j) :=
  (Cap.app (x := x) h i).app j

theorem Cap.mat [Nonempty I] [Nonempty K]
    {x : Hy (Matrix I J ℂ)} {y : Hy (Matrix J K ℂ)}
    (h : Cap x) (g : Cap y) : Cap (x*y) :=
  Cap.pi (x := fun i k => (x*y) i k) (fun i => .pi (fun k =>
    Cap.sum (x := fun j => x i j * y j k) fun j => (h.entry i j).mul (g.entry j k)))

theorem Cap.mv [Nonempty I] {x : Hy (Matrix I J ℂ)} {y : Hy (J → ℂ)}
    (h : Cap x) (g : Cap y) : Cap (x *ᵥ y) :=
  Cap.pi (fun i => Cap.sum (x := fun j => x i j * y j) fun j => (h.entry i j).mul (g.app j))

end

/-! ## Std-length products -/

private theorem prod_local {I : Type} [Nonempty I] {s : Hy (Finset I)}
    (hs : Std YY s) {P : Hy (Finset I) → Prop} (hp : Local YY P) (hz : P ∅)
    [DecidableEq I]
    (step : ∀ i : Hy I, Ev (i ∈ s) →
      ∀ t : Hy (Finset I), Ev (i ∉ t) → P t → P (insert i t)) :
    P s := by
  have loc : Local YY (fun n : Hy ℕ => ∀ t : Hy (Finset I), Ev (t ⊆ s ∧ t.card = n) → P t) := by
    show_local [hp]
  refine loc.induction ?_ ?_ _ (hs.map Finset.card) s (.of_forall ⟨le_rfl,rfl⟩)
  · intro t e
    exact (hp.congr (e.mono fun h => Finset.card_eq_zero.mp h.2)).mpr hz
  · intro n _ ih t e
    have he : Ev (∃ i, i ∈ t) := by
      filter_upwards [e] with _ e
      exact Finset.card_pos.mp (e.2.symm ▸ Nat.succ_pos _)
    obtain ⟨i, hi⟩ := ev_exists.mp he
    have g : P (t.erase i) := ih _ (by
      filter_upwards [e, hi] with _ e hi
      exact ⟨(Finset.erase_subset ..).trans e.1, by rw [Finset.card_erase_of_mem hi, e.2]; rfl⟩)
    have hm : Ev (i ∈ s) := by filter_upwards [e, hi] with _ e hi using e.1 hi
    exact (hp.congr (hi.mono Finset.insert_erase)).mp
      (step i hm _ (.of_forall (Finset.notMem_erase _ _)) g)

theorem Peg.prod {I : Type} [Nonempty I] {s : Hy (Finset I)} {x : Hy (I → ℂ)}
    (hs : Std YY s) (h : ∀ i : Hy I, Ev (i ∈ s) → Peg (x i)) :
    Peg (∏ i ∈ s, x i) := by
  classical
  refine prod_local (P := fun t => Peg (∏ i ∈ t, x i)) hs ?_ ?_ ?_
  · show_local
  · simp only [Finset.prod_empty]
    exact .const _ one_ne_zero
  · intro i hi t ht ih
    exact ((h i hi).mul ih).congr (ht.mono fun ht => (Finset.prod_insert ht).symm)

/-! ## Comparisons -/

variable [Scale]

structure Kin (d : Hy ℝ) (x y : Hy E) : Prop where
  src : Cost 0 x
  dst : Cost 0 y
  diff : Cost d (x-y)

variable {d : Hy ℝ}

theorem local_kin : Local₂ YY (Kin (E := E) d) := by
  simp only [Local₂]
  simp only [show ∀ x y : Hy E, Kin d x y ↔ Cost 0 x ∧ Cost 0 y ∧ Cost d (x-y) by
    exact fun x y => ⟨fun h => ⟨h.1,h.2,h.3⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩]
  show_local

namespace Kin

section
variable {x y z x' y' : Hy E}

theorem abs [Fact Scale.Ok] (hd : Ev (0 ≤ d)) (hx : Cost d x) : Kin d x 0 :=
  ⟨hx.mono hd, .zero, by simpa only [sub_zero]⟩

theorem cost (h : Kin d x 0) : Cost d x := by
  simpa only [sub_zero] using h.diff

theorem make [Fact Scale.Ok] (hd : Ev (0 ≤ d)) (hy : Cost 0 y)
    (h : Cost d (x-y)) : Kin d x y :=
  ⟨hy.of_diff (h.mono hd), hy, h⟩

theorem refl (hx : Cost 0 x) : Kin d x x :=
  ⟨hx,hx,.diff_of_eq (.of_forall rfl)⟩

theorem const (x : E) : Kin d x x := .refl (.const x)

theorem symm (h : Kin d x y) : Kin d y x := ⟨h.dst,h.src,h.diff.symm⟩

theorem trans (h : Kin d x y) (g : Kin d y z) : Kin d x z :=
  ⟨h.src,g.dst,h.diff.tri g.diff⟩

theorem congr (h : Kin d x y) (hx : Ev (x = x')) (hy : Ev (y = y')) :
    Kin d x' y' :=
  ⟨h.src.congr hx, h.dst.congr hy,
    h.diff.congr ((hx.and hy).mono fun e => congrArg₂ _ e.1 e.2)⟩

theorem left (h : Kin d x y) (hx : Ev (x = x')) : Kin d x' y :=
  h.congr hx (.of_forall rfl)

theorem right (h : Kin d x y) (hy : Ev (y = y')) : Kin d x y' :=
  h.congr (.of_forall rfl) hy

theorem mono [Fact Scale.Ok] {d' : Hy ℝ} (h : Kin d x y) (hd : Ev (d' ≤ d)) :
    Kin d' x y := ⟨h.src,h.dst,h.diff.mono hd⟩

theorem add (h : Kin d x y) (g : Kin d x' y') : Kin d (x+x') (y+y') :=
  ⟨h.src.add g.src, h.dst.add g.dst,
    (h.diff.add g.diff).congr (.of_forall (sub_add_sub_comm ..))⟩

theorem neg (h : Kin d x y) : Kin d (-x) (-y) :=
  ⟨h.src.neg,h.dst.neg,
    h.diff.symm.congr (.of_forall (neg_sub_neg ..).symm)⟩

end

section
variable {K : Type} [NormedField K]
variable {x y x' y' : Hy K}

theorem mul (h : Kin d x y) (g : Kin d x' y') : Kin d (x*x') (y*y') :=
  ⟨h.src.mul_left g.src, h.dst.mul_left g.dst,
    h.src.mul_diff g.dst h.diff g.diff⟩

theorem smul [NormedSpace K E] {z w : Hy E}
    (h : Kin d x y) (g : Kin d z w) : Kin d (x • z) (y • w) :=
  ⟨h.src.smul_left g.src,h.dst.smul_left g.dst,
    ((h.src.smul_left g.diff).add (h.diff.smul_right g.dst)).congr
      (.of_forall (by intro; rw [smul_sub, sub_smul, sub_add_sub_cancel]))⟩

theorem scale [Fact Scale.Ok] {d' d'' : Hy ℝ} (h : Kin d x y)
    {z : Hy K} (hz : Cost d' z) (hd' : Ev (0 ≤ d')) (hd : Ev (d'' ≤ d'+d)) :
    Kin d'' (z*x) (z*y) :=
  ⟨(hz.mono hd').mul_left h.src, (hz.mono hd').mul_left h.dst,
    ((hz.mul h.diff).mono hd).congr (.of_forall (mul_sub ..))⟩

theorem inv (h : Kin d x y) (hx : Peg x) (hy : Peg y) :
    Kin d x⁻¹ y⁻¹ :=
  ⟨hx.inv.cap.cost, hy.inv.cap.cost, by
    refine ((hx.inv.cap.cost.mul_left h.symm.diff).mul_right hy.inv.cap.cost).congr ?_
    filter_upwards [hx.ne, hy.ne] with _ hx hy
    rw [mul_sub, sub_mul, inv_mul_cancel₀ hx, one_mul, mul_assoc,
      mul_inv_cancel₀ hy, mul_one]⟩

theorem prod {I : Type} [Nonempty I] {s : Hy (Finset I)} {f g : Hy (I → K)}
    (hs : Std YY s) (h : ∀ i : Hy I, Ev (i ∈ s) → Kin d (f i) (g i)) :
    Kin d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  refine prod_local (P := fun t => Kin d (∏ i ∈ t, f i) (∏ i ∈ t, g i)) hs ?_ ?_ ?_
  · show_local [local_kin (E := K) (d := d)]
  · simp only [Finset.prod_empty]
    exact .const _
  · intro i hi t ht ih
    refine ((h i hi).mul ih).congr ?_ ?_ <;> exact ht.mono fun ht => (Finset.prod_insert ht).symm

end

section
variable {I : Type} [Fintype I]

theorem sum {x y : Hy (I → E)} (h : ∀ i : Hy I, Kin d (x i) (y i)) :
    Kin d (∑ i, x i) (∑ i, y i) :=
  ⟨Cost.sum (.const _) (fun i _ => (h i).src),
    Cost.sum (.const _) (fun i _ => (h i).dst),
    Cost.sum_diff (.const _) (fun i _ => (h i).diff)⟩

theorem pi [Nonempty I] {x y : Hy (I → E)}
    (h : ∀ i : Hy I, Kin d (x i) (y i)) : Kin d x y :=
  ⟨piBound fun i => (h i).src.bound, piBound fun i => (h i).dst.bound,
    piBound fun i => (h i).diff.bound⟩

private theorem cost_app {x : Hy (I → E)} (h : Cost d x) (i : Hy I) : Cost d (x i) :=
  h.of_norm_le (.of_forall (norm_le_pi_norm x i))

theorem app {x y : Hy (I → E)} (h : Kin d x y) (i : Hy I) : Kin d (x i) (y i) :=
  ⟨cost_app h.src _, cost_app h.dst _, cost_app h.diff i⟩

variable {J K : Type} [Fintype J] [Fintype K]

theorem entry {x y : Hy (Matrix I J ℂ)} (h : Kin d x y)
    (i : Hy I) (j : Hy J) : Kin d (x i j) (y i j) :=
  (app (x := x) (y := y) h i).app j

theorem mat [Nonempty I] [Nonempty K]
    {x x' : Hy (Matrix I J ℂ)} {y y' : Hy (Matrix J K ℂ)}
    (h : Kin d x x') (g : Kin d y y') : Kin d (x*y) (x'*y') :=
  pi (x := fun i k => (x*y) i k) (y := fun i k => (x'*y') i k) fun i => pi fun k =>
    sum (x := fun j => x i j * y j k) (y := fun j => x' i j * y' j k) fun j =>
      (h.entry i j).mul (g.entry j k)

theorem mv [Nonempty I] {x x' : Hy (Matrix I J ℂ)} {y y' : Hy (J → ℂ)}
    (h : Kin d x x') (g : Kin d y y') : Kin d (x *ᵥ y) (x' *ᵥ y') :=
  pi fun i => sum (x := fun j => x i j * y j) (y := fun j => x' i j * y' j) fun j =>
    (h.entry i j).mul (g.app j)
end

end Kin

theorem Cap.kin {x : Hy E} (h : Cap x) : Kin d x x := .refl h.cost

end

open Ultra Param Cal Code Stab Pass Shine Matrix
open EAlg (Ten SymIx)

/-! ## Passing a flagged vector through a passage -/

structure Passes (f g : PolFlag) (P : Proc) (s : Fin 2 → ℂ) : Prop where
  good (x : Ten ℂ) : g.good *ᵥ P *ᵥ x = P *ᵥ x
  see {x : Ten ℂ} (hx : f.good *ᵥ x = x) (i : Fin 2) :
    (g.see *ᵥ P *ᵥ x) i = s i * (f.see *ᵥ x) i

def col (f : PolFlag) (i : Fin 2) : Ten ℂ :=
  f.put *ᵥ Pi.single i 1

section

variable {f g h : PolFlag} {P Q : Proc} {r s : Fin 2 → ℂ}

theorem col_good (ok : f.Ok) (i) : f.good *ᵥ col f i = col f i := by
  rw [col, mulVec_mulVec, ok.rep]

theorem col_see (ok : f.Ok) (i) : f.see *ᵥ col f i = Pi.single i 1 := by
  rw [col, mulVec_mulVec, ok.full, one_mulVec]

private theorem gauge (p : Polar f g P) {x : Ten ℂ} (hx : f.good *ᵥ x = x) :
    P *ᵥ x = P *ᵥ f.put *ᵥ f.see *ᵥ x := by
  nth_rw 1 [← hx]
  rw [mulVec_mulVec, p.gauge, ← mulVec_mulVec, ← mulVec_mulVec]

theorem expand (p : Polar f g P) {x : Ten ℂ} (hx : f.good *ᵥ x = x) :
    P *ᵥ x = ∑ i : Fin 2, ((f.see *ᵥ x) i) • P *ᵥ col f i := by
  rw [gauge p hx]
  nth_rw 1 [← Finset.univ_sum_single (f.see *ᵥ x)]
  rw [mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [col, ← mulVec_smul, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem passes (p : Polar f g P) : Passes f g P (ttDiag f g P) := by
  constructor
  · intro x; rw [mulVec_mulVec, p.good]
  intro x hx i
  rw [gauge p hx, mulVec_mulVec, mulVec_mulVec]
  change (ttBlock f g P *ᵥ _) i = _
  rw [p.diag, mulVec_diagonal]

theorem Passes.mul (q : Passes g h Q s) (p : Passes f g P r) :
    Passes f h (Q*P) (fun i => s i * r i) where
  good x := by rw [← mulVec_mulVec, q.good]
  see hx i := by rw [← mulVec_mulVec, q.see (p.good _), p.see hx, mul_assoc]

theorem Passes.add (p : Passes f g P r) (q : Passes f g Q s) :
    Passes f g (P+Q) (fun i => r i + s i) where
  good x := by rw [add_mulVec, mulVec_add, p.good, q.good]
  see hx i := by rw [add_mulVec, mulVec_add, Pi.add_apply, p.see hx, q.see hx, add_mul]

theorem Passes.smul (p : Passes f g P r) (z : ℂ) :
    Passes f g (z • P) (fun i => z * r i) where
  good x := by rw [smul_mulVec, mulVec_smul, p.good]
  see hx i := by rw [smul_mulVec, mulVec_smul, Pi.smul_apply, p.see hx, smul_eq_mul, mul_assoc]

theorem Passes.change (p : Passes f g P r) (e : ∀ i, r i = s i) : Passes f g P s :=
  (funext e) ▸ p

end

/-! ## Plans -/

/-- Phase adjustments on a wire (same on shared spans). -/
abbrev Tint := ℕ → Span → ℂ

def signIn (v : Fin 4 → Ten ℂ) (i : Fin 4) : Ten ℂ :=
  if i.val < 2 then v i else star (v i)

def sid (i : Fin 4) (z : ℂ) : ℂ :=
  if i.val < 2 then z else star z

/-- Transfer amplitude vector to spectral-model channels. -/
def keying (x : Ten ℂ) (c : Chan) : ℂ :=
  if c.2 = 0 then x c.1 else 0

open Pulp (seed)
open Pass.Paint (ideal pair)

section

variable [UIdx] [Bench] [Stock] [Flags] [Colors] [Scope] [Built]
variable [Paint] [Shapes] [Pulp] [Wind]
variable (M : ℕ) (t : Trial)

def flag (u : Hb.Socket) : PolFlag :=
  Flags.flag (factory t.req) u.cord

def tt (p : Span) : Fin 2 → ℂ :=
  ttDiag (flag t p.src) (flag t p.dst) (ideal t p)

/-- An output frame of any span (used on last spans), for either polarization. -/
def frame (p : Span) (s : Fin 2) : Ten ℂ :=
  (tt t p s)⁻¹ • ideal t p *ᵥ col (flag t p.src) s

/-- Tag vector (see later for ticket choice). -/
def label (e : Terminal) : Ten ℂ :=
  (M:ℂ) • frame t (layout.lastSpan e) 0

/-- TT amplitude on input of any span (used on first spans), extended to
an arbitrary amplitude/vector (not necessarily flagged good). -/
def mouth (p : Span) (x : Ten ℂ) (s : Fin 2) : ℂ :=
  ((flag t p.dst).see *ᵥ ideal t p *ᵥ x) s / tt t p s

def head (g : Gate) (a : Input) (s : Fin 2) : ℂ :=
  mouth t (startSpan g) (first t g a) s

/-- Reference TT amplitude including gate scalar gamma. -/
def kappa (g : Gate) : ℂ :=
  gamma t g * ((flag t (.arm (.away g))).see *ᵥ Quad.kick (factory t.req) g
    (signIn fun i => col (flag t (.arm (.into ⟨g,i⟩))) 0)) 0

def join (g : Gate) (a : Input) : ℂ :=
  head t g a 0 / (kappa t g * M^4)

/-- TT transfer along a polarizer variant. -/
def stripe (g : Gate) (j : Fin 2) (b : Bool) (s : Fin 2) : ℂ :=
  tt t (polarLeft g j b) s * tt t (polarRight g j b) s

def stripes (g : Gate) (j : Fin 2) : ℂ :=
  stripe t g j false 0 * stripe t g j true 1 -
  stripe t g j true 0 * stripe t g j false 1

/-- Polarizer mass before scaling. -/
def foil (g : Gate) (j : Fin 2) (b : Bool) : ℂ :=
  (if b then - stripe t g j false 1 else stripe t g j true 1) /
    stripes t g j

/-- Transmission through a polarizer pair of spans with slot mass factors,
before scaling by 1/M. -/
def wing (g : Gate) (B : Tint) (j : Fin 2) (s : Fin 2) : ℂ :=
  ∑ b : Bool, foil t g j b * B (polar j) (polarLeft g j b) *
    B (polar j+1) (polarRight g j b) * stripe t g j b s

def plains (w : Wire) : Finset ℕ :=
  Finset.range (layout.len w) \ {polar 0, polar 0 + 1, polar 1, polar 1 + 1}

def slots (w : Wire) : Finset ℕ :=
  (Finset.range (layout.len w - 1)).filter (· ≠ layout.testSlot w)

def bare (w : Wire) : Finset ℕ :=
  slots w \ {polar 0, polar 1, 60}

def plain (w : Wire) (n : ℕ) : Span := layout.span ⟨w,default⟩ n

/-- Plain factors, including nominal sensor mass `seed`. -/
def core (w : Wire) (B : Tint) (s : Fin 2) : ℂ :=
  seed * (∏ _ ∈ bare w, seed) *
    ∏ n ∈ plains w, B n (plain w n) * tt t (plain w n) s

/-- Coefficient mass before scaling. -/
def modulator (w : Wire) : ℂ :=
  coeff w / (kappa t w.src * core t w 1 0)

/-- Sensor TT reference ratio and dark current correction. -/
def beta (g : Gate) (s : Fin 2) : ℂ :=
  let l := layout.sensorLeft g
  let r := layout.sensorRight g
  ttDiag (flag t l.src) (flag t r.dst) (pair t g) s / (tt t l s * tt t r s)

def dark (g : Gate) : ℂ :=
  -(ratio * seed) * beta t g 0

def darkMass (g : Gate) : ℂ :=
  ↑(t.wave g.bank ^ ι) * dark t g

/-- Pitch (tilt correction) prescription at a link. -/
def dial (e : Link) : ℝ × ℝ :=
  match layout.role e with
  | .polarizer g j b => Wind.pick (foil t g j b / M)
  | .coeff w => Wind.pick (modulator t w / M)
  | .sensor g => Wind.pick (darkMass t g)
  | _ => 0

/-- Shade factor in the ideal propagation for a sensor effect `z`
(already imaginary). -/
def shade (w : Wire) (z : ℂ) (s : Fin 2) : ℂ :=
  if layout.sensed w.dst then
    ratio * (beta t w.dst.gate s - beta t w.dst.gate 0 + z)
  else 1

/-- Polarized gain apart from shade factor. -/
def gain (w : Wire) (B : Tint) (s : Fin 2) : ℂ :=
  modulator t w / M^3 * core t w B s *
    wing t w.src B 0 s * wing t w.src B 1 s

/-- Unperturbed transmission matrices. At the sensor, if used, include
the shade contributions; no small overall scaling. -/
def tintJoint (p : Route) (B : Tint) (z : ℂ) : Proc :=
  let k := layout.testSlot p.wire
  let l := layout.span p k
  let r := layout.span p (k+1)
  let P := ideal t r * ideal t l
  let g := p.wire.dst.gate
  (B k l * B (k+1) r) •
    if layout.sensed p.wire.dst then
      dark t g • P + (ratio * seed) • (pair t g + z • P)
    else seed • P

def tintStep (p : Route) (B : Tint) (z : ℂ) (n : ℕ) : Proc :=
  if n = layout.testSlot p.wire then tintJoint t p B z
  else if n = layout.testSlot p.wire + 1 then 1
  else B n (layout.span p n) • ideal t (layout.span p n)

/-- Nominal weight over all non-test slots. -/
def toll (p : Route) : ℂ :=
  (∏ _ ∈ bare p.wire, seed) *
    (foil t p.wire.src 0 (p.alt 0) / M *
      (foil t p.wire.src 1 (p.alt 1) / M * (modulator t p.wire / M)))

end

/-! ## Label and join rules -/

section

variable [UIdx] [Bench] [Stock] [Flags] [Paint]

structure Clean (t : Trial) (p : Span) : Prop where
  src : (flag t p.src).Ok
  polar : Polar (flag t p.src) (flag t p.dst) (ideal t p)
  ne (s : Fin 2) : tt t p s ≠ 0

namespace Clean

variable {t : Trial} {p : Span} (hp : Clean t p)
include hp

theorem passes : Passes (flag t p.src) (flag t p.dst) (ideal t p) (tt t p) :=
  Helix.passes hp.polar

theorem frame_good (s) : (flag t p.dst).good *ᵥ frame t p s = frame t p s := by
  rw [frame, mulVec_smul, hp.passes.good]

theorem frame_see (s) : (flag t p.dst).see *ᵥ frame t p s = Pi.single s 1 := by
  rw [frame, mulVec_smul]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, hp.passes.see (col_good hp.src _), col_see hp.src]
  by_cases e : i = s
  · rw [e, inv_mul_cancel_left₀ (hp.ne _)]
  · simp only [Pi.single_eq_of_ne e, mul_zero]

theorem mouth_mul (x : Ten ℂ) (s) :
    mouth t p x s * tt t p s = ((flag t p.dst).see *ᵥ ideal t p *ᵥ x) s :=
  div_mul_cancel₀ _ (hp.ne _)

theorem mouth_good {x : Ten ℂ} (hx : (flag t p.src).good *ᵥ x = x) (s) :
    mouth t p x s = ((flag t p.src).see *ᵥ x) s := by
  rw [mouth, hp.passes.see hx, mul_div_cancel_left₀ _ (hp.ne _)]

end Clean

end

private theorem single_zero (z : ℂ) : Pi.single 0 z = ![z,0] := by
  funext i
  fin_cases i <;> simp

theorem label_rule [UIdx] [Bench] [Stock] [Flags] [Paint] [Built] (M : ℕ)
    {t : Trial} {e : Terminal} (hp : Clean t (layout.lastSpan e)) :
    (flag t (.arm (.into e))).good *ᵥ label M t e = label M t e ∧
    (flag t (.arm (.into e))).see *ᵥ label M t e = ![↑M,0] := by
  change (flag t (layout.lastSpan e).dst).good *ᵥ _ = _ ∧
    (flag t (layout.lastSpan e).dst).see *ᵥ _ = _
  constructor
  · rw [label, mulVec_smul, hp.frame_good]
  · rw [label, mulVec_smul, hp.frame_see, ← Pi.single_smul, smul_eq_mul, mul_one, single_zero]

private theorem sign_expand [UIdx] (v : Fin 4 → Ten ℂ) :
    signIn v = (fun i => ∑ c ∈ channels, sid i (keying (v i) c) • key c) := by
  funext i k
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (k,0) (by simp)]
  · unfold sid signIn
    split <;> simp [keying, key]
  · rintro ⟨j,s⟩ hc hne
    by_cases e : s = 0
    · have h : k ≠ j := by rintro rfl; exact hne (by rw [e])
      simp [key, e, h]
    · simp [key, e]

private theorem sid_quad (z : Fin 4 → ℂ) : ∏ i, sid i (z i) = quad z := by
  rw [Fin.prod_univ_four]
  rfl

section

variable [UIdx] [Bench] [Stock] [Colors] [Scope]

theorem first_sum (t : Trial) (g : Gate) (v : Fin 4 → Ten ℂ) :
    (gamma t g : ℂ) • Quad.kick (factory t.req) g (signIn v) =
      ∑ a ∈ inputs, quad (fun i => keying (v i) (a i)) • first t g a := by
  rw [sign_expand v, ← Quad.kickM_apply,
    MultilinearMap.map_sum_finset _ (fun i c => sid i (keying (v i) c) • key c)
      (fun _ => channels), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Quad.kickM_apply, Quad.kick_smul _ _ _ (fun i => key (a i)),
    sid_quad (fun i => keying (v i) (a i)), smul_comm]
  rfl

variable [Flags]

/-- Algebraic rule on pure positive helicity inputs to a gate. -/
def PosKick (t : Trial) (g : Gate) (c : ℂ) : Prop :=
  ∀ (v : Fin 4 → Ten ℂ) (z : Fin 4 → ℂ),
    (∀ i, (flag t (.arm (.into ⟨g,i⟩))).good *ᵥ v i = v i ∧
      (flag t (.arm (.into ⟨g,i⟩))).see *ᵥ v i = ![z i, 0]) →
    let y := Quad.kick (factory t.req) g (signIn v)
    (flag t (startSpan g).src).good *ᵥ y = y ∧
    ((flag t (startSpan g).src).see *ᵥ y) 0 = c * quad z

variable {t : Trial} {g : Gate} {c : ℂ}

theorem kappa_eq (hk : PosKick t g c)
    (hf : ∀ i, (flag t (.arm (.into ⟨g,i⟩))).Ok) :
    kappa t g = gamma t g * c := by
  let v := fun i => col (flag t (.arm (.into ⟨g,i⟩))) 0
  have hz := hk v (fun _ => 1) fun i =>
    ⟨col_good (hf i) 0, (col_see (hf i) 0).trans (single_zero _)⟩
  rw [kappa]
  exact congrArg ((gamma t g : ℂ) * ·) (hz.2.trans (by simp [quad]))

variable [Paint]

theorem join_supp {M : ℕ} {a} (hne : join M t g a ≠ 0) (i : Fin 4) : (a i).2 = 0 := by
  by_contra h
  apply hne
  rw [join, head, mouth, first, ← Quad.kickM_apply, MultilinearMap.map_coord_zero _ i]
  · simp
  · exact ite_eq_right h

theorem join_sum (M : ℕ) (v : Fin 4 → Ten ℂ) :
    (∑ a ∈ inputs, join M t g a * quad (fun i => keying (v i) (a i))) =
      mouth t (startSpan g) ((gamma t g : ℂ) • Quad.kick (factory t.req) g (signIn v)) 0 /
        (kappa t g * M^4) := by
  rw [first_sum, mouth, mulVec_sum, mulVec_sum, Finset.sum_apply, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [join, head, mouth, mulVec_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm, ← mul_div_assoc, ← mul_div_assoc]

theorem contract [Built] {M : ℕ} (hM : 0 < M) (hk : PosKick t g c)
    (he : kappa t g = gamma t g * c) (hne : kappa t g ≠ 0)
    (hstart : Clean t (startSpan g))
    (hlast : ∀ i, Clean t (layout.lastSpan ⟨g,i⟩)) :
    ∑ a ∈ inputs, join M t g a * quad (fun i => keying (label M t ⟨g,i⟩) (a i)) = 1 := by
  let v := fun i => label M t ⟨g,i⟩
  obtain ⟨hg, hs⟩ := hk v (fun _ => M) fun i => label_rule M (hlast i)
  rw [join_sum M v]
  refine (div_eq_one_iff_eq (mul_ne_zero hne (pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne')))).mpr ?_
  rw [hstart.mouth_good (by rw [mulVec_smul, hg]), mulVec_smul, Pi.smul_apply, hs, he,
    smul_eq_mul, ← mul_assoc]
  simp only [quad, map_natCast]
  rw [show (M:ℂ) ^ 4 = M * M * M * M by ring]

end

/-! ## Passing along a route -/

section

variable [UIdx] [Bench] [Stock] [Flags] [Paint] [Built]

def through (t : Trial) (p : Route) (B : Tint) (n : ℕ) (s : Fin 2) : ℂ :=
  ∏ i ∈ Finset.range n, B i (layout.span p i) * tt t (layout.span p i) s

theorem through_succ (t : Trial) (p : Route) (B : Tint) (n : ℕ) (s : Fin 2) :
    through t p B (n+1) s =
      through t p B n s * (B n (layout.span p n) * tt t (layout.span p n) s) :=
  Finset.prod_range_succ _ n

def Duo (t : Trial) (g : Gate) : Prop :=
  Polar (flag t (layout.sensorLeft g).src) (flag t (layout.sensorRight g).dst)
    (pair t g)

structure Line (t : Trial) (p : Route) : Prop where
  valid : layout.Valid
  mem : p ∈ layout.paths
  clean (n : ℕ) : n < layout.len p.wire → Clean t (layout.span p n)
  duo : layout.sensed p.wire.dst → Duo t p.wire.dst.gate

omit [Paint] in
theorem splice (t : Trial) (p : Route) (n : ℕ) (hn : n+1 < layout.len p.wire) :
    flag t (layout.span p n).dst = flag t (layout.span p (n+1)).src := by
  rw [layout.span_dst _ _ hn]
  rfl

namespace Line

variable {t : Trial} {p : Route} (h : Line t p)
include h

theorem slot :
    70 < layout.testSlot p.wire ∧ layout.testSlot p.wire + 2 < layout.len p.wire :=
  h.valid.testSlot_bounds (layout.mem_paths.mp h.mem)

theorem pair_passes (hd : layout.sensed p.wire.dst) :
    let l := layout.span p (layout.testSlot p.wire)
    let r := layout.span p (layout.testSlot p.wire + 1)
    Passes (flag t l.src) (flag t r.dst) (pair t p.wire.dst.gate)
      (fun s => beta t p.wire.dst.gate s * (tt t l s * tt t r s)) := by
  have he := (layout.of_sensed hd).1
  have es := h.slot
  have hl := h.clean (layout.testSlot p.wire) (by omega)
  have hr := h.clean (layout.testSlot p.wire + 1) (by omega)
  rw [h.valid.span_sensorLeft h.mem he] at hl ⊢
  rw [h.valid.span_sensorRight h.mem he] at hr ⊢
  exact (passes (h.duo hd)).change fun s =>
    (div_mul_cancel₀ _ (mul_ne_zero (hl.ne _) (hr.ne _))).symm

variable [Shapes] [Pulp] (B : Tint) (z : ℂ)

theorem joint_passes :
    let k := layout.testSlot p.wire
    let l := layout.span p k
    let r := layout.span p (k+1)
    Passes (flag t l.src) (flag t r.dst) (tintJoint t p B z)
      (fun s => (B k l * tt t l s) * (B (k+1) r * tt t r s) *
        (seed * shade t p.wire z s)) := by
  have es := h.slot
  have hl := (h.clean (layout.testSlot p.wire) (by omega)).passes
  rw [splice _ _ _ (by omega)] at hl
  have hp := (h.clean (layout.testSlot p.wire + 1) (by omega)).passes.mul hl
  dsimp only [tintJoint, shade]
  split
  next hd =>
    refine Passes.change (Passes.smul ((hp.smul _).add
      (((h.pair_passes hd).add (hp.smul _)).smul _)) _) ?_
    intro s
    unfold dark
    ring
  · refine Passes.change ((hp.smul _).smul _) fun s => ?_
    ring

theorem run (x : Ten ℂ) (n : ℕ) (hn : n < layout.len p.wire)
    (hn0 : n ≠ 0) (hne : n ≠ layout.testSlot p.wire + 1) :
    let f := flag t (layout.span p n).src
    let y := feed (tintStep t p B z) x n
    f.good *ᵥ y = y ∧ ∀ s,
      (f.see *ᵥ y) s = through t p B n s * mouth t (startSpan p.wire.src) x s *
        if layout.testSlot p.wire < n then seed * shade t p.wire z s else 1 := by
  have es := h.slot
  dsimp only
  induction n using Nat.strong_induction_on with
  | h n ih =>
  by_cases ej : n = layout.testSlot p.wire + 2
  · -- through sensor
    subst n
    obtain ⟨ig,is⟩ := ih (layout.testSlot p.wire) (by omega) (by omega) (by omega) (by omega)
    have f1 : tintStep t p B z (layout.testSlot p.wire + 1) = 1 := by simp [tintStep]
    have f0 : tintStep t p B z (layout.testSlot p.wire) = tintJoint t p B z := ite_eq_left rfl
    rw [feed, feed, f1, f0, one_mulVec, ← splice _ _ _ hn]
    refine ⟨(h.joint_passes B z).good _, fun s => ?_⟩
    rw [(h.joint_passes B z).see ig, is, ite_eq_right (lt_irrefl _), ite_eq_left (by omega),
      through_succ, through_succ]
    ring
  obtain _ | n := n
  · exact (hn0 rfl).elim
  -- single span
  have f : tintStep t p B z n = B n (layout.span p n) • ideal t (layout.span p n) := by
    rw [tintStep, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp := h.clean n (by omega)
  rw [feed, f, ← splice _ _ _ hn]
  refine ⟨(hp.passes.smul _).good _, fun s => ?_⟩
  rw [through_succ]
  by_cases e : n = 0
  · subst n
    rw [feed, smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← hp.mouth_mul,
      ite_eq_right (by omega), through, Finset.prod_range_zero, layout.span_start]
    ring
  · obtain ⟨ig,is⟩ := ih n (by omega) (by omega) e (by omega)
    rw [(hp.passes.smul _).see ig, is]
    simp only [show layout.testSlot p.wire < n ↔ layout.testSlot p.wire < n+1 by omega]
    ring

theorem finish (x : Ten ℂ) :
    feed (tintStep t p B z) x (layout.len p.wire) =
      ∑ s, ((seed * through t p B (layout.len p.wire) s) *
        (shade t p.wire z s * mouth t (startSpan p.wire.src) x s)) •
          frame t (layout.lastSpan p.wire.dst) s := by
  let n := layout.len p.wire - 1
  have es := h.slot
  have hn : n < layout.len p.wire := by unfold n; omega
  have en : layout.len p.wire = n+1 := by unfold n; omega
  obtain ⟨hg,hs⟩ := h.run B z x n hn (by omega) (by omega)
  have f : tintStep t p B z n = B n (layout.span p n) • ideal t (layout.span p n) := by
    rw [tintStep, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hp := h.clean n hn
  rw [en, feed, f, smul_mulVec, expand hp.polar hg, Finset.smul_sum]
  have he : layout.span p n = _ := h.valid.span_last h.mem
  refine Finset.sum_congr rfl fun s hmem => ?_
  rw [hs, ite_eq_left (by omega), through_succ, ← he, frame, smul_smul, smul_smul]
  congr 1
  field_simp [hp.ne s]

end Line

end

/-! ## Factoring -/

variable [UIdx] [Built]

theorem plains_lt {w n} (hn : n ∈ plains w) : n < layout.len w :=
  Finset.mem_range.mp (Finset.mem_sdiff.mp hn).1

theorem slot_iff (w : Wire) (n : ℕ) :
    n ∈ slots w ↔ n+1 < layout.len w ∧ n ≠ layout.testSlot w := by
  rw [slots, Finset.mem_filter, Finset.mem_range]
  omega

theorem bare_iff (w : Wire) (n : ℕ) :
    n ∈ bare w ↔ n ∈ slots w ∧ n ≠ polar 0 ∧ n ≠ polar 1 ∧ n ≠ 60 := by
  simp [bare]

theorem span_plains (p : Route) {n} (hn : n ∈ plains p.wire) :
    layout.span p n = plain p.wire n := by
  have he := (Finset.mem_sdiff.mp hn).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
  refine layout.span_congr (p:=p) (q:=⟨p.wire,default⟩) rfl n fun j hj => False.elim ?_
  fin_cases j
  · exact hj.elim he.1 he.2.1
  · exact hj.elim he.2.2.1 he.2.2.2

/-- Role that does not prescribe a mass. -/
structure Blank (r : Role) : Prop where
  polar (g j b) : r ≠ .polarizer g j b
  coeff (w) : r ≠ .coeff w
  sensor (g) : r ≠ .sensor g

section

variable (h : layout.Valid) {p : Route} (hp : p ∈ layout.paths)
include h hp

theorem bare_blank {n} (hn : n ∈ bare p.wire) : Blank (layout.role (layout.link p n)) := by
  obtain ⟨hs,h0,h1,hc⟩ := (bare_iff _ _).mp hn
  obtain ⟨hi,hne⟩ := (slot_iff _ _).mp hs
  constructor
  · intro g j b hr
    have he := ((h.polarizer_slot hp hi).mp hr).1
    fin_cases j
    · exact h0 he
    · exact h1 he
  · exact fun w hr => hc ((h.coeff_slot hp hi).mp hr).1
  · exact fun g hr => hne ((h.sensor_slot hp hi).mp hr).1

theorem plain_blank (hd : ¬ layout.sensed p.wire.dst) :
    Blank (layout.role (layout.link p (layout.testSlot p.wire))) := by
  have es := h.testSlot_bounds (layout.mem_paths.mp hp)
  have hi : layout.testSlot p.wire + 1 < layout.len p.wire := by omega
  constructor
  · intro g j b hr
    have he := ((h.polarizer_slot hp hi).mp hr).1
    have := polar_lt j
    omega
  · intro w hr
    have he := ((h.coeff_slot hp hi).mp hr).1
    omega
  · exact fun g hr => hd ((h.sensor_slot hp hi).mp hr).2.1

end

variable [Bench] [Stock] [Flags] [Paint]

section

variable [Colors] [Scope] [Pulp]

/-- Non-sensor mass programmed correctly. -/
structure Preset (M : ℕ) (t : Trial) (r : Role) (z : ℂ) : Prop where
  foil {g j b} : r = .polarizer g j b → z = foil t g j b / M
  modulator {w} : r = .coeff w → z = modulator t w / M
  bare : Blank r → z = seed

theorem prod_slots (h : layout.Valid) {p : Route} (hp : p ∈ layout.paths) {M : ℕ}
    {t : Trial} {mass : ℕ → ℂ}
    (hm : ∀ n ∈ slots p.wire, Preset M t (layout.role (layout.link p n)) (mass n)) :
    ∏ n ∈ slots p.wire, mass n = toll M t p := by
  have es := h.testSlot_bounds (layout.mem_paths.mp hp)
  have sp (j) : polar j ∈ slots p.wire := by
    have := polar_lt j
    rw [slot_iff]; omega
  have sc : 60 ∈ slots p.wire := by rw [slot_iff]; omega
  have hs : {polar 0, polar 1, 60} ⊆ slots p.wire := by
    rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨sp _, sp _, sc⟩
  have fm (j) : mass (polar j) = foil t p.wire.src j (p.alt j) / M :=
    (hm _ (sp j)).foil ((h.polarizer_slot hp ((slot_iff _ _).mp (sp j)).1).mpr
      ⟨rfl, rfl, rfl⟩)
  have cm : mass 60 = modulator t p.wire / M :=
    (hm _ sc).modulator ((h.coeff_slot hp ((slot_iff _ _).mp sc).1).mpr ⟨rfl, rfl⟩)
  rw [← Finset.prod_sdiff hs, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, fm, fm, cm, toll]
  exact congrArg (· * _) (Finset.prod_congr rfl fun n hn =>
    (hm n (Finset.mem_sdiff.mp hn).1).bare (bare_blank h hp hn))

theorem factor_slots (M : ℕ) (t : Trial) (w : Wire) (B : Tint) (s : Fin 2) :
    ∑ b, toll M t ⟨w,b⟩ * (seed * through t ⟨w,b⟩ B (layout.len w) s) =
      gain M t w B s := by
  rw [gain, mul_assoc, ← Fin.prod_univ_two (fun j => wing t w.src B j s)]
  unfold wing
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hs : {polar 0, polar 0 + 1, polar 1, polar 1 + 1} ⊆ Finset.range (layout.len w) := by
    have := layout.len_ge w
    have := polar_lt 0
    have := polar_lt 1
    simp only [Finset.insert_subset_iff, Finset.mem_range, Finset.singleton_subset_iff]
    omega
  have e : (∏ i ∈ plains w, B i (layout.span ⟨w,b⟩ i) * tt t (layout.span ⟨w,b⟩ i) s) =
      ∏ i ∈ plains w, B i (plain w i) * tt t (plain w i) s :=
    Finset.prod_congr rfl fun i hi => by rw [span_plains ⟨w,b⟩ hi]
  rw [through, ← Finset.prod_sdiff hs, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    ← plains, e]
  simp only [layout.span_polarLeft, layout.span_polarRight, toll, Fin.prod_univ_two, stripe,
    core, div_eq_mul_inv, ← inv_pow]
  ring

end

omit [Built] in
theorem wing_one {t : Trial} {g : Gate} {j} (hne : stripes t g j ≠ 0) (s) :
    wing t g 1 j s = if s = 0 then 1 else 0 := by
  rw [wing, Fintype.sum_bool]
  simp only [foil, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, mul_one]
  obtain rfl|rfl : s = 0 ∨ s = 1 := by fin_cases s <;> decide
  · rw [ite_eq_left (by decide)]
    field_simp
    rw [stripes]
    ring
  · rw [ite_eq_right (by decide)]
    ring

variable [Colors] [Scope] [Pulp]

theorem gain_nominal {M : ℕ} {t : Trial} {w : Wire}
    (hs : ∀ j, stripes t w.src j ≠ 0) (hc : core t w 1 0 ≠ 0) :
    gain M t w 1 0 = coeff w / (kappa t w.src * M^3) := by
  rw [gain, wing_one (hs 0), wing_one (hs 1), ite_eq_left rfl, mul_one, mul_one, modulator,
    ← div_div, div_right_comm, div_mul_cancel₀ _ hc, div_div]

theorem gain_zero {M : ℕ} {t : Trial} {w : Wire} (hM : 0 < M)
    (hs : ∀ j, stripes t w.src j ≠ 0) (hc : core t w 1 0 ≠ 0) (z : ℂ) (a : Input) :
    (z * gain M t w 1 0 * head t w.src a 0) • frame t (layout.lastSpan w.dst) 0 =
      z • (coeff w * join M t w.src a) • label M t w.dst := by
  rw [gain_nominal hs hc, label, smul_smul, smul_smul, join]
  congr 1
  field_simp [Nat.cast_ne_zero (R:=ℂ) |>.mpr hM.ne']

variable [Shapes]

/-- Exact polarized synthesis, with phase tints. -/
theorem synthesis (M : ℕ) {t : Trial} {w : Wire} (h : ∀ b, Line t ⟨w,b⟩)
    (B : Tint) (z : ℂ) (a : Input) :
    ∑ b, toll M t ⟨w,b⟩ •
        feed (tintStep t ⟨w,b⟩ B z) (first t w.src a) (layout.len w) =
      ∑ s, (shade t w z s * gain M t w B s * head t w.src a s) •
        frame t (layout.lastSpan w.dst) s := by
  simp_rw [show ∀ b, feed (tintStep t ⟨w,b⟩ B z) (first t w.src a) (layout.len w) = _
    from fun b => (h b).finish B z (first t w.src a), Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← factor_slots, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, head]
  congr 1
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Helix
