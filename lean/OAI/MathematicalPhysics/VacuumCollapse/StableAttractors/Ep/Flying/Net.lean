module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeGearDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonPrederiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcFlip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Combining two-cost estimates in the deep chart

Internal implementation for the host-to-trajectory bridge.

* Salt: losses in R against spare salt.
* Ledger: plotted prices. Twin estimates compare a field to its baseline
  through all orders with a single cost R.
* Net: use also expensive derivative caps, e.g. transverse.
  Three fields and two difference estimates. The second difference takes
  the large costs but with a large reserve factor (available from the
  split hypothesis on the host).
* Lace: a symbol with a few free derivatives.
  `Net.finish` gives Lace estimates on the final field, and on
  its smallness relative to baseline, **without** having to
  pay the expensive cost from the smallness parameter of the
  *first* difference.
* Two crossings of coordinate changes:
  `Flip.cross` from Calc.Flip (record the price per derivative),
  `Crew.master` (use free derivatives to get free derivatives).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying

set_option autoImplicit false
open scoped Accelerate
open Set Function Filter Topology

open scoped Dominance Price

open Ribbon Ribbon.Launch Gauge Wedge Cyl

variable [Epoch]

/-! ## Salt -/

abbrev pinch (b : ℝ) : ℋ ℝ := salt ^ b

attribute [price_unfold] pinch

lemma salt_pos : Ev (0 < salt) := Tariff.salt_pos
lemma salt_lt : Ev (salt < 1) := by dominance only [Fleck.zero_iff.mp Tariff.small_salt, salt_pos]

lemma mist_small : ¬ K.g.Dom (1 : ℋ ℝ) mist := by
  unfold mist
  dominance only [salt_pos, Fleck.zero_iff.mp Tariff.small_salt]

lemma fleck_mist {E : Type} [NormedAddCommGroup E]
    {a b : ℋ E} (h : K.g.Dom (a - b) mist) : Fleck a b :=
  fun e => mist_small (e.trans h.norm)

/-- Allowed single cost R; salt buys a large power. -/
structure Spend (R : ℋ ℝ) : Prop where
  one_le : Ev (1 ≤ R)
  buy : Ev (pinch 0.0001 * R ^ (cfg.N + 10000) ≤ 1)

variable {n : ℕ} {D : Reed n} {R : ℋ ℝ}

lemma spend [Ladder] (h : D.Valid) : Spend D.R := by
  have lr : Ev (1 ≤ D.R) := by evt [h.cap, Tariff.caps]; price
  refine ⟨lr, ?_⟩
  have hs : σX * (cfg.N + (10000 : ℝ)) ≤ 0.0001 * Epoch.tiny 16400000 := by
    change Epoch.tiny 19000000 * ((Epoch.num alpha_stage : ℝ) + 10000) ≤ _
    price
  evt [lr, h.cap] with lr hr
  unfold pinch salt
  price +logs only [lr, hr.2, H.one_lt, hs]

namespace Spend
variable (h : Spend R)
include h

theorem pos : Ev (0 < R) := by evt [h.one_le]; price
theorem unit : K.g.Dom (1 : ℋ ℝ) R := by dominance only [h.one_le]

theorem get (k : ℕ) (hk : k ≤ cfg.N + 10000) {a b : ℝ} (hab : a + 0.0001 ≤ b) :
    K.g.Dom (pinch b * R ^ k) (pinch a) := by
  apply Dom.of_le
  evt [h.buy, h.one_le, salt_pos, salt_lt]
  price +logs
end Spend

variable {E F G U ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  {x : ℋ E} {s t u : ℋ ℝ}

lemma mist_real {k : ℕ∞} {f : ℋ (E → F)}
    (h : K.g.Sym k f x 1 (mist * s)) : ordinary.Sym k f x 1 s :=
  ⟨h.uc, fun w hw _ => by dominance only [mist_small, h.bound w hw]⟩

omit [Epoch] in
lemma cost_const (w : List ι) (r : ℝ) : (w.map (fun _ => r)).prod = r ^ w.length := by simp

/-! ## Price of a test -/

structure Ledger (n : ℕ) where
  p : ℋ (X n)
  R : ℋ ℝ
  pc : ℋ (X n)
  spend : Spend R

namespace Ledger

variable (B : Ledger n)

abbrev J (c : ℋ (ι → ℝ)) (x : ℋ E) (f : ℋ (X n → E → F)) (s : ℋ ℝ) :=
  K.g.Sym ⊤ (uncurry f) (B.p, x) (Sum.elim B.pc c) s Mask.simple.left

abbrev Cost (ι : Type) : ℋ (Fin n ⊕ ι → ℝ) :=
  Sum.elim B.pc (fun _ => B.R)

abbrev Cap : ℋ (ι → ℝ) := fun _ => B.R

abbrev Germ (x : ℋ E) (f g : ℋ (X n → E → F)) :=
  Ev (uncurry f =ᶠ[𝓝 (B.p, x)] uncurry g)

variable {B} {f g : ℋ (X n → E → F)} {c d : ℋ (ι → ℝ)}

lemma boost (hf : B.J c x f s)
    (hc : ∀ i, K.g.Dom (c i) (d i)) (hs : K.g.Dom s t := by exact .refl) :
    B.J d x f t :=
  (hf.mono hs).cost fun
    | .inl _ => .refl
    | .inr i => hc i

lemma identify (hf : B.J c x f s) (he : B.Germ x g f) : B.J c x g s :=
  hf.congr he

lemma splice (hf : B.J c x f s)
    (hd : B.J d x (fun q y => g q y - f q y) t)
    (hc : ∀ i, K.g.Dom (c i) (d i)) (hs : K.g.Dom t s) :
    B.J d x g s :=
  ((hd.mono hs).add (boost hf hc)).congr (.all (Eventually.of_forall fun _ => by simp [uncurry]))

lemma zero_step (f : ℋ (X n → E → F)) : B.J c x (f - f) s :=
  Sym.zero.congr (.all (Eventually.of_forall fun _ => sub_self _))

lemma clm_step (h : B.J c x (f - g) s) (L : F →L[ℝ] G) :
    B.J c x (fun q y => L (f q y) - L (g q y)) s :=
  (h.clm L).congr (.all (Eventually.of_forall fun _ => (map_sub L _ _).symm))

lemma enter (B : Ledger n) (hn : n ≤ 2) {pc : ℋ (X n)}
    (hp : ∀ i, K.g.Dom (pinch 0.01 * pc i) (B.pc i))
    (hf : K.g.Sym ⊤ (uncurry f) (B.p, x) (Sum.elim pc c) (salt * s) Mask.simple.left)
    (hc : ∀ i, K.g.Dom (c i) (d i)) :
    B.J d x f (pinch 0.8 * s) := by
  refine sym_of_slices hf.uc fun w hw => ((hf.slice_left w hw).cost hc).mono ?_
  have hl : w.length ≤ 2 := (show w.Nodup from hw).length_le_card.trans (by simpa using hn)
  have p := Dom.list_prod w fun i _ => hp i
  simp only [List.prod_map_mul, cost_const] at p
  dominance! only [salt_pos, salt_lt, hl, p]

lemma slice (hf : B.J c x f s) (w : List ι) :
    B.J c x (fun q => pds w (f q)) (s * (w.map c).prod) :=
  (hf.space w).congr ((hf.uc w.length le_top).mono fun u =>
    u.ev_nat.mono fun _ e => pds_right w e)

lemma germ_sub (hf : UCAt ⊤ (uncurry f) (B.p, x))
    (hg : UCAt ⊤ (uncurry g) (B.p, x)) (w : List ι) :
    B.Germ x (fun q y => pds w (f q) y - pds w (g q) y)
      (fun q => pds w (f q - g q)) := by
  evt [slices hf w.length, slices hg w.length] with u v
  exact (u.and v).mono fun _ a => (pds_sub w a.1 a.2).symm

/-- Shift the differential inside a difference. -/
lemma slice_sub (hf : UCAt ⊤ (uncurry f) (B.p, x)) (hg : UCAt ⊤ (uncurry g) (B.p, x))
    (hd : B.J c x (fun q y => f q y - g q y) s) (w : List ι) :
    B.J c x (fun q y => pds w (f q) y - pds w (g q) y) (s * (w.map c).prod) :=
  identify (slice hd w) (germ_sub hf hg w)

end Ledger

namespace Ledger

variable (B : Ledger n)

/-- Comparison to a tame field; only a positive-derivative bound
is required on the latter. -/
structure Twin (x : ℋ E) (f : ℋ (E → F)) (g : ℋ (X n → E → F)) (s : ℋ ℝ) : Prop where
  tame : K.g.Drift ⊤ f x (fun _ => 1) 1
  diff : B.J B.Cap x (fun q y => g q y - f y) s

namespace Twin
variable {B} {f : ℋ (E → F)} {g : ℋ (X n → E → F)}

lemma mono (h : B.Twin x f g s) (hs : K.g.Dom s t) : B.Twin x f g t :=
  ⟨h.tame, h.diff.mono hs⟩

lemma val_diff (h : B.Twin x f g s) : K.g.Dom (g B.p x - f x) s :=
  h.diff.val

lemma halo (h : B.Twin x f g s) (hs : ¬ K.g.Dom (1 : ℋ ℝ) s) : Fleck (g B.p x) (f x) := by
  unfold Fleck
  dominance only [h.val_diff, hs]

lemma id (h : K.g.Drift ⊤ f x (fun _ => 1) 1) :
    B.Twin x f (fun _ => f) s :=
  ⟨h, zero_step _⟩

lemma pi [Fintype κ] {a : ℋ (E → κ → F)} {b : ℋ (X n → E → κ → F)}
    (h : ∀ i, B.Twin x (fun y => a y i) (fun q y => b q y i) s) :
    B.Twin x a b s :=
  ⟨.pi (fun i => (h i).tame), Sym.pi (fun i => (h i).diff)⟩

lemma clm (h : B.Twin x f g s) (L : F →L[ℝ] G) :
    B.Twin x (fun y => L (f y)) (fun q y => L (g q y)) s :=
  ⟨h.tame.clm L, clm_step h.diff L⟩

variable [Fintype ι]

lemma base (h : B.Twin x f g s) :
    K.g.Drift ⊤ (fun z : X n × E => f z.2) (B.p, x) (B.Cost ι) B.R⁻¹ Mask.simple.left := by
  refine Drift.comp (f := Prod.snd) (g := f) ?_ Shell.fits_snd
  exact h.tame.raise_unit B.spend.unit

lemma uc (h : B.Twin x f g s) :
    UCAt ⊤ (uncurry g) (B.p, x) :=
  (h.diff.uc.add h.base.uc).congr (.all (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

lemma pd (h : B.Twin x f g s) (i : ι) :
    B.Twin x (StableAttractors.pd i f) (fun q => StableAttractors.pd i (g q)) (s * B.R) := by
  constructor
  · simpa using ((h.tame.pd i (l := ⊤) le_top).drift)
  · have d := slice_sub (g := fun _ => f) h.uc h.base.uc h.diff [i]
    simpa [pds_cons] using d

lemma plotted (h : B.Twin x f g s)
    (hv : K.g.Dom (f x) 1) (hs : K.g.Dom s 1) : B.J B.Cap x g 1 :=
  splice (Shell.sym_lift (f := f) (h.tame.sym hv)) h.diff (fun _ => B.spend.unit) hs

lemma drift (h : B.Twin x f g s) (hs : K.g.Dom s t) (hr : K.g.Dom B.R⁻¹ t) :
    K.g.Drift ⊤ (uncurry g) (B.p, x) (B.Cost ι) t Mask.simple.left :=
  ((h.diff.drift.mono hs).add (h.base.mono hr)).congr
    (.all (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

section
variable [Axes F κ] [Fintype κ]

/-- Composition. Test the outer baseline between the two values. -/
lemma join (h : B.Twin x f g s) (hs : K.g.Dom s B.R⁻¹)
    {a : ℋ (F → G)} {b : ℋ (X n → F → G)}
    (ha : ∀ y : ℋ F, Ev (y ∈ segment ℝ (f x) (g B.p x)) →
      K.g.Sym ⊤ a y (fun _ => 1) 1)
    (hb : B.J B.Cap (g B.p x) (fun q y => b q y - a y) s) :
    B.Twin x (fun y => a (f y)) (fun q y => b q (g q y)) s := by
  refine ⟨((ha _ (.all (left_mem_segment ..))).comp h.tame.fits_one).drift, ?_⟩
  have d := h.drift hs Dom.refl
  have e : K.g.Dom B.R⁻¹ 1 := by dominance only [B.spend.unit]
  have fit : K.g.Fits ⊤ (uncurry g) (B.p, x) (B.Cost ι) B.Cap Mask.simple.left := by
    refine d.fits fun _ => ?_
    change K.g.Dom (B.R * B.R⁻¹) 1
    dominance only [B.spend.unit]
  have e₁ := Sym.fiber hb fit
  have e₂ := h.diff.comp_sub_one (d.mono e) (h.base.mono e) fun _ hy => (ha _ hy).drift
  exact (e₁.add e₂).congr (.all (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

end

lemma pull [Axes G κ] [Fintype κ]
    (a : ℋ (G → E)) {y : ℋ G}
    (h : B.Twin (a y) f g s)
    (ha : K.g.Drift ⊤ a y (fun _ => 1) 1) :
    B.Twin y (fun z => f (a z)) (fun q z => g q (a z)) s := by
  refine ⟨h.tame.comp ha.fits_one, Shell.sym_param _ h.diff ?_⟩
  have he := ha.raise_unit B.spend.unit
  exact Fits.of_inv (fun i => he.coord i)
end Twin
end Ledger

/-! ## A chain of three fields -/

/-- Besides the single cost R, an additional cap and two comparison
scales. The first difference uses R; the second gets the large cap. -/
structure Mesh (B : Ledger n) (ι : Type) where
  cap : ℋ (ι → ℝ)
  a : ℋ ℝ
  b : ℋ ℝ
  ge (i) : K.g.Dom B.R (cap i)
  small : K.g.Dom a 1
  tiny : K.g.Dom b 1

namespace Mesh
variable {B : Ledger n}

/-- Triple of fields: baseline, intermediate, actual. -/
abbrev Fields (n : ℕ) (E F : Type) := Fin 3 → X n → E → F

structure Net (M : Mesh B ι) (x : ℋ E) (f : ℋ (Fields n E F)) (s : ℋ ℝ) : Prop where
  base : B.J 1 x (f 0) s
  step : B.J B.Cap x (f 1 - f 0) (M.a * s)
  tail : B.J M.cap x (f 2 - f 1) (M.b * s)

namespace Net

variable {M : Mesh B ι} {f g : ℋ (Fields n E F)}

lemma mono (hf : M.Net x f s) (hs : K.g.Dom s t) : M.Net x f t :=
  ⟨hf.base.mono hs, hf.step.mono (hs.mul_left _), hf.tail.mono (hs.mul_left _)⟩

lemma mid (hf : M.Net x f s) : B.J B.Cap x (f 1) s :=
  Ledger.splice hf.base hf.step (fun _ => B.spend.unit)
    (by dominance only [M.small])

lemma high (hf : M.Net x f s) : B.J M.cap x (f 2) s :=
  Ledger.splice hf.mid hf.tail M.ge (by dominance only [M.tiny])

lemma origin (hf : M.Net x f s) : B.J B.Cap x (f 0) s :=
  Ledger.boost hf.base (fun _ => B.spend.unit)

lemma any (hf : M.Net x f s) (i : Fin 3) : B.J M.cap x (f i) s := by
  fin_cases i
  · exact Ledger.boost hf.origin M.ge
  · exact Ledger.boost hf.mid M.ge
  · exact hf.high

lemma congr (hf : M.Net x f s) (he : ∀ i, B.Germ x (g i) (f i)) :
    M.Net x g s :=
  ⟨hf.base.congr (he _),
   hf.step.congr (((he 1).and (he 0)).mono fun h => h.1.sub h.2),
   hf.tail.congr (((he 2).and (he 1)).mono fun h => h.1.sub h.2)⟩

lemma clm (hf : M.Net x f s) (L : F →L[ℝ] G) :
    M.Net x (fun i q y => L (f i q y)) s :=
  ⟨hf.base.clm L, Ledger.clm_step hf.step L, Ledger.clm_step hf.tail L⟩

lemma prod {g : ℋ (Fields n E G)} (hf : M.Net x f s) (hg : M.Net x g s) :
    M.Net x (fun i q y => (f i q y, g i q y)) s :=
  ⟨hf.base.prodMk hg.base, hf.step.prodMk hg.step, hf.tail.prodMk hg.tail⟩

lemma add (hf : M.Net x f s) (hg : M.Net x g s) :
    M.Net x (fun i q y => f i q y + g i q y) s :=
  (hf.prod hg).clm (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)

lemma bilinear {g : ℋ (Fields n E G)}
    (hf : M.Net x f s) (hg : M.Net x g t)
    (L : F →L[ℝ] G →L[ℝ] U) :
    M.Net x (fun i q y => L (f i q y) (g i q y)) (s * t) := by
  let H : ℋ (Fields n E U) := fun i q y => L (f i q y) (g i q y)
  have one {c : ℋ (ι → ℝ)} {r : ℋ ℝ} {i j : Fin 3}
      (fi : B.J c x (f i) s) (gj : B.J c x (g j) t)
      (df : B.J c x (f j - f i) (r * s)) (dg : B.J c x (g j - g i) (r * t)) :
      B.J c x (H j - H i) (r * (s * t)) := by
    refine (((df.bilinear gj L).mono (t := r * (s * t)) (by dominance only)).add
      ((fi.bilinear dg L).mono (by dominance only))).congr ?_
    exact .all (Eventually.of_forall fun _ => by simp [uncurry, H])
  exact ⟨hf.base.bilinear hg.base L,
    one hf.origin hg.mid hf.step hg.step,
    one (hf.any _) hg.high hf.tail hg.tail⟩

lemma shift (hf : M.Net x f s) (w : List ι) {N : Mesh B ι}
    (hc : ∀ i, K.g.Dom (M.cap i) (N.cap i))
    (ha : K.g.Dom (M.a * B.R ^ w.length) N.a)
    (hb : K.g.Dom (M.b * (w.map M.cap).prod) N.b) :
    N.Net x (fun i q => pds w (f i q)) s := by
  constructor
  · simpa [show (1 : ι → ℝ) = fun _ => 1 from rfl, cost_const] using! Ledger.slice hf.base w
  · refine (Ledger.slice_sub hf.mid.uc hf.origin.uc hf.step w).mono ?_
    simp only [cost_const]
    dominance! only [ha]
  · exact Ledger.boost (Ledger.slice_sub hf.high.uc hf.mid.uc hf.tail w)
      hc (by dominance only [hb])

lemma pre [Fintype ι] [Axes G κ] [Fintype κ]
    (a : ℋ (G → E)) {y : ℋ G}
    (h : M.Net (a y) f s) {N : Mesh B κ}
    (u : K.g.Fits ⊤ a y 1 1)
    (r : K.g.Fits ⊤ a y B.Cap B.Cap)
    (c : K.g.Fits ⊤ a y N.cap M.cap)
    (ha : K.g.Dom M.a N.a) (hb : K.g.Dom M.b N.b) :
    N.Net y (fun i q z => f i q (a z)) s :=
  ⟨Shell.sym_param a h.base u,
   (Shell.sym_param a h.step r).mono (ha.mul_right _),
   (Shell.sym_param a h.tail c).mono (hb.mul_right _)⟩

lemma enter [Fintype ι] {a : ℋ (E → F)} (h : K.g.Sym ⊤ a x 1 s) :
    M.Net x (fun _ _ => a) s :=
  ⟨Shell.sym_lift h, Ledger.zero_step _, Ledger.zero_step _⟩

lemma zero : M.Net x (fun _ _ _ => (0 : F)) s :=
  ⟨Sym.zero, Ledger.zero_step _, Ledger.zero_step _⟩

end Net

/-- A regular estimate: the last step costs nothing. -/
def regular (B : Ledger n) (ι : Type) : Mesh B ι where
  cap := B.Cap
  a := pinch 0.6
  b := 0
  ge _ := Dom.refl
  small := by dominance only [salt_pos, salt_lt]
  tiny := by dominance only

/-- A triple with the two final entries identical. -/
def two {X : Type} (a b : X) (i : Fin 3) := if i = 0 then a else b

lemma regular_twin [Fintype ι] {f : ℋ (E → F)} {g : ℋ (X n → E → F)}
    (h : B.Twin x f g s) (hs : K.g.Dom s (pinch 0.6))
    (hx : K.g.Dom (f x) 1) :
    (regular B ι).Net x (two (fun _ => f) g) 1 := by
  refine ⟨Shell.sym_lift (h.tame.sym hx), h.diff.mono ?_,
    Ledger.zero_step _⟩
  simpa [regular]

end Mesh

/-! ## Estimates with free derivatives -/

namespace Ledger

/-- Off-parameter derivatives up through order k are free: one can
first take those derivatives without changing the symbol estimate.
This gives both cheap low jets and high bounds gaining one factor
on nonempty words (`lowBound`, `highBound`). -/
def Lace (B : Ledger n) (k : ℕ) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (f : ℋ (X n → E → F)) (s : ℋ ℝ) :=
  ∀ w : List ι, w.length ≤ k → B.J c x (fun q => pds w (f q)) s

namespace Lace

variable {B : Ledger n} {k l : ℕ} {c d : ℋ (ι → ℝ)} {f g : ℋ (X n → E → F)}

lemma root (h : B.Lace k x c f s) : B.J c x f s := h [] (Nat.zero_le _)

lemma shift (h : B.Lace k x c f s) (w : List ι) (hw : l + w.length ≤ k) :
    B.Lace l x c (fun q => pds w (f q)) s :=
  fun u hu => by
    simpa only [pds_append] using h (u ++ w) (by simpa using (Nat.add_le_add_right hu _).trans hw)

lemma joint (h : B.Lace k x c f s) (w : List ι) (hw : w.length ≤ k) :
    K.g.Sym ⊤ (pds (w.map Sum.inr) (uncurry f)) (B.p, x) (Sum.elim B.pc c) s Mask.simple.left :=
  (h w hw).congr
    ((h.root.uc w.length le_top).mono fun u => u.ev_nat.mono fun _ e => (pds_right w e).symm)

lemma low (h : B.Lace k x c f s) :
    K.g.Sym k (uncurry f) (B.p, x) (Sum.elim B.pc (fun _ => 1)) s Mask.simple.left :=
  sym_low_unit (d := c) h

lemma lowBound (h : B.Lace k x c f s) {L : Meter n}
    (hp : ∀ i, K.g.Dom (B.pc i) (L.pc i))
    (hd : ∀ i, K.g.Dom (1 : ℋ ℝ) (d i)) (hk : L.k ≤ k)
    (hr : Ev (L.R = 1)) (hs : K.g.Dom s t := by exact .refl) :
    L.Bound K B.p f x d t := by
  refine (fun hf => ⟨hf, hf.drift.mono (by dominance only [hr])⟩)
    (((h.low.lower hk).mono hs).cost ?_)
  rintro (i | i)
  · exact hp i
  · exact hd i

lemma highBound (h : B.Lace k x c f s) {L : Meter n}
    (hp : ∀ i, K.g.Dom (L.R * B.pc i) (L.pc i))
    (hc : ∀ i, K.g.Dom (c i) (d i)) (hk : 1 ≤ k)
    (hd : ∀ i, K.g.Dom L.R (d i)) (hr : K.g.Dom (1 : ℋ ℝ) L.R)
    (hs : K.g.Dom s t := by exact .refl) :
    L.Bound K B.p f x d t := by
  have cost (i : Fin n ⊕ ι) : K.g.Dom (Sum.elim B.pc c i) (Sum.elim L.pc d i) := by
    rcases i with i | i
    · simp only [Sum.elim_inl]
      dominance only [hp i, hr]
    · exact hc i
  refine ⟨((h.root.lower le_top).mono hs).cost cost,
    .of_pd_after (h.root.uc.lower le_top) (l := ⊤) le_top ?_⟩
  -- Last letter pays R: parameter (by reserve price)
  -- or other direction (by free derivative).
  rintro _ (i | i) hi
  · refine ((h.root.pd_mask (.inl i) le_top (fun _ e => e)).cost cost).mono ?_
    simp only [Sum.elim_inl]
    dominance only [hp i, hs, hr]
  · refine (((h.joint [i] hk).mask (Mask.after_le _ hi)).cost cost).mono ?_
    simp only [Sum.elim_inr]
    dominance only [hd i, hs, hr]

lemma congr (hf : B.Lace k x c f s) (he : B.Germ x g f) :
    B.Lace k x c g s := by
  intro w hw
  refine (hf w hw).congr ?_
  evt [he] with he
  filter_upwards [he.eventuallyEq_nhds] with z hz
  apply pds_congr
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

end Lace

/-- What we retain after using the split. Both a lace on the actual field
and a (small) lace on the difference. -/
structure Stitch (B : Ledger n) (k : ℕ) (x : ℋ E)
    (c : ℋ (ι → ℝ)) (f g : ℋ (X n → E → F)) (s : ℋ ℝ) : Prop where
  lace : B.Lace k x c g s
  diff : B.Lace k x c (g - f) (mist * s)

namespace Stitch
variable {B : Ledger n} {k : ℕ} {c : ℋ (ι → ℝ)} {f g : ℋ (X n → E → F)}

lemma low [Fintype ι] (h : B.Stitch k x c f g s) :
    K.g.Sym k (fun y => g B.p y - f B.p y) x (fun _ => 1) (mist * s) :=
  Shell.sym_freeze h.diff.low

lemma real_low [Fintype ι] {l : ℕ} (h : B.Stitch k x c f g s) (hl : l ≤ k) :
    ordinary.Sym l (fun y => g B.p y - f B.p y) x (fun _ => 1) s :=
  (mist_real h.low).lower (by exact_mod_cast hl)

lemma restore [Fintype ι] {l : ℕ} (h : B.Stitch k x c f g s) (hl : l ≤ k)
    (hf : ordinary.Sym l (f B.p) x (fun _ => 1) s) :
    ordinary.Sym l (g B.p) x (fun _ => 1) s :=
  ((h.real_low hl).add hf).congr (.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

lemma congr (h : B.Stitch k x c f g s) {f' g' : ℋ (X n → E → F)}
    (hf : B.Germ x f' f) (hg : B.Germ x g' g) :
    B.Stitch k x c f' g' s :=
  ⟨h.lace.congr hg, h.diff.congr ((hg.and hf).mono fun h => h.1.sub h.2)⟩

end Stitch
end Ledger

namespace Mesh
variable {B : Ledger n}

/-- Amount of reserve for releasing free derivatives. -/
structure Reserve (M : Mesh B ι) (k : ℕ) : Prop where
  step (w : List ι) (hw : w.length ≤ k) : K.g.Dom (M.a * B.R ^ w.length) mist
  tail (w : List ι) (hw : w.length ≤ k) : K.g.Dom (M.b * (w.map M.cap).prod) mist

lemma Net.finish {M : Mesh B ι} {k : ℕ} {f : ℋ (Fields n E F)}
    (hf : M.Net x f s) (h : M.Reserve k) :
    B.Stitch k x M.cap (f 0) (f 2) s := by
  have hm : K.g.Dom mist 1 := by dominance only [mist_small]
  let N := { M with a := mist, b := mist, small := hm, tiny := hm }
  have shift (w : List ι) (hw : w.length ≤ k) :
      N.Net x (fun i q => pds w (f i q)) s :=
    hf.shift w (fun _ => .refl) (h.step w hw) (h.tail w hw)
  refine ⟨fun w hw => (shift w hw).high, fun w hw => ?_⟩
  have hs := shift w hw
  refine Ledger.identify ?_
    ((Ledger.germ_sub hf.high.uc hf.origin.uc w).mono fun e => e.symm)
  exact (hs.tail.add (Ledger.boost hs.step M.ge)).congr
    (.all (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))

lemma Net.halo {M : Mesh B ι} {k : ℕ} {f : ℋ (Fields n E F)}
    (hf : M.Net x f 1) (h : M.Reserve k) (i : Fin 3) : Fleck (f i B.p x) (f 0 B.p x) := by
  fin_cases i
  · exact .refl _
  · exact fleck_mist (hf.step.val.trans (by simpa using h.step [] (by simp)))
  · exact fleck_mist (by simpa using! (hf.finish h).diff.root.val)

lemma regular_reserve (B : Ledger n) (ι : Type) : (regular B ι).Reserve 300 := by
  constructor
  · intro w hw
    exact B.spend.get w.length (by omega) (a := 0.001) (b := 0.6) (by norm_num)
  · intro w hw
    simp only [regular]
    dominance only
end Mesh

/-! ## Passing free derivatives across charts -/

namespace Mesh

/-- Event with a preferred coordinate system ("comoving"). The mesh
bounds themselves describe derivatives in comoving coordinates.
We also free some derivatives in the underlying ("aligned") coordinates.
-/
structure Spot (B : Ledger n) (E : Type) (ι : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : Mesh B ι
  x : ℋ E
  move : ℋ (E → E)
  back : ℋ (E → E)
  flip : Flip B.p x (fun _ => move) (fun _ => back)

namespace Spot

variable {B : Ledger n} (S : Spot B E ι)

/-- Aligned point. -/
abbrev y : ℋ E := S.move S.x

def Crew (k : ℕ) (f : ℋ (Fields n E F)) (s : ℋ ℝ) :=
  ∀ w : List ι, w.length ≤ k →
    S.M.Net S.x (fun i q z => pds w (f i q) (S.move z)) s

namespace Crew

variable {S} {k l : ℕ} {f g : ℋ (Fields n E F)}

lemma net (hf : S.Crew k f s) :
    S.M.Net S.x (fun i q z => f i q (S.move z)) s :=
  hf [] (Nat.zero_le _)

lemma uc (hf : S.Crew k f s) (i : Fin 3) : UCAt ⊤ (uncurry (f i)) (B.p, S.y) :=
  S.flip.undo (hf.net.any i).uc

lemma mono (hf : S.Crew k f s) (hs : K.g.Dom s t) : S.Crew k f t :=
  fun w hw => (hf w hw).mono hs

lemma lower (hf : S.Crew k f s) (hl : l ≤ k) : S.Crew l f s :=
  fun w hw => hf w (hw.trans hl)

lemma congr (hf : S.Crew k f s)
    (he : ∀ i, B.Germ S.y (g i) (f i)) : S.Crew k g s := by
  intro w hw
  refine (hf w hw).congr (fun i => ?_)
  evt [S.flip.limit, he i] with l e
  filter_upwards [l.eventually e.eventuallyEq_nhds] with z hz
  exact pds_congr _ ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz)

lemma deriv (hf : S.Crew k f s) (j : ι) (hl : l + 1 ≤ k) :
    S.Crew l (fun i q => pd j (f i q)) s :=
  fun w hw => by
    simpa only [pds_append] using! hf (w ++ [j]) (by simp; omega)

lemma succ (h : S.M.Net S.x (fun i q z => f i q (S.move z)) s)
    (hd : ∀ j, S.Crew k (fun i q => pd j (f i q)) s) :
    S.Crew (k + 1) f s := by
  intro w hw
  cases w using List.reverseRecOn with
  | nil => exact h
  | append_singleton w j =>
    simp only [pds_append]
    exact hd j w (by simpa using hw)

lemma add (hf : S.Crew k f s) (hg : S.Crew k g s) :
    S.Crew k (fun i q y => f i q y + g i q y) s := by
  intro w hw
  refine ((hf w hw).add (hg w hw)).congr (fun i => ?_)
  evt [slices (hf.uc i) w.length, slices (hg.uc i) w.length, S.flip.limit] with u v l
  exact (l.eventually (u.and v)).mono fun _ a => pds_add _ a.1 a.2

lemma clm (hf : S.Crew k f s) (L : F →L[ℝ] G) :
    S.Crew k (fun i q y => L (f i q y)) s := by
  intro w hw
  refine ((hf w hw).clm L).congr (fun i => ?_)
  evt [slices (hf.uc i) w.length, S.flip.limit] with u l
  exact (l.eventually u).mono fun _ a => pds_clm L _ a

lemma zero : S.Crew k (fun _ _ _ => (0 : F)) s := by
  intro w hw
  simpa only [pds_zero] using Net.zero

lemma sum (t : Finset κ) {f : ℋ (κ → Fields n E F)}
    (h : ∀ j ∈ t, S.Crew k (f j) s) :
    S.Crew k (fun i q y => ∑ j ∈ t, f j i q y) s := by
  simpa only [Finset.sum_fn] using
    seq_sum_induction (f := f) (fun g => S.Crew k g s) add zero h

lemma bilinear {g : ℋ (Fields n E G)}
    (hf : S.Crew k f s) (hg : S.Crew k g t)
    (L : F →L[ℝ] G →L[ℝ] U) :
    S.Crew k (fun i q y => L (f i q y) (g i q y)) (s * t) := by
  induction k generalizing f g with
  | zero =>
    rintro (_ | _) hw
    · exact hf.net.bilinear hg.net L
    · simp at hw
  | succ k ih =>
    refine succ (hf.net.bilinear hg.net L) (fun j => ?_)
    refine ((ih (hf.deriv j le_rfl) (hg.lower (by omega))).add
      (ih (hf.lower (by omega)) (hg.deriv j le_rfl))).congr (fun i => ?_)
    evt [slices (hf.uc i) 1, slices (hg.uc i) 1] with u v
    exact (u.and v).mono fun _ a => pd_bilinear L _ a.1.diff1 a.2.diff1

/-- Free derivatives in master. -/
lemma master [Fintype ι] [Axes G κ]
    {a : ℋ (Fields n E G)} {b : ℋ (Fields n G E)}
    {f : ℋ (Fields n G F)}
    (h : ∀ i, Flip B.p S.y (a i) (b i))
    (hf : S.Crew k (fun i q y => f i q (a i q y)) s)
    (hb : ∀ j, S.Crew k (fun i q y => pd j (b i q) (a i q y)) 1)
    (w : List κ) (hw : l + w.length ≤ k) :
    S.Crew l (fun i q y => pds w (f i q) (a i q y)) s := by
  induction w generalizing l with
  | nil => exact hf.lower (by simpa using hw)
  | cons j w ih =>
    have hd := ih (l := l + 1) (by simp at hw; omega)
    let term : ℋ (ι → Fields n E F) := fun m i q y =>
      Axes.coord m (pd j (b i q) (a i q y)) • pd m (pds w (f i q) ∘ a i q) y
    refine (sum Finset.univ (f := term) ?_).congr (fun i => (h i).formula (hd.uc i) j)
    intro m _
    exact ((((hb j).clm (Axes.coord m)).lower (by omega)).bilinear
      (hd.deriv m le_rfl) (ContinuousLinearMap.lsmul ℝ ℝ)).mono
      (by dominance only)
end Crew
end Spot
end Mesh

/-! ## Making a lace by interpolation in the warm region -/

namespace Ledger

variable {k : ℕ} {f : ℋ (X n → E → F)} {pc : ℋ (X n)}

/-- Pure words: interpolate. Others: trade on a parameter. -/
lemma lace_of_reserve [Fintype ι] (B : Ledger n)
    (hm : ∃ a : ℝ, K.g.Dom B.R (K.val ^ a))
    (hi : K.g.Sym ⊤ (uncurry f) (B.p, x) (Sum.elim pc B.Cap) s Mask.simple.left)
    (hp : ∀ i, K.g.Dom (B.R ^ k * pc i) (B.pc i))
    (h : ∀ y : ℋ E, K.g.Dom (y - x) B.R⁻¹ →
      K.g.Sym ⊤ (f B.p) y B.Cap s ∧ K.g.Sym k (f B.p) y (fun _ => 1) s) :
    B.Lace k x B.Cap f s := by
  intro w hw
  let L := { B with pc := pc }
  have hd := slice (B := L) (x := x) (c := B.Cap) (f := f) hi w
  refine hd.trade_left (fun i => ?_) (fun i => ?_) ?_
  · dominance! only [hp i, B.spend.unit]
  · simp only [cost_const]
    dominance! only [hp i, hw, B.spend.unit]
  · exact K.reserve (B.spend.pos.mono fun e => e.ne') hm h w (by exact_mod_cast hw)
end Ledger

/-! ## Plot prices -/

/-- The reserve price is just below this ledger's price; the trajectory
fee is above it. Both transitions have plenty of slack to pay powers of R. -/
def toll [Ladder] (h : D.Valid) (r : ℋ ℝ) : Ledger n where
  p := D.p
  R := D.R
  pc := pinch 0.005 • D.pc r
  spend := spend h

def Pays (D : Reed n) (r t : ℋ ℝ) :=
  ∀ i : Fin n, K.g.Dom (D.pc r i) (D.pc t i)

variable {r : ℋ ℝ} {A : ℋ Rail}

namespace Pays

lemma refl : Pays D r r := fun _ => Dom.refl
lemma trans (p : Pays D r t) (q : Pays D t u) : Pays D r u :=
  fun i => (p i).trans (q i)
lemma near (h : D.Valid) (e : Fleck r t) : Pays D r t :=
  fun i => (h.step i).near (by dominance only [e.not_lo])
lemma past (h : D.Valid) (e : Ev (r ≤ t)) : Pays D r t :=
  fun i => (h.step i).past e
lemma uniform (h : D.Uniform) : Pays D r t := by
  intro i
  apply Dom.of_le
  evt [h] with he
  rw [he r, he t]; price

variable [Ladder] {dv : D.Valid}

lemma deposit (h : Pays D r t) (i : Fin n) :
    K.g.Dom (pinch 0.01 * D.pc r i) ((toll dv t).pc i) := by
  simp only [toll, Pi.smul_apply, smul_eq_mul]
  dominance only [h i, salt_pos, salt_lt]

lemma collect (h : Pays D r t) (i : Fin n) :
    K.g.Dom (D.R * (toll dv r).pc i) (D.fee t i) := by
  have e : K.g.Dom (pinch 0.005 * D.R) (pinch 0.001) := by
    simpa using (spend dv).get 1 (by omega) (a := 0.001) (b := 0.005) (by norm_num)
  simp only [Reed.fee, toll, Pi.smul_apply, smul_eq_mul, mist]
  dominance only [h i, e]

lemma extra (h : Pays D r t) (k : ℕ) (hk : k ≤ 500) (i : Fin n) :
    K.g.Dom (D.R ^ k * D.reserve.pc r i) ((toll dv t).pc i) := by
  simp only [toll, Reed.reserve, Pi.smul_apply, smul_eq_mul]
  dominance only [h i, (spend dv).get k (by omega) (a := 0.005) (b := 0.01) (by norm_num)]
end Pays

namespace Ledger.Lace
variable [Ladder] {dv : D.Valid} {c d : ℋ (ι → ℝ)} {f : ℋ (X n → E → F)} {k : ℕ}

lemma high_out (h : (toll dv r).Lace k x c f s)
    (p : Pays D r (t + A.c.center))
    (hc : ∀ i, K.g.Dom (c i) (d i)) (hd : ∀ i, K.g.Dom D.R (d i))
    (hk : 1 ≤ k) (hs : K.g.Dom s u := by exact .refl) :
    (D.high A t).Bound K D.p f x d u :=
  h.highBound p.collect hc hk hd (Flying.spend dv).unit hs

lemma low_out (h : (toll dv r).Lace k x c f s)
    (p : Pays D r (t + A.c.center))
    (hd : ∀ i, K.g.Dom (1 : ℋ ℝ) (d i))
    (hk : 200 ≤ k) (hs : K.g.Dom s u := by exact .refl) :
    (D.low A t).Bound K D.p f x d u := by
  refine h.lowBound (L := D.low A t) ?_ hd (show 200 ≤ (k : ℕ∞) by exact_mod_cast hk) (.all rfl) hs
  intro i
  change K.g.Dom _ (D.fee (t + A.c.center) i)
  dominance only [p.collect (dv := dv) i, (Flying.spend dv).unit]

lemma coat {y c d : ℋ (X 4)} {f : ℋ (X n → X 4 → F)}
    (h : (toll dv r).Lace k y c f s)
    (p : Pays D r (t + A.c.center))
    (hc : ∀ i, K.g.Dom (c i) (d i)) (hd : ∀ i, K.g.Dom D.R (d i))
    (hk : 13 ≤ k) (hs : K.g.Dom s u := by exact .refl) :
    D.Coated A t y d f u :=
  fun w hw => (h.shift (l := 1) w (by omega)).high_out p hc hd le_rfl hs

end Ledger.Lace

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying
