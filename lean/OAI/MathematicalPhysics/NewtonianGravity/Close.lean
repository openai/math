module

public import OAI.MathematicalPhysics.NewtonianGravity.UJetTac.UJet

import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UMonad

public section

/-!
## Pairs in ultrapowers

Projection formulas. Optional simp attribute via `open scoped UProd`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Ul
variable [World] {E F : Type*}

theorem upair_eq {x y : Ul (E × F)} : x = y ↔ (x.fst = y.fst ∧ x.snd = y.snd) := by
  transfer
  exact Prod.ext_iff

lemma upair_ext {x y : Ul (E × F)} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  upair_eq.mpr ⟨h, k⟩

lemma ufst_std (x : E × F) :
    (std x).fst = std x.fst := by transfer; rfl

lemma ufst_zero [Zero E] [Zero F] :
    (0 : Ul (E × F)).fst = 0 := by transfer; rfl

lemma ufst_neg [Neg E] [Neg F] (x : Ul (E × F)) :
    (-x).fst = -x.fst := by transfer; rfl

lemma ufst_add [Add E] [Add F] (x y : Ul (E × F)) :
    (x + y).fst = x.fst + y.fst := by transfer; rfl

lemma ufst_sub [Sub E] [Sub F] (x y : Ul (E × F)) :
    (x - y).fst = x.fst - y.fst := by transfer; rfl

lemma ufst_smul [SMul ℝ E] [SMul ℝ F] (a : Ul ℝ) (x : Ul (E × F)) :
    (a • x).fst = a • x.fst := by transfer; rfl

lemma usnd_std (x : E × F) :
    (std x).snd = std x.snd := by transfer; rfl

lemma usnd_zero [Zero E] [Zero F] :
    (0 : Ul (E × F)).snd = 0 := by transfer; rfl

lemma usnd_neg [Neg E] [Neg F] (x : Ul (E × F)) :
    (-x).snd = -x.snd := by transfer; rfl

lemma usnd_add [Add E] [Add F] (x y : Ul (E × F)) :
    (x + y).snd = x.snd + y.snd := by transfer; rfl

lemma usnd_sub [Sub E] [Sub F] (x y : Ul (E × F)) :
    (x - y).snd = x.snd - y.snd := by transfer; rfl

lemma usnd_smul [SMul ℝ E] [SMul ℝ F] (a : Ul ℝ) (x : Ul (E × F)) :
    (a • x).snd = a • x.snd := by transfer; rfl

lemma upair_zero [Zero E] [Zero F] : (pair 0 0 : Ul (E × F)) = 0 := by
  transfer
  rfl

lemma upair_add [Add E] [Add F] (x y : Ul E) (a b : Ul F) :
    pair (x + y) (a + b) = pair x a + pair y b := by
  transfer
  rfl

lemma upair_sub [Sub E] [Sub F] (x y : Ul E) (a b : Ul F) :
    pair (x - y) (a - b) = pair x a - pair y b := by
  transfer
  rfl

namespace UProd
attribute [scoped simp] ufst_std ufst_zero ufst_neg ufst_add ufst_sub ufst_smul
  usnd_std usnd_zero usnd_neg usnd_add usnd_sub usnd_smul upair_zero
end UProd

/-! ### Bounds in coordinates (including for the pgrade tactic) -/

-- Specialized rule so pgrade doesn't need a fully generic SMul rewrite.
lemma usmul (x y : Ul ℝ) : x • y = x * y := smul_eq_mul ..

open scoped Gauge

variable {g : Gauge (Ul ℝ)} {y : Ul ℝ}

theorem un_le {x : Ul ℝ} : un x ≼⟦g⟧ y ↔ x ≼⟦g⟧ y := by
  rw [Gauge.LE, un_real, abs_abs]; rfl

theorem un_lt {x : Ul ℝ} : un x ≺⟦g⟧ y ↔ x ≺⟦g⟧ y := by
  rw [Gauge.LT, Gauge.LE, un_real, abs_abs]; rfl

variable [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable {x : Ul (E × F)}

theorem split_le : un x ≼⟦g⟧ y ↔ (un x.fst ≼⟦g⟧ y ∧ un x.snd ≼⟦g⟧ y) := by
  rw [un_prod]
  constructor
  · intro h; constructor <;> trop [h]
  · rintro ⟨h, k⟩; trop [h, k]

theorem split_lt : un x ≺⟦g⟧ y ↔ (un x.fst ≺⟦g⟧ y ∧ un x.snd ≺⟦g⟧ y) := by
  rw [un_prod]
  constructor
  · intro h; constructor <;> trop [h]
  · rintro ⟨h, k⟩; trop [h, k]

end OAI.MathematicalPhysics.NewtonianGravity.Two.F

/-! ## Closeness -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul
open scoped Gauge

namespace Two.F.Close
/-- Close in the gauge. -/
scoped notation:50 x " ≈⟦" g "⟧ " y:50 => Gauge.LT g (un (x - y)) 1
end Two.F.Close

open scoped Two.F.Close

variable [World] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {g : Gauge (Ul ℝ)} {x y z a : Ul E} {r : Ul ℝ}

namespace Gauge

lemma LT.nrefl : x ≈⟦g⟧ x := by rw [sub_self]; trop

lemma LT.nsymm (h : un (x - y) ≺⟦g⟧ r) : un (y - x) ≺⟦g⟧ r := by
  rw [← neg_sub]
  trop [h]

lemma LT.ntrans (h : un (x - y) ≺⟦g⟧ r) (h' : un (y - z) ≺⟦g⟧ r) :
    un (x - z) ≺⟦g⟧ r := by
  rw [← sub_add_sub_cancel x y]
  trop [h, h']

lemma LT.nbound (h : un (x - y) ≺⟦g⟧ r) (hy : un y ≼⟦g⟧ r) : un x ≼⟦g⟧ r := by
  trop [h, hy]

lemma LE.nrefl : un (x - x) ≼⟦g⟧ r := by rw [sub_self]; trop

lemma LE.nsymm (h : un (x - y) ≼⟦g⟧ r) : un (y - x) ≼⟦g⟧ r := by
  rw [← neg_sub]
  trop [h]

lemma LE.ntrans (h : un (x - y) ≼⟦g⟧ r) (h' : un (y - z) ≼⟦g⟧ r) :
    un (x - z) ≼⟦g⟧ r := by
  rw [← sub_add_sub_cancel x y]
  trop [h, h']

lemma LE.nbound (h : un (x - y) ≼⟦g⟧ r) (hy : un y ≼⟦g⟧ r) : un x ≼⟦g⟧ r := by
  trop [h, hy]

/-! ### Products and scalars -/

variable {p q : Ul (E × F)}

open Two.F

namespace LT

lemma vfst (h : un p ≺⟦g⟧ r) : un p.fst ≺⟦g⟧ r := (split_lt.mp h).1

lemma vsnd (h : un p ≺⟦g⟧ r) : un p.snd ≺⟦g⟧ r := (split_lt.mp h).2

lemma vpair {u : Ul F} (h : un x ≺⟦g⟧ r) (h' : un u ≺⟦g⟧ r) :
    un (pair x u) ≺⟦g⟧ r := by
  rw [split_lt, fst_pair, snd_pair]; exact ⟨h, h'⟩

lemma nfst (h : un (p - q) ≺⟦g⟧ r) : un (p.fst - q.fst) ≺⟦g⟧ r :=
  ufst_sub p q ▸ h.vfst

lemma nsnd (h : un (p - q) ≺⟦g⟧ r) : un (p.snd - q.snd) ≺⟦g⟧ r :=
  usnd_sub p q ▸ h.vsnd

lemma npair {u v : Ul F} (h : un (x - y) ≺⟦g⟧ r) (h' : un (u - v) ≺⟦g⟧ r) :
    un (pair x u - pair y v) ≺⟦g⟧ r :=
  upair_sub x y u v ▸ h.vpair h'

lemma nreal {t : Ul ℝ} (h : un t ≺⟦g⟧ r) : t ≺⟦g⟧ r := un_lt.mp h

lemma vnorm {t : Ul ℝ} (h : t ≺⟦g⟧ r) : un t ≺⟦g⟧ r := un_lt.mpr h

end LT

namespace LE

lemma vfst (h : un p ≼⟦g⟧ r) : un p.fst ≼⟦g⟧ r := (split_le.mp h).1

lemma vsnd (h : un p ≼⟦g⟧ r) : un p.snd ≼⟦g⟧ r := (split_le.mp h).2

lemma vpair {u : Ul F} (h : un x ≼⟦g⟧ r) (h' : un u ≼⟦g⟧ r) :
    un (pair x u) ≼⟦g⟧ r := by
  rw [split_le, fst_pair, snd_pair]; exact ⟨h, h'⟩

lemma nfst (h : un (p - q) ≼⟦g⟧ r) : un (p.fst - q.fst) ≼⟦g⟧ r :=
  ufst_sub p q ▸ h.vfst

lemma nsnd (h : un (p - q) ≼⟦g⟧ r) : un (p.snd - q.snd) ≼⟦g⟧ r :=
  usnd_sub p q ▸ h.vsnd

lemma npair {u v : Ul F} (h : un (x - y) ≼⟦g⟧ r) (h' : un (u - v) ≼⟦g⟧ r) :
    un (pair x u - pair y v) ≼⟦g⟧ r :=
  upair_sub x y u v ▸ h.vpair h'

lemma nreal {t : Ul ℝ} (h : un t ≼⟦g⟧ r) : t ≼⟦g⟧ r := un_le.mp h

lemma vnorm {t : Ul ℝ} (h : t ≼⟦g⟧ r) : un t ≼⟦g⟧ r := un_le.mpr h

end LE

end Gauge

/-! ### Good maps and their variations -/

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {f : Ul E → Ul F}

lemma Gauge.LT.nmap (h : y ≈⟦g⟧ x) (hf : Good g ⊤ f x 1) : f y ≈⟦g⟧ f x :=
  hf.close le_top one_ne_zero h

lemma Gauge.LE.nmap (h : un (y - x) ≼⟦g⟧ r) (hf : Good g ⊤ f x 1)
    (hr : r ≺⟦g⟧ 1) : un (f y - f x) ≼⟦g⟧ r := by
  trop [h, hf.lip le_top (h.trans_lt hr)]

namespace Good

variable {b : Ul E}

lemma vcont (hf : Good g ⊤ f x 1) (h : y ≈⟦g⟧ x) : f y ≈⟦g⟧ f x :=
  h.nmap hf

lemma vgood (hf : Good g ⊤ f x 1) (ha : un a ≼⟦g⟧ 1) :
    Good g ⊤ (fun y => ud f y a) x 1 :=
  ((hf.fderiv le_top).uclm (Good.const a)).mono (by trop [ha])

lemma vbound (hf : Good g ⊤ f x 1) (ha : un a ≼⟦g⟧ 1) :
    un (ud f x a) ≼⟦g⟧ 1 :=
  (hf.vgood ha).val

lemma vdiff (hf : Good g ⊤ f x 1) (ha : un a ≼⟦g⟧ 1)
    (h : y ≈⟦g⟧ x) (hb : b ≈⟦g⟧ a) :
    ud f y b ≈⟦g⟧ ud f x a := by
  have h₀ := h.nmap (hf.vgood ha)
  refine Gauge.LT.ntrans ?_ h₀
  rw [← ud_sub_input]
  trop [hb, (hf.shift h).ud_le le_top (b - a)]

lemma vdiff_le (hf : Good g ⊤ f x 1) (ha : un a ≼⟦g⟧ 1)
    (hr : r ≺⟦g⟧ 1) (h : un (y - x) ≼⟦g⟧ r) (hb : un (b - a) ≼⟦g⟧ r) :
    un (ud f y b - ud f x a) ≼⟦g⟧ r := by
  have h₀ := h.nmap (hf.vgood ha) hr
  refine Gauge.LE.ntrans ?_ h₀
  rw [← ud_sub_input]
  trop [hb, (hf.shift (h.trans_lt hr)).ud_le le_top (b - a)]

end Good

end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Near standard points

Lifting facts to a monad, compactness as existence of near-standard representatives, and an
application to coarse jets.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter
open scoped Gauge Topology ContDiff Two.F.Close

namespace Ul

variable [World] {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x : Ul E} {y a : E} {g : Gauge (Ul ℝ)}

lemma lift_near {P : E → Prop} (hx : x ≈⟦g⟧ std a) (ha : ∀ᶠ y in 𝓝 a, P y) : std P x := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp ha
  have rp : 0 < std r := by transfer; exact hr
  have lt : un (x - std a) < std r := by trop [hx, rp]
  transfer [lt]
  exact fun H => h (by rwa [dist_eq_norm])

lemma lift_unit [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiffAt ℝ ∞ f a) (hne : f a ≠ 0)
    (hx : x ≈⟦g⟧ std a) : std f x ≍⟦g⟧ 1 := by
  have ne' : std (f a) ≠ 0 := by transfer; exact hne
  have h := hx.nmap (Good.std hf)
  have e : std f (std a) = std (f a) := by transfer; rfl
  rw [e] at h
  trop [h, ne']

theorem near_mem {s : Set E} (hs : s ∈ 𝓝 y) (hx : un (x - std y) ≺⟦⊥⟧ 1) :
    x ∈ std s := by
  transfer [lift_near (P := (· ∈ s)) hx hs]
  exact id

theorem near_iff_mem :
    un (x - std y) ≺⟦⊥⟧ 1 ↔ ∀ s ∈ 𝓝 y, x ∈ std s := by
  refine ⟨fun hx _ hs => near_mem hs hx, fun h hle => ?_⟩
  obtain ⟨n, hn⟩ := Gauge.bot_le_iff.mp hle
  let s : Set E := {z | (n : ℝ) * ‖z - y‖ < 1}
  have hs : s ∈ 𝓝 y :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
      (gt_mem_nhds (by simp))
  transfer [hn, h s hs]
  intro he hm
  rw [abs_one, abs_of_nonneg (norm_nonneg _)] at he
  exact (not_lt_of_ge he) hm

theorem near_continuous {f : E → F} (hf : ContinuousAt f y)
    (hx : un (x - std y) ≺⟦⊥⟧ 1) : un (std f x - std (f y)) ≺⟦⊥⟧ 1 := by
  refine near_iff_mem.mpr fun s hs => ?_
  have hm : x ∈ std (f ⁻¹' s) := near_mem (hf hs) hx
  transfer [hm]
  exact id

theorem near_iff_tendsto :
    un (x - std y) ≺⟦⊥⟧ 1 ↔ Tendsto x.rep World.filt (𝓝 y) := by
  rw [near_iff_mem]
  constructor
  · intro h s hs
    exact (transfer_iff% x ∈ std s).mp (h s hs)
  · intro h s hs
    exact (transfer_iff% x ∈ std s).mpr (h hs)

theorem near_compact {K : Set E} (hK : IsCompact K) (hx : x ∈ std K) :
    ∃ y ∈ K, un (x - std y) ≺⟦⊥⟧ 1 := by
  obtain ⟨y, hy, ht⟩ := hK.ultrafilter_le_nhds' (World.uf.map x.rep)
    ((transfer_iff% x ∈ std K).mp hx)
  exact ⟨y, hy, near_iff_tendsto.mpr ht⟩

theorem near_finite [ProperSpace E] (hx : un x ≼⟦⊥⟧ 1) :
    ∃ y : E, un (x - std y) ≺⟦⊥⟧ 1 := by
  obtain ⟨n, hn⟩ := Gauge.bot_le_iff.mp hx
  have h : x ∈ std (Metric.closedBall 0 n) := by
    transfer [hn]; simp
  obtain ⟨y, _, he⟩ := near_compact (isCompact_closedBall ..) h
  exact ⟨y, he⟩

end Ul

open Ul

/-- Good bounds for smooth standard maps at every finite point. -/
theorem Good.finite [World] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {f : E → F} (hf : ContDiff ℝ k f) {x} (hx : un x ≼⟦⊥⟧ 1) :
    Good ⊥ k (std f) x 1 := by
  obtain ⟨y, hy⟩ := near_finite hx
  exact (Good.std hf.contDiffAt).shift hy

end OAI.MathematicalPhysics.NewtonianGravity

end

/-!
## Differentiating equations on a monad

Use `ud_match` to derive an equality by differentiating; use
`udpair [..]` to calculate the derivatives on both sides (including
when outputs given).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Ul UJetTac

namespace Two.F

open scoped Close

variable [World] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : Gauge (Ul ℝ)} {f f' : Ul E → Ul F} {x y : Ul E} {u u' : Ul F}

public theorem ud_match (hg : SmallGauge g)
    (he : ∀ z, z ≈⟦g⟧ x → f z = f' z)
    (hy : y ≈⟦g⟧ x) (v : Ul E) (d : Has f y v u ∧ Has f' y v u') : u = u' :=
  d.1.eq.symm.trans ((ud_eq_of_monad hg d.1.cont.internal d.2.cont.internal
    (fun z hz => he z (hz.ntrans hy)) v).trans d.2.eq)

end Two.F

open Lean Meta Elab Tactic

meta section

private def derive (ty : Expr) : M Expr := do
  match_expr ty with
  | Has _ _ _ _ _ _ _ f x v _ => solve ⟨.diff v, ← normalize f, x⟩
  | _ => throwError "expected derivative goal"

/-- Solve a goal `Has ... ∧ Has ...` (as in `ud_match`) by the
`udiff` method. Hints and side goals as for `udiff`. No holes in input
(expressions, points, directions); outputs may be provided or free. -/
elab &"udpair" " [" hints:term,* "]" : tactic => withMainContext do
  let ctx ← context (some hints)
  liftMetaTactic fun goal => do
    let type ← instantiateMVars (← goal.getType)
    let_expr And a b := type | throwError "expected And goal"
    let proof : M Expr := do mkAppM ``And.intro #[← derive a, ← derive b]
    let (pf, s) ← (proof ctx).run {}
    let actual ← Core.betaReduce (← inferType pf)
    unless ← isDefEq type actual do throwError "derivative mismatch (got{indentExpr actual})"
    goal.checkNotAssigned `udpair
    unless ← goal.checkedAssign pf do throwError "could not assign"
    return s.goals.toList

end
end OAI.MathematicalPhysics.NewtonianGravity
