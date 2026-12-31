module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.SplitMaps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailFlat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber

-- internal

/-!
# Calculus on slow fields

Slow split fields (`Split`): linear rules; agreement / change of ambient
extension (`Split.congr`); plot parameters (`SplitPlotAt.extract`);
single-field symbol bounds, e.g. `Split.sym_low`; tail bounds;
change of regular witness (`Split.replace`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped Dominance EvRW Sat.Tactic

open Filter Topology Set Function

derive_ev SplitAt, Splits, Split, SplitPlotAt, SplitsPlot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Gauge} {S T : ℋ Slow} {k k' : ℕ∞} {w w' : ℋ (ℝ → ℝ)}
variable {x y : ℋ (X 4)}
variable {a : ℕ} {pc pc' : ℋ (ℝ → X a)} {p : ℋ (X a)} {M : Mask (Fin a)}

/-! ## Linear and monotonicity rules

Pointwise `SplitAt` and `SplitPlotAt` kernels + thin wrappers.
`lower`: lose ambient regularity at axis; `order`: lose tail order;
`mono`: enlarge the size; `cost`: enlarge slow costs. -/

section Algebra
variable {n n' : ℋ ℝ}

-- Align the geometry *definitionally* while changing R and stripe.

private lemma SlowLE.align (hc : SlowLE G S T) :
    Ev (T = ⟨S.toDrum, S.radi, T.R, T.stripe⟩) := /-impl-/ by
  evt [hc.drum, hc.radi] with d r
  rw [d, r]

namespace SplitAt
variable {f g : ℋ (X 4 → E)} {B C : ℋ (X 4 → E)}

-- begin internal

private lemma uc_sub {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : ℋ (A → E)} {y : ℋ A}
    (hf : UCAt k f y) (hg : UCAt k g y) : UCAt k (fun z ↦ f z - g z) y := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

private lemma uc_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : ℋ (A → ℝ)} {g : ℋ (A → E)} {y : ℋ A}
    (hr : UCAt k r y) (hg : UCAt k g y) : UCAt k (fun z ↦ r z • g z) y :=
  hr.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

private lemma tail_order (hs : GoodSlow G S)
    (hx : Ev (x ∈ S.active ∩ S.punct)) (hn : Ev (n' ≤ n)) :
    G.Dom (S.ρ x ^ n) (S.ρ x ^ n') := by
  apply Gauge.Dom.of_le
  evt [hs.active_pos, hx, hn] with h hx hn
  obtain ⟨hp, hl⟩ := h x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact (Real.rpow_le_rpow_of_exponent_ge hp hl hn).trans (le_abs_self _)

-- end internal

theorem of_sym (hf : Ev (x ∈ S.wedge ∪ S.zone) →
      G.Sym ⊤ f x (fun _ ↦ S.R) (w (x 0))) :
    SplitAt G S k n w f f x := /-impl-/ by
  constructor
  · exact fun h ↦ (hf (h.mono fun h ↦ .inl h)).uc.lower le_top
  · exact fun h ↦ (hf (h.mono fun h ↦ .inl h.1)).uc
  · exact fun h ↦ hf (h.mono fun h ↦ .inl h.1)
  · exact fun h ↦ hf (h.mono fun h ↦ .inr h)
  · exact .all fun _ ↦ rfl
  · intro _
    simp only [sub_self]; exact Gauge.Sym.zero

theorem zero : SplitAt G S k n w (E := E) 0 0 x := /-impl-/
  .of_sym (fun _ ↦ .zero)

variable (hf : SplitAt G S k n w f B x)
include hf

theorem sub (hg : SplitAt G S k n w g C x) : SplitAt G S k n w (f - g) (B - C) x := /-impl-/ by
  constructor
  · exact fun h ↦ SplitAt.uc_sub (hf.uc h) (hg.uc h)
  · exact fun h ↦ SplitAt.uc_sub (hf.smooth h) (hg.smooth h)
  · exact fun h ↦ (hf.ordinary h).sub (hg.ordinary h)
  · exact fun h ↦ (hf.regular h).sub (hg.regular h)
  · evt [hf.agrees, hg.agrees] with a b
    intro h
    exact congrArg₂ _ (a h) (b h)
  · intro h
    apply ((hf.tail h).sub (hg.tail h)).congr
    exact .all (Eventually.of_forall fun _ ↦ sub_sub_sub_comm ..)

theorem neg : SplitAt G S k n w (-f) (-B) x := /-impl-/ by
  simpa only [zero_sub] using zero.sub hf

theorem add (hg : SplitAt G S k n w g C x) : SplitAt G S k n w (f + g) (B + C) x := /-impl-/ by
  simpa only [sub_neg_eq_add] using hf.sub hg.neg

theorem time_smul {u : ℋ (ℝ → ℝ)}
    (hu : G.Sym ⊤ u (x 0) (fun _ ↦ S.R) (w' (x 0))) :
    SplitAt G S k n (fun t ↦ w' t * w t)
      (fun y ↦ u (y 0) • f y) (fun y ↦ u (y 0) • B y) x := /-impl-/ by
  have ht (y : ℋ (X 4)) (hy : Ev (y 0 = x 0)) (c : ℋ (X 4)) (hc : G.Dom S.R (c 0)) :
      G.Sym ⊤ (fun z ↦ u (z 0)) y c (w' (x 0)) := by
    have hu' : G.Sym ⊤ u (y 0) (fun _ ↦ S.R) (w' (x 0)) := by evrw [hy]; exact hu
    refine hu'.comp (f := fun z ↦ z 0) (x := y) (Gauge.Fits.of_linear (Axes.coord 0) ?_)
    intro i j
    simp only [Axes.coord_real, Axes.coord_axis]
    split
    · subst i; simpa using hc
    · simp only [mul_zero]; dominance only
  have hx := ht x (.all rfl) (fun _ ↦ S.R) .refl
  refine ⟨fun h ↦ uc_smul (hx.uc.lower le_top) (hf.uc h), fun h ↦ uc_smul hx.uc (hf.smooth h),
    fun h ↦ hx.smul (hf.ordinary h), fun h ↦ hx.smul (hf.regular h), ?_, fun h ↦ ?_⟩
  · exact hf.agrees.mono fun a h ↦ congrArg _ (a h)
  · have hb := ht (S.boxPt x) (.all <| S.time_boxPt x)
      (S.cap x) (by simp only [Slow.cap, twoCap_zero]; exact .refl)
    refine ((hb.smul (hf.tail h)).mono ?_).congr ?_
    · dominance only
    · exact .all <| Eventually.of_forall fun z ↦ by
        simp only [comp_apply, Pi.sub_apply, Drum.time_boxMap, smul_sub]

theorem const_smul (r : ℋ ℝ) : SplitAt G S k n (fun t ↦ r * w t) (r • f) (r • B) x := /-impl-/
  hf.time_smul (u := fun _ ↦ r) (w' := fun _ ↦ r) (.const .refl)

theorem mono (hw : G.Dom (w (x 0)) (w' (x 0))) : SplitAt G S k n w' f B x := /-impl-/ by
  exact ⟨hf.uc, hf.smooth, fun h ↦ (hf.ordinary h).mono hw, fun h ↦ (hf.regular h).mono hw,
    hf.agrees, fun h ↦ (hf.tail h).mono (hw.mul_right _)⟩

theorem cost (hc : SlowLE G S T) : SplitAt G T k n w f B x := /-impl-/ by
  evrw [hc.align]
  refine ⟨hf.uc, hf.smooth,
    fun h ↦ (hf.ordinary h).cost (fun _ ↦ hc.R),
    fun h ↦ (hf.regular h).cost (fun _ ↦ hc.R),
    hf.agrees, fun h ↦ (hf.tail h).cost ?_⟩
  evrw [← hc.align]; exact hc.cap h

theorem lower (hk : k' ≤ k) : SplitAt G S k' n w f B x := /-impl-/
  { hf with uc h := (hf.uc h).lower hk }

theorem order (hs : GoodSlow G S) (hn : Ev (n' ≤ n)) : SplitAt G S k n' w f B x := /-impl-/
  { hf with tail h := (hf.tail h).mono ((SplitAt.tail_order hs h hn).mul_left _) }

end SplitAt

namespace Splits
variable {f g : ℋ (X 4 → E)} {B C : ℋ (X 4 → E)}

theorem zero : Splits G S k n w (E := E) 0 0 := /-impl-/
  fun _ ↦ .zero

variable (hf : Splits G S k n w f B)
include hf

theorem add (hg : Splits G S k n w g C) : Splits G S k n w (f + g) (B + C) := /-impl-/
  fun x ↦ (hf x).add (hg x)

theorem sub (hg : Splits G S k n w g C) : Splits G S k n w (f - g) (B - C) := /-impl-/
  fun x ↦ (hf x).sub (hg x)

theorem neg : Splits G S k n w (-f) (-B) := /-impl-/
  fun x ↦ (hf x).neg

theorem const_smul (r : ℋ ℝ) : Splits G S k n (fun t ↦ r * w t) (r • f) (r • B) := /-impl-/
  fun x ↦ (hf x).const_smul r

theorem mono (hw : ∀ t : ℋ ℝ, G.Dom (w t) (w' t)) : Splits G S k n w' f B := /-impl-/
  fun x ↦ (hf x).mono (hw _)

theorem cost (hc : SlowLE G S T) : Splits G T k n w f B := /-impl-/
  fun x ↦ (hf x).cost hc

theorem lower (hk : k' ≤ k) : Splits G S k' n w f B := /-impl-/
  fun x ↦ (hf x).lower hk

theorem order (hs : GoodSlow G S) (hn : Ev (n' ≤ n)) : Splits G S k n' w f B := /-impl-/
  fun x ↦ (hf x).order hs hn

end Splits

namespace Split
variable {f g : ℋ (X 4 → E)}

theorem zero : Split G S k n w (E := E) 0 := /-impl-/
  ⟨_, .zero⟩

variable (hf : Split G S k n w f)
include hf

theorem add (hg : Split G S k n w g) : Split G S k n w (f + g) := /-impl-/
  hf.elim fun _ hf ↦ hg.elim fun _ hg ↦ ⟨_, hf.add hg⟩

theorem sub (hg : Split G S k n w g) : Split G S k n w (f - g) := /-impl-/
  hf.elim fun _ hf ↦ hg.elim fun _ hg ↦ ⟨_, hf.sub hg⟩

theorem neg : Split G S k n w (-f) := /-impl-/
  hf.elim fun _ hf ↦ ⟨_, hf.neg⟩

theorem const_smul (r : ℋ ℝ) : Split G S k n (fun t ↦ r * w t) (r • f) := /-impl-/
  hf.elim fun _ hf ↦ ⟨_, hf.const_smul r⟩

theorem mono (hw : ∀ t : ℋ ℝ, G.Dom (w t) (w' t)) : Split G S k n w' f := /-impl-/
  hf.elim fun _ hf ↦ ⟨_, hf.mono hw⟩

theorem cost (hc : SlowLE G S T) : Split G T k n w f := /-impl-/
  hf.elim fun _ hf ↦ ⟨_, hf.cost hc⟩

theorem lower (hk : k' ≤ k) : Split G S k' n w f := /-impl-/
  hf.elim fun _ hf ↦ ⟨_, hf.lower hk⟩

theorem order (hs : GoodSlow G S) (hn : Ev (n' ≤ n)) : Split G S k n' w f := /-impl-/
  hf.elim fun _ hf ↦ ⟨_, hf.order hs hn⟩

end Split

namespace SplitPlotAt
variable {f g : ℋ (X a → X 4 → E)} {B C : ℋ (X a → X 4 → E)}

theorem of_sym (hf : Ev (x ∈ S.wedge ∪ S.zone) →
      G.Sym ⊤ (uncurry f) (p, x) (Sum.elim (pc (x 0)) fun _ ↦ S.R) (w (x 0)) M.left) :
    SplitPlotAt G S k n w pc f f p x M := /-impl-/ by
  constructor
  · exact fun h ↦ (hf (h.mono fun h ↦ .inl h)).uc.lower le_top
  · exact fun h ↦ (hf (h.mono fun h ↦ .inl h.1)).uc
  · exact fun h ↦ hf (h.mono fun h ↦ .inl h.1)
  · exact fun h ↦ hf (h.mono fun h ↦ .inr h)
  · exact .all fun _ ↦ Eventually.of_forall fun _ _ ↦ rfl
  · intro _
    simp only [sub_self]; exact Gauge.Sym.zero

theorem zero : SplitPlotAt G S k n w pc (E := E) 0 0 p x M := /-impl-/
  .of_sym (fun _ ↦ .zero)

variable (hf : SplitPlotAt G S k n w pc f B p x M)
include hf

theorem sub (hg : SplitPlotAt G S k n w pc g C p x M) :
    SplitPlotAt G S k n w pc (f - g) (B - C) p x M := /-impl-/ by
  constructor
  · exact fun h ↦ SplitAt.uc_sub (hf.uc h) (hg.uc h)
  · exact fun h ↦ SplitAt.uc_sub (hf.smooth h) (hg.smooth h)
  · exact fun h ↦ (hf.ordinary h).sub (hg.ordinary h)
  · exact fun h ↦ (hf.regular h).sub (hg.regular h)
  · evt [hf.agrees, hg.agrees] with a b
    intro h
    filter_upwards [a h, b h] with z e e' h
    exact congrArg₂ _ (e h) (e' h)
  · intro h
    apply ((hf.tail h).sub (hg.tail h)).congr
    exact .all (Eventually.of_forall fun _ ↦ sub_sub_sub_comm ..)

theorem neg : SplitPlotAt G S k n w pc (-f) (-B) p x M := /-impl-/ by
  simpa only [zero_sub] using zero.sub hf

theorem add (hg : SplitPlotAt G S k n w pc g C p x M) :
    SplitPlotAt G S k n w pc (f + g) (B + C) p x M := /-impl-/ by
  simpa only [sub_neg_eq_add] using hf.sub hg.neg

theorem const_smul (r : ℋ ℝ) :
    SplitPlotAt G S k n (fun t ↦ r * w t) pc (r • f) (r • B) p x M := /-impl-/ by
  have hz : G.Dom r r := .refl
  refine ⟨fun h ↦ SplitAt.uc_smul (.const r) (hf.uc h),
    fun h ↦ SplitAt.uc_smul (.const r) (hf.smooth h),
    fun h ↦ (Gauge.Sym.const hz).smul (hf.ordinary h),
    fun h ↦ (Gauge.Sym.const hz).smul (hf.regular h), ?_, fun h ↦ ?_⟩
  · exact hf.agrees.mono fun a h ↦ (a h).mono fun _ e h ↦ congrArg _ (e h)
  · refine (((Gauge.Sym.const hz).smul (hf.tail h)).mono ?_).congr ?_
    · dominance only
    · exact .all <| Eventually.of_forall fun _ ↦ (smul_sub ..).symm

theorem mono (hw : G.Dom (w (x 0)) (w' (x 0))) : SplitPlotAt G S k n w' pc f B p x M := /-impl-/ by
  exact ⟨hf.uc, hf.smooth, fun h ↦ (hf.ordinary h).mono hw, fun h ↦ (hf.regular h).mono hw,
    hf.agrees, fun h ↦ (hf.tail h).mono (hw.mul_right _)⟩

theorem cost (hc : SlowLE G S T) : SplitPlotAt G T k n w pc f B p x M := /-impl-/ by
  evrw [hc.align]
  refine ⟨hf.uc, hf.smooth,
    fun h ↦ (hf.ordinary h).cost (Sum.rec (fun _ ↦ .refl) (fun _ ↦ hc.R)),
    fun h ↦ (hf.regular h).cost (Sum.rec (fun _ ↦ .refl) (fun _ ↦ hc.R)),
    hf.agrees, fun h ↦ (hf.tail h).cost ?_⟩
  evrw [← hc.align]
  exact Sum.rec (fun _ ↦ .refl) (hc.cap h)

theorem lower (hk : k' ≤ k) : SplitPlotAt G S k' n w pc f B p x M := /-impl-/
  { hf with uc h := (hf.uc h).lower hk }

theorem order (hs : GoodSlow G S) (hn : Ev (n' ≤ n)) :
    SplitPlotAt G S k n' w pc f B p x M := /-impl-/
  { hf with tail h := (hf.tail h).mono ((SplitAt.tail_order hs h hn).mul_left _) }

theorem pc_mono (hc : ∀ t : ℋ ℝ, ∀ i, G.Dom (pc t i) (pc' t i)) :
    SplitPlotAt G S k n w pc' f B p x M := /-impl-/ by
  have hr (d : ℋ (X 4)) (i) :
      G.Dom (Sum.elim (pc (x 0)) d i) (Sum.elim (pc' (x 0)) d i) := by
    cases i
    · exact hc _ _
    · exact .refl
  exact ⟨hf.uc, hf.smooth, fun h ↦ (hf.ordinary h).cost (hr _),
    fun h ↦ (hf.regular h).cost (hr _), hf.agrees, fun h ↦ (hf.tail h).cost (hr _)⟩

theorem mask {M' : Mask (Fin a)} (hM : M' ≤ M) : SplitPlotAt G S k n w pc f B p x M' := /-impl-/ by
  have hr : (M'.left : Mask (_ ⊕ Fin 4)) ≤ M.left := fun _ h ↦ hM h
  exact ⟨hf.uc, hf.smooth, fun h ↦ (hf.ordinary h).mask hr,
    fun h ↦ (hf.regular h).mask hr, hf.agrees, fun h ↦ (hf.tail h).mask hr⟩

end SplitPlotAt

namespace SplitsPlot
variable {f g : ℋ (X a → X 4 → E)} {B C : ℋ (X a → X 4 → E)}

theorem zero : SplitsPlot G S k n w pc (E := E) 0 0 p M := /-impl-/
  fun _ ↦ .zero

variable (hf : SplitsPlot G S k n w pc f B p M)
include hf

theorem add (hg : SplitsPlot G S k n w pc g C p M) :
    SplitsPlot G S k n w pc (f + g) (B + C) p M := /-impl-/
  fun x ↦ (hf x).add (hg x)

theorem sub (hg : SplitsPlot G S k n w pc g C p M) :
    SplitsPlot G S k n w pc (f - g) (B - C) p M := /-impl-/
  fun x ↦ (hf x).sub (hg x)

theorem neg : SplitsPlot G S k n w pc (-f) (-B) p M := /-impl-/
  fun x ↦ (hf x).neg

theorem const_smul (r : ℋ ℝ) :
    SplitsPlot G S k n (fun t ↦ r * w t) pc (r • f) (r • B) p M := /-impl-/
  fun x ↦ (hf x).const_smul r

theorem mono (hw : ∀ t : ℋ ℝ, G.Dom (w t) (w' t)) : SplitsPlot G S k n w' pc f B p M := /-impl-/
  fun x ↦ (hf x).mono (hw _)

theorem cost (hc : SlowLE G S T) : SplitsPlot G T k n w pc f B p M := /-impl-/
  fun x ↦ (hf x).cost hc

theorem lower (hk : k' ≤ k) : SplitsPlot G S k' n w pc f B p M := /-impl-/
  fun x ↦ (hf x).lower hk

theorem order (hs : GoodSlow G S) (hn : Ev (n' ≤ n)) : SplitsPlot G S k n' w pc f B p M := /-impl-/
  fun x ↦ (hf x).order hs hn

theorem pc_mono (hc : ∀ t : ℋ ℝ, ∀ i, G.Dom (pc t i) (pc' t i)) :
    SplitsPlot G S k n w pc' f B p M := /-impl-/
  fun x ↦ (hf x).pc_mono hc

theorem mask {M' : Mask (Fin a)} (hM : M' ≤ M) : SplitsPlot G S k n w pc f B p M' := /-impl-/
  fun x ↦ (hf x).mask hM

end SplitsPlot

variable {f B g : ℋ (X 4 → E)}

/-! ## Agreement and congruence -/

theorem Splits.split (hf : Splits G S k n w f B) : Split G S k n w f := /-impl-/
  ⟨_, hf⟩

theorem Splits.agrees (hf : Splits G S k n w f B) : Ev (EqOn f B S.under) := /-impl-/
  Ev.forall_iff.mpr fun x ↦ (hf x).agrees

theorem Splits.agrees_pds (hf : Splits G S k n w f B) (hs : GoodSlow G S)
    (l : List (Fin 4)) (hl : l.length ≤ k) :
    Ev (EqOn (pds l f) (pds l B) S.under) := /-impl-/ by
  refine Ev.forall_iff.mpr fun x ↦ Ev.imp_iff.mpr fun hx ↦ ?_
  have hw : Ev (x ∈ S.wedge) := by evt [hs.under_wedge, hx] with hw hx; exact hw hx
  have hz : Ev (x ∈ S.zone) := hx.mono (·.1)
  evt [(hf x).uc hw _ hl, ((hf x).regular hz).uc l.length le_top,
    hs.under_dense, hf.agrees, hx] with hf hB hd he hx
  exact pds_eq_boundary (hd hx) (mem_of_superset self_mem_nhdsWithin fun _ hz ↦ he hz) l hf hB

private lemma axis_of_not {D : Drum} {x : X 4} (h : x ∉ D.punct) : x = D.axis (x 0) := /-impl-/ by
  have e : X.tail x = D.o := not_not.mp h
  simp [Drum.axis, ← e, X.cons_tail (d := 3)]

theorem Splits.congr (hf : Splits G S k n w f B) (hs : GoodSlow G S)
    (he : Ev (EqOn f g S.wedge))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S.wedge) → UCAt k g x)
    (h' : ∀ x : ℋ (X 4), Ev (x ∈ S.wedge ∩ S.punct) → UCAt ⊤ g x) :
    Splits G S k n w g B := /-impl-/ by
  intro x
  -- transfer jets of symbols and boxed symbols across equality on the wedge
  have transfer {c : ℋ (X 4)} {v : ℋ ℝ} {u z : ℋ (X 4 → E)} {y : ℋ (X 4)}
      (hu : G.Sym ⊤ u y c v) (h : ∀ j : ℕ, Ev (JEq y j u z)) : G.Sym ⊤ z y c v :=
    ⟨fun j _ ↦ (h j).mono (·.right),
      fun l hl hm ↦ (hu.bound l hl hm).congr ((h l.length).mono (·.jets l le_rfl))⟩
  have jets (hx : Ev (x ∈ S.wedge ∩ S.punct)) (j : ℕ) : Ev (JEq x j f g) := by
    evt [hs.wedge_dense, hx, (hf x).smooth hx j le_top, h' x hx j le_top, he]
      with hd hx hf hg he
    exact JEq.of_closure hf hg (closure_mono (interior_mono he) (hd hx.1))
  refine ⟨h x, h' x, ?_, (hf x).regular, ?_, ?_⟩
  · intro hx
    apply transfer ((hf x).ordinary hx)
    apply jets
    evt [hs.active_axis, hx] with ha hx
    exact ⟨hx.1, by_contra fun hn ↦ hx.2 ((axis_of_not hn).symm ▸ ha (x 0))⟩
  · evt [hs.under_wedge, he, (hf x).agrees] with hw he ha
    exact fun hx ↦ (he (hw hx)).symm.trans (ha hx)
  · intro hx
    apply transfer ((hf x).tail hx)
    have hw : Ev (x ∈ S.wedge ∩ S.punct) := by
      evt [hs.active_wedge, hx] with hw hx
      exact ⟨hw hx.1, hx.2⟩
    intro j
    evt [jets hw j, ((hf x).regular (hx.mono (·.1.1))).uc j le_top] with eq hb
    refine JEq.pre ?_ ((com_reg _ _ _ _).lower le_top)
    rw [Drum.boxMap_boxPt]
    exact eq.sub (.refl hb)

theorem Split.congr (hf : Split G S k n w f) (hs : GoodSlow G S)
    (he : Ev (EqOn f g S.wedge))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S.wedge) → UCAt k g x)
    (h' : ∀ x : ℋ (X 4), Ev (x ∈ S.wedge ∩ S.punct) → UCAt ⊤ g x) :
    Split G S k n w g := /-impl-/
  hf.elim fun _ hf ↦ (hf.congr hs he h h').split

theorem Split.reprice (hf : Split G S k n w f) (hs : GoodSlow G S)
    (hg : Split G S k n w' g) (he : Ev (EqOn f g S.wedge)) :
    Split G S k n w g := /-impl-/
  hg.elim fun _ hg ↦ hf.congr hs he (fun x ↦ (hg x).uc) (fun x ↦ (hg x).smooth)

/-! ## Single fields vs plots -/

theorem Splits.plot_const (hf : Splits G S k n w f B) :
    SplitsPlot G S k n w pc (fun _ ↦ f) (fun _ ↦ B) p M := /-impl-/ by
  intro x
  have hs {j : ℕ∞} : UCAt j Prod.snd (p, x) := UCAt.of_ev (.all contDiffAt_snd)
  refine ⟨fun h ↦ ((hf x).uc h).comp (f := Prod.snd) (x := (p, x)) hs,
    fun h ↦ ((hf x).smooth h).comp (f := Prod.snd) (x := (p, x)) hs,
    fun h ↦ ((hf x).ordinary h).comp (f := Prod.snd) (x := (p, x)) .snd_proj,
    fun h ↦ ((hf x).regular h).comp (f := Prod.snd) (x := (p, x)) .snd_proj,
    ?_,
    fun h ↦ ((hf x).tail h).comp (f := Prod.snd) (x := (p, S.boxPt x)) .snd_proj⟩
  exact hf.agrees.mono fun h _ ↦ Eventually.of_forall fun _ hz ↦ h hz

end Algebra

section Plot
open scoped EO
variable {n : ℋ ℝ} {f B : ℋ (X a → X 4 → E)}

/-- Extract a parameter derivative (e.g., for a simple mask, squarefree).
It consumes ambient derivatives and parameter prices but *no tail order*. -/
theorem SplitPlotAt.extract (hf : SplitPlotAt G S k n w pc f B p x M)
    (l : List (Fin a)) (hl : l ∈ M) (h : k' + l.length ≤ k) :
    SplitAt G S k' n (fun t ↦ w t * (l.map (pc t)).prod)
      (fun y ↦ pds l (fun q ↦ f q y) p) (fun y ↦ pds l (fun q ↦ B q y) p) x := /-impl-/ by
  have uc {k k' : ℕ∞} (hf : UCAt k (uncurry f) (p, x)) (h : k' + l.length ≤ k) :
      UCAt k' (fun y ↦ pds l (fun q ↦ f q y) p) x := by
    intro i hi
    exact (hf (i+l.length) (by enat_omega)).mono fun k ↦ k.sliceL l le_rfl
  have sym {z : ℋ (X 4)} {v : ℋ ℝ} {d : ℋ (X 4)} {u : ℋ (X a × X 4 → E)}
      (hu : G.Sym ⊤ u (p, z) (Sum.elim (pc (x 0)) d) v M.left) :
      G.Sym ⊤ (fun y ↦ pds l (fun q ↦ u (q, y)) p) z d (v * (l.map (pc (x 0))).prod) := by
    apply (hu.slice_left l hl).congr
    evt [hu.uc l.length le_top] with hu
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hu.ev_nat).mono
      fun _ h ↦ pds_left l h
  refine ⟨fun hx ↦ uc (hf.uc hx) h, fun hx ↦ uc (hf.smooth hx) le_top,
    fun hx ↦ sym (hf.ordinary hx), fun hx ↦ sym (hf.regular hx), ?_, ?_⟩
  · evt [hf.agrees] with ha
    intro hx
    exact pds_congr l
      (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (ha hx)).mono fun _ h ↦ h hx)
  · intro hx
    refine ((sym (hf.tail hx)).mono ?_).congr ?_
    · dominance only
    -- Identify parameter derivative of the boxed tail with the boxed tail
    -- of the derivative. Write f = tail + regular before differentiating;
    -- thus we only use smoothness of those two terms (no need to know that
    -- active lies in the wedge).
    · have hz : Ev (x ∈ S.zone) := hx.mono (·.1.1)
      evt [(hf.tail hx).uc l.length le_top, (hf.regular hz).uc l.length le_top] with ht hb
      have ha : Tendsto (fun y ↦ (p, y)) (𝓝 (S.boxPt x)) (𝓝 (p, S.boxPt x)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      have hc : Tendsto (fun y ↦ (p, S.boxMap x y)) (𝓝 (S.boxPt x)) (𝓝 (p, x)) := by
        simpa only [Drum.boxMap_boxPt] using
          (show ContinuousAt (fun y ↦ (p, S.boxMap x y)) (S.boxPt x) from
            continuousAt_const.prodMk (com_reg _ _ _ _).continuousAt).tendsto
      filter_upwards [ha.eventually ht.ev_nat, hc.eventually hb.ev_nat] with y ht hb
      apply sub_eq_iff_eq_add.mpr
      simpa only [Pi.sub_apply, uncurry_apply_pair, sub_add_cancel] using
        pds_add l (CAt.left ht) (CAt.left hb)

theorem SplitsPlot.extract (hf : SplitsPlot G S k n w pc f B p M)
    (l : List (Fin a)) (hl : l ∈ M) (h : k' + l.length ≤ k) :
    Splits G S k' n (fun t ↦ w t * (l.map (pc t)).prod)
      (fun y ↦ pds l (fun q ↦ f q y) p) (fun y ↦ pds l (fun q ↦ B q y) p) := /-impl-/
  fun x ↦ (hf x).extract l hl h

theorem SplitPlotAt.at_param (hf : SplitPlotAt G S k n w pc f B p x M) :
    SplitAt G S k n w (f p) (B p) x := /-impl-/ by
  simpa only [pds_nil, List.map_nil, List.prod_nil, mul_one] using
    hf.extract (k' := k) [] M.nil (by simp)

theorem SplitsPlot.at_param (hf : SplitsPlot G S k n w pc f B p M) :
    Splits G S k n w (f p) (B p) := /-impl-/
  fun x ↦ (hf x).at_param

end Plot

/-! ## Symbol bounds

Now tail order n is standard. Working in good slow geometry:

* `tail_aligned`: crude spacetime prices; `tail_pds`, `tail_com`:
  comoving bounds on spacetime derivatives of the tail.
* Whole field in aligned coordinates: `sym_far` (away from axis),
  `sym_punct` (crude price), `sym_punct_low` (low derivatives paid for by
  tail order alone). See `Allow` for the general principle. These three
  don't need agreement under and work at a single point.
* `sym_low` also at axis, so uses ambient regularity and agreement;
  for a single point we offer only the plot version (stronger agreement). -/

variable {n : ℝ}

-- begin internal

private lemma away_axis {d : ℋ ℝ} (hd : Ev (0 < d)) (hr : G.Dom d (S.ρ x)) : Ev (x ∈ S.punct) := by
  have hn : Ev (S.ρ x ≠ 0) := by dominance only [hr, hd]
  evt [hn]
  by_contra e
  rw [axis_of_not e, Drum.ρ_axis] at hn
  exact hn rfl

private lemma GoodSlow.radius (hs : GoodSlow G S) (ha : Ev (x ∈ S.active))
    (hp : Ev (x ∈ S.punct)) : Ev (0 < S.ρ x) ∧ Ev (S.ρ x ≤ 1) :=
  ⟨hs.rho_pos (ha.and hp), hs.rho_le (ha.mono (·.1))⟩

/-- When does an isotropic cost r suffice for the whole field through k derivatives?
Charge the ordinary/regular part at R. In active, also ask puncturedness and
pay for the tail: crude cost R/ρ, with size gain ρ^n (gain if n positive).
This tests only counts of spacetime derivatives: plot derivatives keep their caps. -/
private structure Allow (G : Gauge) (S : ℋ Slow) (x : ℋ (X 4)) (n : ℝ)
    (k : ℕ∞) (r : ℋ ℝ) : Prop where
  wedge : Ev (x ∈ S.wedge)
  regular : G.Dom S.R r
  tail : Ev (x ∈ S.active) → Ev (x ∈ S.punct) ∧
    ∀ i : ℕ, i ≤ k → G.Dom (S.ρ x ^ n * (S.R / S.ρ x)^i) (r^i)

private lemma Allow.far (hs : GoodSlow G S) (hx : Ev (x ∈ S.wedge))
    (hfar : G.Dom (1 : ℋ ℝ) ‖S.rel x‖) : Allow G S x n ⊤ S.R := by
  refine ⟨hx, .refl, fun ha ↦ ?_⟩
  have hr := hs.rho_large ha hfar
  have hp := away_axis (.all zero_lt_one) hr
  refine ⟨hp, fun i _ ↦ ?_⟩
  dominance only [hs.radius ha hp, hr]

private lemma Allow.punct {d : ℋ ℝ} (hs : GoodSlow G S) (hx : Ev (x ∈ S.wedge))
    (hd : Ev (0 < d)) (hsmall : G.Dom d 1) (hr : Ev (x ∈ S.active) → G.Dom d (S.ρ x))
    (hn : 0 ≤ n) : Allow G S x n ⊤ (S.R / d) := by
  refine ⟨hx, by dominance only [hd, hsmall], fun ha ↦ ?_⟩
  have hp := away_axis hd (hr ha)
  refine ⟨hp, fun i _ ↦ ?_⟩
  dominance only [hs.radius ha hp, hr ha, hd, hn]

private lemma Allow.low {j : ℕ} (hs : GoodSlow G S)
    (hx : Ev (x ∈ S.wedge ∩ S.punct)) (hn : j ≤ n) : Allow G S x n j S.R := by
  have hp : Ev (x ∈ S.punct) := hx.mono (·.2)
  refine ⟨hx.mono (·.1), .refl, fun ha ↦ ⟨hp, fun i hi ↦ ?_⟩⟩
  have : i ≤ j := by exact_mod_cast hi
  dominance only [hs.radius ha hp, this, hn]

private lemma factor (l : List (Fin a ⊕ Fin 4)) (c : X a) (r : ℝ) :
    (l.map (Sum.elim c (fun _ ↦ r))).prod =
      ((l.filterMap Sum.getLeft?).map c).prod * r^(l.filterMap Sum.getRight?).length := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    cases j <;>
      simp only [Sum.elim_inl, Sum.elim_inr, List.filterMap_cons, Sum.getLeft?, Sum.getRight?,
        List.length_cons, List.map_cons, List.prod_cons, pow_succ'] <;> ac_rfl

private lemma Allow.collect {f B : ℋ (X a × X 4 → E)} {r A : ℋ ℝ} {c : ℋ (X a)}
    (h : Allow G S x n k r)
    (ho : Ev (x ∈ S.ordinaryPart) →
      G.Sym ⊤ f (p, x) (Sum.elim c (fun _ ↦ S.R)) A M.left)
    (hb : Ev (x ∈ S.zone) →
      G.Sym ⊤ B (p, x) (Sum.elim c (fun _ ↦ S.R)) A M.left)
    (ht : Ev (x ∈ S.active ∩ S.punct) →
      G.Sym ⊤ (f-B) (p, x) (Sum.elim c (fun _ ↦ S.R / S.ρ x)) (A * S.ρ x ^ n) M.left) :
    G.Sym k f (p, x) (Sum.elim c (fun _ ↦ r)) A M.left := by
  have inc (i : Fin a ⊕ Fin 4) :
      G.Dom (Sum.elim c (fun _ ↦ S.R) i) (Sum.elim c (fun _ ↦ r) i) := by
    cases i
    · exact .refl
    · exact h.regular
  by_cases ha : Ev (x ∈ S.active)
  swap
  · exact ((ho (h.wedge.and (Ev.not_iff.mpr ha))).cost inc).lower le_top
  have hz : Ev (x ∈ S.zone) := ha.mono (·.1)
  -- add regular and tail symbols
  have e : Ev ((f-B) + B = f) := .all (sub_add_cancel ..)
  evrw [← e]
  refine Gauge.Sym.add ?_ (((hb hz).cost inc).lower le_top)
  obtain ⟨hp, pay⟩ := h.tail ha
  have u := ht (ha.and hp)
  refine ⟨u.uc.lower le_top, fun l hl hm ↦ (u.bound l le_top hm).trans ?_⟩
  have hlen : ((l.filterMap Sum.getRight?).length : ℕ∞) ≤ k :=
    le_trans (by exact_mod_cast l.length_filterMap_le _) hl
  simp only [factor]
  dominance only [pay _ hlen]

-- Shift cap and size along with the comoving chart when its depth is
-- comparable and y stays in a bounded label box.

private lemma rebox (hs : GoodSlow G S) (hx : Ev (x ∈ S.active ∩ S.punct))
    {c : ℋ ℝ} (hy : Ev (com S.o S.b c y = x)) (hy' : G.Dom (X.tail y) 1)
    (hd : G.Dom (depth S.b c (y 0)) (S.ρ x)) (j : ℕ) (a : ℋ ℝ) :
    let d : ℋ ℝ := depth S.b c (y 0)
    (∀ i, G.Dom (S.cap x i) (twoCap S.b d S.R (S.wid x) i)) ∧
    G.Dom (a * S.ρ x ^ n * (S.R / S.ρ x)^j) (a * d^n * (S.R/d)^j) := by
  have hr := hs.com_rho c hy'
  evrw [hy] at hr
  have hp : Ev (0 < depth S.b c (y 0)) := .all (depth_pos ..)
  have hw : Ev (0 < S.wid x) := hs.pos.mono fun hw ↦ hw _ _
  exact ⟨hs.cap_change hx hp hd hw .refl, by dominance only [hd, hr, hp, hs.rho_pos hx]⟩

-- end internal

namespace SplitPlotAt
variable {f B : ℋ (X a → X 4 → E)}
variable (hf : SplitPlotAt G S k n w pc f B p x M) (hs : GoodSlow G S)
include hf hs

theorem tail_aligned (hx : Ev (x ∈ S.active ∩ S.punct)) :
    G.Sym ⊤ (uncurry (f - B)) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ S.R / S.ρ x))
      (w (x 0) * S.ρ x ^ n) M.left := /-impl-/
  hs.of_box_plot hx (hf.tail hx)

theorem tail_pds (hx : Ev (x ∈ S.active ∩ S.punct)) (l : List (Fin 4)) :
    G.Sym ⊤ (fun z : X a × X 4 ↦ pds l (f z.1 - B z.1) (S.boxMap x z.2))
      (p, S.boxPt x) (Sum.elim (pc (x 0)) (S.cap x))
      (w (x 0) * S.ρ x ^ n * (S.R / S.ρ x)^l.length) M.left := /-impl-/
  hs.box_pds_plot (f := f-B) hx (hf.tail hx) l

theorem tail_com {c : ℋ ℝ} (hy : Ev (com S.o S.b c y = x))
    (hx : Ev (x ∈ S.active ∩ S.punct))
    (hy' : G.Dom (X.tail y) 1)
    (hd : G.Dom (depth S.b c (y 0)) (S.ρ x))
    (l : List (Fin 4)) :
    G.Sym ⊤ (fun z : X a × X 4 ↦ pds l (f z.1 - B z.1) (com S.o S.b c z.2))
      (p, y) (Sum.elim (pc (x 0)) (twoCap S.b (depth S.b c (y 0)) S.R (S.wid x)))
      (w (x 0) * depth S.b c (y 0) ^ n * (S.R / depth S.b c (y 0))^l.length) M.left := /-impl-/ by
  have h := hs.box_change_plot (f := fun q ↦ pds l (f q - B q))
    hx (hf.tail_pds hs hx l) hy hd
  obtain ⟨cap, size⟩ := rebox (n := n) hs hx hy hy' hd l.length (w (x 0))
  refine (h.cost ?_).mono size
  rintro (i | i)
  · exact .refl
  · exact cap i

-- begin internal

private lemma sym {j : ℕ∞} {r : ℋ ℝ} (h : Allow G S x n j r) :
    G.Sym j (uncurry f) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ r)) (w (x 0)) M.left :=
  h.collect hf.ordinary hf.regular (hf.tail_aligned hs)

-- end internal

theorem sym_far (hx : Ev (x ∈ S.wedge)) (hfar : G.Dom (1 : ℋ ℝ) ‖S.rel x‖) :
    G.Sym ⊤ (uncurry f) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ S.R))
      (w (x 0)) M.left := /-impl-/
  hf.sym hs (.far hs hx hfar)

theorem sym_punct {d : ℋ ℝ} (hx : Ev (x ∈ S.wedge))
    (hd : Ev (0 < d)) (hsmall : G.Dom d 1)
    (hr : Ev (x ∈ S.active) → G.Dom d (S.ρ x)) (hn : 0 ≤ n) :
    G.Sym ⊤ (uncurry f) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ S.R / d))
      (w (x 0)) M.left := /-impl-/
  hf.sym hs (.punct hs hx hd hsmall hr hn)

theorem sym_punct_low {j : ℕ} (hx : Ev (x ∈ S.wedge ∩ S.punct)) (hn : j ≤ n) :
    G.Sym j (uncurry f) (p, x) (Sum.elim (pc (x 0)) (fun _ ↦ S.R))
      (w (x 0)) M.left := /-impl-/
  hf.sym hs (.low hs hx hn)

end SplitPlotAt

namespace SplitAt
variable {f B : ℋ (X 4 → E)}
variable (hf : SplitAt G S k n w f B x) (hs : GoodSlow G S)
include hf hs

theorem tail_aligned (hx : Ev (x ∈ S.active ∩ S.punct)) :
    G.Sym ⊤ (f - B) x (fun _ ↦ S.R / S.ρ x) (w (x 0) * S.ρ x ^ n) := /-impl-/
  hs.of_box hx (hf.tail hx)

theorem tail_pds (hx : Ev (x ∈ S.active ∩ S.punct)) (l : List (Fin 4)) :
    G.Sym ⊤ (pds l (f - B) ∘ S.boxMap x)
      (S.boxPt x) (S.cap x)
      (w (x 0) * S.ρ x ^ n * (S.R / S.ρ x)^l.length) := /-impl-/
  hs.box_pds (f := f-B) hx (hf.tail hx) l

theorem tail_com {c : ℋ ℝ} (hy : Ev (com S.o S.b c y = x))
    (hx : Ev (x ∈ S.active ∩ S.punct))
    (hy' : G.Dom (X.tail y) 1)
    (hd : G.Dom (depth S.b c (y 0)) (S.ρ x))
    (l : List (Fin 4)) :
    G.Sym ⊤ (pds l (f - B) ∘ com S.o S.b c)
      y (twoCap S.b (depth S.b c (y 0)) S.R (S.wid x))
      (w (x 0) * depth S.b c (y 0) ^ n * (S.R / depth S.b c (y 0))^l.length) := /-impl-/ by
  have h := hs.box_change
    hx (hf.tail_pds hs hx l) hy hd
  obtain ⟨cap, size⟩ := rebox (n := n) hs hx hy hy' hd l.length (w (x 0))
  exact (h.cost cap).mono size

-- begin internal

private lemma sym {j : ℕ∞} {r : ℋ ℝ} (h : Allow G S x n j r) :
    G.Sym j f x (fun _ ↦ r) (w (x 0)) := by
  exact (h.collect (M := (⊤ : Mask (Fin 0))) (p := 0) (c := 0)
    (fun hx ↦ (hf.ordinary hx).comp (f := Prod.snd) .snd_proj)
    (fun hx ↦ (hf.regular hx).comp (f := Prod.snd) .snd_proj)
    (fun hx ↦ (hf.tail_aligned hs hx).comp (f := Prod.snd) (g := f-B)
      (x := (0, x)) .snd_proj)).onFiber

-- end internal

theorem sym_far (hx : Ev (x ∈ S.wedge)) (hfar : G.Dom (1 : ℋ ℝ) ‖S.rel x‖) :
    G.Sym ⊤ f x (fun _ ↦ S.R) (w (x 0)) := /-impl-/
  hf.sym hs (.far hs hx hfar)

theorem sym_punct {d : ℋ ℝ} (hx : Ev (x ∈ S.wedge))
    (hd : Ev (0 < d)) (hsmall : G.Dom d 1)
    (hr : Ev (x ∈ S.active) → G.Dom d (S.ρ x)) (hn : 0 ≤ n) :
    G.Sym ⊤ f x (fun _ ↦ S.R / d) (w (x 0)) := /-impl-/
  hf.sym hs (.punct hs hx hd hsmall hr hn)

theorem sym_punct_low {j : ℕ} (hx : Ev (x ∈ S.wedge ∩ S.punct)) (hn : j ≤ n) :
    G.Sym j f x (fun _ ↦ S.R) (w (x 0)) := /-impl-/
  hf.sym hs (.low hs hx hn)

end SplitAt

theorem SplitPlotAt.sym_low {f B : ℋ (X a → X 4 → E)} (hf : SplitPlotAt G S k n w pc f B p x M)
    (hs : GoodSlow G S) {j : ℕ} (hx : Ev (x ∈ S.wedge)) (hk : j ≤ k) (hn : j ≤ n) :
    G.Sym j (uncurry f) (p, x)
      (Sum.elim (pc (x 0)) fun _ ↦ S.R) (w (x 0)) M.left := /-impl-/ by
  by_cases hp : Ev (x ∈ S.punct)
  · exact hf.sym_punct_low hs (hx.and hp) hn
  have hu : Ev (x ∈ S.under) := by
    evt [Ev.not_iff.mpr hp, hs.under_axis] with hp ha
    rw [axis_of_not hp]
    exact ha _
  have hz : Ev (x ∈ S.zone) := hu.mono (·.1)
  refine ((hf.regular hz).lower le_top).via_thick ((hf.uc hx).lower hk)
    (u := univ ×ˢ S.under) ?_ ?_
  · evt [hu, hs.under_dense] with hu hd
    rw [interior_prod_eq, closure_prod_eq]
    exact ⟨by simp, hd hu⟩
  · evt [hf.agrees, hu] with he hu
    exact (he hu).mono fun _ e hz ↦ (e hz.2).symm

variable {f B : ℋ (X 4 → E)}

namespace Split
variable (hf : Split G S k n w f) (hs : GoodSlow G S)
include hf hs

theorem sym_far (hx : Ev (x ∈ S.wedge)) (hfar : G.Dom (1 : ℋ ℝ) ‖S.rel x‖) :
    G.Sym ⊤ f x (fun _ ↦ S.R) (w (x 0)) := /-impl-/
  hf.elim fun _ hf ↦ (hf x).sym_far hs hx hfar

theorem sym_punct {d : ℋ ℝ} (hx : Ev (x ∈ S.wedge))
    (hd : Ev (0 < d)) (hsmall : G.Dom d 1)
    (hr : Ev (x ∈ S.active) → G.Dom d (S.ρ x)) (hn : 0 ≤ n) :
    G.Sym ⊤ f x (fun _ ↦ S.R / d) (w (x 0)) := /-impl-/
  hf.elim fun _ hf ↦ (hf x).sym_punct hs hx hd hsmall hr hn

theorem sym_punct_low {j : ℕ} (hx : Ev (x ∈ S.wedge ∩ S.punct)) (hn : j ≤ n) :
    G.Sym j f x (fun _ ↦ S.R) (w (x 0)) := /-impl-/
  hf.elim fun _ hf ↦ (hf x).sym_punct_low hs hx hn

theorem sym_low {j : ℕ} (hx : Ev (x ∈ S.wedge)) (hk : j ≤ k) (hn : j ≤ n) :
    G.Sym j f x (fun _ ↦ S.R) (w (x 0)) := /-impl-/
  hf.elim fun _ hf ↦
    ((hf.plot_const (p := (0 : ℋ (X 0))) (pc := 0) (M := ⊤) x).sym_low hs hx hk hn).onFiber

end Split

/-! ## Changing witnesses -/

/-- Taylor gain from vertical distance when the field vanishes under.
`_hR` (usual slow-cap regime) retained for API compatibility; proof doesn't need it. -/
theorem GoodSlow.flat_bd {R : ℋ ℝ} {j : ℕ} (hs : GoodSlow G S)
    (_hR : Ev (1 ≤ R))
    (hB : ∀ y : ℋ (X 4), Ev (y ∈ S.zone) →
      G.Sym (k + j) B y (fun _ ↦ R) (w (y 0)))
    (hz : Ev (EqOn B 0 S.under))
    (hx : Ev (x ∈ S.zone)) (d : ℋ ℝ) (hd : G.Dom (S.ρ x) d) (hv : G.Dom (S.v x) d) :
    G.Sym k B x (fun _ ↦ R) (w (x 0) * (R * d)^j) := /-impl-/ by
  evrw [hs.zone] at hx
  refine hs.toTidy.vertical_gain hx ?_ ?_ hd hv
  · intro y e hy
    evrw [← e]
    evrw [← hs.zone] at hy
    exact hB y hy
  · evt [hs.under_dense, hs.zone, hs.under, hz] with h z u hz
    intro y _ hc hl
    have hy : y ∈ S.under := by rw [u, z]; exact ⟨hc, hl⟩
    exact closure_mono (interior_mono (show S.under ⊆ {z | B z = 0} from hz)) (h hy)

/-- Flatness. Typically applied to difference of two regular witnesses; the
gain carries over to comoving boxes via `GoodSlow.to_box`. -/
theorem GoodSlow.flat (hs : GoodSlow G S)
    (hB : ∀ y : ℋ (X 4), Ev (y ∈ S.zone) →
      G.Sym ⊤ B y (fun _ ↦ S.R) (w (y 0)))
    (hz : Ev (EqOn B 0 S.under))
    (hx : Ev (x ∈ S.zone)) (d : ℋ ℝ) (hd : G.Dom (S.ρ x) d) (hv : G.Dom (S.v x) d)
    (j : ℕ) :
    G.Sym ⊤ B x (fun _ ↦ S.R) (w (x 0) * (S.R * d)^j) := /-impl-/ by
  apply hs.flat_bd hs.one_le _ hz hx d hd hv
  exact fun y hy ↦ (hB y hy).lower le_top

/-- Any regular symbol B agreeing under can replace the witness,
at the expense of slow derivatives (`⌈n⌉₊` powers of R). -/
theorem Split.replace (hf : Split G S k n w f) (hs : GoodSlow G S)
    (hB : ∀ y : ℋ (X 4), Ev (y ∈ S.zone) →
      G.Sym ⊤ B y (fun _ ↦ S.R) (w (y 0)))
    (he : Ev (EqOn f B S.under)) :
    Splits G S k n (fun t ↦ w t * S.R ^ ⌈n⌉₊) f B := /-impl-/ by
  obtain ⟨C, hf⟩ := hf
  have hflat : Ev (EqOn (C-B) 0 S.under) := by
    evt [hf.agrees, he] with a b
    exact fun z hz ↦ sub_eq_zero.mpr ((a hz).symm.trans (b hz))
  intro x
  have hw : G.Dom (w (x 0)) (w (x 0) * S.R ^ ⌈n⌉₊) := by dominance only [hs.one_le]
  refine ⟨(hf x).uc, (hf x).smooth,
    fun h ↦ ((hf x).ordinary h).mono hw,
    fun h ↦ (hB x h).mono hw, he.mono fun he hx ↦ he hx, ?_⟩
  intro hx
  have ha : Ev (x ∈ S.active) := hx.mono (·.1)
  have hz : Ev (x ∈ S.zone) := ha.mono (·.1)
  have hi := hs.flat (fun y hy ↦ ((hf y).regular hy).sub (hB y hy))
    hflat hz _ .refl (hs.v_dom ha) ⌈n⌉₊
  have hb := (hs.to_box hx (hi.cost (by intro i; dominance only [hs.cost_lo hx i]))).cost
    (hs.cap_lo hx)
  refine ((((hf x).tail hx).mono (hw.mul_right _)).add (hb.mono ?_)).congr ?_
  · dominance only [hs.rho_pos hx, hs.rho_le hz, Nat.le_ceil n]
  · exact .all <| Eventually.of_forall fun _ ↦ (sub_add_sub_cancel ..).symm

/-! ## Saturation -/

@[sat_rule] theorem sat_splitAt {K : Scale} :
    Sat fun z : ℋ (Slow × ℝ × (ℝ → ℝ) × (X 4 → E) × (X 4 → E) × X 4) =>
      SplitAt K.g z.1 k z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := /-impl-/ by
  sati

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
