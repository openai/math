module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch.CalcWatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafeExtras

/-!
# Observation calculus

Algebra and chain rule for observing derivatives from a moving point
(see `Calc.Watch` for motivation). In particular:

* `Step.comp`, `Jet.comp`: compose fields (in the spatial slot)
  with free spatial costs on the outside and size 1 on the inside.
  The outer observer is the inner observer pushed along the inner field;
  no need to control that pushforward as a symbol.
* Likewise `Mobile.comp`, `Stock.comp` with tame bounds on observations.
  `Stock.smooth`: preserve stock under fixed smooth post-composition
  (through a safe set).

Proof pattern: treat Step first; upgrade to Jet by giving the value.
Treat Mobile and Stock via Step and Jet used at two regularities
(`.light` to see ordinary bounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch

set_option autoImplicit false

public section
noncomputable section
open scoped Accelerate

open Filter Topology Gauge

variable {P ι E F H α β : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {W : Watch P ι}
  {n m : ℕ} {f g : ℋ (P → E → F)} {x : ℋ (P → E)}
  {u v : ℋ (P → F)} {c : ℋ (α → ℝ)} {s t : ℋ ℝ}

/-! ## Values -/

/-- Observe continuity and ordinary bound only. -/
@[expose] def light (W : Watch P ι) : Watch P ι := { W with G := ordinary, k := 0 }

theorem Clean.light (h : W.Clean u) : W.light.View u 1 := by
  refine ⟨h.view.uc.lower bot_le, fun w hw _ => ?_⟩
  have : w = [] := by simpa [Watch.light] using hw
  subst w
  simpa [Watch.light] using h.tame

theorem Clean.of_light (hi : W.View u 1) (lo : W.light.View u 1) : W.Clean u :=
  ⟨hi, lo.val⟩

theorem Clean.congr (hu : W.Clean u) (e : Ev (v =ᶠ[𝓝 W.p] u)) : W.Clean v :=
  of_light (hu.view.congr e) (hu.light.congr e)

theorem Clean.const {z : ℋ F} (h : ordinary.Dom z 1) : W.Clean (fun _ => z) :=
  ⟨Sym.const h.of_ordinary, h⟩

theorem Clean.clm (hu : W.Clean u) (L : F →L[ℝ] H) : W.Clean (fun q => L (u q)) :=
  of_light (hu.view.clm L) (hu.light.clm L)

theorem Clean.fst {u : ℋ (P → F × H)} (hu : W.Clean u) : W.Clean (fun q => (u q).1) :=
  of_light hu.view.fst hu.light.fst

theorem Clean.snd {u : ℋ (P → F × H)} (hu : W.Clean u) : W.Clean (fun q => (u q).2) :=
  of_light hu.view.snd hu.light.snd

theorem Clean.apply [Fintype α] {u : ℋ (P → α → F)} (hu : W.Clean u) (i : α) :
    W.Clean (fun q => u q i) :=
  of_light (hu.view.apply i) (hu.light.apply i)

theorem Clean.neg (hu : W.Clean u) : W.Clean (fun q => -u q) :=
  of_light hu.view.neg hu.light.neg

theorem Clean.add (hu : W.Clean u) (hv : W.Clean v) : W.Clean (fun q => u q + v q) :=
  of_light (hu.view.add hv.view) (hu.light.add hv.light)

theorem Clean.sub (hu : W.Clean u) (hv : W.Clean v) : W.Clean (fun q => u q - v q) :=
  of_light (hu.view.sub hv.view) (hu.light.sub hv.light)

theorem Clean.prodMk {v : ℋ (P → H)} (hu : W.Clean u) (hv : W.Clean v) :
    W.Clean (fun q => (u q, v q)) :=
  of_light (hu.view.prodMk hv.view) (hu.light.prodMk hv.light)

theorem Clean.pi [Fintype α] {u : ℋ (P → α → F)} (h : ∀ i, W.Clean (fun q => u q i)) : W.Clean u :=
  ⟨Sym.pi fun i => (h i).view, Dom.pi fun i => (h i).tame⟩

section
variable [FiniteDimensional ℝ F] {S : Set F} {a : F → H}

theorem Clean.safe (h : W.Clean u) : ordinary.Safe Set.univ (u W.p) :=
  h.tame.safe_univ_ord

theorem Clean.smooth (hu : W.Clean u) (ha : COn W.k a S) (hs : ordinary.Safe S (u W.p)) :
    W.Clean (fun q => a (u q)) :=
  ⟨hu.view.smooth ha hs.liftFromOrdinary, hs.dom_of_continuousOn ha.continuousOn⟩

end

/-! ## Basic operations on observed jets -/

omit [NormedSpace ℝ P] [Axes P ι] in
theorem Reg.lower (h : W.Reg n f x) (hm : m ≤ n) : W.Reg m f x :=
  Ev.mono h fun e => e.mono fun _ t => t.lower (Nat.cast_le.mpr hm)

omit [NormedSpace ℝ P] [Axes P ι] in
theorem Reg.comp {g : ℋ (P → F → H)} (hg : W.Reg n g (fun q => f q (x q))) (hf : W.Reg n f x) :
    W.Reg n (fun q => g q ∘ f q) x :=
  Ev.mono (Ev.and hg hf) fun h => (h.1.and h.2).mono fun _ ⟨sg, sf⟩ => sg.chain sf

variable [Axes E α]

omit [NormedSpace ℝ P] [Axes P ι] in
theorem Reg.pd (h : W.Reg (n+1) f x) (i : α) : W.Reg n (fun q => pd i (f q)) x :=
  Ev.mono h fun e => e.mono fun _ t => t.pd i (by simp)

theorem Jet.step (h : W.Jet n f x c s) : W.Step n f x c s :=
  ⟨h.reg, fun w _ => h.view w⟩

theorem Jet.val (h : W.Jet n f x c s) : W.View (fun q => f q (x q)) s := by
  simpa using h.view [] (by simp)

theorem Step.jet (h : W.Step n f x c s) (hu : W.View (fun q => f q (x q)) s) :
    W.Jet n f x c s := by
  refine ⟨h.reg, fun w hw => ?_⟩
  by_cases hn : w = []
  · subst w
    simpa using hu
  · exact h.view _ hn hw

theorem Stock.mobile (h : W.Stock n f x) : W.Mobile n f x :=
  ⟨h.reg, fun w _ => h.clean w⟩

theorem Stock.val (h : W.Stock n f x) : W.Clean (fun q => f q (x q)) :=
  h.clean [] (by simp)

theorem Mobile.stock (h : W.Mobile n f x) (hu : W.Clean (fun q => f q (x q))) : W.Stock n f x := by
  refine ⟨h.reg, fun w hw => ?_⟩
  by_cases hn : w = []
  · subst w
    exact hu
  · exact h.clean _ hn hw

theorem Step.view_one (h : W.Step n f x 1 s) (w : List α) (hn : w ≠ []) (hw : w.length ≤ n) :
    W.View (fun q => pds w (f q) (x q)) s := by
  simpa only [Pi.one_def, List.prod_map_one, mul_one] using h.view w hn hw

theorem Mobile.step (h : W.Mobile n f x) : W.Step n f x 1 1 := by
  refine ⟨h.reg, fun w hn hw => ?_⟩
  simpa only [Pi.one_def, List.prod_map_one, mul_one] using (h.clean w hn hw).view

theorem Mobile.light (h : W.Mobile n f x) : W.light.Step n f x 1 1 := by
  refine ⟨h.reg, fun w hn hw => ?_⟩
  simpa only [Pi.one_def, List.prod_map_one, mul_one] using (h.clean w hn hw).light

theorem Mobile.of_light (hi : W.Step n f x 1 1) (lo : W.light.Step n f x 1 1) : W.Mobile n f x :=
  ⟨hi.reg, fun w hn hw => Clean.of_light (hi.view_one w hn hw) (lo.view_one w hn hw)⟩

theorem Jet.view_one (h : W.Jet n f x 1 s) (w : List α) (hw : w.length ≤ n) :
    W.View (fun q => pds w (f q) (x q)) s := by
  simpa only [Pi.one_def, List.prod_map_one, mul_one] using h.view w hw

theorem Stock.jet (h : W.Stock n f x) : W.Jet n f x 1 1 :=
  h.mobile.step.jet h.val.view

theorem Stock.light (h : W.Stock n f x) : W.light.Jet n f x 1 1 :=
  h.mobile.light.jet h.val.light

theorem Stock.of_light (hi : W.Jet n f x 1 1) (lo : W.light.Jet n f x 1 1) : W.Stock n f x :=
  ⟨hi.reg, fun w hw => Clean.of_light (hi.view_one w hw) (lo.view_one w hw)⟩

theorem Step.lower (hf : W.Step n f x c s) (hm : m ≤ n) : W.Step m f x c s :=
  ⟨hf.reg.lower hm, fun w hn hw => hf.view w hn (hw.trans hm)⟩

theorem Jet.lower (hf : W.Jet n f x c s) (hm : m ≤ n) : W.Jet m f x c s :=
  (hf.step.lower hm).jet hf.val

theorem Mobile.lower (hf : W.Mobile n f x) (hm : m ≤ n) : W.Mobile m f x :=
  of_light (hf.step.lower hm) (hf.light.lower hm)

theorem Stock.lower (hf : W.Stock n f x) (hm : m ≤ n) : W.Stock m f x :=
  of_light (hf.jet.lower hm) (hf.light.lower hm)

theorem Step.mono (hf : W.Step n f x c s) (h : W.G.Dom s t) : W.Step n f x c t :=
  ⟨hf.reg, fun w hn hw => (hf.view w hn hw).mono (h.mul_right _)⟩

theorem Jet.mono (hf : W.Jet n f x c s) (h : W.G.Dom s t) : W.Jet n f x c t :=
  (hf.step.mono h).jet (hf.val.mono h)

theorem Step.cost {d : ℋ (α → ℝ)} (hf : W.Step n f x c s) (h : ∀ i, W.G.Dom (c i) (d i)) :
    W.Step n f x d s :=
  ⟨hf.reg, fun w hn hw => (hf.view w hn hw).mono ((Dom.list_prod w fun i _ => h i).mul_left _)⟩

theorem Jet.cost {d : ℋ (α → ℝ)} (hf : W.Jet n f x c s) (h : ∀ i, W.G.Dom (c i) (d i)) :
    W.Jet n f x d s :=
  (hf.step.cost h).jet hf.val

theorem Step.congr_x {y : ℋ (P → E)} (hf : W.Step n f x c s) (e : Ev (y =ᶠ[𝓝 W.p] x)) :
    W.Step n f y c s :=
  ⟨Ev.mono (Ev.and hf.reg e) fun h =>
      (h.1.and h.2).mono fun _ ⟨a, b⟩ => by simpa only [b] using a,
    fun w hn hw => (hf.view w hn hw).congr (e.mono fun a => a.mono fun _ eq => congrArg _ eq)⟩

theorem Jet.congr_x {y : ℋ (P → E)} (hf : W.Jet n f x c s) (e : Ev (y =ᶠ[𝓝 W.p] x)) :
    W.Jet n f y c s :=
  (hf.step.congr_x e).jet (hf.val.congr (e.mono fun a => a.mono fun _ eq => congrArg _ eq))

theorem Mobile.congr_x {y : ℋ (P → E)} (hf : W.Mobile n f x) (e : Ev (y =ᶠ[𝓝 W.p] x)) :
    W.Mobile n f y :=
  of_light (hf.step.congr_x e) (hf.light.congr_x e)

theorem Stock.congr_x {y : ℋ (P → E)} (hf : W.Stock n f x) (e : Ev (y =ᶠ[𝓝 W.p] x)) :
    W.Stock n f y :=
  of_light (hf.jet.congr_x e) (hf.light.congr_x e)

theorem Step.congr (hf : W.Step n f x c s) (e : Ev (∀ᶠ q in 𝓝 W.p, g q =ᶠ[𝓝 (x q)] f q)) :
    W.Step n g x c s :=
  ⟨Ev.mono (Ev.and hf.reg e) fun h => (h.1.and h.2).mono fun _ a => a.1.congr a.2,
    fun w hn hw => (hf.view w hn hw).congr (e.mono fun a => a.mono fun _ => pds_congr w)⟩

theorem Jet.congr (hf : W.Jet n f x c s) (e : Ev (∀ᶠ q in 𝓝 W.p, g q =ᶠ[𝓝 (x q)] f q)) :
    W.Jet n g x c s :=
  (hf.step.congr e).jet (hf.val.congr (e.mono fun a => a.mono fun _ eq => eq.self_of_nhds))

theorem Mobile.congr (hf : W.Mobile n f x) (e : Ev (∀ᶠ q in 𝓝 W.p, g q =ᶠ[𝓝 (x q)] f q)) :
    W.Mobile n g x :=
  of_light (hf.step.congr e) (hf.light.congr e)

theorem Stock.congr (hf : W.Stock n f x) (e : Ev (∀ᶠ q in 𝓝 W.p, g q =ᶠ[𝓝 (x q)] f q)) :
    W.Stock n g x :=
  of_light (hf.jet.congr e) (hf.light.congr e)

/-! ## Linearity -/

theorem Step.clm (hf : W.Step n f x c s) (L : F →L[ℝ] H) : W.Step n (fun q y => L (f q y)) x c s :=
  ⟨Ev.mono hf.reg fun h => h.mono fun _ a => a.clm L,
    fun w hn hw => ((hf.view w hn hw).clm L).congr
      (Ev.mono (hf.reg.lower hw) fun h => h.mono fun _ a => pds_clm _ _ a)⟩

theorem Jet.clm (hf : W.Jet n f x c s) (L : F →L[ℝ] H) : W.Jet n (fun q y => L (f q y)) x c s :=
  (hf.step.clm L).jet (hf.val.clm L)

theorem Mobile.clm (hf : W.Mobile n f x) (L : F →L[ℝ] H) : W.Mobile n (fun q y => L (f q y)) x :=
  of_light (hf.step.clm L) (hf.light.clm L)

theorem Stock.clm (hf : W.Stock n f x) (L : F →L[ℝ] H) : W.Stock n (fun q y => L (f q y)) x :=
  of_light (hf.jet.clm L) (hf.light.clm L)

theorem Step.prodMk {g : ℋ (P → E → H)} (hf : W.Step n f x c s) (hg : W.Step n g x c s) :
    W.Step n (fun q y => (f q y, g q y)) x c s :=
  ⟨Ev.mono (Ev.and hf.reg hg.reg) fun h => (h.1.and h.2).mono fun _ a => a.1.prodMk a.2,
    fun w hn hw => ((hf.view w hn hw).prodMk (hg.view w hn hw)).congr
      (Ev.mono (Ev.and (hf.reg.lower hw) (hg.reg.lower hw)) fun h =>
        (h.1.and h.2).mono fun _ a => pds_prod _ a.1 a.2)⟩

theorem Jet.prodMk {g : ℋ (P → E → H)} (hf : W.Jet n f x c s) (hg : W.Jet n g x c s) :
    W.Jet n (fun q y => (f q y, g q y)) x c s :=
  (hf.step.prodMk hg.step).jet (hf.val.prodMk hg.val)

theorem Mobile.prodMk {g : ℋ (P → E → H)} (hf : W.Mobile n f x) (hg : W.Mobile n g x) :
    W.Mobile n (fun q y => (f q y, g q y)) x :=
  of_light (hf.step.prodMk hg.step) (hf.light.prodMk hg.light)

theorem Stock.prodMk {g : ℋ (P → E → H)} (hf : W.Stock n f x) (hg : W.Stock n g x) :
    W.Stock n (fun q y => (f q y, g q y)) x :=
  of_light (hf.jet.prodMk hg.jet) (hf.light.prodMk hg.light)

theorem Step.neg (hf : W.Step n f x c s) : W.Step n (fun q y => -f q y) x c s :=
  hf.clm (-ContinuousLinearMap.id ℝ F)

theorem Jet.neg (hf : W.Jet n f x c s) : W.Jet n (fun q y => -f q y) x c s :=
  hf.step.neg.jet hf.val.neg

theorem Mobile.neg (hf : W.Mobile n f x) : W.Mobile n (fun q y => -f q y) x :=
  of_light hf.step.neg hf.light.neg

theorem Stock.neg (hf : W.Stock n f x) : W.Stock n (fun q y => -f q y) x :=
  of_light hf.jet.neg hf.light.neg

theorem Step.add (hf : W.Step n f x c s) (hg : W.Step n g x c s) :
    W.Step n (fun q y => f q y + g q y) x c s :=
  (hf.prodMk hg).clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem Jet.add (hf : W.Jet n f x c s) (hg : W.Jet n g x c s) :
    W.Jet n (fun q y => f q y + g q y) x c s :=
  (hf.step.add hg.step).jet (hf.val.add hg.val)

theorem Mobile.add (hf : W.Mobile n f x) (hg : W.Mobile n g x) :
    W.Mobile n (fun q y => f q y + g q y) x :=
  of_light (hf.step.add hg.step) (hf.light.add hg.light)

theorem Stock.add (hf : W.Stock n f x) (hg : W.Stock n g x) :
    W.Stock n (fun q y => f q y + g q y) x :=
  of_light (hf.jet.add hg.jet) (hf.light.add hg.light)

theorem Step.sub (hf : W.Step n f x c s) (hg : W.Step n g x c s) :
    W.Step n (fun q y => f q y - g q y) x c s := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Jet.sub (hf : W.Jet n f x c s) (hg : W.Jet n g x c s) :
    W.Jet n (fun q y => f q y - g q y) x c s :=
  (hf.step.sub hg.step).jet (hf.val.sub hg.val)

theorem Mobile.sub (hf : W.Mobile n f x) (hg : W.Mobile n g x) :
    W.Mobile n (fun q y => f q y - g q y) x :=
  of_light (hf.step.sub hg.step) (hf.light.sub hg.light)

theorem Stock.sub (hf : W.Stock n f x) (hg : W.Stock n g x) :
    W.Stock n (fun q y => f q y - g q y) x :=
  of_light (hf.jet.sub hg.jet) (hf.light.sub hg.light)

/-! ## Constants, identity, spatial differentiation -/

theorem Step.const (u : ℋ (P → F)) : W.Step n (fun q _ => u q) x c s :=
  ⟨Ev.all (Eventually.of_forall fun _ => contDiffAt_const), fun w hn _ =>
    Sym.zero.congr (Ev.all (Eventually.of_forall fun _ => pds_const_of_ne_nil w hn _))⟩

theorem Mobile.const (u : ℋ (P → F)) : W.Mobile n (fun q _ => u q) x :=
  of_light (.const _) (.const _)

theorem Jet.const (hu : W.View u s) : W.Jet n (fun q _ => u q) x c s :=
  (Step.const u).jet hu

theorem Stock.const (hu : W.Clean u) : W.Stock n (fun q _ => u q) x :=
  (Mobile.const u).stock hu

theorem Step.id : W.Step n (fun _ y => y) x 1 1 := by
  refine ⟨Ev.all (Eventually.of_forall fun _ => contDiffAt_id), fun w hn _ => ?_⟩
  simp only [Pi.one_def, List.prod_map_one, one_mul]
  cases w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w i _ =>
    have e : pd i (fun y : E => y) = fun _ => axis E i := funext fun y => pd_of i (hasFDerivAt_id y)
    simp only [pds_snoc, e]
    by_cases hw : w = []
    · subst w
      exact Sym.fixed _
    · apply Sym.zero.congr
      exact Ev.all (Eventually.of_forall fun _ => pds_const_of_ne_nil w hw _)

theorem Mobile.id : W.Mobile n (fun _ y => y) x :=
  of_light .id .id

theorem Step.pd (h : W.Step (n+1) f x c s) (i : α) :
    W.Jet n (fun q => pd i (f q)) x c (s * c i) := by
  refine ⟨h.reg.pd i, fun w hw => ?_⟩
  simpa [pds_snoc, mul_comm, mul_left_comm, mul_assoc] using
    h.view (w ++ [i]) (by simp) (by simpa using hw)

theorem Step.pd_one (h : W.Step (n+1) f x 1 s) (i : α) :
    W.Jet n (fun q => StableAttractors.pd i (f q)) x 1 s := by
  simpa using h.pd i

theorem Mobile.pd (h : W.Mobile (n+1) f x) (i : α) : W.Stock n (fun q => pd i (f q)) x :=
  Stock.of_light (h.step.pd_one i) (h.light.pd_one i)

/-! ## Chain rule -/

theorem View.list_sum (w : List β) {u : ℋ (P → β → F)}
    (h : ∀ i ∈ w, W.View (fun q => u q i) s) : W.View (fun q => (w.map (u q)).sum) s := by
  induction w with
  | nil => exact Sym.zero
  | cons i w ih => exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem View.sum [Fintype β] {u : ℋ (P → β → F)} (h : ∀ i, W.View (fun q => u q i) s) :
    W.View (fun q => ∑ i, u q i) s :=
  Sym.sum (f := fun i q => u q i) _ fun i _ => h i

section
variable [Axes F β] [Fintype β] {g : ℋ (P → F → H)}

theorem Step.comp (hg : W.Step n g (fun q => f q (x q)) 1 s) (hf : W.Step n f x c 1) :
    W.Step n (fun q => g q ∘ f q) x c s := by
  induction n generalizing g with
  | zero =>
    refine ⟨hg.reg.comp hf.reg, fun w hn hw => ?_⟩
    simp [hn] at hw
  | succ n ih =>
    refine ⟨hg.reg.comp hf.reg, fun w hn hw => ?_⟩
    cases w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton w i _ =>
      -- Chain rule, then product rule: terms indexed by j (axis of F)
      -- and z (split of w); the two factors come from a coordinate of
      -- the inner derivative, and a lower-order composition with outer
      -- field ∂ⱼ g, respectively.
      refine Sym.congr ?_ (Ev.mono (Ev.and (hg.reg.lower hw) (hf.reg.lower hw))
        (fun h => (h.1.and h.2).mono fun _ a => pds_comp_snoc w i a.1 a.2))
      refine View.sum (fun j => View.list_sum _ fun z hz => ?_)
      have e := splits_perm hz
      simp only [List.length_append, List.length_singleton, ← e.length_eq] at hw
      have g' := hg.pd_one j
      have step := (ih g'.step (hf.lower (Nat.le_succ n))).jet g'.val
      have len : (z.1 ++ [i]).length ≤ n+1 := by
        rw [List.length_append, List.length_singleton]
        omega
      have l := (hf.view _ (by simp) len).coord j
      have r := step.view z.2 (by omega)
      refine (l.smul r).mono (Dom.refl.congr_right (Ev.all ?_))
      intro
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ← (e.map c).prod_eq, one_mul]
      ac_rfl

theorem Jet.comp (hg : W.Jet n g (fun q => f q (x q)) 1 s) (hf : W.Step n f x c 1) :
    W.Jet n (fun q => g q ∘ f q) x c s :=
  (hg.step.comp hf).jet hg.val

theorem Mobile.comp (hg : W.Mobile n g (fun q => f q (x q))) (hf : W.Mobile n f x) :
    W.Mobile n (fun q => g q ∘ f q) x :=
  of_light (hg.step.comp hf.step) (hg.light.comp hf.light)

theorem Stock.comp (hg : W.Stock n g (fun q => f q (x q))) (hf : W.Mobile n f x) :
    W.Stock n (fun q => g q ∘ f q) x :=
  of_light (hg.jet.comp hf.step) (hg.light.comp hf.light)

end

section
variable {a : F → H} {S : Set F} [FiniteDimensional ℝ F]

theorem Stock.smooth_base [Axes F β] (hu : W.Clean u)
    (hS : IsOpen S) (ha : COn ⊤ a S) (hs : ordinary.Safe S (u W.p)) :
    W.Stock n (fun _ => a) u := by
  refine ⟨?_, fun w _ => hu.smooth (fun _ h => (ha _ h).pds w le_top) hs⟩
  evt [hu.view.uc.continuous, hs.mem] with hc hm
  exact (hc.eventually (hS.mem_nhds hm)).mono fun _ h => (ha _ h).lower le_top

theorem Stock.smooth (hf : W.Stock n f x) (hS : IsOpen S) (ha : COn ⊤ a S)
    (hs : ordinary.Safe S (f W.p (x W.p))) : W.Stock n (fun q y => a (f q y)) x := by
  let := Axes.ofBasis (Module.finBasis ℝ F)
  exact (smooth_base hf.val hS ha hs).comp hf.mobile

theorem Stock.fixed (hf : W.Stock n f x) (ha : COn ⊤ a Set.univ) :
    W.Stock n (fun q y => a (f q y)) x :=
  hf.smooth isOpen_univ ha hf.val.safe

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Watch
