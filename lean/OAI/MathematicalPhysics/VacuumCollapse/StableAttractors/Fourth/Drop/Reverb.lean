module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

/-!
# Two calculus helpers for detachment

1. Comparing modulo negligible. Qualified comparison (`Reverb`)
   includes moderateness of derivatives and so allows composition.
   For moving between raw fields and smoothed versions, through
   changes of coordinates. We can freely transfer symbol estimates
   (with non-negligible budgets).
2. Two tiers of reserve (`Reserve`): ordinary bounds through order n,
   and power bounds with a cap through all orders. By squaring the cap
   (of size at least 1) we can spend up to n/2 derivatives for free.
   We also use a version without value bounds (`Drift`), for charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance

open scoped Accelerate

/-! ## Reverb -/

section

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Scale}

/-- Flexible comparison: two local fields have the same jets modulo
negligible, and derivatives are moderate. The two points need not coincide.
Values must still agree modulo negligible but needn't be moderate
(e.g., we may be at a huge time). -/
structure Reverb (K : Scale) (f : ℋ (E → F)) (x : ℋ E)
    (f' : ℋ (E → F)) (x' : ℋ E) : Prop where
  uc : UCAt ⊤ f x
  uc' : UCAt ⊤ f' x'
  jet (w : List ι) : K.Negl (pds w f x - pds w f' x')
  modt (w : List ι) (_ : w ≠ []) : K.Modt (pds w f x)

namespace Reverb

variable {f f' : ℋ (E → F)} {x x' : ℋ E}

theorem val (h : Reverb K f x f' x') : K.Negl (f x - f' x') := h.jet []

theorem symm (h : Reverb K f x f' x') : Reverb K f' x' f x :=
  ⟨h.uc', h.uc, fun w => (h.jet w).symm, fun w hw => (h.modt w hw).transfer (h.jet w).symm⟩

theorem trans {f'' : ℋ (E → F)} {x'' : ℋ E} (h : Reverb K f x f' x')
    (h' : Reverb K f' x' f'' x'') : Reverb K f x f'' x'' :=
  ⟨h.uc, h'.uc', fun w => (h.jet w).trans (h'.jet w), h.modt⟩

open Topology in
theorem germ {f'' : ℋ (E → F)} (h : Reverb K f x f' x')
    (e : Ev (f'' =ᶠ[𝓝 x'] f')) : Reverb K f x f'' x' :=
  ⟨h.uc, h.uc'.congr e, fun w =>
    (h.jet w).congr (by evt [e]; rw [pds_congr w e]), h.modt⟩

theorem pd (h : Reverb K f x f' x') (i : ι) : Reverb K (pd i f) x (pd i f') x' := by
  refine ⟨h.uc.pd i le_top, h.uc'.pd i le_top, ?_, ?_⟩
  · intro w
    simpa only [pds_snoc] using h.jet (w ++ [i])
  · intro w _
    simpa only [pds_snoc] using h.modt (w ++ [i]) (by simp)

section

variable {a b : ℋ F}

private structure Pair (K : Scale) (a b : ℋ F) : Prop where
  close : K.Negl (a - b)
  modt : K.Modt a

section
omit [NormedSpace ℝ F]

private theorem Pair.congr {a' b' : ℋ F} (h : Pair K a b) (ea : Ev (a = a'))
    (eb : Ev (b = b')) : Pair K a' b' :=
  ⟨h.close.congr (by evt [ea, eb]; rw [ea, eb]), h.modt.congr ea⟩

private theorem Pair.add {a' b' : ℋ F} (h : Pair K a b) (h' : Pair K a' b') :
    Pair K (a + a') (b + b') :=
  ⟨(h.close.add h'.close).congr (Ev.all (add_sub_add_comm ..).symm), h.modt.add h'.modt⟩

private theorem Pair.list {A : Type} {a b : ℋ (A → F)} {w : List A}
    (h : ∀ j ∈ w, Pair K (a j) (b j)) : Pair K (w.map a).sum (w.map b).sum := by
  induction w with
  | nil => exact ⟨Scale.Negl.refl, Scale.Modt.zero⟩
  | cons j w ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h j (by simp)).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

private theorem Pair.sum {A : Type} {a b : ℋ (A → F)} (w : Finset A)
    (h : ∀ j, Pair K (a j) (b j)) : Pair K (w.sum a) (w.sum b) := by
  simp_rw [← Finset.sum_map_toList]
  exact Pair.list fun j _ => h j

end

private theorem Pair.smul {s t : ℋ ℝ} (p : Pair K s t) (h : Pair K a b) :
    Pair K (s • a) (t • b) := by
  have e : Ev (s • a - t • b = (s-t) • a + t • (a-b)) := by
    evt []; rw [sub_smul, smul_sub, sub_add_sub_cancel]
  exact ⟨by dominance only [e, p.close, p.modt, h.close, h.modt],
    by dominance only [p.modt, h.modt]⟩

private theorem Pair.clm (h : Pair K a b) (L : F →L[ℝ] G) :
    Pair K (L a) (L b) :=
  ⟨(h.close.fixL L).congr (Ev.all (map_sub ..)), h.modt.fixL L⟩

end

section Composition

variable [Axes F κ] [Fintype κ] {g g' : ℋ (F → G)}

-- Chain-rule recursion for a nonempty jet of a composite: terms are
-- products of an inner derivative and a lower-order jet of a composite
-- with differentiated outer function. Every factor is moderate.

private theorem composite
    (hg : Reverb K g (f x) g' (f' x')) (hf : Reverb K f x f' x')
    (w : List ι) (hw : w ≠ []) :
    Pair K (pds w (g ∘ f) x) (pds w (g' ∘ f') x') := by
  induction w using (measure List.length).wf.induction generalizing g g' with
  | _ w ih =>
    cases w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton w i =>
      refine Pair.congr ?_
        (((hg.uc _ le_top).and (hf.uc _ le_top)).mono fun h =>
          (pds_comp_snoc w i h.1 h.2).symm)
        (((hg.uc' _ le_top).and (hf.uc' _ le_top)).mono fun h =>
          (pds_comp_snoc w i h.1 h.2).symm)
      refine Pair.sum _ fun j => Pair.list ?_
      rintro ⟨u, v⟩ hv
      have shorter : v.length < (w ++ [i]).length := by
        have := (splits_perm hv).length_eq
        simp only [List.length_append, List.length_singleton] at this ⊢
        omega
      refine Pair.smul (Pair.clm ⟨hf.jet _, hf.modt _ (by simp)⟩ _) ?_
      by_cases z : v = []
      · subst v; exact ⟨hg.jet [j], hg.modt [j] (by simp)⟩
      · exact ih v shorter (hg.pd j) z

theorem comp (hg : Reverb K g (f x) g' (f' x')) (hf : Reverb K f x f' x') :
    Reverb K (g ∘ f) x (g' ∘ f') x' := by
  refine ⟨hg.uc.comp hf.uc, hg.uc'.comp hf.uc', ?_,
    fun w hw => (composite hg hf w hw).modt⟩
  intro w
  by_cases z : w = []
  · subst w; exact hg.val
  · exact (composite hg hf w z).close

end Composition

theorem prod {g g' : ℋ (E → G)} (h : Reverb K f x f' x') (g₀ : Reverb K g x g' x') :
    Reverb K (fun z => (f z, g z)) x (fun z => (f' z, g' z)) x' := by
  refine ⟨h.uc.prod g₀.uc, h.uc'.prod g₀.uc', fun w => ?_, fun w hw => ?_⟩
  · apply ((h.jet w).prodMk (g₀.jet w)).congr
    evt [h.uc w.length le_top, g₀.uc w.length le_top, h.uc' w.length le_top, g₀.uc' w.length le_top]
      with a b c d
    rw [pds_prod _ a b, pds_prod _ c d]; rfl
  · apply ((h.modt w hw).prodMk (g₀.modt w hw)).congr
    evt [h.uc w.length le_top, g₀.uc w.length le_top] with a b
    rw [pds_prod _ a b]

private theorem uc_sub {g : ℋ (E → F)} (hf : UCAt ⊤ f x) (hg : UCAt ⊤ g x) :
    UCAt ⊤ (fun z => f z - g z) x := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

private theorem jet_sub {g : ℋ (E → F)} (w : List ι) (hf : UCAt ⊤ f x) (hg : UCAt ⊤ g x) :
    Ev (pds w (fun z => f z - g z) x = pds w f x - pds w g x) := by
  evt [hf w.length le_top, hg w.length le_top] with a b
  exact pds_sub w a b

theorem sub {g g' : ℋ (E → F)} (h : Reverb K f x f' x') (g₀ : Reverb K g x g' x') :
    Reverb K (fun z => f z - g z) x (fun z => f' z - g' z) x' := by
  refine ⟨uc_sub h.uc g₀.uc, uc_sub h.uc' g₀.uc', ?_, ?_⟩
  · intro w
    apply ((h.jet w).sub (g₀.jet w)).congr
    evt [jet_sub w h.uc g₀.uc, jet_sub w h.uc' g₀.uc'] with a b
    rw [a, b, sub_sub_sub_comm]
  · intro w hw
    exact ((h.modt w hw).sub (g₀.modt w hw)).congr ((jet_sub w h.uc g₀.uc).mono fun e => e.symm)

/-- Mild jets (unrestricted value). -/
abbrev Mild (K : Scale) (f : ℋ (E → F)) (x : ℋ E) := Reverb K f x f x

theorem mild (h : Reverb K f x f' x') : Mild K f x := h.trans h.symm

theorem refl (u : UCAt ⊤ f x) (m : ∀ w : List ι, w ≠ [] → K.Modt (pds w f x)) :
    Mild K f x := ⟨u, u, fun _ => Scale.Negl.refl, m⟩

/-- A common-point comparison via a discrepancy field. -/
theorem glue (h : Mild K f x) (u : UCAt ⊤ f' x)
    (m : ∀ w : List ι, K.Negl (pds w (f - f') x)) : Reverb K f x f' x :=
  ⟨h.uc, u, fun w => (m w).congr (jet_sub w h.uc u), h.modt⟩

private theorem deriv_modt [Fintype ι]
    (h : ∀ i : ι, K.Modt (StableAttractors.pd i f x)) : K.Modt (fderiv ℝ f x) := by
  simp_rw [← sum_columnL_pd]
  exact .sum _ fun i _ => (h i).fixL _

/-- Jets at negligibly close points agree modulo negligible if derivatives
are moderate on the monad. -/
theorem motion [Fintype ι] (h : ∀ y : ℋ E, K.Negl (y-x) → Mild K f y)
    (e : K.Negl (x-x')) : Reverb K f x f x' := by
  have a := h x Scale.Negl.refl
  refine ⟨a.uc, (h x' e.symm).uc, ?_, a.modt⟩
  intro w
  apply Scale.Negl.symm
  apply Scale.monad_mvt_negl (f' := fderiv ℝ (pds w f)) _ e.symm
  intro y hy
  have g := h y hy
  refine ⟨?_, deriv_modt fun i => g.modt (i :: w) (by simp)⟩
  exact ((g.uc.pds (l := 1) w le_top).diff le_rfl).mono fun a => a.hasFDerivAt

variable {c : ℋ (ι → ℝ)} {s : ℋ ℝ} {P : Gauge} {n : ℕ∞} {m : Mask ι}

theorem mild_drift (h : K.g.Drift ⊤ f x c s)
    (hs : K.Modt s) (hc : ∀ i, K.Modt (c i)) : Mild K f x := by
  have cost (w : List ι) : K.Modt (w.map c).prod := by
    induction w with
    | nil => simp only [List.map_nil, List.prod_nil]; dominance only
    | cons i w ih => simp only [List.map_cons, List.prod_cons]; exact (hc i).mul ih
  exact refl h.uc fun w hw => by dominance only [hs, cost w, h.bound w hw le_top]

theorem damp (h : Reverb K f x f' x')
    (hs : ¬ K.Negl s) (hc : ∀ i, ¬ K.Negl (c i))
    (w : List ι) :
    P.Dom (pds w f x - pds w f' x') (s * (w.map c).prod) := by
  have a : ¬ K.Negl (w.map c).prod := by
    induction w with
    | nil => simp only [List.map_nil, List.prod_nil]; dominance only
    | cons i w ih => simp only [List.map_cons, List.prod_cons]; dominance only [hc i, ih]
  apply Gauge.Dom.of_ordinary
  dominance only [a, hs, h.jet w]

/-- Transfer symbol estimates. -/
theorem sym (h : Reverb K f x f' x')
    (g : P.Sym n f x c s m) (hs : ¬ K.Negl s) (hc : ∀ i, ¬ K.Negl (c i)) :
    P.Sym n f' x' c s m := by
  refine ⟨h.uc'.lower le_top, fun w l hm => ?_⟩
  dominance only [g.bound w l hm, h.damp (P := P) hs hc w]

/-- For a common-point comparison, the difference passes any symbol
test with non-negligible budgets. -/
theorem mute (h : Reverb K f x f' x)
    (hs : ¬ K.Negl s) (hc : ∀ i, ¬ K.Negl (c i)) :
    P.Sym n (f - f') x c s m :=
  ⟨(uc_sub h.uc h.uc').lower le_top,
    fun w _ _ => (h.damp hs hc w).congr ((jet_sub w h.uc h.uc').mono fun e => e.symm)⟩

end Reverb

end

/-! ## Reserve -/

open Ep (K)
open Gauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y : ℋ (X 4)} {a b s : ℋ ℝ}

/-- An isotropic estimate with two tiers: ordinarily with derivative
cap 1 through order n; in powers with cap a through all orders. -/
structure Reserve (n : ℕ) (a : ℋ ℝ) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) (s : ℋ ℝ) :
    Prop where
  low : ordinary.Sym n f x (fun _ => 1) s
  high : K.g.Sym ⊤ f x (fun _ => a) s

namespace Reserve

variable {n l : ℕ} {f : ℋ (X 4 → E)}

lemma move (h : Reserve n a f x s) (hl : l ≤ n) (hab : K.g.Dom a b) :
    Reserve l b f x s :=
  ⟨h.low.lower (by exact_mod_cast hl), h.high.cost (fun _ => hab)⟩

lemma from_drift (lo : ordinary.Drift n f x (fun _ => 1) s)
    (hi : K.g.Drift ⊤ f x (fun _ => a) s)
    (ha : K.g.Dom (1 : ℋ ℝ) a) (hb : K.g.Dom (a^2) b)
    (u : List (Fin 4)) (ne : u ≠ []) (hu : l + 2*u.length ≤ n) :
    Reserve l b (pds u f) x s := by
  have short {w} (hw : w.length + u.length ≤ n) : ordinary.Dom (pds w (pds u f) x) s := by
    simpa [pds_append] using lo.bound (w ++ u) (by simp [ne])
      (by rw [Nat.cast_le, List.length_append]; exact hw)
  refine ⟨⟨hi.uc.pds u le_top, fun w h _ => ?_⟩, ⟨hi.uc.pds u le_top, fun w _ _ => ?_⟩⟩
  · rw [Nat.cast_le] at h
    simpa using short (w := w) (by omega)
  · simp only [List.map_const', List.prod_replicate]
    by_cases h : u.length ≤ w.length
    · have g := hi.bound (w ++ u) (by simp [ne]) le_top
      simp only [pds_append, List.map_const', List.prod_replicate, List.length_append] at g
      dominance only [ha, hb, h, g]
    · dominance only [ha, hb, short (w := w) (by omega)]

/-- Spend part of the low reserve, at the cost of squaring the cap. -/
lemma pdList (h : Reserve n a f x s) (ha : K.g.Dom (1 : ℋ ℝ) a)
    (hb : K.g.Dom (a^2) b) (w : List (Fin 4))
    (hw : l + 2*w.length ≤ n) :
    Reserve l b (pds w f) x s := by
  by_cases z : w = []
  · subst w; exact h.move (by simpa using hw) (by dominance only [ha, hb])
  · exact from_drift h.low.drift h.high.drift ha hb w z hw

lemma jacobian {f : ℋ (X 4 → X 4)}
    (lo : ordinary.Drift n f x (fun _ => 1) s)
    (hi : K.g.Drift ⊤ f x (fun _ => a) s)
    (ha : K.g.Dom (1 : ℋ ℝ) a) (hb : K.g.Dom (a^2) b) (hn : l+2 ≤ n) :
    Reserve l b (jac f) x s :=
  have col (j) : Reserve l b (pd j f) x s := from_drift lo hi ha hb [j] (by simp) hn
  ⟨Sym.pi fun i => Sym.pi fun j => (col j).low.apply i,
    Sym.pi fun i => Sym.pi fun j => (col j).high.apply i⟩

lemma reverb {g : ℋ (X 4 → E)} (h : Reserve n a f x s)
    (e : Reverb K f x g y) (ha : ¬K.Negl a) (hs : ¬K.Negl s) :
    Reserve n a g y s :=
  ⟨e.sym h.low hs (fun _ => by dominance), e.sym h.high hs (fun _ => ha)⟩

lemma mild (h : Reserve n a f x s) (ha : K.Modt a) (hs : K.Modt s) :
    Reverb.Mild K f x :=
  Reverb.mild_drift h.high.drift hs fun _ => ha

end Reserve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
