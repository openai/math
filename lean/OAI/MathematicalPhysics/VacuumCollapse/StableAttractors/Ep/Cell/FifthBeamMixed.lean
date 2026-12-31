module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMixedDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFlowCoefficients -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.Polar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRun -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcNeglExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Squarefree coefficients respect charge words

Results for solve (actual and comparison inputs), raw, and run
(including composition root to leg, charging at the root vertex).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section

-- begin internal

section
namespace Polar

open Fifth ER Scale
open Far (Charge Word)
open scoped Accelerate FastAdditive

/-! ## Comparing mixed coefficients

Twin disks: two sets of inputs indexed by Bool (false = original,
true = second); not to be confused with actual vs comparison
components within a solve. A weight ζ(s,w) on a multi-index and key
describes the sought coefficient scaling law between disks.

We prove just **one** invariant of the script: the inputs respecting
this law implies fields respecting it (mod negligible). Here ζ
must be multiplicative and subpower-bounded.

Specialization for degree: both grids are identical; use character
weights testing agreement with the predicted charge.
-/

abbrev Twin (ι : Type) := Bool × (ι → ℝ)

variable {ι κ E F : Type}

def Dom [Fintype ι] (b : ℋ (Twin ι)) := K.Bd 0 b.2

/-! ### The residual and its exact linear-algebra identities -/

section Δ

variable [Cur]
variable [AddCommGroup E] [Module ℂ E] [Module ℝ E]
variable [AddCommGroup F] [Module ℂ F] [Module ℝ F]
variable (s : Finset ι) (μ : ℂ)

/-- Residual in the law, for one coefficient. -/
def delta (g : Twin ι → E) : E :=
  K.mix (fun t => g (true, t)) s - μ • K.mix (fun t => g (false, t)) s

lemma delta_add (g h : Twin ι → E) :
    delta s μ (fun t => g t + h t) = delta s μ g + delta s μ h := by
  unfold delta
  rw [mix_add, mix_add, smul_add, add_sub_add_comm]

lemma delta_sum (t : Finset κ) (g : κ → Twin ι → E) :
    delta s μ (fun x => ∑ i ∈ t, g i x) = ∑ i ∈ t, delta s μ (g i) := by
  simp only [delta, mix_sum, Finset.smul_sum, Finset.sum_sub_distrib]

lemma delta_apply (g : Twin ι → κ → E) (i : κ) :
    delta s μ g i = delta s μ (fun t => g t i) := by
  simp only [delta, Pi.sub_apply, Pi.smul_apply, mix_apply]

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]

lemma delta_map (g : Twin ι → E) (L : E →ₗ[ℂ] F) :
    delta s μ (fun t => L (g t)) = L (delta s μ g) := by
  unfold delta
  rw [map_sub, map_smul, ← show (L.restrictScalars ℝ : E → F) = L from rfl,
    mix_map, mix_map]

lemma delta_linear (g : Twin ι → E) {L : E → F} (h : IsLinearMap ℂ L) :
    delta s μ (fun t => L (g t)) = L (delta s μ g) :=
  delta_map s μ g h.mk'

lemma delta_smul (g : Twin ι → E) (z : ℂ) :
    delta s μ (fun t => z • g t) = z • delta s μ g :=
  delta_linear (L := fun x : E => z • x) s μ g
    ⟨fun _ _ => smul_add .., fun _ _ => smul_comm ..⟩

end Δ

lemma delta_congr [Fintype ι] [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    {g h : ℋ (Twin ι → E)} {μ ν : ℋ ℂ}
    (he : ∀ t : ℋ (Twin ι), Dom t → Ev (g t = h t)) (he' : Ev (μ = ν))
    (s : Finset ι) : Ev (delta s μ g = delta s ν h) := by
  have k (b : Bool) :
      Ev (K.mix (fun t => g (b, t)) s = K.mix (fun t => h (b, t)) s) :=
    mix_congr (fun t ht => he (b, t) ht) s
  evt [k true, k false, he'] with k1 k2 k3
  rw [delta, k1, k2, k3]; rfl

/-- Multiplicative weights on pairs of a squarefree multi-index
and a key. -/
structure Weights (ι : Type) where
  ζ : Finset ι → ℋ (Word → ℂ)
  bd (s : Finset ι) (w : ℋ Word) : K.Bd 0 (ζ s w)
  one : Ev (ζ ∅ 0 = 1)
  mul [DecidableEq ι] {s t : Finset ι} (h : t ⊆ s) (v w : ℋ Word) :
    Ev (ζ s (v + w) = ζ t v * ζ (s \ t) w)

namespace Weights

variable (C : Weights ι)
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- Mixed relation at weight w. -/
def Matches (w : ℋ Word) (f : ℋ (Twin ι → E)) : Prop :=
  ∀ s, K.Negl (delta s (C.ζ s w) f)

namespace Matches
variable {C} {u v w : ℋ Word} {f g : ℋ (Twin ι → E)}

lemma congr [Fintype ι] (hf : C.Matches u f)
    (h : ∀ t : ℋ (Twin ι), Dom t → Ev (f t = g t)) (he : Ev (u = v)) :
    C.Matches v g := fun s =>
  (hf s).congr (delta_congr h (he.mono <| congrArg _) s)

lemma const (x : ℋ E) : C.Matches 0 (fun _ => x) := by
  classical
  intro s
  refine Negl.zero.congr ?_
  evt [C.one] with h
  rw [delta, mix_const]
  split
  · subst s; rw [h, one_smul, sub_self]
  · rw [smul_zero, sub_self]

lemma delta_bd [Fintype ι] {d : ℝ} (h : ∀ t : ℋ (Twin ι), Dom t → K.Bd d (f t)) (s : Finset ι) :
    K.Bd d (delta s (C.ζ s u) f) := by
  have k (b : Bool) : K.Bd d (K.mix (fun t => f (b, t)) s) :=
    mix_bd (f := fun t => f (b, t)) (fun t ht => h (b, t) ht) s
  unfold delta
  exact (k true).sub (((C.bd s u).smul (k false)).mono (by rw [zero_add]))

lemma of_negl [Fintype ι] (h : ∀ t : ℋ (Twin ι), Dom t → K.Negl (f t)) : C.Matches u f :=
  fun s d => delta_bd (fun t ht => h t ht d) s

lemma zero [Fintype ι] : C.Matches u (fun _ => (0 : E)) := of_negl (fun _ _ => Negl.zero)

lemma add (hf : C.Matches u f) (hg : C.Matches u g) :
    C.Matches u (fun t => f t + g t) := fun s =>
  ((hf s).add (hg s)).congr (Ev.all (delta_add ..).symm)

lemma smul [IsScalarTower ℝ ℂ E] {z : ℋ ℂ} (hf : C.Matches u f) (hz : K.Modt z) :
    C.Matches u (fun t => z • f t) := by
  intro s
  simp only [delta_smul]
  exact hz.smul_negl (hf s)

lemma hsum {s : ℋ (Finset κ)} {g : ℋ (κ → Twin ι → E)}
    (hs : K.Modt (s.card : ℋ ℝ))
    (hg : ∀ i : ℋ κ, Ev (i ∈ s) → C.Matches u (g i)) :
    C.Matches u (fun t => ∑ i ∈ s, g i t) := by
  intro a
  simp only [delta_sum]
  exact Negl.hsum hs fun i hi => hg i hi a

lemma sum {s : Finset κ} {g : ℋ (κ → Twin ι → E)}
    (hg : ∀ i ∈ s, C.Matches u (g i)) :
    C.Matches u (fun t => ∑ i ∈ s, g i t) := by
  intro a
  simp only [delta_sum]
  intro b
  exact Bd.sum s (fun i hi => hg i hi a b)

lemma approx [Fintype ι]
    (h : ∀ n : ℕ, ∃ g : ℋ (Twin ι → E), C.Matches u g ∧
      ∀ t : ℋ (Twin ι), Dom t → K.Bd (-n) (g t - f t)) :
    C.Matches u f := by
  intro s d
  obtain ⟨n, hn⟩ := exists_nat_gt (-d)
  obtain ⟨g, hg, k⟩ := h n
  have h1 : K.Bd d (delta s (C.ζ s u) (fun t => g t - f t)) :=
    delta_bd (fun t ht => (k t ht).mono (neg_le.mp hn.le)) s
  refine ((hg s d).sub h1).congr (Ev.all (fun [Cur] => ?_))
  rw [sub_eq_iff_eq_add, ← delta_add]
  simp

/-- Multiplicativity of the twin-grid invariant. This is the only
step using Leibniz on mixed coefficients. -/
lemma mul [Fintype ι] {f g : ℋ (Twin ι → ℂ)} (hf : C.Matches u f) (hg : C.Matches v g)
    (pf : ∀ b, K.GridPlot (fun t => f (b, t)))
    (pg : ∀ b, K.GridPlot (fun t => g (b, t))) :
    C.Matches (u + v) (fun t => f t * g t) := by
  classical
  intro s
  let F : ℋ (Bool → Finset ι → ℂ) := fun b a => K.mix (fun t => f (b, t)) a
  let G : ℋ (Bool → Finset ι → ℂ) := fun b a => K.mix (fun t => g (b, t)) a
  let P : ℋ (Bool → Finset ι → ℂ) := fun b a => F b a * G b (s \ a)
  let z : ℋ ℂ := C.ζ s (u + v)
  have k (b : Bool) : K.Negl (K.mix (fun t => f (b, t) * g (b, t)) s -
      ∑ a ∈ s.powerset, P b a) := (pf b).mix_mul (pg b) s
  have hz : K.Modt z := (C.bd s _).modt
  refine (k true).trans (Negl.trans ?_ (hz.smul_negl_sub (k false).symm))
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  intro d
  refine Bd.sum _ fun a ha => ?_
  have h1 : K.Negl (F true a - C.ζ a u * F false a) := hf a
  have h2 : K.Negl (G true (s \ a) - C.ζ (s \ a) v * G false (s \ a)) := hg _
  have k1 : K.Modt (F false a) := (pf false).mix_modt a
  have k2 : K.Modt (G true (s \ a)) := (pg true).mix_modt _
  refine (((h1.mul_modt k2).add (((C.bd a u).modt.mul k1).mul_negl h2)).congr ?_) d
  evt [C.mul (Finset.mem_powerset.mp ha) u v] with he
  dsimp only [z, P]
  rw [he, smul_eq_mul]
  ring

end Matches

/-! ### Feed and field invariants -/

/-- Lines testing plots on each grid. -/
structure Line (ι : Type) [Fintype ι] where
  side : Bool
  x : ℋ (ι → ℝ)
  y : ℋ (ι → ℝ)
  hx : K.Bd 0 x
  hy : K.Bd 0 y

variable [Fintype ι]

def Line.point [Cur] (l : Line ι) (t : ℝ) : Twin ι :=
  (l.side, l.x + t • l.y)

lemma Line.dom (l : Line ι) (t : ℋ ℝ) (ht : K.PlotDom .arc t) : Dom (l.point t) :=
  l.hx.add ((show K.Bd 0 t from ht).smul l.hy |>.mono (by rw [zero_add]))

variable [Epoch] {c : ℋ Cell} {q : ℋ Charge} {x : ℋ (X 4)} {e : ℝ}

/-- Invariant on traces, using weight for the projected word of each harmonic. -/
def Traces (c : ℋ Cell) (slots : ℋ (Finset Addr)) (u : ℋ (Twin ι → Feed)) : Prop :=
  ∀ j : ℋ Addr, Ev (j ∈ slots) → ∀ (n : ℋ ℤ) (y : ℋ (X 3)),
    C.Matches (c.note j n) (fun t => u t j n y)

/-- Twin grid of inputs suitable for polarization. -/
structure Driven (c : ℋ Cell) (slots : ℋ (Finset Addr)) (e b : ℝ)
    (u : ℋ (Twin ι → Feed)) : Prop where
  fed (t : ℋ (Twin ι)) : Dom t → Fed slots e b (u t)
  plots (l : Line ι) : FedPlots slots .arc (fun t => u (l.point t))
  traces : C.Traces c slots u

abbrev Input (c : ℋ Cell) (e : ℝ) := C.Driven c c.inputs e (20 + duration c)

abbrev FieldFamily (ι E : Type) := ℋ (Twin ι → Charge → X 4 → E)

def Bounded (c : ℋ Cell) (u : FieldFamily ι E) : Prop :=
  ∃ b, ∀ t : ℋ (Twin ι), Dom t → (view c).Env carrier 0.051 b (u t)

/-- Invariant: scaling law on field values, using weight factor for field key. -/
def Fields (c : ℋ Cell) (u : FieldFamily ι E) : Prop :=
  ∀ q : ℋ Charge, InBook q → ∀ x : ℋ (X 4), (view c).has x →
    C.Matches (c.key q) (fun t => u t q x)

variable {C} {u : FieldFamily ι E}

omit [NormedSpace ℂ E] in
lemma null_val {g : ℋ (X 4 → E)} (h : (view c).Null g)
    (hx : (view c).has x) : K.Negl (g x) :=
  fun b => (h.bd b).bare_val (d := view c) _ hx

-- With band control, get the law modulo Null (derivatives too).

lemma Fields.null [BeamOK] (hu : C.Fields c u) (bu : Bounded c u) (hq : InBook q) (s : Finset ι) :
    (view c).Null (delta s (C.ζ s (c.key q)) (fun t => u t q)) := by
  obtain ⟨b, h⟩ := bu
  have hb (k : Bool) : (view c).Band 0 0.051 b (K.mix (fun t => u (k, t) q) s) :=
    .mix (fun t ht => (h (k, t) ht).band q hq) _
  have hd := (hb true).sub (((hb false).const_smul (C.bd s (c.key q))).grow (by rw [zero_add]))
  refine ((view_reg c).mono (le_max_left ..)).null (hd.widen (le_max_right ..)).cap fun d =>
    (View.bd_bare (d := view c)).mpr (fun x hx => ?_)
  change K.Bd _ (delta s (C.ζ s (c.key q)) (fun t => u t q) x)
  simp only [delta_apply]
  exact hu q hq x hx s d

omit [Fintype ι] in
lemma fields_pi {u : ℋ (Twin ι → Entry)}
    (h : ∀ i, C.Fields c (fun t => piece (u t) i)) : C.Fields c u := by
  intro q hq x hx s b
  refine Bd.pi fun i => ?_
  simp only [delta_apply]
  exact h i q hq x hx s b

omit [Fintype ι] in
lemma Fields.piece {u : ℋ (Twin ι → Entry)} (h : C.Fields c u) (i : IdS) :
    C.Fields c (fun t => piece (u t) i) := by
  intro q hq x hx s b
  have := (h q hq x hx s b).coord i
  simp only [delta_apply] at this
  exact this

lemma Driven.feed [BeamOK] {v : ℋ (Twin ι → Feed)} (hv : C.Input c e v) :
    C.Fields c (fun t => c.liftIn (v t)) := by
  intro q _ x hx s
  let μ : ℋ ℂ := C.ζ s (c.key q)
  have h : K.Negl (c.liftIn (delta s μ v) q x) := by
    apply liftIn_negl hx
    intro i hi n hn y
    simp only [delta_apply]
    exact (hv.traces i hi n y).congr (fun _ _ => Ev.all rfl) (hn.mono Eq.symm) s
  refine h.congr ?_
  evt []
  rw [← delta_linear _ _ _ (liftIn_linear c), delta_apply, delta_apply]

lemma Fields.flow [BeamOK] {u : ℋ (Twin ι → Entry)} (hu : C.Fields c u) (bu : Bounded c u) :
    C.Fields c (fun t => c.primitive (u t)) := by
  intro q hq x hx s
  obtain ⟨L, hl, h0⟩ := primitive_linear hx q
  have h := h0 _ (hu.null bu hq s)
  simp only [← delta_map] at h
  obtain ⟨_, b⟩ := bu
  exact h.congr (delta_congr (fun t ht => (hl _ _ _ ((b t ht).band q hq)).mono Eq.symm)
    (Ev.all rfl) s)

lemma fields_pure {g : ℋ (Twin ι → X 4 → ℂ)}
    (h : ∀ x : ℋ (X 4), (view c).has x → C.Matches (c.key .lf) (fun t => g t x)) :
    C.Fields c (fun t => carrier.pure (g t)) := by
  intro q _ x hx
  rcases evsplit (q = carrier.lf) with he | he
  · exact (h x hx).congr
      (fun _ _ => he.mono (fun he => by dsimp; rw [Carrier.pure, ite_eq_left he]))
      (he.mono fun he => congrArg _ he.symm)
  · exact Matches.zero.congr
      (fun _ _ => he.mono (fun he => by dsimp; rw [Carrier.pure, ite_eq_right he]; rfl))
      (Ev.all rfl)

lemma fields_pure_const (h : ℋ (X 4 → ℂ)) :
    C.Fields c (fun _ => carrier.pure h) := by
  refine fields_pure (fun x _ => ?_)
  simp only [key, Far.Charge.word, Far.Recipe.proj_zero]
  exact Matches.const (h x)

variable {g h : ℋ (Twin ι → Scalar)}

lemma Fields.tool [BeamOK] (hg : C.Fields c g) (bg : Bounded c g) (p : Pel) :
    C.Fields c (fun t => carrier.pure (c.el p (g t .lf))) := by
  apply fields_pure
  intro x hx s
  have h := null_val ((elReady c).op_null p (hg.null bg (view_carrier c).low_mem s)) hx
  refine h.congr ?_
  evt []
  rw [← delta_map, delta_apply]
  rfl

omit [Epoch] in
/-- Passage of residual through derivatives. -/
lemma delta_pd {f : ℋ (Twin ι → X 4 → ℂ)}
    (hf : ∀ t : ℋ (Twin ι), Dom t → UCAt 1 (f t) x)
    (s : Finset ι) (μ : ℋ ℂ) (i : Fin 4) :
    Ev (pd i (delta s μ f) x = delta s μ (fun t => pd i (f t) x)) := by
  let m : ℋ (Bool → X 4 → ℂ) := fun b => K.mix (fun t => f (b, t)) s
  have hd (b : Bool) : Ev (DifferentiableAt ℝ (m b) x) :=
    (ucAt_mix (f := fun t => f (b, t)) (fun t ht => hf (b, t) ht) s).diff le_rfl
  have he (b : Bool) :
      Ev (pd i (m b) x = K.mix (fun t => pd i (f (b, t)) x) s) :=
    pd_mix (f := fun t => f (b, t)) (fun t ht => hf (b, t) ht) s i
  evt [hd true, hd false, he true, he false] with h1 h2 e1 e2
  change pd i (fun y => m true y - μ • m false y) x = delta _ _ _
  rw [delta, pd_sub _ (g := fun y => μ • m false y) h1 (h2.const_smul μ),
    pd_smul _ (differentiableAt_const _) h2,
    pd_const, zero_smul, zero_add, e1, e2]

lemma Fields.diff [BeamOK] (hg : C.Fields c g) (bg : Bounded c g) (i : Fin 4) :
    C.Fields c (fun t q => pd i (g t q)) := by
  intro q hq x hx s
  refine (null_val ((hg.null bg hq s).pd i) hx).congr ?_
  obtain ⟨_, b⟩ := bg
  exact delta_pd (fun t ht n _ => ((b t ht).band q hq).uc x hx n le_top) ..

def Smooth (c : ℋ Cell) (g : ℋ (Twin ι → Scalar)) : Prop :=
  ∀ l : Line ι, Plots c .arc (fun t => g (l.point t))

lemma Smooth.grid (pg : Smooth c g) (hq : InBook q) (hx : (view c).has x)
    (b : Bool) : K.GridPlot (fun t => g (b, t) q x) :=
  fun _ _ hu hv => pg ⟨b, _, _, hu, hv⟩ q hq x hx

variable [BeamOK]

/-- Product. On-Join, use multiplicativity. Off-Join the whole summand
is negligible (one input disallowed, or merger exactly zero). -/
lemma Fields.mul (hc : Ev c.Ok) (fg : C.Fields c g) (fh : C.Fields c h)
    (bg : Bounded c g) (bh : Bounded c h) (pg : Smooth c g) (ph : Smooth c h) :
    C.Fields c (fun t => carrier.mul K.val (g t) (h t)) := by
  intro q hq x hx
  have hcount := (view_carrier c).count.modt
  unfold Carrier.mul Carrier.zip
  refine Matches.hsum hcount fun p hp => Matches.hsum hcount fun r hr => ?_
  by_cases hj : K.Joins carrier p r q x
  · have hkey := (SceneOK.charges hc x hx).key_add hj
    have hh := (fg p hp x hx).mul (fh r hr x hx) (pg.grid hp hx) (ph.grid hr hx)
    exact (hh.smul (merge_modt hp hr hq hx)).congr (fun _ _ => Ev.all rfl) (hkey.mono Eq.symm)
  obtain ⟨_, bg⟩ := bg
  obtain ⟨_, bh⟩ := bh
  refine Matches.of_negl fun t ht => ?_
  have h0 := (bg t ht).merge_null (bh t ht) .left (view_carrier c) hp hr hq
  exact fun d => (h0.bd d).bare_val
    (d := (view c).restrict (fun x => ¬ K.Joins carrier p r q x)) x ⟨hx, hj⟩

variable {f : ℋ LF}

lemma script_smooth (hc : Ev c.Ok) (hf : BeamLF e f)
    (hg : Script c Dom (fun _ => f) (C.Input c e) (Tools c) g) :
    Smooth c g := fun l =>
  script_plot hc l.point l.dom
    (fun x hx => Plot.const ((hf.band c).bd.bare_val (d := view c) x hx).modt)
    (fun _ hu => hu.plots l) hg

/-- The script preserves our weighted relation. -/
lemma script_fields (hc : Ev c.Ok) (hf : BeamLF e f)
    (hg : Script c Dom (fun _ => f) (C.Input c e) (Tools c) @g) :
    C.Fields c g := by
  induction hg with
  | one => exact fields_pure_const _
  | input => exact fields_pure_const _
  | feed hu i => exact (Driven.feed hu).piece i
  | add _ _ _ _ pu pv => exact fun q hq x hx => (pu q hq x hx).add (pv q hq x hx)
  | diag _ _ hg pu =>
    obtain ⟨_, h⟩ := hg
    exact fun q hq x hx => (pu q hq x hx).smul (h q hq x hx).1.modt
  | mul ru rv hu hv pu pv =>
    exact Fields.mul hc pu pv ru rv (script_smooth hc hf hu) (script_smooth hc hf hv)
  | diff ru _ i pu => exact pu.diff ru i
  | @tool _ ru _ P hp pu =>
    change Tools c @P at hp
    obtain ⟨p, rfl⟩ := hp
    exact pu.tool ru p
  | @flow u ru _ i pu =>
    exact ((fields_pi pu).flow (env_of_ready ru)).piece i
  | approx _ _ close pu =>
    exact fun q hq x hx => Matches.approx fun n =>
      ⟨_, pu n q hq x hx, fun t ht => close n t ht q hq x hx⟩

/-! ### The invariant on generated fields -/

/-- Mixed relation at the level of the whole entry, modulo Null. -/
def Output (C : Weights ι) (c : ℋ Cell) (z : ℋ (Twin ι → Entry)) : Prop :=
  ∀ q : ℋ Charge, InBook q → ∀ s,
    (view c).Null (delta s (C.ζ s (c.key q)) z q)

lemma generated (hc : Ev c.Ok) (hf : BeamLF e f)
    {z : ℋ (Twin ι → Entry)}
    (hz : Generated c Dom (fun _ => f) (C.Input c e) (Tools c) z) :
    C.Output c z := by
  have fz : C.Fields c z := fields_pi (fun i => script_fields hc hf (hz i).2)
  have bz := env_of_ready (fun i => (hz i).1)
  intro q hq s
  simp only [delta_apply]
  exact fz.null bz hq s

omit [Fintype ι] in
lemma Output.give {z : ℋ (Twin ι → Entry)} (hz : C.Output c z) (hc : Ev c.Ok) :
    C.Traces c c.slots (fun t => c.give (z t)) := by
  intro i hi n y s
  have h : K.Vanish (c.give (delta s (C.ζ s (c.note i n)) z) i n) := by
    apply give_negl hc hi
    intro q hq hn x hx
    exact (null_val (hz q hq s) hx).congr (by evt [hn]; rw [hn]; rfl)
  refine (h y).congr ?_
  evt []
  rw [← delta_linear _ _ _ (give_linear c), delta_apply, delta_apply, delta_apply]

/-! ### Solve and composition through root interaction and leg -/

open CellOps

variable {u v : ℋ (Twin ι → Feed)}

lemma Driven.solve (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : C.Input c e u) (hv : C.Input c e v)
    (r : FieldTag) : C.Output c (fun t => c.solve f (u t) (v t) r) :=
  generated hc hf (solve_generated hc (fun _ _ => hf) hu.fed hv.fed hu hv
    (fun p => ⟨p, rfl⟩) r)

lemma Driven.raw (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : C.Input c e u) :
    C.Output c (fun t => c.raw f (u t)) :=
  generated hc hf (raw_generated hc (fun _ _ => hf) hu.fed hu)

omit [BeamOK] in
lemma Traces.pumps (hu : C.Traces c.root c.root.inputs u) :
    C.Traces c.root c.root.inputs (fun t => c.pumps (u t)) := by
  intro i hi n y
  rcases cases_pumps c i with h | h
  · exact (hu i hi n y).congr (fun _ _ => by evt [h]; rw [h]) (Ev.all rfl)
  · exact Matches.zero.congr (fun _ _ => by evt [h]; rw [h]; rfl) (Ev.all rfl)

lemma Traces.via (hc : Ev c.Ok)
    (hu : C.Traces c.root c.root.inputs u) (hv : C.Traces c.root c.root.slots v) :
    C.Traces c c.inputs (fun t => c.via (u t) (v t)) := by
  intro i hi n y
  rcases via_cases hc hi with ⟨hj, h⟩ | ⟨hj, h⟩
  · exact (hu i hj n y).congr (fun _ _ => by evt [h]; rw [h]) (Ev.all rfl)
  · exact (hv i hj n y).congr (fun _ _ => by evt [h]; rw [h]) (Ev.all rfl)

lemma Driven.run (hc : Ev c.Ok) (hf : BeamLF e f)
    (hu : C.Driven c c.root.inputs e (30 + duration c) u)
    (r : FieldTag) : C.Output c (fun t => c.run f (u t) r) := by
  -- Estimates and plots.
  have h (t : ℋ (Twin ι)) (ht : Dom t) :=
    (rich hc hf le_rfl ((hu.fed t ht).mono le_rfl (by linarith only))).running
  have p (l : Line ι) := use_plots hc
    (fun t ht => (h _ (l.dom t ht)).toMounted)
    (fun x hx => Plot.const (hf.good.bd.bare_val (d := lfView) x hx).modt) (hu.plots l)

  -- At root use feed and pumps; for leg inputs use traces from root solve.
  have h0 : Ev c.root.Ok := by evt [cellNet, hc] with _net hc; exact hc.root
  have a : C.Input c.root e u :=
    ⟨fun t ht => (h t ht).disk_input, hu.plots, hu.traces⟩
  have b : C.Input c.root e (fun t => c.pumps (u t)) :=
    ⟨fun t ht => (h t ht).disk_pumps, fun l => pumps_plots c (a.plots l), a.traces.pumps⟩
  have g r := (a.solve h0 hf b r).give h0
  exact Driven.solve hc hf
    (u := fun t => c.useAct f (u t)) (v := fun t => c.useCmp f (u t))
    ⟨fun t ht => (h t ht).act, fun l => (p l).1, a.traces.via hc (g .act)⟩
    ⟨fun t ht => (h t ht).cmp, fun l => (p l).2, b.traces.via hc (g .cmp)⟩ r

end Weights

variable [Epoch] {c : ℋ Cell} {q : ℋ Charge} {e b : ℝ}

/-- Uniform propagation of the script invariant on all twin grids. -/
def Propagates (c : ℋ Cell) (slots : ℋ (Finset Addr)) (e b : ℝ)
    (L : ℋ (Feed → Feed → Entry)) : Prop :=
  ∀ {ι : Type} [Fintype ι] {C : Weights ι} {u v : ℋ (Twin ι → Feed)},
    C.Driven c slots e b u → C.Driven c slots e b v → C.Output c (fun t => L (u t) (v t))

/-! ### Specialize to linear grids -/

variable [Fintype ι]
variable {C : Weights ι} {slots : ℋ (Finset Addr)}

namespace Weights

lemma linear {u : ℋ (Bool → ι → Feed)}
    (hu : ∀ k i, Fed slots e b (u k i))
    (he : ∀ (i : ι) (j : ℋ Addr), Ev (j ∈ slots) →
      ∀ (n : ℋ ℤ) (y : ℋ (X 3)),
      K.Negl (u true i j n y - C.ζ {i} (c.note j n) • u false i j n y)) :
    C.Driven c slots e b (fun t => ∑ i, t.2 i • u t.1 i) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine Fed.sum _ fun i _ => Fed.smul_zero ?_ (Bd.coord ht i)
    obtain ⟨k, hk⟩ := Ev.exists_const t.1
    exact (hu k i).congr (by evt [hk]; rw [hk])
  · intro l
    refine FedPlots.sum _ fun i _ => (FedPlots.const (hu l.side i)).smul ?_
    exact (Plot.const (l.hx.coord i).modt).add ((K.plot_id _).mul (Plot.const (l.hy.coord i).modt))
  · intro j hj n y
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Matches.sum (fun i _ s => ?_)
    simp only [delta, mix_coord_smul]
    split
    · subst s; exact he i j hj n y
    · simp only [smul_zero, sub_self]
      exact Negl.zero

/-! ### Two specializations for scaling and degree -/

def scaling (z : ℋ (ι → ℂ)) (hz : ∀ i, K.Bd 0 (z i)) : Weights ι where
  ζ s := fun [Cur] _ => ∏ i ∈ s, z i
  bd s _ := by
    rw [← Finset.prod_fn]
    exact Finset.prod_induction _ _ (fun _ _ h k => (h.mul k).mono (by rw [zero_add]))
      (K.const_bd 1) (fun i _ => hz i)
  one := Ev.all (Finset.prod_empty)
  mul h _ _ := Ev.all (fun [Cur] => by rw [mul_comm, Finset.prod_sdiff h])

lemma linearScaling (z : ℋ (ι → ℂ)) (hz : ∀ i, K.Bd 0 (z i))
    {u : ℋ (ι → Feed)} (hu : ∀ i, Fed slots e b (u i)) :
    (scaling z hz).Driven c slots e b
      (fun t => ∑ i, t.2 i • (if t.1 then z i • u i else u i)) := by
  refine linear (u := fun k i => if k then z i • u i else u i) ?_ ?_
  · rintro (_ | _) i
    · exact hu i
    · exact (hu i).smul_zero (hz i)
  · intro i _ _ _ _
    refine Negl.zero.congr (Ev.all ?_)
    simp [scaling]

structure Character where
  val : Word → ℂ
  zero : val 0 = 1
  add (v w : Word) : val (v + w) = val v * val w
  norm (v : Word) : ‖val v‖ = 1

def probe (i : Addr) (t : ℝ) : Character where
  val w := Complex.exp ((↑(t * (w i : ℝ)) : ℂ) * Complex.I)
  zero := by simp
  add v w := by
    rw [Finsupp.add_apply, Int.cast_add, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  norm _ := Complex.norm_exp_ofReal_mul_I _

omit [Epoch] in
lemma separating (w : Word) : ∃ χ : Character, w ≠ 0 → χ.val w = -1 := by
  by_cases h : w = 0
  · exact ⟨probe default 0, fun hw => (hw h).elim⟩
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hh
    exact h (Finsupp.ext hh)
  have hne : (w i : ℝ) ≠ 0 := by exact_mod_cast hi
  refine ⟨probe i (Real.pi / (w i : ℝ)), fun _ => ?_⟩
  dsimp only [probe]
  rw [div_mul_cancel₀ _ hne, Complex.exp_pi_mul_I]

def degree (χ : ℋ Character) (w : ℋ (ι → Word)) : Weights ι where
  ζ s := fun [Cur] k => χ.val (k - ∑ i ∈ s, w i)
  bd _ _ := Bd.of_le (Ev.all (fun [Cur] => by rw [Character.norm, Real.rpow_zero]))
  one := Ev.all (fun [Cur] => by rw [Finset.sum_empty, sub_self, Character.zero])
  mul h _ _ := Ev.all (fun [Cur] => by
    rw [← Character.add, ← add_sub_add_comm, add_comm (∑ i ∈ _, w i), Finset.sum_sdiff h])

lemma linearDegree (χ : ℋ Character) {w : ℋ (ι → Word)}
    {u : ℋ (ι → Feed)} (hu : ∀ i, Fed slots e b (u i))
    (du : ∀ i, PureFeed c slots (w i) (u i)) :
    (degree χ w).Driven c slots e b (fun t => ∑ i, t.2 i • u i) := by
  refine linear (u := fun _ i => u i) (fun _ => hu) ?_
  intro i j hj n y
  rcases evsplit (c.note j n = w i) with h | h
  · refine Negl.zero.congr ?_
    evt [h]
    dsimp only [degree]
    rw [Finset.sum_singleton, h, sub_self, Character.zero, one_smul, sub_self]
  · have hx := du i j hj n h y
    exact hx.sub (((degree χ w).bd _ _).modt.smul_negl hx)

end Weights

lemma Propagates.mixes {L : ℋ (Feed → Feed → Entry)}
    (h : Propagates c slots e b L) : Mixes c slots e b L where
  scale := by
    intro ι _ u v hu hv z hz s q hq
    exact h (Weights.linearScaling z hz hu) (Weights.linearScaling z hz hv) q hq s
  degree := by
    intro ι _ w u v hu hv du dv s q hq hne
    let χ : ℋ Weights.Character := (Weights.separating (c.key q - ∑ i ∈ s, w i)).choose
    have hm : Ev ((Weights.degree χ w).ζ s (c.key q) = -1) :=
      hne.mono (fun hne => (Weights.separating _).choose_spec (sub_ne_zero.mpr hne))
    have hh := h (Weights.linearDegree χ hu du) (Weights.linearDegree χ hv dv) q hq s
    refine (hh.const_smul (K.const_bd ((2 : ℂ)⁻¹)).modt).congr ?_
    evt [hm]
    rw [hm, delta, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ]
    funext y
    simp only [Pi.smul_apply, inv_smul_smul₀ (NeZero.ne (2 : ℂ))]

end Polar
end

-- end internal

public section

open Fifth
open Far (Word Charge)

/-! ## Results -/

variable [Epoch] [BeamOK] {c : ℋ Cell} {e : ℝ} {f : ℋ LF}

theorem solve_mixes (hc : Ev c.Ok) (hf : BeamLF e f) (r : FieldTag) :
    Mixes c c.inputs e (20 + duration c) (fun u v => c.solve f u v r) := /-impl-/ by
  apply Polar.Propagates.mixes
  exact fun hu hv => hu.solve hc hf hv r

theorem raw_mixes (hc : Ev c.Ok) (hf : BeamLF e f) :
    Mixes c c.inputs e (20 + duration c) (fun u _ => c.raw f u) := /-impl-/ by
  apply Polar.Propagates.mixes
  exact fun hu _ => hu.raw hc hf

theorem run_mixes (hc : Ev c.Ok) (hf : BeamLF e f) (r : FieldTag) :
    Mixes c c.root.inputs e (30 + duration c) (fun u _ => c.run f u r) := /-impl-/ by
  apply Polar.Propagates.mixes
  exact fun hu _ => hu.run hc hf r

theorem PureEntry.give {w : ℋ Word} {z : ℋ Entry} (hz : PureEntry c w z) (hc : Ev c.Ok) :
    PureFeed c c.slots w (c.give z) := /-impl-/ by
  intro i hi n hn
  apply give_negl hc hi
  intro q hq hkey x hx
  apply Polar.Weights.null_val (hz q hq ?_) hx
  evt [hn, hkey]
  exact hkey ▸ hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
