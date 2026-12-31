module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus
import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Utility

/-!
# Tame horizontal deductions
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Amp
open scoped NNReal ENNReal Topology

namespace Concerto

/-- Eventually means at no cost (need not mean true at identity). -/
def free (E : Point) : Filter E.M where
  sets := {s | E.cost s = 0}
  univ_sets := E.valid.univ
  sets_of_superset h f := le_antisymm ((E.valid.anti f).trans (le_of_eq h)) bot_le
  inter_sets {s t} hs ht := by
    change E.cost s = 0 at hs
    change E.cost t = 0 at ht
    exact le_antisymm ((E.cost_inter _ _).trans (by rw [hs,ht,add_zero])) bot_le

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

theorem free_bound (A : ACloud E X) {x} (hx : x ∈ A.tame) :
    ∀ᶠ m in free E, ∃ r, m • x ∈ A.ball r := by
  change E.cost {m | ∃ r, m • x ∈ A.ball r} = 0
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense ?_) bot_le
  intro c hc
  obtain ⟨r,h⟩ := hx c hc
  exact E.payMono h fun _ h => ⟨r,h⟩

theorem free_eq (A : ACloud E X) {x y : X}
    (h : ∀ᶠ m in free E, m • x = m • y) : x = y := by
  have : A.fee (x-y) 0 = 0 := show ∀ᶠ m in free E, m • (x-y) ∈ A.ball 0 from
    h.mono (by intro m e; rw [smul_sub,e,sub_self]; exact A.zero _)
  simpa [A.fee_zero_iff,A.sep,sub_eq_zero] using this

variable {w : ℕ → ℝ≥0} {x y : ℕ}

/-- A running edge. Conditions certified via amplification. -/
structure Runs (C : Concerto E w) (f : C.Edge x y) : Prop where
  frame : C.Framed f
  decline : C.Decline f
  zero : C.Horizontal f 0 0
  sub_ball {r u v u' v'} (hu : u ∈ (C.tune x).ball r) (hv : v ∈ (C.tune y).ball r)
      (hu' : u' ∈ (C.tune x).ball r) (hv' : v' ∈ (C.tune y).ball r)
      (h : C.Horizontal f u v) (h' : C.Horizontal f u' v') :
    C.Horizontal f (u-u') (v-v')
  desmul {r n u v} : 0 < (n : ℕ) → u ∈ (C.tune x).ball r → v ∈ (C.tune y).ball r →
    C.Horizontal f (n • u) (n • v) → C.Horizontal f u v

variable {C : Concerto E w} (api : C.API) {f : C.Edge x y} {u u' : C.Stream x} {v : C.Stream y}

lemma free_pair (hu : u ∈ (C.tune x).tame) (hv : v ∈ (C.tune y).tame) :
    ∀ᶠ m in free E, ∃ r,
      m • u ∈ (C.tune x).ball r ∧ m • v ∈ (C.tune y).ball r := by
  filter_upwards [free_bound _ hu,free_bound _ hv] with m ⟨r,ru⟩ ⟨s,sv⟩
  exact ⟨max r s, (C.tune x).mono (le_max_left ..) ru,
    (C.tune y).mono (le_max_right ..) sv⟩

include api

lemma Runs.local_iff (r : C.Runs f) (hu : u ∈ (C.tune x).tame) (hv : v ∈ (C.tune y).tame) :
    C.Horizontal f u v ↔ E.cost {m |
      C.Horizontal f (m • u) (m • v) ∧ ∃ s,
      m • u ∈ (C.tune x).ball s ∧ m • v ∈ (C.tune y).ball s} = 0 := by
  change _ ↔ ∀ᶠ m in free E, _
  constructor
  · intro h
    exact (free_pair hu hv).mono fun m p => ⟨C.horizontal_move h m,p⟩
  · intro h
    apply api.reflect r.decline hu hv
    exact h.mono fun _ p => p.1

omit api in
lemma Runs.determines (r : C.Runs f)
    (unique : ∀ s u, u ∈ (C.tune x).ball s → C.Horizontal f u 0 → u = 0)
    (hu : u ∈ (C.tune x).tame) (hu' : u' ∈ (C.tune x).tame) (hv : v ∈ (C.tune y).tame)
    (h : C.Horizontal f u v) (h' : C.Horizontal f u' v) : u = u' := by
  apply free_eq (C.tune x)
  filter_upwards [free_pair hu hv,free_pair hu' hv] with m ⟨s,a,b⟩ ⟨t,a',b'⟩
  have p : s ≤ max s t := le_max_left ..
  have q : t ≤ max s t := le_max_right ..
  have eqn := r.sub_ball ((C.tune x).mono p a) ((C.tune y).mono p b)
    ((C.tune x).mono q a') ((C.tune y).mono q b') (C.horizontal_move h m) (C.horizontal_move h' m)
  rw [sub_self] at eqn
  exact sub_eq_zero.mp (unique _ _ ((C.tune x).sub a a') eqn)

lemma ready_running {t : C.Test} (run : ∀ x y, ∀ f ∈ t x y, C.Runs f) (S) :
    C.Ready S t := by
  refine api.ready (fun x _ y _ f hf => ⟨(run x y f hf).frame,(run x y f hf).decline⟩) ?_
  constructor
  · exact ⟨fun _ _ => rfl, fun x _ y _ f hf => (run x y f hf).zero⟩
  · rintro s t z z' ⟨b,sup,h⟩ ⟨b',sup',h'⟩
    refine ⟨fun x hx => by rw [Pi.sub_apply,sup x hx,sup' x hx,sub_self],?_⟩
    intro x hx y hy f hf
    have bs := C.stage_ball.mp (C.stage.mono (le_max_left s t) b)
    have bt := C.stage_ball.mp (C.stage.mono (le_max_right s t) b')
    exact (run x y f hf).sub_ball (bs x) (bs y) (bt x) (bt y)
      (h x hx y hy f hf) (h' x hx y hy f hf)
  · rintro s z n pos hz ⟨sup,h⟩
    have b := C.stage_ball.mp hz
    refine ⟨?_,fun x hx y hy f hf =>
      (run x y f hf).desmul pos (b x) (b y) (h x hx y hy f hf)⟩
    intro x hx
    apply (C.tune x).torsion pos
    beta_reduce
    rw [smul_zero]
    exact sup x hx

omit api

lemma Ready.span_of_ball {S t t'} (h : C.Ready S t) (h' : C.Ready S t')
    (sub : ∀ r, C.Ball S t r ⊆ C.Ball S t' r) {z} (hz : C.Solution S t z) :
    C.Solution S t' z := by
  refine ⟨hz.1,h'.reflect hz.1 ?_⟩
  exact (free_bound _ (h.tame.mpr hz)).mono (by
    rintro m ⟨r,b⟩
    rw [h.ball] at b
    exact (sub r b).2)

lemma recover_all_of_boost (cp : C.API) {t} (ready : ∀ S, C.Ready S t)
    (b : ∀ (S : Finset ℕ), 2 ≤ S.card → ∀ x ∉ S, ∃ y, ∃ e : C.Edge x y, C.Boost e S t)
    {S R : Finset ℕ} (sub : R ⊆ S) (many : 2 ≤ R.card) :
    C.Recovers S R t := by
  apply recovers_of_insert sub
  intro V rv _ x _ fresh
  obtain ⟨y,e,k⟩ := b V (many.trans (Finset.card_le_card rv)) x fresh
  exact cp.insertVertex k (ready _) (ready _)

namespace Tactus
variable {D : Concerto E Amp.w} {P : Tactus D} {η : ℝ} {S : Finset ℕ}

lemma Pressure.compressed (h : P.Pressure S η) : D.Compressed S (P.tests η) := by
  intro x hx
  filter_upwards [h 2 x hx] with k hk
  intro z hz
  exact ((D.voice x k).fee_anti _ (div_le_self bot_le (one_le_g k))).trans (hk z hz)

lemma Determinism.separate (h : P.Determinism) (g : P.Steady) (η' : 0 < η)
    (hy : y ∈ S)
    {u v} (hu : D.Solution S (P.tests η) u) (hv : D.Solution S (P.tests η) v)
    (eqn : u y = v y) : u = v := by
  funext x
  by_cases eq : x = y
  · rw [eq,eqn]
  by_cases hx : x ∈ S
  · obtain ⟨e,e',b⟩ := g.boost η' eq
    refine h b (D.stage_eval hu.1 _) (D.stage_eval hv.1 _) (D.stage_eval hv.1 _)
      ?_ (hv.2.2 x hx y hy e e')
    rw [← eqn]
    exact hu.2.2 x hx y hy e e'
  · rw [hu.2.1 x hx,hv.2.1 x hx]

lemma Determinism.keep_zero (h : P.Determinism) (g : P.Steady) (η' : 0 < η)
    (ready : D.Ready (insert x S) (P.tests η)) (nonempty : S.Nonempty)
    {r z} (hz : z ∈ D.Ball (insert x S) (P.tests η) r) (hz' : D.keep S z = 0) :
    z = 0 := by
  obtain ⟨y,hy⟩ := nonempty
  apply h.separate g η' (show y ∈ insert x S from Finset.mem_insert_of_mem hy)
  · exact ⟨D.stage.bounded hz.1,hz.2⟩
  · exact ready.tame.mp (Submodule.zero_mem _)
  · simpa only [keep_apply,ite_eq_left hy] using congrFun hz' y
