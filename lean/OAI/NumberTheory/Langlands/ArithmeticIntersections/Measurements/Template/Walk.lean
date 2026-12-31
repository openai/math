module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Packet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Stages
public import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Packets as codes

A lot is the analytic context for producing codes. A walk in a lot
is a packet-like family of sample points with the associated code,
without specifying an order through which it decodes. For proving
streamability we need only a uniform tape construction for all walks
at some tightness parameter (depending on the round).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

open ArithmeticIntersections.Literal (Sheet SheetDom stageImage mem_stageImage algField)
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {s : Scale}
variable {S : Reel.StudyOf p} {A : S.Star}

structure Lot (A : S.Star) where
  L : Sheet A
  core : L.Core
  atPt : SheetDom A
  collar : Set (SheetDom A)
  good : core.Good atPt collar

structure Walk (l : Lot A) (s : Scale) where
  c : Code p s
  anchor : c.J → SheetDom A
  visit : ∀ {i : s.ι}, Seat i → Cell c.J i → SheetDom A
  anchor_mem (j) : anchor j ∈ l.collar
  anchor_core (j) : anchor j ∈ l.core.region
  core_mem {i : s.ι} (k : Seat i) (a) : visit k a ∈ l.core.region
  anchor_over : ∀ᶠ E in OC.stages p, ∀ j, l.L.Coord (stageImage E) (anchor j)
  over : ∀ᶠ E in OC.stages p, ∀ {i : s.ι} (k : Seat i) (a),
    l.L.Coord (stageImage E) (visit k a)
  band {i : s.ι} (k : Seat i) {f d} (hf : f ∈ l.core.space d)
    {x : Cell c.J i → QpBar p} (hx : ∀ a, algebraMap _ _ (x a) = f (visit k a)) :
    x ∈ (c.grid k).band d

namespace Walk

variable {l : Lot A} (w : Walk l s)

def ref {i : s.ι} : Cell w.c.J i → SheetDom A :=
  paint l.atPt (fun j _ => w.anchor j)

def Tight (ρ : ℝ) : Prop :=
  ∀ {i : s.ι} (k : Seat i) (a), l.L.sep (w.visit k a) (w.ref a) ≤ ρ

lemma Tight.mono {w : Walk l s} {ρ ρ'} (h : w.Tight ρ) (e : ρ ≤ ρ') :
    w.Tight ρ' :=
  fun _ _ => (h ..).trans e

end Walk

def fine (A : S.Star) : Filter (Lot A) := comap (fun l => l.L.N) atTop

lemma fine_of_sheet {P : Sheet A → Prop}
    (h : ∀ᶠ n in atTop, ∀ L : Sheet A, L.N = n → P L) :
    ∀ᶠ l in fine A, P l.L :=
  (tendsto_comap.eventually h).mono fun l k => k l.L rfl

def tight (l : Lot A) (s : Scale) : Filter (Walk l s) where
  sets := {U | ∃ ρ > 0, ∀ w, w.Tight ρ → w ∈ U}
  univ_sets := ⟨1, by norm_num, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨ρ, h, i⟩ k
    exact ⟨ρ, h, fun w t => k (i w t)⟩
  inter_sets := by
    rintro _ _ ⟨ρ, h, i⟩ ⟨σ, k, j⟩
    exact ⟨min ρ σ, lt_min h k, fun w t =>
      ⟨i w (t.mono (min_le_left ..)), j w (t.mono (min_le_right ..))⟩⟩

lemma tight_le (l : Lot A) (s : Scale) {ρ : ℝ} (h : 0 < ρ) :
    ∀ᶠ w in tight l s, w.Tight ρ :=
  ⟨ρ, h, fun _ => id⟩


/-- Algebraic descent, arbitrary off-domain. -/
def descend : Cp p → QpBar p :=
  Function.invFun (algebraMap _ _)

@[simp] lemma descend_map (z : QpBar p) :
    descend (algebraMap _ (Cp p) z) = z :=
  Function.leftInverse_invFun (algebraMap (QpBar p) (Cp p)).injective z

lemma descend_eq {x : Cp p} {E} (h : x ∈ stageImage E) :
    algebraMap _ _ (descend x) = x := by
  obtain ⟨y, _, rfl⟩ := h
  rw [descend_map]

lemma descend_mem {x : Cp p} {E} (h : x ∈ stageImage E) :
    descend x ∈ E := by
  rwa [← mem_stageImage, descend_eq h]

namespace Lot

variable (l : Lot A)

private def visitGrid {Ω : Type} (v : Ω → SheetDom A) : Grid (QpBar p) Ω where
  band d :=
    { carrier := {x | ∃ f ∈ l.core.space d, ∀ t, algebraMap _ _ (x t) = f (v t)}
      zero_mem' := ⟨0, (l.core.space d).zero_mem, fun _ => map_zero _⟩
      add_mem' := by
        rintro x y ⟨f, hf, e⟩ ⟨g, hg, k⟩
        refine ⟨_, (l.core.space d).add_mem hf hg, fun t => ?_⟩
        simp only [Pi.add_apply, map_add, e, k]
      smul_mem' := by
        rintro c x ⟨f, hf, e⟩
        refine ⟨_, (l.core.space d).smul_mem (algebraMap _ _ c) hf, fun t => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, e] }
  mono := by
    rintro d e h x ⟨f, hf, k⟩
    exact ⟨_, l.core.mono h hf, k⟩
  const d v := ⟨_, l.core.const d (algebraMap _ _ v), fun _ => rfl⟩
  mul := by
    rintro d e x y ⟨f, hf, m⟩ ⟨g, hg, n⟩
    refine ⟨_, l.core.mul hf hg, fun t => ?_⟩
    rw [map_mul, m, n]; rfl

variable {ρ H : ℝ} {n r : ℕ}
variable (P : Sheet.Packet l.core l.atPt l.collar ρ H (n + 1) r)

private abbrev point {i : s.ι} (k : Seat i) :=
  paint (i := i) (P.center k) P.node

private abbrev weight {i : s.ι} (h k : Seat i) (j : Fin r) (u : Seat i) : Cp p :=
  P.decode h j u * P.port k (P.node j u)

private lemma weight_over :
    ∀ᶠ E in OC.stages p, ∀ {i : s.ι} (h k : Seat i) j u,
      weight l P h k j u ∈ stageImage E := by
  filter_upwards [eventually_map.mp P.decode_over, eventually_map.mp P.port_over,
    eventually_map.mp P.node_over] with E e g v i h k j u
  exact (stageImage E).mul_mem (e ..) (g _ (v ..))

private abbrev code : Code p s where
  J := Fin r
  grid k := visitGrid l (point l P k)
  route h k j u := descend (weight l P h k j u)

private abbrev walk : Walk l s where
  c := code l P
  anchor := P.anchor
  visit := point l P
  anchor_mem j := (P.anchor_in j).2
  anchor_core j := (P.anchor_in j).1
  core_mem := by
    rintro i k (_ | ⟨j, u⟩)
    · exact P.center_in k
    · exact (P.node_in j u).1
  anchor_over := eventually_map.mp P.anchor_over
  over := by
    filter_upwards [eventually_map.mp P.center_over, eventually_map.mp P.node_over] with
      E e v i k
    rintro (_ | ⟨j, u⟩)
    · exact e k
    · exact v ..
  band := by
    intro i k f d hf x hx
    exact ⟨_, hf, hx⟩

private lemma reads (f : Frame s) : (code l P).Reads f n ((H + H) * f.m) where
  fixed := by
    filter_upwards [weight_over (s := s) l P] with E e
    exact .of_forall fun _ _ _ _ _ => descend_mem (e ..)
  cost := by
    obtain ⟨E, e⟩ := (weight_over (s := s) l P).exists
    filter_upwards [f.mul_k] with i eq h k j u
    change ‖descend (weight l P h k j u)‖ ≤ Real.exp _
    rw [← norm_algebraMap' (Cp p), descend_eq (e h k j u),
      neg_mul, neg_neg, mul_assoc, ← Nat.cast_mul, eq, add_mul, Real.exp_add,
      weight, norm_mul]
    exact mul_le_mul (P.decode_bound ..) (P.port_bound ..) (norm_nonneg _) (Real.exp_pos _).le
  correct := by
    obtain ⟨E, e⟩ := (weight_over (s := s) l P).exists
    rintro i h k x ⟨g, hg, eq⟩
    have src := P.recover (f := P.port k * g)
      (by rw [add_mul, one_mul, add_comm]; exact l.core.mul (P.port_mem k) hg) h
    change _ = ∑ j, ∑ u, descend (weight l P h k j u) * x (some (j, u))
    apply (algebraMap (QpBar p) (Cp p)).injective
    refine Eq.trans ?_ (src.trans ?_)
    · rw [Pi.mul_apply, P.port_eval]
      by_cases he : h = k
      · subst k; simpa [point, paint] using eq none
      · simp [he, Ne.symm he]
    simp only [Pi.mul_apply, map_sum, map_mul, eq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
    rw [descend_eq (e h k j u), weight, mul_assoc]; rfl

lemma walks (f : Frame s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ H : ℝ, ∃ D : ℕ, ∀ n : ℕ, ∃ w : Walk l s, w.Tight ρ ∧ w.c.Reads f n H ∧
      Nat.card w.c.J ≤ D * (n + 1) := by
  obtain ⟨g, D, _, h⟩ := l.good.packet hρ
  refine ⟨(g + g) * f.m, D, fun n => ?_⟩
  obtain ⟨r, hr, _, ⟨P⟩⟩ := h (n + 1) (Nat.succ_pos _)
  refine ⟨l.walk P, ?_, l.reads P f, ?_⟩
  · rintro i k (_ | ⟨j, u⟩)
    · exact P.center_sep k
    · exact P.node_sep j u
  · simpa only [walk, code, Nat.card_fin] using hr

end Lot

variable {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

/-- Streamability criterion from uniform tapes in a lot. -/
lemma Round.streams {a : Round I R} (l : Lot A) (P : ℝ)
    (D : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (tapes : ∀ w : Walk l s, w.Tight ρ → ∃ t : a.Tape w.c, t.Works D P) :
    a.Streams P := by
  obtain ⟨H, d, h⟩ := l.walks f hρ
  refine ⟨H, d * (2 * D + 1), fun n hn => ?_⟩
  obtain ⟨w, close, read, size⟩ := h (2 * (n * D))
  obtain ⟨t, hw⟩ := tapes w close
  refine ⟨D, _, _, size.trans ?_, read, hw⟩
  rw [mul_assoc d, add_mul, one_mul, mul_assoc 2, mul_comm D n]
  gcongr
  exact hn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
