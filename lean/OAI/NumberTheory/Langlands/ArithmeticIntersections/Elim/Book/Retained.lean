module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book
import OAI.NumberTheory.Langlands.WireSys.MetricClosure
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Retaining the closure of book cuts

For an optimizing book, this closure is already a subsystem.
Indeed requests can enforce closeness to a target by high penalties.
This works not just for syntactic references, but also for their meets
and joins, via specific tilts exposing these.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book

open scoped Ac NNReal

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type}
variable {W : WireSys C} [W.Complete] {A B : C} {T : Trial S I W}

variable (b : Book T)

/-- Closure of book cuts. -/
def Retained (p : W.pred A) : Prop := p ∈ closure (Set.range b.get)

theorem retained_get (q : Ask S I A) : b.Retained (b.get q) :=
  subset_closure (Set.mem_range_self q)

theorem closed_retained : IsClosed {p : W.pred A | b.Retained p} := isClosed_closure

variable {b}

theorem Retained.induction {P : W.pred A → Prop} {p : W.pred A} (hp : b.Retained p)
    (h : ∀ q, P (b.get q)) (hc : IsClosed {p | P p}) : P p :=
  closure_minimal (by rintro _ ⟨q,rfl⟩; exact h q) hc hp

theorem Retained.induction₂ {P : W.pred A → W.pred B → Prop}
    {p : W.pred A} {x : W.pred B} (hp : b.Retained p) (hx : b.Retained x)
    (h : ∀ q q', P (b.get q) (b.get q'))
    (hc : IsClosed {z : W.pred A × W.pred B | P z.1 z.2}) : P p x := by
  have hm : (p, x) ∈ closure (Set.range b.get ×ˢ Set.range b.get) := by
    rw [closure_prod_eq]; exact ⟨hp, hx⟩
  refine closure_minimal ?_ hc hm
  rintro ⟨_, _⟩ ⟨⟨q,rfl⟩, ⟨q',rfl⟩⟩
  exact h q q'

namespace Best

private theorem amplify (b : Book T) (k : ℝ≥0) (J : CutTilt (Ref S I A)) :
    ∃ K : CutTilt (Ref S I A), ∀ p,
      (K.refMap b.read).bonus p = k * (J.refMap b.read).bonus p := by
  induction J with
  | nil => exact ⟨[], by simp⟩
  | cons r J ih =>
    obtain ⟨K, h⟩ := ih
    refine ⟨(k * r.1, r.2) :: K, fun p => ?_⟩
    simp [h, mul_add, mul_assoc]

variable (h : b.Best)
include h

/-- Targets exposed by tilt and rank term are retained. -/
theorem retained_exposed (J : CutTilt (Ref S I A)) (r : ℝ) {p : W.pred A}
    (hp : T.compat.mem p)
    (exposed : ∀ u, (J.refMap b.read).bonus u - r * rk u + dist p u ≤
      (J.refMap b.read).bonus p - r * rk p) :
    b.Retained p := by
  let x := S.base A
  obtain ⟨c, hc⟩ := (T.price.degree x).bounded
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℝ, 0 < k ∧
      c + W.mass A ^ 2 - T.price.pay x p < k * ε := by
    obtain ⟨k, hk⟩ := exists_gt (max 0 ((c + W.mass A ^ 2 - T.price.pay x p) / ε))
    exact ⟨k, (max_lt_iff.mp hk).1, (div_lt_iff₀ hε).mp (max_lt_iff.mp hk).2⟩
  obtain ⟨K, hK⟩ := amplify b ⟨k, hk.le⟩ J
  obtain ⟨q, hb, hr⟩ := Ask.exists_request ⟨x, k * r, 1, one_pos⟩ K
  refine ⟨_, Set.mem_range_self q, (mul_lt_mul_iff_right₀ hk).mp ?_⟩
  refine lt_of_le_of_lt ?_ hk'
  have hs := h q p hp
  change ∀ _, _ = k * _ at hK
  simp only [score_query, hb, Pricing.offer, tilt, hr, hK, Bid.rent] at hs
  have hu : T.price.pay x (b.get q) ≤ c := by
    rw [← EReal.coe_le_coe_iff, (b.rat q).coe_pay]
    exact hc _
  have hm := pow_le_pow_left₀ (rk_nonneg _) (W.rk_le_mass (b.get q)) 2
  linarith only [mul_le_mul_of_nonneg_left (exposed (b.get q)) hk.le,
    sq_nonneg (rk p), hs, hu, hm]

theorem retained_bot : b.Retained (⊥ : W.pred A) := by
  apply h.retained_exposed [] 1 T.compat.bot
  intro u
  rw [dist_eq_rdist, rdist_of_le bot_le]; simp

theorem retained_top : b.Retained (⊤ : W.pred A) := by
  apply h.retained_exposed [] (-1) T.compat.top
  intro u
  rw [dist_comm, dist_eq_rdist, rdist_of_le le_top]; simp

theorem retained_read_inf (r s : Ref S I A) :
    b.Retained (b.read r ⊓ b.read s) := by
  apply h.retained_exposed [(2, r), (2, s)] 3 (T.compat.inf (b.mem_read r) (b.mem_read s))
  intro u
  simp only [CutTilt.refMap_cons, CutTilt.refMap_nil, CutTilt.bonus_cons, CutTilt.bonus_nil,
    NNReal.coe_ofNat, dist_eq_rdist, rdist, gap]
  generalize b.read r = x; generalize b.read s = y
  rw [inf_eq_left.mpr inf_le_left, inf_eq_left.mpr inf_le_right,
    inf_comm u x, inf_comm u y, inf_comm u (x ⊓ y)]
  linarith only [supermodular_rk_inf u x y,
    rk_mono (inf_le_right (a := x ⊔ y) (b := u))]

theorem retained_read_sup (r s : Ref S I A) :
    b.Retained (b.read r ⊔ b.read s) := by
  apply h.retained_exposed [(2, r), (2, s)] 1 (T.compat.sup (b.mem_read r) (b.mem_read s))
  intro u
  simp only [CutTilt.refMap_cons, CutTilt.refMap_nil, CutTilt.bonus_cons, CutTilt.bonus_nil,
    NNReal.coe_ofNat, dist_eq_rdist, rdist, gap]
  generalize b.read r = x; generalize b.read s = y
  rw [inf_eq_right.mpr (le_sup_left (a := x) (b := y)),
    inf_eq_right.mpr (le_sup_right (a := x) (b := y)),
    inf_comm u x, inf_comm u y, inf_comm u (x ⊔ y)]
  linarith only [supermodular_rk_inf u x y,
    rk_mono (inf_le_left (a := x ⊓ y) (b := u)), rk_sup_add_rk_inf x y]

theorem retained_read (r : Ref S I A) : b.Retained (b.read r) := by
  simpa using h.retained_read_inf r r

open scoped RankMetric

theorem retained_inf {p p' : W.pred A} (hp : b.Retained p) (hp' : b.Retained p') :
    b.Retained (p ⊓ p') :=
  hp.induction₂ (P := fun p p' => b.Retained (p ⊓ p')) hp'
    (fun q q' => h.retained_read_inf (.direct q) (.direct q'))
    (b.closed_retained.preimage continuous_inf)

theorem retained_sup {p p' : W.pred A} (hp : b.Retained p) (hp' : b.Retained p') :
    b.Retained (p ⊔ p') :=
  hp.induction₂ (P := fun p p' => b.Retained (p ⊔ p')) hp'
    (fun q q' => h.retained_read_sup (.direct q) (.direct q'))
    (b.closed_retained.preimage continuous_sup)

theorem retained_pre (f : Mor B A) {p : W.pred A} (hp : b.Retained p) :
    b.Retained (W.pre f p) :=
  hp.induction (P := fun p => b.Retained (W.pre f p))
    (fun q => h.retained_read (.pre f q))
    (b.closed_retained.preimage (W.continuous_pre f))

theorem retained_cyl (B : C) {p : W.pred A} (hp : b.Retained p) :
    b.Retained (W.ten.cyl B p) :=
  hp.induction (P := fun p => b.Retained (W.ten.cyl B p))
    (fun q => h.retained_read (.cyl q B))
    (b.closed_retained.preimage (W.continuous_cyl B))

theorem retained_map (f : Mor A B) {p : W.pred A} (hp : b.Retained p) :
    b.Retained (W.map f p) := by
  rw [← W.pre_inr_prod p (W.map f p)]
  apply h.retained_pre
  have hp' : b.Retained (W.prod p (⊥ : W.pred B)) :=
    h.retained_inf (h.retained_pre _ hp) (h.retained_pre _ h.retained_bot)
  rw [← bot_sup_eq (a := W.map f p), ← W.prod_sup_shear, W.map_hom]
  exact h.retained_sup hp' (h.retained_pre _ hp')

/-- Subsystem of retained cuts. -/
def retained : W.Sub where
  mem := b.Retained
  bot := h.retained_bot
  top := h.retained_top
  inf := h.retained_inf
  sup := h.retained_sup
  pre := h.retained_pre
  map := h.retained_map
  cyl B := h.retained_cyl B

instance : h.retained.sys.Complete :=
  (show h.retained.MetricClosed from fun _ => b.closed_retained).complete

/-- Generator in the retained system. -/
def keep (q : Ask S I A) : h.retained.sys.pred A :=
  ⟨b.get q, b.retained_get q⟩

/-- Reference in the retained system. -/
def ref (r : Ref S I A) : h.retained.sys.pred A :=
  ⟨b.read r, h.retained_read r⟩

@[simp] theorem incl_keep (q : Ask S I A) : h.retained.incl (h.keep q) = b.get q := rfl

@[simp] theorem incl_ref (r : Ref S I A) : h.retained.incl (h.ref r) = b.read r := rfl

theorem denseRange_keep : DenseRange (h.keep (A := A)) := by
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ :=
    Metric.mem_closure_iff.mp (show b.Retained (h.retained.incl p) from p.property) ε hε
  exact ⟨_, Set.mem_range_self q, hq⟩

/-- Pricing on the retained system. -/
abbrev price : Pricing S h.retained.sys := T.price.restrict h.retained.incl

theorem rat_keep (q : Ask S I A) : h.price.Rational (h.keep q) := b.rat q

theorem denseRat : h.price.DenseRat := by
  intro A
  apply Dense.mono _ h.denseRange_keep
  rintro _ ⟨q, rfl⟩
  exact h.rat_keep q

end Best
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Book
