module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Shell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Graded invariance by smooth local continuation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
open BSD.Plate BSD.Common.TruncPath TopologicalSpace Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {M : Stage X} {R : Scale M}
  {a b : X} {d : ℕ} {fil : Flag d a}

/-- Smooth primitive criterion (a theorem). -/
def Solvable : Prop := ∀ D : Opens ℂ, Convex ℝ (D : Set ℂ) → Primitives (domain D)

namespace Band

variable (B : Band R fil)

def atArc (p : Arc a b) : Capture (P ℂ d a a) B.I :=
  (B.capture b).comp (append p).toLinearMap

lemma arc_chart (p : Arc a b) :
    Chart B.tag length (fil.view p) (B.atArc p) where
  bij := (B.chart b).bij.comp (append p).bijective
  high x := (B.chart b).high (append p x)
  level n x := by
    refine Iff.trans ?_ ((B.chart b).level n (append p x))
    cases n with
    | zero => simp
    | succ n =>
      by_cases h : n ≤ d
      · rw [mem_length_succ h, mem_length_succ h, trunc_append]; simp
      · simp [length, h]

private lemma arc_eq {p q : Arc a b} (i) (x : P ℂ d a a)
    (hx : x ∈ length (B.tag.level i)) : B.atArc p x i = B.atArc q x i := by
  let r := p.trans q.symm
  have e (y : P ℂ d a a) : append p y = append q (append r y) := by
    induction y <;> simp_all [r, trans_assoc]
  have k := ((B.arc_chart q).level _ _).mp (append_sub r _ x hx) i (by omega)
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at k
  change B.capture b (append p x) i = _
  rw [e]
  exact k

private def Same (i : B.I) (x : P ℂ d a a) (c : ℂ) (y : X) : Prop :=
  ∃ p : Arc a y, B.atArc p x i = c

private lemma same_plot (s : Solvable)
    {D : Opens ℂ} (conv : Convex ℝ (D : Set ℂ)) {p} (hp : (domain D).Smooth M p)
    {i x} (hx : x ∈ length (B.tag.level i)) (c : ℂ) (z w : D) :
    B.Same i x c (p z) → B.Same i x c (p w) := by
  have : ContractibleSpace D := conv.contractibleSpace ⟨_, z.2⟩
  let f : C(↥D, X) := ⟨p, hp.continuous⟩
  let u (y : D) : Arc z y := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath ..)
  rintro ⟨t, rfl⟩
  let q (y) := t.trans ((u y).map f)
  have flat : Flat hp.continuous q := by
    intro y y' r
    dsimp [q]
    rw [trans_assoc, show u y' = (u y).trans r from Subsingleton.elim _ _]
    congr 1
    generalize u y = a'
    rcases a' with ⟨a'⟩
    rcases r with ⟨r⟩
    exact congrArg Path.Homotopic.Quotient.mk (a'.map_trans r hp.continuous).symm
  refine ⟨q w, ?_⟩
  rw [B.arc_eq (p:=t) (q:=q z) i x hx]
  obtain ⟨H⟩ := (B.W.pull _ hp).exists_harp (s D conv) z
  have link : Chart.Link B.tag (B.atArc (q z)) (B.atArc (q w)) (H.mat w) :=
    B.echo D p hp conv q flat z H w
  rw [link.link x]
  nth_rw 1 [← Matrix.one_mulVec (B.atArc (q w) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  by_cases h : B.tag.level i ≤ B.tag.level j
  · rw [link.low i j h]
  · rw [((B.arc_chart (q w)).level _ _).mp hx j (by omega), mul_zero, mul_zero]

private lemma same_clopen (s : Solvable)
    {i x} (hx : x ∈ length (B.tag.level i)) (c : ℂ) :
    IsClopen {y | B.Same i x c y} := by
  have loc (y : X) : ∀ᶠ y' in nhds y, B.Same i x c y ↔ B.Same i x c y' := by
    obtain ⟨f, w, e, _⟩ := M.exists_window (x:=y) Filter.univ_mem
    filter_upwards [w.isOpen_range.mem_nhds ⟨_, e⟩]
    rintro _ ⟨v, rfl⟩
    let D : Opens ℂ := ⊤
    have u : Convex ℝ (D : Set ℂ) := convex_univ
    have hp : (domain D).Smooth M (fun z => f ((z : ℂ).re • v)) :=
      ((Room ℂ).smooth_cut D).trans
        (((Stage.smooth_room_iff (a:= fun z : ℂ => Complex.reCLM z • v)).mpr
          (by fun_prop)).trans w.smooth)
    have move := B.same_plot s u hp hx c
    constructor
    · simpa [e] using move ⟨0, trivial⟩ ⟨1, trivial⟩
    · simpa [e] using move ⟨1, trivial⟩ ⟨0, trivial⟩
  apply And.symm
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy => (loc y).mono (fun _ h => h.mp hy),
    isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy =>
      (loc y).mono (fun _ h hx => hy (h.mpr hx)))⟩

include B
lemma graded (s : Solvable) (p : Arc a b) : SameGr length (fil a) (fil.view p) := by
  refine (B.chart a).graded (B.arc_chart p) ?_
  intro i x hx
  let c := B.capture a x i
  have base : B.Same i x c a := by
    have e (x : P ℂ d a a) : append (refl a) x = x := by induction x <;> simp_all
    exact ⟨refl a, congrArg (fun y => B.capture a y i) (e x)⟩
  obtain ⟨q, hq⟩ : B.Same i x c b := by
    obtain ⟨γ⟩ := p
    have eq := ((B.same_clopen s hx c).preimage γ.continuous).eq_univ
      ⟨0, show B.Same _ _ _ _ by simpa⟩
    simpa using eq.ge (Set.mem_univ 1)
  exact hq.symm.trans (B.arc_eq i x hx)

omit B in
private lemma finite : FinFil (length (R:=ℂ) (a:=a) (b:=a) (d:=d)) (d+1) :=
  ⟨length_anti, length_zero, length_end⟩

omit B in
private lemma flat {U : Set ℂ} {p : Family a} (h : p.Flat U)
    (D : Opens ℂ) (sub : (D:Set ℂ) ⊆ U)
    (c : Continuous (fun z : D => p.x z)) : Flat c (fun z => p.q z) := by
  obtain ⟨hp, flat⟩ := h
  let f : C(↥U, X) := ⟨_, hp.domRestrict⟩
  let i : C(↥D, ↥U) := ⟨Set.inclusion sub, continuous_inclusion sub⟩
  intro z w r
  change (p.q z).trans (r.map (f.comp i)) = _
  rw [Path.Homotopic.Quotient.map_comp]
  exact flat (i z) (i w) (r.map i)

lemma interior (s : Solvable) {U : Set ℂ} (ho : IsOpen U) (p : Family a)
    (hp : p.Flat U)
    (smooth : ∀ z ∈ U, (Room ℂ).SmoothAt M p.x z)
    (high : ∀ z ∈ U, ∀ v ∈ R.f 1, (Turn.std ℂ).High 1 ((Room ℂ).pull M p.x v.val z)) :
    ∀ K, Split length K (fil a) → ∀ z ∈ U, Reg (holAt z) (fun w => Split.pr K (fil.family p w)) := by
  intro K hK
  have k z : Split length K (fil.family p z) :=
    hK.vary finite (B.graded s (p.q z))
  intro z hz l
  rw [mem_holAt]
  refine DifferentiableOn.analyticAt (fun y hy => DifferentiableAt.differentiableWithinAt ?_)
    (ho.mem_nhds hz)
  obtain ⟨r, rp, sub⟩ := Metric.isOpen_iff.mp ho _ hy
  let D : Opens ℂ := ⟨_, Metric.isOpen_ball (x:=y) (ε:=r)⟩
  have cv : Convex ℝ (D:Set ℂ) := convex_ball ..
  have g : (domain D).Smooth M (fun z => p.x z) :=
    fun z => (Stage.smoothAt_fromCut_iff _ _ _).mpr (smooth _ (sub z.2))
  let y' : D := ⟨y, Metric.mem_ball_self rp⟩
  refine Chart.dot_out D.isOpen y' _ ?_
  exact (B.echo D _ g cv _ (flat hp D sub g.continuous)).hol
    (fun z => B.arc_chart (p.q z)) (s D cv) finite (fun z => k z) y' (by
      intro i j h
      change (Turn.std ℂ).High _ (((domain D).dRPull M g (B.W.w i j)).val y')
      rw [Stage.dRPull_val, (Room ℂ).pull_fromCut]
      exact high _ hy _ (R.anti (by omega : 1 ≤ B.tag.fuel i - B.tag.fuel j) (B.flag i j))) l

lemma cusp (s : Solvable) (D : Opens ℂ) (h : left ⊆ D) (cv : Convex ℝ (D:Set ℂ))
    (p : Family a) (hp : p.Flat D) {u}
    (e : ∀ z : D, p.x z = u (Complex.exp z))
    (hu : ∀ z : D, (Room ℂ).SmoothAt M u (Complex.exp z))
    (deep : ∀ t, ∀ v ∈ R.f t, ∃ C : ℝ, ∀ z : ℂ, z.re ≤ -C →
      ‖show Blade ℂ from (Room ℂ).pull M (u ∘ Complex.exp) v.val z‖ ≤ C)
    {K} (k : Split length K (fil a)) :
    Modest (fun y : left => ‖(y : ℂ)‖) (fun y => Split.pr K (fil.family p y)) := by
  have g : (domain D).Smooth M (fun z => p.x z) := by
    rw [funext e]
    have ex : (Room ℂ).Smooth (Room ℂ) Complex.exp :=
      Stage.smooth_room_iff.mpr Complex.contDiff_exp
    exact fun z => (((Room ℂ).smooth_cut D).trans ex z).trans (hu z)
  exact (B.echo D _ g cv _ (flat hp D le_rfl g.continuous)).growth
    (fun z => B.arc_chart (p.q z)) (s D cv) finite
    (fun z => k.vary finite (B.graded s (p.q z))) h
    (fun i j => slow_left _ h g e hu _ (deep _ _ (B.flag i j)))

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
