module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Models
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.Loose

/-!
# Positive models and families

* A model is a holomorphic matrix applied (pushforward) to a fixed nice
  program. Sum, extend, tensor stay of this form. For tensor use
  interchange modulo zero fee.
* Compute model volume by presenting the program by generator plus
  equations: it is a holomorphically varying generator volume minus
  a constant (the denominator, from the equations). Therefore the
  finite-row maximum principle applies.
* All these results pass readily from models to positive families by
  continuity for gap.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat H2 _root_.Filter Filter Topology

variable {A B C D : Slot} {e : Env}
variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  {test : (ℂ → K) → Prop} {other : (ℂ → L) → Prop}

namespace OpHol

variable {F : (ℕ → K) → Op A B}

private theorem pull (h : OpHol test F) (f : ℕ → L → K)
    (hc : ∀ i, Continuous (f i))
    (hk : ∀ i d, other d → test (f i ∘ d)) :
    OpHol other (fun x => F (fun i => f i (x i))) := by
  intro i a b
  obtain ⟨g, hg, k⟩ := h i a b
  exact ⟨g ∘ f i, ⟨hg.1.comp (hc i), fun d hd => hg.2 _ (hk _ d hd)⟩, fun x => k _⟩

private theorem kron {G : (ℕ → K) → Op C D} (h : OpHol test F) (k : OpHol test G) :
    OpHol test (fun x => F x ⍟ G x) := by
  rintro i ⟨a, c⟩ ⟨b, d⟩
  obtain ⟨f, hf, l⟩ := h i a b
  obtain ⟨g, hg, m⟩ := k i c d
  exact ⟨f * g, ⟨hf.1.mul hg.1, fun t ht z hz => (hf.2 t ht z hz).mul (hg.2 t ht z hz)⟩,
    fun x => by simp [l, m]⟩

private theorem cols {G : (ℕ → K) → Op A C} (h : OpHol test F) (k : OpHol test G) :
    OpHol test (fun x => (F x).cols (G x)) := by
  rintro i a (b | c)
  · exact h i a b
  · exact k i a c

private theorem bidi {G : (ℕ → K) → Op C D} (h : OpHol test F) (k : OpHol test G) :
    OpHol test (fun x => (F x).bidi (G x)) := by
  rintro i (a | c) (b | d)
  · exact h i a b
  · exact OpHol.const (test:=test) (0 : Op A D) i a d
  · exact OpHol.const (test:=test) (0 : Op C B) i c b
  · exact k i c d

private theorem mm {G : (ℕ → K) → Op B C} (h : OpHol test F) (k : OpHol test G) :
    OpHol test (fun x => F x ◆ G x) := by
  intro i a c
  choose f hf l using h i a
  choose g hg m using fun b => k i b c
  refine ⟨fun x => ∑ b, f b x * g b x, ⟨continuous_finsetSum _ (fun b _ =>
    (hf b).1.mul (hg b).1), fun d hd z hz => ?_⟩, fun x => by simp [Matrix.mul_apply, l, m]⟩
  exact DifferentiableAt.fun_sum fun b _ => ((hf b).2 d hd z hz).mul ((hg b).2 d hd z hz)

end OpHol

private theorem disk_row {F : (ℕ → K) → Op A B} (h : OpHol test F)
    (hf : ∀ x, (F x).Surj) (lay : e.Layer B)
    (i : ℕ) (c r : ℝ) (hr : 0 < r) :
    ∃ v, DiskUpper test v ∧ ∀ x : ℕ → K, v (x i) = (e.raw (A:=A) lay i (F x i) - c) / r := by
  classical
  choose f hf' l using h i
  let mat (x) : Matrix (A i) (B i) ℂ := Matrix.of fun a b => f a b x
  have cm : Continuous mat := continuous_matrix fun a b => (hf' a b).1
  have eq (x : ℕ → K) : mat (x i) = F x i :=
    Matrix.ext fun a b => (l a b x).symm
  have sur (x) : ∃ n : Matrix (B i) (A i) ℂ, mat x * n = 1 := by
    obtain ⟨n, hn⟩ := hf (fun _ => x)
    rw [eq (fun _ => x)]
    exact ⟨n i, congrFun hn i⟩
  refine ⟨fun x => (e.raw (A:=A) lay i (mat x) - c) / r, ⟨?_, ?_⟩, fun x => by dsimp only; rw [eq]⟩
  · have usc := (e.law.usc (A:=A) lay i)
    have u := upperSemicontinuousOn_univ_iff.mp (usc.comp cm.continuousOn (fun x _ => sur x))
    intro x b hb
    simp only [div_lt_iff₀ hr, sub_lt_iff_lt_add] at hb ⊢
    exact u x _ hb
  · intro d hd g hg
    obtain ⟨z, hz, k⟩ := e.law.disk (A:=A) lay i (fun z => mat (d z)) (fun z => r * g z)
      (fun _ h a b => (hf' a b).2 d hd _ h)
      (fun _ h => (hg _ h).const_mul _) (fun _ _ => sur _)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at k
    refine ⟨z, hz, ?_⟩
    field_simp
    linarith only [k]

namespace Cloud
variable [Live A] [Live B]
variable {X : (ℕ → K) → Cloud e A} {Y : (ℕ → K) → Cloud e B}
namespace Model

private theorem of_prog {x : Program e A} (hx : x.Admitted) :
    Model test (fun _ => ofProg x) :=
  ⟨_, x, _, hx.nice, .const 1, fun _ => ⟨⟨1, by simp⟩, by simpa, by simp⟩⟩

private theorem empty [IsEmpty K] : Model test X :=
  (Subsingleton.elim (fun _ => ofProg 0) X) ▸ of_prog .zero

private theorem pull (h : Model test X) (f : ℕ → L → K)
    (hc : ∀ i, Continuous (f i))
    (hk : ∀ i d, other d → test (f i ∘ d)) :
    Model other (fun y => X (fun i => f i (y i))) := by
  obtain ⟨_, _, _, n, k, l⟩ := h
  exact ⟨_, _, _, n, k.pull f hc hk, fun _ => l _⟩

open Program

private theorem plus (h : Model test X) (k : Model test Y) :
    Model test (fun x => (X x).sum (Y x)) := by
  obtain ⟨_, _, _, n, h, l⟩ := h
  obtain ⟨_, _, _, m, k, r⟩ := k
  have fit := e.fits_own (A + B)
  refine ⟨_, _, _, (n.mono fit.left.gle).sum (m.mono fit.right.gle), h.bidi k, fun x => ?_⟩
  obtain ⟨s, hx, p⟩ := l x
  obtain ⟨u, hy, q⟩ := r x
  refine ⟨s.bidi u, ?_⟩
  rw [push_bidi, ofProg_sum hx hy, p, q]
  exact ⟨hx.sum hy, rfl⟩

private theorem ext (h : Model test X) (k : Model test Y)
    {F : (ℕ → K) → Op B A} (hf : OpHol test F) (ha : ∀ x, e.Admits (F x)) :
    Model test (fun x => (X x).extend (F x) (Y x)) := by
  rcases isEmpty_or_nonempty K with hem | ⟨⟨a⟩⟩
  · exact empty
  obtain ⟨_, _, _, n, h, l⟩ := h
  obtain ⟨_, _, _, m, k, r⟩ := k
  refine ⟨_, _, _, (n.mono (ha (fun _ => a)).peers.fits.gle).sum m,
    (hf.cols (.const 1)).mm (h.bidi k), fun x => ?_⟩
  obtain ⟨s, hx, p⟩ := l x
  obtain ⟨u, hy, q⟩ := r x
  refine ⟨Surj.mm ⟨_, cols_inr ..⟩ (s.bidi u), ?_⟩
  rw [← push_push, push_bidi, ← extend_eq, ofProg_extend hx hy (ha x), p, q]
  exact ⟨hx.extend hy (ha x), rfl⟩

private theorem change (h : Model test X) {g : (ℕ → K) → BasisChange B A}
    (hg : OpHol test fun x => (g x).mat) (hr : ∀ x, e.Ready (g x)) :
    Model test (fun x => act (g x) (X x)) := by
  rcases isEmpty_or_nonempty K with hem | ⟨⟨a⟩⟩
  · exact empty
  obtain ⟨_, _, _, n, h, l⟩ := h
  rw [← (g (fun _ => a)).own] at n
  refine ⟨_, _, _, n, hg.mm h, fun x => ?_⟩
  obtain ⟨s, hx, p⟩ := l x
  refine ⟨(g x).surj.mm s, ?_⟩
  rw [← push_push, ofProg_act hx (hr x), p]
  exact ⟨hx.change (hr x), rfl⟩

private theorem tensor (h : Model test X) (k : Model test Y) :
    Model test (fun x => (X x).ten (Y x)) := by
  obtain ⟨_, _, _, n, h, l⟩ := h
  obtain ⟨_, _, _, m, k, r⟩ := k
  have nm := n.ten m
  rw [← Shape.own_mul] at nm
  refine ⟨_, _, _, nm, h.kron k, fun x => ?_⟩
  obtain ⟨s, hx, p⟩ := l x
  obtain ⟨u, hy, q⟩ := r x
  have same := (n.ten_push m s u).symm
  rw [← Shape.own_mul] at same
  refine ⟨s.kron u, ?_⟩
  dsimp only
  rw [← p, ← q, ← ofProg_ten hx hy]
  have pr := hx.ten hy
  refine (and_iff_left_of_imp fun h => (ofProg_eq h pr).mpr same).mpr ?_
  exact ⟨same.warm pr.toWarm, nm.push (s.kron u)⟩

private theorem volume (h : Model test X) :
    ∃ v : ℕ → K → ℝ, (∀ i, DiskUpper test (v i)) ∧
      ∀ x : ℕ → K, Tendsto (fun i => v i (x i)) e.u (𝓝 (vol (X x))) := by
  obtain ⟨_, y, F, n, h, l⟩ := h
  obtain ⟨E, G, hg, rfl⟩ := n.pp
  let c := e.total (G.push surj_snd)
  choose v up r using fun i => disk_row (e:=e) ((h.bidi (.const (1 : Op E E))).mm (.const G.row))
    (fun x => ((l x).1.bidi .one).mm G.full) G.lay i (c i) _ (A.own.pos i)
  refine ⟨v, up, fun x => e.ζ_cash.mp ?_⟩
  obtain ⟨s, hx, p⟩ := l x
  rw [← p, vol_ofProg hx, v_present_push _ hg s, RowData.value, RowData.value, ← map_sub]
  simp_rw [r]
  rfl

end Model

namespace PositiveProofs

private theorem binary [Live C] (h : Positive test X) (k : Positive test Y)
    (f : (ℕ → K) → Cloud e A → Cloud e B → Cloud e C)
    (model : ∀ {X Y}, Model test X → Model test Y → Model test (fun x => f x (X x) (Y x)))
    (a b : ℝ) (g : ∀ x P P' Q Q', gap (f x P Q) (f x P' Q') ≤ a * gap P P' + b * gap Q Q') :
    Positive test (fun x => f x (X x) (Y x)) := by
  intro ε hε
  let δ := ε / (|a| + |b| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨_, u, m⟩ := h δ hd
  obtain ⟨_, v, n⟩ := k δ hd
  have w (x) {P P' Q Q'} (p : gap P P' ≤ δ) (q : gap Q Q' ≤ δ) :
      gap (f x P Q) (f x P' Q') ≤ ε := calc
    _ ≤ |a| * δ + |b| * δ := (g ..).trans (add_le_add
      (mul_le_mul (le_abs_self _) p (gap_nonneg ..) (abs_nonneg _))
      (mul_le_mul (le_abs_self _) q (gap_nonneg ..) (abs_nonneg _)))
    _ ≤ (|a| + |b| + 1) * δ := by rw [← add_mul]; gcongr 1; simp
    _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨_, model u v, fun x => ⟨w x (m x).1 (n x).1, w x (m x).2 (n x).2⟩⟩

private theorem gaps {P Q : Cloud e A} {ε} (h : dist P Q ≤ ε) :
    gap P Q ≤ ε ∧ gap Q P ≤ ε :=
  ⟨(gap_le_dist ..).trans (by simpa), (gap_le_dist ..).trans (by rw [dist_comm]; simpa)⟩

public section

theorem const (X : Cloud e A) : Positive test (fun _ => X) := by
  intro ε he
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Metric.mem_closure_iff.mp (dense_ofProg X) ε he
  exact ⟨_, .of_prog hx, fun _ => gaps h.le⟩

theorem approx (h : ∀ ε : ℝ, 0 < ε → ∃ X', Positive test X' ∧
    ∀ x, gap (X x) (X' x) ≤ ε ∧ gap (X' x) (X x) ≤ ε) :
    Positive test X := by
  intro ε he
  obtain ⟨_, k, l⟩ := h _ (half_pos he)
  obtain ⟨_, k', l'⟩ := k _ (half_pos he)
  exact ⟨_, k', fun x =>
    ⟨(gap_triangle ..).trans ((add_le_add (l x).1 (l' x).1).trans (add_halves ε).le),
     (gap_triangle ..).trans ((add_le_add (l' x).2 (l x).2).trans (add_halves ε).le)⟩⟩

theorem approx_dist (h : ∀ ε : ℝ, 0 < ε → ∃ X', Positive test X' ∧
    ∀ x, dist (X x) (X' x) ≤ ε) :
    Positive test X := by
  apply approx
  intro ε he
  obtain ⟨_, k, l⟩ := h ε he
  exact ⟨_, k, fun x => gaps (l x)⟩

theorem pull (h : Positive test X) (f : ℕ → L → K)
    (hc : ∀ i, Continuous (f i))
    (hk : ∀ i d, other d → test (f i ∘ d)) :
    Positive other (fun y => X (fun i => f i (y i))) := by
  intro ε he
  obtain ⟨_, k, l⟩ := h ε he
  exact ⟨_, k.pull f hc hk, fun x => l _⟩

theorem ten (h : Positive test X) (k : Positive test Y) :
    Positive test (fun x => (X x).ten (Y x)) := by
  exact binary h k (fun _ => Cloud.ten) Model.tensor 1 1 fun _ _ _ _ _ => by
    simp only [one_mul]; exact gap_ten ..

theorem sum (h : Positive test X) (k : Positive test Y) (hp : e.Peers A B) :
    Positive test (fun x => (X x).sum (Y x)) := by
  exact binary h k (fun _ => Cloud.sum) Model.plus _ _ fun _ _ _ _ _ => (gap_sum hp ..).le

theorem extend (h : Positive test X) (k : Positive test Y)
    {F : (ℕ → K) → Op B A} (hf : OpHol test F) (ha : ∀ x, e.Admits (F x)) :
    Positive test (fun x => (X x).extend (F x) (Y x)) := by
  exact binary h k (fun x p => p.extend (F x)) (fun h k => h.ext k hf ha)
    (e.ratio A B) 1 fun x _ _ _ _ => by rw [one_mul]; exact gap_extend (ha x) ..

theorem act (h : Positive test X) {g : (ℕ → K) → BasisChange B A}
    (hg : OpHol test fun x => (g x).mat) (hr : ∀ x, e.Ready (g x)) :
    Positive test (fun x => act (g x) (X x)) := by
  intro ε he
  obtain ⟨_, k, l⟩ := h ε he
  exact ⟨_, k.change hg hr, fun x => by simp only [gap_act (hr x)]; exact l x⟩

theorem volume (h : Positive test X) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : ℕ → K → ℝ, (∀ i, DiskUpper test (v i)) ∧
      ∀ x : ℕ → K, ∀ᶠ i in e.u, |vol (X x) - v i (x i)| ≤ ε := by
  obtain ⟨Y, k, l⟩ := h _ (half_pos hε)
  obtain ⟨v, up, t⟩ := k.volume
  refine ⟨v, up, fun x => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (t x) _ (half_pos hε)] with i hi
  rw [dist_comm, Real.dist_eq] at hi
  refine (abs_sub_le _ (vol (Y x)) _).trans ((add_le_add ?_ hi.le).trans (add_halves ε).le)
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_sub_right (vol_mono le_sup_left) _).trans (l x).1,
    (sub_le_sub_right (vol_mono le_sup_left) _).trans (l x).2⟩

end
end PositiveProofs
end Cloud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
