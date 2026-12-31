module

public import OAI.NumberTheory.Langlands.Bose.Layer
public import OAI.NumberTheory.Langlands.Bose.Chord

/-! # Recovering a pure convex probe by potential drops -/

public section
namespace OAI.NumberTheory.Langlands.Bose.Layer

open Tensor _root_.MeasureTheory Filter Topology

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A} {y : A}

variable {n : ℕ} {t : Finset Space} {f g : Space → ℝ}
  [ChordAPI] (S : Layer n t) (hd : σ.Euclidean)

include hd

private theorem via (h : S.In f) (k : S.In g) (le : f ≤ g)
    (r : Read σ s x y f) {u : Sheet Space A} {c : ℝ}
    (p : ∀ z, Read σ s z y g → Pays σ.p s z u c) :
    Pays σ.p s x u ((∫ z, g z - f z ∂beta σ.b) + c) := by
  have near := h.near.trans k.near.symm
  obtain ⟨l, _, up, _⟩ := ChordAPI.chord k.pl k.pl le le near near
  let H := Stage.readLaw hd s
  exact (H.upgrade_pay up r).of_append (p _ (H.upgrade_read up r)) (H.upgrade_del up y)

private theorem final (h : S.In f) (r : Read σ s x y f) :
    Pays σ.p s x (S.F.sheet σ.b y) (∫ z, S.U z - f z ∂beta σ.b) := by
  rw [← add_zero (∫ z, S.U z - f z ∂beta σ.b)]
  refine via S hd h S.top h.le r (fun z u => ?_)
  have cv : Covers σ s z y S.F := fun _ he => u.tap (Fan.le_prof he)
  exact pays_zero.mpr cv.free

variable (ok : CutOK K n) (hy : y ^ n = y)
include ok hy

private theorem tail_fill (m : ℕ)
    {c : ℝ} (hc : 0 ≤ c) (h : S.In f) (le : S.cap c ≤ f) (r : Read σ s x y f) :
    Pays σ.p s x (S.F.sheet σ.b y)
      (S.due σ.b f + S.tail σ.b ((n : ℝ)^m*c)) := by
  induction m generalizing c f x with
  | zero =>
    rw [pow_zero, one_mul]
    refine (final S hd h r).mono (le_add_of_nonneg_of_le (S.due_nn _ h) ?_)
    exact integral_mono (S.top.int h _) (S.top.int (S.cap_in hc) _)
      (fun z => sub_le_sub le_rfl (le z))
  | succ m ih =>
    have hc' := mul_nonneg S.pos.le hc
    have lift : Read σ s x y (dilation n (S.cap c)) := by
      have up := (r.mono (S.cap_in hc).pl le).frob hd n (by exact_mod_cast S.pos) ok
      rw [hy] at up
      exact up
    rw [← S.due_step σ.b h hc, add_assoc, pow_succ, mul_assoc]
    have k := h.join (S.cap_in hc')
    exact via S hd (h.join (S.cap_in hc).dilate) k
      (sup_le_sup le_rfl (by rw [S.dil_cap]; exact inf_le_right)) (r.max hd lift)
      (fun _ => ih hc' k le_sup_right)

private theorem capped {c : ℝ} (hc : 0 < c) (h : S.In f) (le : S.cap c ≤ f)
    (r : Read σ s x y f) :
    Pays σ.p s x (S.F.sheet σ.b y) (S.due σ.b f) := by
  rw [← add_zero (S.due σ.b f)]
  have lim := (S.tail_zero σ.b).comp
    ((tendsto_pow_atTop_atTop_of_one_lt S.one).atTop_mul_const hc)
  exact Pays.limit (lim.const_add _) (Eventually.of_forall fun m =>
    tail_fill S hd ok hy m hc.le h le r)

theorem fill (h : S.In f) (r : Read σ s x y f) :
    Pays σ.p s x (S.F.sheet σ.b y) (S.due σ.b f) := by
  rw [← zero_add (S.due σ.b f)]
  refine Pays.limit ((S.foot_zero σ.b).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have cap := S.cap_in hc.le
  have k := h.join cap
  refine (via S hd h k le_sup_left r (fun _ =>
    capped S hd ok hy hc k le_sup_right)).mono
    (add_le_add ?_ (S.due_anti _ h k le_sup_left))
  refine integral_mono (k.int h _) (cap.int S.bottom _) (fun z => ?_)
  have := h.ge z; have := cap.ge z
  simp only [Pi.sup_apply]
  grind

end OAI.NumberTheory.Langlands.Bose.Layer
