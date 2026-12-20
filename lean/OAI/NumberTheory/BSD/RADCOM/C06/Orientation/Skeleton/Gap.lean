module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Skeleton.Pair
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Step

/-! Anchors on a skeleton. Gap criteria via pair calculus. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul Loop Moves Shapes
open scoped Quaternion

namespace Face

/-- Gap test. -/
abbrev test (x y : Face) (q : ℍ) (f : HMat ℕ → ℝ) :=
  SF.gap f x.b y.b x.a y.a q

/-- Admissibility for a test. -/
structure Probes (x y : Face) (q : ℍ) : Prop where
  shape : x.shape = y.shape
  src : q ∈ x.shape.src.coeff
  tgt : q ∈ x.shape.tgt.coeff

namespace Probes

variable {x y : Face} {q : ℍ}

lemma one (s : x.shape = y.shape) : x.Probes y 1 :=
  ⟨s,one_mem _,one_mem _⟩

lemma i (sx : x.shape = ⟨.M,.M⟩) (sy : y.shape = ⟨.M,.M⟩) : x.Probes y qi :=
  ⟨sx.trans sy.symm, by rw [sx]; simp, by rw [sx]; simp⟩

lemma neg (h : x.Probes y q) : x.Probes y (-q) :=
  ⟨h.shape, neg_mem h.src, neg_mem h.tgt⟩

lemma step_a (h : x.Probes y q) :
    (SF.step x.a y.a q).Width (x.supp ∪ y.supp) :=
  SF.width_step (congrArg Shape.src h.shape)
    (Finset.mem_union_left _ x.a_mem) (Finset.mem_union_right _ y.a_mem) h.src

lemma step_b (h : x.Probes y q) :
    (SF.step x.b y.b q).Width (x.supp ∪ y.supp) :=
  SF.width_step (congrArg Shape.tgt h.shape)
    (Finset.mem_union_left _ x.b_mem) (Finset.mem_union_right _ y.b_mem) h.tgt

/-- Induction principle: test built additively from evaluations on PSD widths. -/
lemma ind (h : x.Probes y q) (P : ((HMat ℕ → ℝ) → ℝ) → Prop)
    (eval : ∀ W : HMat ℕ, W.Width (x.supp ∪ y.supp) → 0 ≤ W → P (fun f => f W))
    (add : ∀ u v, P u → P v → P (fun f => u f + v f))
    (sub : ∀ u v, P u → P v → P (fun f => u f - v f)) :
    P (x.test y q) :=
  let aux (t) (ht : x.Probes y t) :
      P (fun f => SF.diff f (SF.step x.b y.b t) (SF.step x.a y.a t)) :=
    sub _ _
      (sub _ _
        (add _ _
          (eval _ (ht.step_b.add ht.step_a)
            (add_nonneg (SF.step_nonneg _ _ _) (SF.step_nonneg _ _ _)))
          (eval _ .zero le_rfl))
        (eval _ ht.step_b (SF.step_nonneg _ _ _)))
      (eval _ ht.step_a (SF.step_nonneg _ _ _))
  add _ _ (aux q h) (aux _ h.neg)

lemma congr (h : x.Probes y q) {f g : HMat ℕ → ℝ}
    (e : ∀ W, W.Width (x.supp ∪ y.supp) → 0 ≤ W → f W = g W) :
    x.test y q f = x.test y q g :=
  h.ind (fun u => u f = u g) e (fun _ _ => congrArg₂ _) (fun _ _ => congrArg₂ _)

open Filter Topology in
lemma tendsto (h : x.Probes y q) {ι : Type*} {l : Filter ι}
    {f : ι → HMat ℕ → ℝ} {g : HMat ℕ → ℝ}
    (e : ∀ W, W.Width (x.supp ∪ y.supp) → 0 ≤ W →
      Tendsto (fun i => f i W) l (𝓝 (g W))) :
    Tendsto (fun i => x.test y q (f i)) l (𝓝 (x.test y q g)) :=
  h.ind (fun u => Tendsto (fun i => u (f i)) l (𝓝 (u g)))
    e (fun _ _ => Tendsto.add) (fun _ _ => Tendsto.sub)

end Probes
end Face

variable {κ : Type*}

/-- Selection of anchor kinds. -/
structure Compass (κ : Type*) [Shapes κ] where
  pick : Color → κ
  shape_pick (c) : shape (pick c) = ⟨c,.M⟩

attribute [simp] Compass.shape_pick

/-- Token from anchors. -/
def Compass.token [Shapes κ] (a : Compass κ) : Token (Move κ) where
  i := istep (a.pick .M)
  b := fwd (a.pick .M)
  x := fwd (a.pick .E)
  src_i := by simp [istep]
  tgt_i := by simp [istep]
  src_b := by simp [fwd]
  tgt_b := by simp [fwd]
  src_x := by simp [fwd]
  tgt_x := by simp [fwd]

variable [Deck κ]

/-- Function agrees with pattern polynomial, shifted, at least on PSD widths. -/
def TestsPair (P : Page κ) (x y : Tile κ) (f : HMat ℕ → ℝ) : Prop :=
  ∃ U, ∀ W, W.Width (x.supp ∪ y.supp) → 0 ≤ W → f W = P [x,y] (U+W)

namespace Skeleton

variable {P : Page κ} (h : Skeleton P) {f : HMat ℕ → ℝ}
include h

private lemma pair_diff {x y : Mark κ}
    (d : clear x y) (s : src x = src y) (t : tgt x = tgt y) (U : HMat ℕ) :
    let g := fun W => P [x.edge,y.edge] (U+W)
    SF.diff g (x.inRow+y.inRow).sq (x.outRow+y.outRow).sq +
    SF.diff g (y.inRow-x.inRow).sq (y.outRow-x.outRow).sq =
      2 * (2 - trace P [rv y.blue, x.blue]) := by
  have p := on_pair d
  have i := s ▸ in_tint x
  have o := t ▸ out_tint x
  dsimp only [SF.diff]
  rw [add_zero,
      mixed_diff (h.homog p) (h.shell p) (i.add (in_tint y)) (o.add (out_tint y)),
      mixed_diff (h.homog p) (h.shell p) ((in_tint y).sub i) ((out_tint y).sub o)]
  exact h.mixed_sum d

variable {x y : Tile κ}

private lemma pair_gap (tst : TestsPair P x y f) (d : Disjoint x.supp y.supp)
    (i j : Pick) {q} (probe : x.face.Probes y.face q)
    (s : i.col (shape x.kind) = (shape y.kind).src)
    (t : j.col (shape x.kind) = (shape y.kind).tgt)
    (pull_i : i.row x.face = QMat.scalar q * QMat.unitRow x.face.a)
    (pull_j : j.row x.face = QMat.scalar q * QMat.unitRow x.face.b) :
    x.face.test y.face q f =
      2 * (2 - trace P [rv (fwd y.kind), ⟨x.kind,i,j⟩]) := by
  obtain ⟨U,hU⟩ := tst
  rw [probe.congr (g:=fun W => P [x,y] (U+W)) hU, Face.test,SF.gap_comm,SF.gap]
  have e := h.pair_diff (x:=⟨x,i,j⟩) (y:=fwd y) d s t U
  simp only [fwd,Move.inRow_mk,Move.outRow_mk,Pick.row_a,Pick.row_b,pull_i,pull_j] at e
  rw [add_comm _ (QMat.unitRow y.face.a),
      add_comm _ (QMat.unitRow y.face.b)] at e
  simpa only [SF.step,QMat.scalar_neg,QMat.neg_mul,sub_eq_add_neg] using! e

lemma test_one (tst : TestsPair P x y f) (d : Disjoint x.supp y.supp)
    (s : shape x.kind = shape y.kind) :
    x.face.test y.face 1 f =
      2 * (2 - trace P [rv (fwd y.kind), fwd x.kind]) :=
  h.pair_gap tst d .a .b (.one (by rw [x.shape_face,y.shape_face,s]))
    (congrArg Shape.src s) (congrArg Shape.tgt s) (by simp) (by simp)

lemma test_i (tst : TestsPair P x y f) (d : Disjoint x.supp y.supp)
    (sx : shape x.kind = ⟨.M,.M⟩) (sy : shape y.kind = ⟨.M,.M⟩)
    {k : κ} (sk : (shape k).src = .M) :
    x.face.test y.face qi f =
      2 * (2 - trace P [rv (fwd y.kind), istep k, fwd x.kind, rv (istep k)]) := by
  rw [h.trace_twist sx sk sy]
  exact h.pair_gap tst d .ia .ib (.i (x.shape_face.trans sx) (y.shape_face.trans sy))
    (by simp [sx,sy]) (by simp [sx,sy])
    (Pick.row_ia (by simp [sx])) (Pick.row_ib (by simp [sx]))

lemma one_nonneg (tst : TestsPair P x y f) (d : Disjoint x.supp y.supp)
    (s : shape x.kind = shape y.kind) :
    0 ≤ x.face.test y.face 1 f := by
  rw [h.test_one tst d s]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h.pair_bound ..))

/-- The gap conditions yield a live token. -/
lemma live (a : Compass κ)
    (test : ∀ c, ∃ (x y : Tile κ), ∃ f,
      x.kind = a.pick c ∧ y.kind = a.pick c ∧ Disjoint x.supp y.supp ∧
      TestsPair P x y f ∧ x.face.test y.face 1 f = 0 ∧
      (c = .M → 0 < x.face.test y.face qi f)) :
    a.token.Live (trace P) := by
  have mm : (shape (a.pick .M)).src = .M := by simp
  have back (c) : trace P [rv (fwd (a.pick c)), fwd (a.pick c)] = 2 := by
    obtain ⟨x,y,f,ex,ey,d,t,w,_⟩ := test c
    rw [h.test_one t d (by rw [ex,ey]), ex,ey] at w
    linarith
  refine
    { toIsTrace := h.traced.toIsTrace
      i_re := h.trace_i mm
      i_back := h.trace_i_back mm
      b_back := back .M
      x_back := back .E
      lt := ?_ }
  obtain ⟨x,y,f,ex,ey,d,t,_,w⟩ := test .M
  have pos := w rfl
  rw [h.test_i t d (by simp [ex]) (by simp [ey]) mm, ex,ey] at pos
  exact sub_pos.mp (pos_of_mul_pos_right pos (by norm_num))

end Skeleton
end OAI.NumberTheory.BSD.RADCOM.Ori
