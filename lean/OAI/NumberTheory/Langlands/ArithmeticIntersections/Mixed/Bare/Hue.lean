module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.Paint
import OAI.NumberTheory.Langlands.CellRdist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.InsignRank

/-!
# Bare wing signs: uniform closure of painted families

As in Insign/InsignOps (Chamber), using padded signs as the exact case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands

open scoped Ac
open Beta BLine LForm

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {Ω : Type} {b : Box K}
  {W : Wings b (FB.system C)} {s : Stage b Ω}
  {P Q : FG C} {A : LForm P} {B : LForm Q}
  {x : Ω → Cell A} {y : Ω → Cell B} {σ τ : Rack.Side}

/-- Uniform closure under d₁ on active samples. -/
def Hue (W : Wings b (FB.system C)) (s : Stage b Ω) (σ : Rack.Side) (x : Ω → Cell A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y : Ω → Cell A, Paint W s σ y ∧
    ∀ i, W.Active s i → rdist (x i) (y i) ≤ ε

lemma Paint.hue (h : Paint W s σ x) : Hue W s σ x :=
  fun _ he => ⟨_, h, fun _ _ => by simpa using he.le⟩

lemma Pads.hue (h : Pads x y) (k : W.Insign s σ y) : Hue W s σ x :=
  (h.paint k).hue

lemma hue (h : W.Insign s σ x) : Hue W s σ x := (paint h).hue

namespace Hue

open Geometry.Langlands

lemma uniform (h : ∀ ε : ℝ, 0 < ε → ∃ y : Ω → Cell A,
    Hue W s σ y ∧ ∀ i, W.Active s i → rdist (x i) (y i) ≤ ε) :
    Hue W s σ x := by
  intro ε he
  obtain ⟨y,hy,hxy⟩ := h _ (half_pos he)
  obtain ⟨z,hz,hyz⟩ := hy _ (half_pos he)
  refine ⟨z,hz,fun i hi => (rdist_triangle _ (y i) _).trans ?_⟩
  exact (add_le_add (hxy i hi) (hyz i hi)).trans_eq (add_halves ε)

lemma pair (h : Hue W s σ x) (k : Hue W s τ y) {ε : ℝ} (he : 0 < ε) :
    ∃ u v, Paint W s σ u ∧ Paint W s τ v ∧
      ∀ i, W.Active s i → rdist (x i) (u i) + rdist (y i) (v i) ≤ ε := by
  obtain ⟨u,hu,a⟩ := h _ (half_pos he)
  obtain ⟨v,hv,b⟩ := k _ (half_pos he)
  exact ⟨_,_,hu,hv,fun i hi => (add_le_add (a i hi) (b i hi)).trans_eq (add_halves ε)⟩

lemma map (h : Hue W s σ x) {t : Ω → Cell A → Cell B}
    (ht : ∀ {x}, Paint W s σ x → Paint W s σ (fun i => t i (x i)))
    (hl : ∀ i x y, rdist (t i x) (t i y) ≤ rdist x y) :
    Hue W s σ (fun i => t i (x i)) := by
  intro ε he
  obtain ⟨u,hu,a⟩ := h ε he
  exact ⟨_,ht hu,fun i hi => (hl ..).trans (a i hi)⟩

lemma reframe (h : Hue W s σ x) (e : IsoA P Q) :
    Hue W s σ (fun i => Cell.reframe e (x i)) :=
  h.map (t := fun _ => Cell.reframe e) (fun a => a.move e (fun _ => rfl)) (by simp)

lemma rebase (h : Hue W s σ x)
    {L : LForm P} (t : EBT.Same (Finish.mk A) (Finish.mk L)) :
    Hue W s σ (fun i => EBT.Cell.rebase t (x i)) :=
  h.map (t := fun _ => EBT.Cell.rebase t)
    (fun a => a.move (.refl _) (fun _ => CForm.reframe_refl _)) (by simp)

lemma sum (h : Hue W s σ x) (k : Hue W s σ y) :
    Hue W s σ (fun i => Cell.sum (x i) (y i)) := by
  intro ε he
  obtain ⟨_,_,hu,hv,a⟩ := h.pair k he
  exact ⟨_,hu.sum hv,fun i hi => by rw [Cell.rdist_sum]; exact a i hi⟩

lemma tensor (h : Hue W s σ x) (k : Hue W s σ y) :
    Hue W s σ (fun i => Cell.tensor (x i) (y i)) := by
  intro ε he
  obtain ⟨c,hc,l⟩ := Cell.exists_rdist_tensor A B
  obtain ⟨_,_,hu,hv,a⟩ := h.pair k (div_pos he hc)
  exact ⟨_,hu.tensor hv,fun i hi => (l ..).trans ((le_div_iff₀' hc).mp (a i hi))⟩

lemma project (h : Hue W s .pos x) {f : Mor P Q} (hf : f.Epic) :
    Hue W s .pos (fun i => Cell.project hf (x i)) :=
  h.map (t := fun _ => Cell.project hf) (fun a => a.project hf) (fun _ => Cell.rdist_project hf)

lemma restrict (h : Hue W s .neg x) {f : Mor Q P} (hf : f.Monic) :
    Hue W s .neg (fun i => Cell.restrict hf (x i)) :=
  h.map (t := fun _ => Cell.restrict hf) (fun a => a.restrict hf) (fun _ => Cell.rdist_restrict hf)

lemma continuous_rank (h : Hue W s σ x)
    {v} (hv : v ∈ b.bd) {z} (hz : pt z ∈ W.U v) :
    ContinuousAt (fun a => rk (x (s.read v a))) z := by
  apply Wings.continuous_rank_of_approx hv hz
  intro ε he
  obtain ⟨t,⟨_,_,n,g⟩,d⟩ := h ε he
  exact ⟨t, by simpa only [rk_pad n] using g.continuous_rank hv hz, d⟩

variable [IsAlgClosed K]

lemma shift (h : Hue W s σ x) {f} (hf : W.Prescription s f) :
    Hue W s σ (fun i => BT.shift (x i) (f i)) :=
  h.map (t := fun i x => BT.shift x (f i)) (fun a => a.shift hf) (by simp)

variable [Rack.NatTransferWorks.{0,0}] [CompleteSpace K]

lemma rank (h : Hue W s .pos x) : W.Comparison s (fun i => rk (x i)) := by
  apply Wings.Comparison.uniform
  intro ε he
  obtain ⟨u,hu,a⟩ := h ε he
  exact ⟨_,hu.rank,fun i hi => (abs_rk_sub_le_rdist ..).trans (a i hi)⟩

lemma neg_rank (h : Hue W s .neg x) : W.Comparison s (fun i => -rk (x i)) := by
  apply Wings.Comparison.uniform
  intro ε he
  obtain ⟨u,hu,a⟩ := h ε he
  exact ⟨_,hu.neg_rank,fun i hi => by
    rw [dist_neg_neg]
    exact (abs_rk_sub_le_rdist ..).trans (a i hi)⟩

lemma gap (h : Hue W s .pos x) {z} (k : Hue W s .neg z) :
    W.Comparison s (fun i => Langlands.gap (x i) (z i)) := by
  apply Wings.Comparison.uniform
  intro ε he
  obtain ⟨u,v,hu,hv,a⟩ := h.pair k he
  refine ⟨_,hu.gap hv,fun i hi => le_trans ?_ (a i hi)⟩
  have l (x y u v : Cell A) : Langlands.gap x u - Langlands.gap y v ≤ rdist x y + rdist u v := by
    rw [rdist_comm u v]
    linarith [gap_triangle x y u, gap_triangle y v u, gap_le_rdist x y, gap_le_rdist v u]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨l .., by rw [rdist_comm (x i), rdist_comm (z i)]; exact l ..⟩

end Hue

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
