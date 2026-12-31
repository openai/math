module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Priced
public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Sound

/-!
# Finite-position score rules
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor
open scoped Classical

namespace Runway

variable {F S : Type} [Field F] [PseudoMetricSpace S]

/-- Standing assumptions for a deterministic price. -/
structure Good (r : Runway S) (g : Price S F) (τ : Tariff F) : Prop where
  iso : Isometry r.far
  law : g.MetricLaw τ
  na : τ.side = 0

namespace Good

variable [ScoreAPI]
  {r : Runway S} {g : Price S F} {τ : Tariff F}
  (h : r.Good g τ) {J : ℝ}
  {R T C R' T' C' α β : Type}
  [Fintype R] [Fintype T] [Fintype C]
  [Fintype R'] [Fintype T'] [Fintype C']
  {x : Tri F R T C}

include h

lemma score : g.ScoreLaw τ := h.law.toLaw.score

lemma equiv [Finite α] [Finite β]
    {A : Format S α} {B : Format S β}
    {t : α → F} {u : β → F} {σ φ}
    (e : α ≃ β) (hs : A.LocalSum σ) (hf : B.LocalSum φ)
    (fmt : FitTape A B e) (eq : ∀ a, u (e a) = t a)
    (sc : ∀ a, φ (e a) = σ a) :
    g.score B u φ = g.score A t σ :=
  (h.score.pad e ⟨fmt, eq, fun b n => (n (e.surjective b)).elim⟩ hs hf
    (fun a _ => (sc a).symm)).symm
omit [Fintype R] [PseudoMetricSpace S] [ScoreAPI] h in
lemma ne (hx : x.Sound) : x.entries ≠ 0 := by
  intro e
  obtain ⟨⟨i⟩,hr⟩ := hx
  obtain ⟨a,k⟩ := hr i
  have z (b c) : x.mat (i,b) c = 0 := congrFun e (i,b,c)
  simpa [z] using k i

variable (D : Format S T)

lemma priced (hx : x.Sound) :
    g.score (r.fmt J D) x.entries x.scores = ↑(r.priced g D x J) := by
  unfold Runway.priced
  cases e : g.score (r.fmt J D) x.entries x.scores
  · exact False.elim (ne hx (h.score.bot_iff.mp e))
  · rw [WithBot.unbotD_coe]

lemma priced_reindex (hx : x.Sound) (i : R ≃ R') (b : T ≃ T') (c : C ≃ C')
    (E : Format S T') (f : FitTape D E b) :
    r.priced g E (x.reindex i b c) J = r.priced g D x J := by
  apply WithBot.coe_eq_coe.mp
  rw [← h.priced E (hx.reindex ..),← h.priced D hx]
  refine h.equiv (i.prodCongr (b.prodCongr c)) (r.scores_local ..) (r.scores_local ..) ?_ ?_ ?_
  · exact FitTape.prod (by intro; simp) (f.prod (by intro; simp))
  · simp [Tri.entries,Tri.reindex]
  · simp [Tri.scores,Tri.reindex]

lemma priced_shift (hx : x.Sound) (a : ℝ) :
    r.priced g D (x.shift a) J = r.priced g D x J + a := by
  apply le_antisymm
  · apply WithBot.coe_le_coe.mp
    rw [← h.priced D (hx.shift _), WithBot.coe_add, ← h.priced D hx]
    exact h.score.mono (r.scores_local ..) a (fun _ _ => le_rfl)
  · rw [← le_sub_iff_add_le, sub_eq_add_neg]
    apply WithBot.coe_le_coe.mp
    rw [← h.priced D hx,WithBot.coe_add, ← h.priced D (hx.shift _)]
    exact h.score.mono (r.scores_local ..) _ (fun i _ => by simp [Tri.scores,Tri.shift,Tri.bump])

lemma priced_row_le (hx : x.Sound) (M : Matrix R' R F) (hy : (x.row M).Sound)
    (a : ℝ) (bd : ∀ i j, τ.charge (M i j) ≤ ↑a) :
    r.priced g D (x.row M) J ≤ r.priced g D x J + a := by
  apply WithBot.coe_le_coe.mp
  have e : (x.row M).entries = act M x.entries := by
    funext i
    simp [Tri.entries,Tri.row,act,finsum_eq_sum_of_fintype]
  rw [← h.priced D hy,WithBot.coe_add,← h.priced D hx,e]
  refine h.score.matrix_le h.na _ _ _ _ _ (r.scores_local ..) ?_
  intro j i k _
  rw [add_comm]
  exact add_le_add_right (bd i j) _
section
omit [Fintype R] [Fintype T] [Fintype C] [PseudoMetricSpace S] [ScoreAPI] h

def rot : C × (R × T) ≃ R × T × C :=
  (Equiv.prodComm ..).trans (Equiv.prodAssoc ..)

private lemma rot_fit :
    FitTape ((Format.single r.center).prod ((Format.single (r.far J)).prod D))
      (r.fmt J D) (rot (R:=R) (C:=C)) :=
  fun _ _ _ => ⟨fun ⟨a,b,c⟩ => ⟨c,a,b⟩,fun ⟨a,b,c⟩ => ⟨b,c,a⟩⟩

private lemma rot_local {σ : R × T × C → ℝ} (hs : (r.fmt J D).LocalSum σ) :
    ((Format.single r.center).prod ((Format.single (r.far J)).prod D)).LocalSum (σ ∘ rot) :=
  hs.comp rot (fun i => ⟨i,fun _ _ a => (rot_fit D ..).mpr a⟩)

end

lemma score_col_le {y : Tri F R T C'}
    (M : Matrix C C' F) (eq : y.mat = x.mat * M)
    {σ ψ} (hs : (r.fmt J D).LocalSum σ) (hf : (r.fmt J D).LocalSum ψ)
    (a : ℝ)
    (bd : ∀ i j k l,
     τ.charge (M i j) + ↑(ψ (k,l,j)) ≤ ↑(σ (k,l,i)) + ↑a) :
    g.score (r.fmt J D) y.entries ψ ≤ g.score (r.fmt J D) x.entries σ + ↑a := by
  rw [h.equiv (t := y.entries ∘ rot) rot (rot_local D hf) hf
        (rot_fit D) (fun _ => rfl) (fun _ => rfl),
      h.equiv (t := x.entries ∘ rot) rot (rot_local D hs) hs
        (rot_fit D) (fun _ => rfl) (fun _ => rfl)]
  have e : y.entries ∘ rot = act M.transpose (x.entries ∘ rot) := by
    funext i
    change y.mat i.2 i.1 = ∑ᶠ j, M j i.1 * x.mat i.2 j
    simp [eq,Matrix.mul_apply,finsum_eq_sum_of_fintype,mul_comm]
  rw [e]
  exact h.score.matrix_le h.na _ _ _ _ _ (rot_local D hs) (fun _ _ _ _ => bd ..)

lemma priced_col_le (hx : x.Sound) {y : Tri F R T C'} (hy : y.Sound)
    (M : Matrix C C' F) (eq : y.mat = x.mat * M)
    (a : ℝ) (bd : ∀ i j, τ.charge (M i j) + ↑(y.score j) ≤ ↑(x.score i) + ↑a) :
    r.priced g D y J ≤ r.priced g D x J + a := by
  apply WithBot.coe_le_coe.mp
  rw [← h.priced D hy,WithBot.coe_add,← h.priced D hx]
  exact h.score_col_le D M eq (r.scores_local ..) (r.scores_local ..) a
    (fun i j _ _ => bd i j)
lemma priced_face_le (hx : x.Sound) {y : Tri F R T C} (hy : y.Sound)
    (a : R → ℝ) (c : C → ℝ)
    (pos : ∀ i j k, x.mat (i,j) k ≠ 0 → 0 ≤ a i + c k)
    (eq : ∀ i j k, y.mat (i,j) k = if a i + c k = 0 then x.mat (i,j) k else 0)
    (sc : y.score = x.score) :
    r.priced g D y J ≤ r.priced g D x J := by
  apply WithBot.coe_le_coe.mp
  let e : R × T × C → ℝ := fun i => a i.1 + c i.2.2
  have loc : (r.fmt J D).LocalSum e :=
    .add (.site (r.far J) (fun _ _ h => congrArg a (h.1 (Finset.mem_singleton_self _))))
      (.site r.center (fun _ _ h => congrArg c (h.2.2 (Finset.mem_singleton_self _))))
  have ey : y.entries = {i | e i = 0}.indicator x.entries := by
    funext i
    simp [Set.indicator,Tri.entries,e,eq]
  have es : y.scores = x.scores := by funext i; simp [Tri.scores,sc]
  rw [← h.priced D hy,← h.priced D hx,ey,es]
  exact h.score.face_le _ (r.scores_local ..) loc 0 (fun _ => pos _ _ _)

lemma net_anti (hx : x.Sound) : Antitone (r.net g D x) := by
  intro j k jk
  have w : _ ≤ _ := h.score.move (r.far j) (r.far k) _ x.entries (r.scores_local _ D x)
  change g.score (r.fmt k D) _ _ ≤ g.score (r.fmt j D) _ _ + _ at w
  rw [h.priced D hx, h.priced D hx, h.law.gap_eq, h.iso.dist_eq,
    dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr jk), Nat.card_eq_fintype_card,
    ← WithBot.coe_add, WithBot.coe_le_coe] at w
  unfold net
  linarith

lemma priced_prod (hx : x.Sound) {y : Tri F R' T' C'} (hy : y.Sound) (E : Format S T') :
    r.priced g (D.prod E) (x.prod y) J = r.priced g D x J + r.priced g E y J := by
  apply WithBot.coe_eq_coe.mp
  rw [← h.priced _ (hx.prod hy),WithBot.coe_add,← h.priced D hx,← h.priced E hy,
    ← h.score.prod _ _ (r.scores_local ..) (r.scores_local ..)]
  let b : (R × T × C) × (R' × T' × C') ≃
      (R × R') × (T × T') × (C × C') :=
    (Equiv.prodProdProdComm ..).trans
      (Equiv.prodCongr (.refl _) (Equiv.prodProdProdComm ..))
  refine h.equiv b ((r.scores_local ..).prod (r.scores_local ..))
    (r.scores_local ..) ?_ (fun _ => rfl) (fun _ => rfl)
  intro z i j
  simp [fmt,b,imp_and]
  tauto

lemma priced_pow (hx : x.Sound) (I : Type) [Fintype I] [DecidableEq I] :
    r.priced g (.pi fun _ => D) (x.pow I) J = Fintype.card I * r.priced g D x J := by
  apply WithBot.coe_eq_coe.mp
  have v := h.score.pi (fun _ : I => r.fmt J D) (fun _ => x.entries)
    (fun _ => x.scores) (fun _ => r.scores_local ..)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    h.priced D hx,← WithBot.coe_nsmul,nsmul_eq_mul] at v
  rw [← h.priced _ (hx.pow I), ← v]
  let b : (I → R × T × C) ≃ (I → R) × (I → T) × (I → C) :=
    (Equiv.arrowProdEquivProdArrow ..).trans
      (Equiv.prodCongr (.refl _) (Equiv.arrowProdEquivProdArrow ..))
  have fit : FitTape (.pi fun _ => r.fmt J D) (r.fmt J (.pi fun _ => D)) b := by
    intro z i j
    simp [fmt,b,funext_iff,forall_and]
    exact and_congr forall_comm (and_congr Iff.rfl forall_comm)
  have sc i : (x.pow I).scores (b i) = ∑ᶠ j, x.scores (i j) := by
    rw [finsum_eq_sum_of_fintype]; rfl
  let lc := r.scores_local J (.pi fun _ => D) (x.pow I)
  refine h.equiv b
    ((lc.comp b (fun z => ⟨z,fun _ _ => (fit ..).mpr⟩)).congr sc)
    lc fit ?_ sc
  intro i; rw [finprod_eq_prod_of_fintype]; rfl

end Good
end Runway
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
