module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Tie
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Budget
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Half
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.WordSplit
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank

/-!
# A row of boxes

Given an upper endpoint and its erosion as lower endpoint, make
repeated copies. Under split noise, layer evaluations agree with
narrow boxes; arbitrary moments with a factor for each pair
separate; score budgets propagate. Also give relabeling laws.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Root
open Sheet MeasureTheory Function Term

variable {s : Kit} (r : Root s)
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def layer (U : r.Tpl I 1) (η : ℝ) (ω : r.Ω.power I) : ℝ :=
  U.rk ((r.all I).cov 0 ω) - (U.erode η).rk ((r.all I).cov 0 ω)

variable (T : r.Tpl Bool 1) (η : ℝ)

/-- Row invariants. -/
structure Row (I : Type) [Fintype I] : Prop where
  box (ω : r.Ω.power (I × Bool)) :
    rdist ((r.all (I × Bool)).cov 0 ω)
      ((r.high T I).erode η) (r.low (T.erode η) T I) = 0
  moment (w : I → r.Ω.power Bool → ℝ) :
    (∫ ω, r.layer (r.high T I) η ω *
          ∏ i, w i (fun b => ω (i,b)) ∂(r.Ω.power (I × Bool)).μ)
      = ∏ i, ∫ ω, r.layer T η ω * w i ω ∂(r.Ω.power Bool).μ
  budget {ξ : r.Ω → ℝ} {b : ℝ} (hξ : MemLp ξ 2 r.Ω.μ)
      (h : r.Ω.Budget ξ b (.refl Bool) (r.layer T η)) :
    r.Ω.Budget ξ b (.refl _) (r.layer (r.high T I) η)

section Equiv

theorem row_high_equiv (f : I ≃ J) :
    r.cyl (f.prodCongr (.refl Bool)).toEmbedding (r.high T I) = r.high T J := by
  rw [high, high, cyl_finset_inf]
  simp only [← cyl_trans]
  apply le_antisymm <;> apply Finset.le_inf
  · intro j _
    obtain ⟨i,rfl⟩ := f.surjective j
    exact Finset.inf_le_of_le (Finset.mem_univ i) le_rfl
  · intro i _
    exact Finset.inf_le_of_le (Finset.mem_univ (f i)) le_rfl

variable [s.Law] (e : I ≃ J) (U : r.Tpl I 1)

theorem erode_cyl_equiv :
    (r.cyl e.toEmbedding U).erode η = r.cyl e.toEmbedding (U.erode η) := by
  rwₒ [cyl_equiv, cyl_equiv, erode_map]
  rw [erode_lift]
  exact (e.prodCongr (.refl _)).surjective

private theorem rk_row_rename {Z} (hz : Z ∈ (r.all J).dom) (ω) :
    (r.cyl e.toEmbedding U).rk ((r.all J).cov Z ω) =
      U.rk ((r.all I).cov (Z.select e) (ω ∘ e)) := by
  have h := (r.all J).cov_legal hz ω
  rwₒ [cyl_equiv, rk_map_of_mono h, rk_lift h (r.geo.free_repeatEmb _)]
  apply congrArg U.rk
  exact r.geo.cov_word_select (.refl _) (.refl _) e.toEmbedding e.toEmbedding
    (fun _ => rfl) (fun _ => id) _ _

theorem row_ρ_equiv {Z} (hz : Z ∈ (r.all J).dom) :
    (r.all J).ρ Z (r.cyl e.toEmbedding U) = (r.all I).ρ (Z.select e) U := by
  unfold Stage.ρ Stage.avg
  apply congrArg (· / 1)
  exact (integral_congr_ae (Filter.Eventually.of_forall (r.rk_row_rename e U hz))).trans
    (r.Ω.integral_rename e (fun ω => U.rk ((r.all I).cov (Z.select e) ω)))

private theorem layer_equiv :
    r.layer (r.cyl e.toEmbedding U) η = fun ω => r.layer U η (ω ∘ e) := by
  funext ω
  rw [layer, layer, erode_cyl_equiv, rk_row_rename _ _ _ (Geo.zero_mem_dom _),
    rk_row_rename _ _ _ (Geo.zero_mem_dom _)]
  simp [HMat.select]
end Equiv

private theorem row_single [s.Law] [Unique I] : r.Row T η I := by
  let e := (Equiv.uniqueProd Bool I).symm
  have h : r.high T I = r.cyl e.toEmbedding T := by
    rw [high, Finset.univ_unique, Finset.inf_singleton]; rfl
  constructor
  · intro ω
    rw [low, Finset.univ_unique, Finset.sup_singleton, h, erode_cyl_equiv]
    change rdist _ _ (_ ⊓ r.cyl e.toEmbedding _) = 0
    rw [inf_eq_right.mpr (r.cyl_mono _ (T.erode_le _))]
    simp [rdist]
  · intro w
    simp only [h, layer_equiv, Finset.univ_unique, Finset.prod_singleton]
    exact r.Ω.integral_rename e (fun ω => r.layer T η ω * w default ω)
  · intro ξ b hξ ht
    rw [h, layer_equiv]
    exact ht.reindex hξ e e (fun _ => rfl)

section Split
variable {i : I ↪ K} {j : J ↪ K} (d : Split i j)
include d
local notation "i'" => i.prodMap (Embedding.refl Bool)
local notation "j'" => j.prodMap (Embedding.refl Bool)

private theorem prod_split (f : K → ℝ) :
    ∏ k, f k = (∏ a, f (i a)) * ∏ b, f (j b) := by
  rw [← d.equiv.prod_comp f, Fintype.prod_sum_type]; rfl

private theorem sup_split {L : Type*} [SemilatticeSup L] [OrderBot L] (f : K → L) :
    Finset.univ.sup f = Finset.univ.sup (fun a => f (i a)) ⊔ Finset.univ.sup (fun b => f (j b)) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    rcases d.cover k with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ a) le_rfl)
    · exact le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ b) le_rfl)
  · exact sup_le (Finset.sup_le fun _ _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun _ _ => Finset.le_sup (Finset.mem_univ _))

private theorem high_split :
    r.high T K = r.tie i' j' (r.high T I) (r.high T J) := by
  simp only [high, tie, cyl_finset_inf, ← cyl_trans]
  exact sup_split d (L := OrderDual (r.Tpl (K × Bool) 1))
    (fun k => r.cyl (.sectR k _) T)

private def slice {I : Type} [Fintype I] (a : I) :=
  r.high T I ⊓ r.cyl (.sectR a Bool) (T.erode η)

private theorem low_split :
    r.low (T.erode η) T K =
      Finset.univ.sup (fun a => r.tie i' j' (r.slice T η a) (r.high T J)) ⊔
        Finset.univ.sup (fun b => r.tie i' j' (r.high T I) (r.slice T η b)) := by
  rw [low, sup_split d, r.high_split T d]
  simp only [slice, tie, cyl_inf, ← cyl_trans]
  congr 1
  · apply Finset.sup_congr rfl; intro a _
    exact inf_right_comm _ _ _
  · apply Finset.sup_congr rfl; intro b _
    exact inf_assoc _ _ _

theorem cov_base_split (ω) :
    (r.all K).cov 0 ω = (d.repeat r.geo.P).anc.block
      ((r.all I).cov 0 (ω ∘ i)) ((r.all J).cov 0 (ω ∘ j)) :=
  r.geo.cov_word_zero_split (.refl _) (.refl _) (.refl _) d ω

omit d in
theorem cov_base_legal (ω) :
    (r.geo.P.repeat I).Legal ((r.all I).cov 0 ω) :=
  (r.all I).cov_legal (Geo.zero_mem_dom _) ω

variable [s.Law]

private theorem layer_high_split :
    r.layer (r.high T K) η =
      fun ω => r.layer (r.high T I) η (ω ∘ i') * r.layer (r.high T J) η (ω ∘ j') := by
  funext ω
  rw [layer, r.cov_base_split (d.prodMap Bool), r.high_split T d]
  exact r.layer_tie (d.prodMap _) _ _ _ (r.cov_base_legal _) (r.cov_base_legal _)

private theorem row_split (hi : r.Row T η I) (hj : r.Row T η J) : r.Row T η K := by
  let e := (d.prodMap Bool).equiv
  constructor
  · intro ω
    rw [r.cov_base_split (d.prodMap Bool), r.high_split T d, r.low_split T η d]
    exact r.pack_tie (d.prodMap Bool) _ _ _ (r.cov_base_legal _) (r.cov_base_legal _)
      (G := r.slice T η) (H := r.slice T η) (hi.box _) (hj.box _)
  · intro w
    have hi' := hi.moment (fun a => w (i a))
    have hj' := hj.moment (fun b => w (j b))
    dsimp only at hi' hj'
    rw [prod_split d, ← hi', ← hj', ← r.Ω.integral_split e, r.layer_high_split T η d]
    apply integral_congr_ae
    filter_upwards with ω
    rw [prod_split d]
    exact mul_mul_mul_comm _ _ _ _
  · intro ξ b hξ ht
    rw [r.layer_high_split T η d]
    exact (hi.budget hξ ht).prod (hj.budget hξ ht) hξ e e (fun _ => rfl) (fun _ => rfl)
end Split

variable [s.Law]

theorem row (I : Type) [Fintype I] [Nonempty I] : r.Row T η I := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases h : Fintype.card I ≤ 1
    · let : Unique I := ⟨⟨Classical.ofNonempty⟩, fun x => Fintype.card_le_one_iff.mp h _ _⟩
      exact r.row_single T η
    · have : NeZero (n-1) := ⟨by omega⟩
      let e : Fin (n-1) ⊕ Unit ≃ I := Fintype.equivOfCardEq (by simp; omega)
      exact r.row_split T η (Split.ofEquiv e)
        (ih (n-1) (by omega) _ (Fintype.card_fin _)) (r.row_single T η)

theorem layer_mass (U : r.Tpl I 1) :
    (∫ ω, r.layer U η ω ∂(r.Ω.power I).μ) =
      (r.all I).mass (U.erode η) U 0 := by
  have hz := (r.all I).zero_mem_dom
  have h := ((r.all I).spread_ρ hz U).sub ((r.all I).spread_ρ hz (U.erode η))
  exact h.eq.symm.trans (mul_one _)

theorem layer_cont (U : r.Tpl I 1) : Continuous (r.layer U η) := by
  have hz := (r.all I).zero_mem_dom
  exact ((r.all I).continuous_rk hz U).sub ((r.all I).continuous_rk hz _)

theorem layer_nonneg (U : r.Tpl I 1) (ω) : 0 ≤ r.layer U η ω :=
  sub_nonneg.mpr (Term.rk_mono (r.cov_base_legal ω) (U.erode_le _))

theorem dist_base_zero (U V : r.Tpl I 1)
    (h : ∀ ω, rdist ((r.all I).cov 0 ω) U V = 0) :
    (r.all I).dist 0 U V = 0 := by
  have hs : Spread (r.Ω.power I) 1 ((r.all I).dist 0 U V)
      (fun ω => rdist ((r.all I).cov 0 ω) U V) :=
    (r.all I).spread_dist (Geo.zero_mem_dom _) _ _
  rw [funext h] at hs
  simpa using hs.eq

variable (I) [Nonempty I]

theorem high_mass_zero :
    (r.all _).mass ((r.high T I).erode η) (r.high T I) 0 =
      ((r.all Bool).mass (T.erode η) T 0) ^ Fintype.card I := by
  rw [← layer_mass, ← layer_mass]
  simpa using (r.row T η I).moment (fun _ _ => 1)

theorem high_box_dist :
    (r.all _).dist 0 ((r.high T I).erode η) (r.low (T.erode η) T I) = 0 :=
  r.dist_base_zero _ _ (r.row T η I).box

end OAI.NumberTheory.BSD.RADCOM.C10.Root
