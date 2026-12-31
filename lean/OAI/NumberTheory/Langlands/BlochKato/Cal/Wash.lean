module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Ground
public import OAI.NumberTheory.Langlands.Noise.Register
import OAI.NumberTheory.Langlands.BlochKato.Family.WorksBasic
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Free proximal wash

For grade-slope requirement of calibration: unit-time total-degree prox.
Costs negligible. Also the zero-height locus is noise-stable.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Analysis.Langlands
open EN Lab _root_.Filter Grant

abbrev wash {G : Geo finiteKit} (D : Family G) {A : Lab finiteKit} :=
  (D A).prox 1

namespace StockLaw

variable {G : Geo finiteKit} {D : Family G} (H : StockLaw D)
    {A B : Lab finiteKit}

private lemma nil_eq (z : (Test.nil G).Refs A) : z = 0 := by
  funext i
  exact Empty.elim i

include H

private lemma works : D.Works (Test.nil G) := by
  have adm : D.Admits (Test.nil G) := by
    intro A z
    have e (x : State G A) : (Test.nil G).value z x = 0 := by
      exact Finset.sum_eq_zero fun i => Empty.elim i
    simpa only [e, add_zero] using (D A).concave
  have hl : (Test.nil G).Law :=
    ⟨fun i => Empty.elim i, fun i => Empty.elim i⟩
  refine ⟨H.toLaw, H.toAdds, hl, (fun i => Empty.elim i),adm,?_⟩
  intro A B z w
  rw [nil_eq ((Test.nil G).tens z w), adm.aug_nil hl]
  exact fun _ hx => H.split hx

lemma wash_push (e : Gate A B) (x : State G A) :
    wash D (push e x) = push e (wash D x) := by
  have h := H.works.prox_push zero_lt_one e 0 x
  rw [nil_eq ((Test.nil G).push e 0), H.works.aug_nil,H.works.aug_nil] at h
  exact h

lemma wash_tens (x : State G A) (y : State G B) :
    wash D (x ⊗ₑ y) = wash D x ⊗ₑ wash D y := by
  have h := H.works.prox_tens zero_lt_one 0 0 x y
  rw [nil_eq ((Test.nil G).tens (A := A) (B := B) 0 0), H.works.aug_nil,H.works.aug_nil,
    H.works.aug_nil] at h
  exact h

lemma wash_light {K h : ℝ} {x : State G A} (hx : Light D K h x) :
    Light D K h (wash D x) where
  size := by
    rw [← H.toLaw.prox_zero zero_lt_one A]
    exact ((D A).dist_prox zero_lt_one x 0).trans hx.size
  mem := (D A).prox_mem zero_lt_one _
  height := (neg_le_neg (((D A).le_M_self zero_lt_one hx.mem).trans
    ((D A).M_le_val_prox zero_lt_one _))).trans hx.height

lemma wash_sq {K h : ℝ} {x : State G A} (hx : Light D K h x) :
    dist x (wash D x) ^ 2 ≤ 2 * h := by
  have hn := H.nonpos (H.wash_light hx).mem
  unfold wash at hn ⊢
  linarith only [hn,hx.height,(D A).le_M_self zero_lt_one hx.mem,
    ((D A).prox_spec zero_lt_one x).2]

lemma stable : Noise.Stable (fun A => {x | x ∈ (D A).dom ∧ 0 ≤ D A x}) where
  closed A := (D A).isClosed _
  convex A := by
    intro x hx y hy t ht ht'
    refine ⟨(D A).concave.1 hx.1 hy.1 ht ht', le_trans ?_
      ((D A).concave.2 hx.1 hy.1 ht ht')⟩
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') hx.2) (mul_nonneg ht hy.2)
  anchor A t := ⟨(H.anchor A t).1,(H.anchor A t).2.ge⟩
  push g _ hx := ⟨(H.map_push g hx.1).1,hx.2.trans (H.map_push g hx.1).2.ge⟩
  tensor hx hy :=
    ⟨(H.dom ..).mpr ⟨hx.1,hy.1⟩, (add_nonneg hx.2 hy.2).trans (H.value hx.1 hy.1).ge⟩
  dilate t hx := by
    rw [← dilate_clamp]
    exact ⟨(H.map_dilate hx.1 (le_max_right t 0)).1,
      (mul_nonneg (le_max_right t 0) hx.2).trans (H.map_dilate hx.1 (le_max_right t 0)).2.ge⟩
  unpad {A} B x y hx hy := by
    refine ((D A).isClosed 0).mem_of_tendsto (f := fun n => (EN.split (x n)).1)
      (b := atTop) ?_ (.of_forall ?_)
    · refine tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
        (fun n => by simpa using dist_split_fst_le (x n) (y ⊗ₑ 0)) hy
    · intro n
      have q := H.light_unpair (H.light_proj ⟨le_rfl,(hx n).1, neg_nonpos.mpr (hx n).2⟩)
      exact ⟨q.mem, neg_nonpos.mp q.height⟩

end StockLaw

lemma Run.N.of_sq {I : Type} {p : Run I} {x : I → ℝ} {a : ℝ}
    (h : p.N a (fun i => x i ^ 2)) : p.N a x := by
  open Run in
  simp only [pow_two,N,← UFrame.cls_mul] at h
  by_contra hn
  unfold Run.N at hn
  have hz : p.U.cls x ≠ 0 := fun e => hn (e.symm ▸ negligible_zero)
  have := Negligible.div h hn
  rw [mul_div_cancel_right₀ _ hz] at this
  exact hn this

namespace Ground.Lit

variable {g : Ground} {A : ℕ → Lab finiteKit} {x : ∀ k, State (g.G k) (A k)}
    (hx : g.Lit x)
include hx

lemma wash' : g.Lit (fun k => wash (g.D k) (x k)) :=
  let ⟨_,_,a,b,e⟩ := hx
  ⟨_,_,a,b,e.mono fun k h => (g.stock k).wash_light h⟩

lemma wash_dist : home.N 0.404 (fun k => dist (x k) (wash (g.D k) (x k))) :=
  let ⟨_,_,_,b,e⟩ := hx
  .of_sq (((Run.M.const 2).mn b).lower (e.mono fun k h =>
    ⟨sq_nonneg _, (g.stock k).wash_sq h⟩))

lemma wash_tiny : (small home 0.39).Pays (fun k => dist (x k) (wash (g.D k) (x k))) :=
  pays_small (hx.wash_dist.weaken (by norm_num))

lemma wash_slope (n : ℕ) :
    ∀ᶠ k in home.f,
      (g.D k _).SlopeLe (wash (g.D k) (x k)) (((k + 1 : ℝ)^n)⁻¹) := by
  have m : home.M 0.404 (fun k => (k+1 : ℝ)^n) :=
    ((home.m_width (by norm_num)).add (.const 1)).pow n
  filter_upwards [(hx.wash_dist.nm m).limit.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk
  apply ((g.D k _).slopeLe_prox zero_lt_one (x k)).mono
  rw [div_one, ←one_div]
  exact (le_div_iff₀ (by positivity)).mpr hk

end Ground.Lit

end OAI.NumberTheory.Langlands.BlochKato.Cal
