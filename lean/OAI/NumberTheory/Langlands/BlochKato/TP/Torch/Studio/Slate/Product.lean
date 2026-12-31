module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Slate.Run

/-!
# Reading Ready multiplications as bounded integral matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis First OrdFrame
open Filter _root_.Topology OrderDual MPoly _root_.NumberField

variable {g : ℕ} {μ : Type} [Finite μ]

namespace Slate

variable (R S : Slate g μ) (F : GField) (V W : (frame g).Width)

variable {F} {τ : Raw μ U.ultra}

def mask (τ : Raw μ U.ultra) : Film μ where
  hom n := AddMonoidHom.mulLeft (film τ n)

omit [Finite μ] in
lemma mask_im (τ : Raw μ U.ultra) (X : Word μ U.ultra) :
    (mask τ).im X = times τ X := by
  have e : (mask τ).act = AddMonoidHom.mulLeft τ :=
    AddMonoidHom.ext fun x => (congrFun (send_mul _) x).trans
      (congrArg (· * x) (film_ok τ))
  rw [Pipe.im,e]
  rfl

open Classical in
def dyes (f : Poly μ) (e i : μ →₀ ℕ) : K :=
  if i ≤ e then f.coeff (e - i) else 0

lemma coeff_dye (n v f e) :
    (f * R.pack n v).coeff e = ∑ i, dyes f e (R.ix n i) * v i := by
  classical
  change (f * scroll (R.ix n) v).coeff e = _
  simp only [scroll, finsum_eq_sum_of_fintype, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_mul_monomial', dyes, ite_mul, zero_mul]

def paint (F : GField) (τ : Raw μ U.ultra) : Mat F S.m R.m :=
  fun n => Matrix.of fun i j =>
    Function.invFun (hue F) (dyes (film τ n) (S.ix n i) (R.ix n j))

lemma hue_paint (h : Ready F τ) :
    ∀ᶠ n in U.f, ∀ i j,
      hue F (R.paint S F τ n i j) = dyes (film τ n) (S.ix n i) (R.ix n j) := by
  filter_upwards [h.letters] with n hn i j
  refine Function.invFun_eq ?_
  rw [dyes]
  split
  · exact hn _
  · exact ⟨0,map_zero _⟩

lemma paint_plays (h : Ready F τ) {l h' : μ → ℝ} (hr : τ ∈ rect U.ultra l h')
    (hl : S.lo ≤ l + R.lo) (hh : h' + R.hi ≤ S.hi) :
    R.Plays S (R.paint S F τ) (mask τ) := by
  filter_upwards [R.hue_paint S h, mem_rect_film.mp hr,R.lays,S.lays]
    with n hn hr' hR hS v
  refine Eq.symm (scroll_eq (S.inj n) (f := film τ n * R.pack n v) ?_ ?_)
  · rw [hS]
    apply rectAt_iff_grid.mp
    refine (hr'.mul (rectAt_iff_grid.mpr ?_)).mono hl hh
    exact Set.Subset.trans (R.fits_pack n v) hR.subset
  · intro j
    rw [R.coeff_dye]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hn j i).symm

def Bridge (F : GField) (τ : Raw μ U.ultra) : Prop :=
  V.w ≤ W.w ∧ Regular τ ∧
    ∃ A : Mat F S.m R.m, R.Runs S V W A (mask τ)

lemma bridges (h : Ready F τ) :
    ∃ (l h' : μ → ℝ) (B : ℝ), ∀ (S : Slate g μ) (W : (frame g).Width),
      S.lo ≤ l → h' ≤ S.hi → B ≤ W.w → R.Bridge S V W F τ := by
  obtain ⟨D,hD⟩ := h.watts
  obtain ⟨l,h',hr⟩ := h.reg.rect
  refine ⟨_,_,max V.w (D + V.w), fun S W hl hh hw =>
    ⟨(max_le_iff.mp hw).1,h.reg,_,?_,R.paint_plays S h hr hl hh⟩⟩
  refine watts.mpr fun e he => ?_
  filter_upwards [R.hue_paint S h,hD] with n hn hb i j x hx
  change x.abv (hue F _) ≤ _
  rw [hn,dyes]
  split
  · apply (hb _ hx _).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((le_sub_iff_add_le.mpr (max_le_iff.mp hw).2).trans he.le) (fac_pos _).le)
  · rw [map_zero]
    exact (Real.exp_pos _).le

lemma bridges_pair [InkAPI] [RegularAPI] (ht : Regular τ) (ho : τ ∈ over U.ultra F) :
    ∃ c T L, R.Bridge T V L F c ∧ S.Bridge T W L F (c * τ) := by
  obtain ⟨c,hc,hct⟩ := makeReady ht ho
  obtain ⟨l,h,b,h₁⟩ := R.bridges V hc
  obtain ⟨l',h',b',h₂⟩ := S.bridges W hct
  exact ⟨c, custom R.card (l ⊓ l') (h ⊔ h'), (frame g).ppow default (max b b'),
    h₁ _ _ inf_le_left le_sup_left ((le_max_left ..).trans (le_max_left ..)),
    h₂ _ _ inf_le_right le_sup_right ((le_max_right ..).trans (le_max_left ..))⟩


end Slate

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
