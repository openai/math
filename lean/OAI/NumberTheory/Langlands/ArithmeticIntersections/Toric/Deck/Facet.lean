module

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.Bounds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Seal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Bid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Meets.SimultaneousAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.Api
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Yard

/-!
# Truncated-positive affine roof

Finite maxima of scaled cones (one classic marker tuple). We verify the
hypotheses for unpaired meets over this flat in the score pairing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
open Axis First _root_.NumberField
open scoped Ac

variable {g : ℕ} {τ : PlaceTower} {F : GField}
variable {M : Press g τ} {W : Width g} {a : Vec g} {c : F.G} {I : Band} {h : ℝ} {P : Mark g}

inductive Facet (M : Press g τ) (W : Width g) (a : Vec g) (c : F.G)
    (I : Band) (P : Mark g) (h : ℝ) : Score (Cut M W a F) → Prop where
  | atom {u v α} (le : u ≤ h) (nonneg : 0 ≤ v) (pos : 0 < α) :
      Facet M W a c I P h ((cone M W a c I P v u).scale α)
  | sup {x y} : Facet M W a c I P h x → Facet M W a c I P h y →
      Facet M W a c I P h (x ⊔ y)

namespace Facet

open ArithmeticGeometry.Langlands

variable {x y : Score (Cut M W a F)}

variable {u : ℝ} {v : Vec g}

lemma whole (le : u ≤ h) (nonneg : 0 ≤ v) :
    Facet M W a c I P h (cone M W a c I P v u) := by
  simpa using (atom (M:=M) (W:=W) (a:=a) (c:=c) (I:=I) (P:=P) le nonneg zero_lt_one)

lemma zero : Facet M W a c I P h 0 := by
  rw [← cone_zero (k:=0) le_rfl (min_le_left 0 h)]
  exact whole (min_le_right _ _) le_rfl

lemma nn (p : Facet M W a c I P h x) : 0 ≤ x := by
  induction p with
  | @atom u v α =>
    simpa using Score.scale_mono (show 0 ≤ cone M W a c I P v u from cone_nonneg) α
  | sup _ _ ih => exact le_sup_of_le_left ih

lemma scale (p : Facet M W a c I P h x) (b) : Facet M W a c I P h (x.scale b) := by
  rcases le_or_gt b 0 with n|b
  · rw [← Score.scale_max_zero,max_eq_right n,Score.scale_zero]; exact zero
  induction p with
  | atom le nn pos =>
    rw [Score.scale_scale _ pos.le b.le]
    exact atom le nn (mul_pos b pos)
  | sup _ _ ix iy =>
    convert ix.sup iy using 1
    exact Score.ext_gt (fun t => by simp [Score.gt_scale _ b])

private lemma lower (le : u ≤ h) (nonneg : 0 ≤ v) :
    cone M W a c I P v u = (cone M W a c I P v h).addConst (u-h) ⊔ 0 := by
  apply Score.ext_gt; intro t
  rw [Score.gt_sup,Score.zero_def]

  rcases lt_or_ge t 0 with lt|ge
  · have top : (cone M W a c I P v u).gt t = ⊤ := by
      apply top_unique
      simpa [lt] using (Score.le_iff_gt.mp
        (show Score.constant 0 ≤ cone M W a c I P v u from cone_nonneg) t)
    simp [lt,top]
  rw [Score.gt_constant,ite_eq_right ge.not_gt,sup_bot_eq,Score.gt_addConst,
    cone_gt nonneg ge, cone_gt nonneg (by linarith),
    show h-(t-(u-h)) = u-t by ring]

open Search.Payload Pave

private def loc (I : Band) (a : Vec g) (h : ℝ) (z : Ω (Fin g)) : ℝ × Vec g :=
  open Classical in
  if z ∈ (box (blk I h) 0 1).event then Search.Payload.cases (h,0)
    (fun p => (max p.2.1 0, a * p.2.2)) z
  else (h,0)

private def valAt (v : Vec g) (u : ℝ) (z : ℝ × Vec g) :=
  max (u-(z.1 + v ⬝ᵥ z.2)) 0

private lemma draw (hh : 0 < h) (z : Ω (Fin g)) :
    h * drawing (blk I h) (ratio h a v) z = valAt v h (loc I a h z) := by
  classical
  unfold loc drawing
  split
  next hz =>
    rw [Set.indicator_of_mem hz]
    cases z with
    | inl => simp [Search.Payload.cases,valAt]
    | inr p =>
      change h * max (affine h _ _ _) 0 = _
      rw [mul_max_of_nonneg _ _ hh.le]
      rw [mul_zero,valAt]
      congr 1
      change _ = h - (max p.2.1 0 + v ⬝ᵥ (a * p.2.2))
      rw [affine, mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hh.ne',Finset.mul_sum, ← sub_sub]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.mul_apply, ← mul_assoc, ratio,mul_div_cancel₀ _ hh.ne',mul_assoc]
  next hz => simp [hz,valAt]

private def Chart (c : F.G) (I : Band) (P : Mark g) (h : ℝ)
    (G : Grid (Ω (Fin g)) (Cut M W a F)) :=
  ∀ ⦃u : ℝ⦄ ⦃v : Vec g⦄, u ≤ h → 0 ≤ v → G.Realizes (cone M W a c I P v u)
    (fun z => valAt v u (loc I a h z))

private lemma chart [BoxBranchAPI] [Issued M] [Theory]
    (ha : Pos a) (hw : 0 < W.w) (hp : Over F P)
    (hh : 0 < h) (fit : Fits W F I h) :
    ∃ G : Grid (Ω (Fin g)) (Cut M W a F), Chart c I P h G := by
  have weak := blk_weak.mpr ⟨hh.le, fit⟩
  let p i : Point F := ⟨P i,hp i⟩
  have valid : (homeYard M W a c).Valid _ := yard_valid ha hw
  choose q sep using fun i => exists_ne (p i)
  obtain ⟨G,s⟩ := valid.results.canvas weak (fun i => (sep i).symm)
  refine ⟨G, fun {u v} le nn => ?_⟩
  rw [lower le nn]
  rw [show P = markOf p from rfl, cone_home ha hw hh fit p nn]
  convert (((s.realizes weak le_rfl (ratio_nonneg hh ha nn)).scale hh.le).addConst
    (u-h)).sup G.realizes_zero using 1
  funext z

  rw [draw hh,valAt,valAt]
  simp only [max_def]
  split_ifs <;> linarith

variable {G : Grid (Ω (Fin g)) (Cut M W a F)}

private lemma Chart.realizes (r : Chart c I P h G) (p : Facet M W a c I P h x) :
    ∃ f, G.Realizes x f := by
  induction p with
  | atom le nn pos => exact ⟨_, (r le nn).scale pos.le⟩
  | sup _ _ ix iy =>
    exact ⟨_,ix.choose_spec.sup iy.choose_spec⟩

private lemma blend (α β : ℝ) (p : 0 < α) (q : 0 < β)
    (v w : Vec g) (u t : ℝ) (z : ℝ × Vec g) :
    α * valAt v u z + β * valAt w t z =
      max (max (α * valAt v u z) (β * valAt w t z))
        ((α+β) * valAt ((α+β)⁻¹ • (α • v + β • w)) ((α*u + β*t) / (α+β)) z) := by
  have nz := add_pos p q
  unfold valAt
  rw [mul_max_of_nonneg _ _ p.le,mul_max_of_nonneg _ _ q.le,mul_max_of_nonneg _ _ nz.le]
  simp only [mul_zero,smul_dotProduct, add_dotProduct, smul_eq_mul]
  have aux : ∀ A B C : ℝ, A+B = C →
      max A 0 + max B 0 = max (max (max A 0) (max B 0)) (max C 0) := by
    rintro A B _ rfl
    simp only [sup_add,add_sup,zero_add,add_zero]
    ac_rfl
  apply aux
  field_simp
  ring

private lemma Chart.add (r : Chart c I P h G)
    (p : Facet M W a c I P h x) (q : Facet M W a c I P h y) :
    Facet M W a c I P h (x+y) := by
  induction p with
  | @atom u v α le nn pos =>
    have A := (r le nn).scale pos.le
    induction q with
    | @atom t w β l n b =>
      have B := (r l n).scale b.le
      have nz := add_pos pos b
      have lt : (α*u + β*t)/(α+β) ≤ h := (div_le_iff₀ nz).mpr (by nlinarith)
      have nw : 0 ≤ (α+β)⁻¹ • (α • v + β • w) :=
        smul_nonneg (inv_nonneg.mpr nz.le) (add_nonneg (smul_nonneg pos.le nn)
          (smul_nonneg b.le n))
      rw [(A.add B).eq_of ((A.sup B).sup ((r lt nw).scale nz.le))
        (fun _ => blend _ _ pos b ..)]
      exact ((atom le nn pos).sup (atom l n b)).sup (atom lt nw nz)
    | sup f g ix iy =>
      obtain ⟨_,F⟩ := r.realizes f
      obtain ⟨_,H⟩ := r.realizes g
      rw [(A.add (F.sup H)).eq_of ((A.add F).sup (A.add H))
        (fun _ => add_sup ..)]
      exact ix.sup iy
  | sup f g ix iy =>
    obtain ⟨_,F⟩ := r.realizes f
    obtain ⟨_,H⟩ := r.realizes g
    obtain ⟨_,B⟩ := r.realizes q
    rw [((F.sup H).add B).eq_of ((F.add B).sup (H.add B))
      (fun _ => sup_add ..)]
    exact ix.sup iy

lemma gt (p : Facet M W a c I P h x) {t} (t0 : 0 ≤ t) :
    x.gt t ∈ basin M W a c I P h := by
  induction p with
  | atom le nn pos =>
    rw [Score.gt_scale _ pos,cone_gt nn (div_nonneg t0 pos.le)]
    exact ⟨_, (drop_cone nn).mono ((sub_le_self _ (div_nonneg t0 pos.le)).trans le),rfl⟩
  | sup _ _ ix iy =>
    rw [Score.gt_sup]
    exact sup_basin ix iy

variable [Issued M]

lemma flat [BoxBranchAPI] [Theory] (ha : Pos a) (hw : 0 < W.w) (hp : Over F P)
    (hh : 0 < h) (fit : Fits W F I h)
    {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : ScorePair (Cut M W a F) L} (cones : HasCones D) :
    Meets.Flat D {x | Facet M W a c I P h x} := by
  obtain ⟨G,r⟩ := chart (M:=M) (c:=c) ha hw hp hh fit
  refine ⟨nn,sup,r.add,scale,?_,?_⟩
  · exact Grid.Cogrid.of_realizes (fun x => (r.realizes x.property).choose_spec)
  · intro x fx
    change Facet M W a c I P h x at fx
    induction fx with
    | atom _ n _ => exact ⟨_, (cones _ _ _ hp _ n _).choose_spec.scale _⟩
    | sup _ _ ix iy => exact ⟨_,ix.choose_spec.sup iy.choose_spec⟩

lemma boundary (ha : Pos a) (hp : Over F P) (cl : Classic P) (hh : 0 ≤ h)
    (e : Room W F I a P h) :
    Meets.Frame {x | Facet M W a c I P h x} (M.d _) (basin M W a c I P h) := by
  have fit := (e.ahead ha).fits
  have inter : ∀ {x y}, x ∈ basin M W a c I P h → y ∈ basin M W a c I P h →
      x ⊓ y ∈ basin M W a c I P h := by
    rintro _ _ ⟨_,p,rfl⟩ ⟨_,q,rfl⟩
    exact ⟨_,p.inf q,low_inf ha hp fit p q⟩
  refine ⟨bot_basin,inter,sup_basin,basin_paid ha hp fit,?_,?_, fun p _ t => gt p t⟩
  · intro x y p q
    rw [(basin_paid ha hp fit p).eq,(basin_paid ha hp fit q).eq,
      (basin_paid ha hp fit (inter p q)).eq,(basin_paid ha hp fit (sup_basin p q)).eq,
      ← EReal.coe_add,← EReal.coe_add, ← neg_add,← neg_add,basin_modular ha hp cl hh e p q]
  · obtain ⟨K,H⟩ := basin_lip M c ha hp hh e
    refine ⟨K,fun x p y q => ?_⟩
    unfold fee at H
    rw [rdist_comm]
    linarith [H y q x p]

end Facet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
