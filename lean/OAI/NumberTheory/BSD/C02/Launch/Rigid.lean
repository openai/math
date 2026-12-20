module

public import OAI.NumberTheory.BSD.C02.Launch.RawLaunch
public import OAI.NumberTheory.BSD.C02.Rig.Spec
import OAI.NumberTheory.BSD.C02.Launch.Pad
import OAI.NumberTheory.BSD.C02.Launch.Measure

noncomputable section

namespace OAI.NumberTheory.BSD.C02
open HeckeWeil AR G Realize

variable {V : Type} {ν : V → ℝ} {S : Stage ν} {A B : S.F}

section Pullback

variable {R : Raw ν} {x : R.P.Obj}

namespace Postcard

/-- Renormalized price on cuts. Extend off indicators using the cut at 1;
this way it behaves well on cylinders of all inputs. -/
def price (Λ : ℝ) (k : R.Heights) (p : Pixel S A (R.F.obj x)) (z : S.X A) : WithTop ℝ :=
  ↑((Λ * (R.F.obj x).vol)⁻¹ : ℝ) * k x (p (cut z 1))

variable {Λ : ℝ} {k : R.Heights} {p : Pixel S A (R.F.obj x)}

lemma pre (hp : Postcard Λ R p) (e : Mount B A) : Postcard Λ R (p.pre e) where
  h_cut z := by rw [Pixel.pre_cut, hp.h_cut, Mount.ind_cut, S.h_mount]
  local_inf v _ ht z w := by
    simp only [Pixel.pre_cut, hp.local_inf v ht, Mount.ind_cut,
      ← Mount.pt_dil, S.R_mount, ← Mount.pt_inf, Mount.len_pt]

lemma defect_eq (hp : Postcard Λ R p) (v : V) (z w : Obj (S.X A)) {t} (ht : 0 ≤ t) :
    defect ((R.con x).spec v) (p z) (p w) (Λ*t) =
      Λ * (R.F.obj x).vol * defect (specialize (S.R v)) z w t := by
  rw [defect, defect, hp.local_inf v ht, ← p.map_inf, p.len_cut,
    mul_sub, mul_mul_mul_comm Λ]
  rfl

lemma price_angle (hp : Postcard Λ R p) (hΛ : 0 < Λ) (hk : R.Candidate k)
    (z w : Obj (S.X A)) (s : Finset V) (t : V → ℝ) (ht : ∀ v, 0 ≤ t v) :
    let q := fun X => price Λ k p (ind X)
    q (z ⊓ w) + q (z ⊔ w) +
      ↑(∑ v ∈ s, ν v * defect (specialize (S.R v)) z w (t v) : ℝ) ≤ q z + q w := by
  have hm := mul_pos hΛ p.pos
  simp only [price, cut_ind_one]
  apply (WT.mul_le_iff hm).mp
  simp only [WT.mul_add, WT.mul_inv_cancel hm.ne', p.map_inf, p.map_sup]
  rw [← WithTop.coe_mul, Finset.mul_sum]
  simp_rw [mul_left_comm (Λ * (R.F.obj x).vol) (ν _), ← hp.defect_eq _ _ _ (ht _)]
  exact hk.angle _ _ _ s _ fun v _ => mul_nonneg hΛ.le (ht v)

lemma subtract {a b c d : WithTop ℝ} {D x y u v : ℝ}
    (h : a+b+D ≤ c+d) (h' : x+y-(u+v) ≤ D) :
    a + ↑(-u) + (b + ↑(-v)) ≤ c + ↑(-x) + (d + ↑(-y)) := by
  rw [add_add_add_comm a, add_add_add_comm c, ← WithTop.coe_add, ← WithTop.coe_add,
    WT.le_slide, add_assoc, ← WithTop.coe_add,
    show -u + -v + -(-x + -y) = x+y-(u+v) by abel]
  exact (add_le_add le_rfl (WithTop.coe_le_coe.mpr h')).trans h

lemma rival (hp : Postcard Λ R p) (hΛ : 0 < Λ) (hk : R.Candidate k) :
    Rig.Rival S (price Λ k p) where
  nonneg _ := WT.mul_nonneg (inv_nonneg.mpr (mul_pos hΛ p.pos).le) (hk.nonneg ..)
  le hz := by
    apply (WT.mul_le_iff (mul_pos hΛ p.pos)).mp
    rw [price, WT.mul_inv_cancel (mul_pos hΛ p.pos).ne']
    refine (hk.le ..).trans_eq ?_
    rw [hp.h_cut, ind_cut_one hz]
  aug_submod s u hu z w hz hw := by
    choose b hb hc _ using fun v => (hu v).common (hu v)
    have ha v := (neg_nonpos.mpr (hb v).le).trans (hb v).le
    dsimp only
    rw [← ind_cut_one hz, ← ind_cut_one hw, ← ind_inf, ← ind_sup]
    apply subtract (hp.price_angle hΛ hk (cut z 1) (cut w 1) s _ (fun v => sub_nonneg.mpr (ha v)))
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← mul_add, ← mul_sub]
    refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (S.pos v).le
    simp only [← (S.ordered v).specCharge_eq_charge _ (hu v)]
    exact (S.ordered v).isSpec.specCharge_defect_le _ _ (ha v) (hc v)

end Postcard
end Pullback


namespace RawLaunch

open Mosaic Shape

variable {Λ : ℝ} {R : Shaped ν S.F}

structure Plate (S : Stage ν) (A : S.F) where
  I : Slots
  atom : Atom S.F
  mount : Mount A (S.F.copy I ▣ atom.reg)

namespace Plate

def bare (A : S.F) : Plate S A :=
  ⟨LaunchPad.nil, ⟨A, 1, one_pos⟩, LaunchPad.bare A⟩

variable (r : Plate S A) (s : Plate S B)

def tens : Plate S (A ▣ B) :=
  ⟨r.I.prod s.I, r.atom.mul s.atom,
   r.mount.combine s.mount (S.F.shuffle _ _ _ _ ≫ᵍ S.F.fuse r.I s.I ⊠ᵍ S.F.id _)⟩

abbrev shape := array r.I r.atom

variable (L : RawLaunch S Λ R)

def pixel : Pixel S A (R.model.obj r.shape) := (L.post r.I r.atom).pre r.mount

theorem card : Postcard Λ R.raw (r.pixel L) :=
  (L.card r.I r.atom).pre _

include L in
lemma vol_tens :
    (R.model.obj (r.tens s).shape).vol =
      (R.model.obj r.shape).vol * (R.model.obj s.shape).vol := by
  dsimp only [shape, tens]
  rw [L.vol_array, L.vol_array, L.vol_array, Atom.wt_mul, mul_mul_mul_comm]
  simp [Slots.prod, Slots.of]

lemma pixel_left (X : Obj (S.X A)) :
    (r.tens s).pixel L (G.cylR X B) =
      R.raw.left r.shape s.shape (r.pixel L X) := by
  dsimp only [pixel, tens]
  rw [Pixel.pre_cut, Pixel.pre_cut]
  refine Eq.trans (congrArg _ ?_) (L.toArrayLaunch.cylR r.I s.I r.atom s.atom (r.mount.cut X))
  apply ind_inj.mp
  simp only [Mount.ind_cut, ind_cylR, Mount.combine_ten, Mount.pt_zero, ind_objAct, Web.o]

lemma pixel_right (Y : Obj (S.X B)) :
    (r.tens s).pixel L (G.cylL A Y) =
      R.raw.right r.shape s.shape (s.pixel L Y) := by
  dsimp only [pixel, tens]
  rw [Pixel.pre_cut, Pixel.pre_cut]
  refine Eq.trans (congrArg _ ?_) (L.toArrayLaunch.cylL r.I s.I r.atom s.atom (s.mount.cut Y))
  apply ind_inj.mp
  simp only [Mount.ind_cut, ind_cylL, Mount.combine_ten, Mount.pt_zero, ind_objAct, Web.o]

lemma scale {u v : WithTop ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : u ≤ ↑b * v) :
    ↑((a*b)⁻¹ : ℝ) * u ≤ ↑(a⁻¹ : ℝ) * v := by
  rw [mul_inv, WithTop.coe_mul, mul_assoc]
  exact WT.mul_le (inv_pos.mpr ha).le ((WT.mul_le (inv_pos.mpr hb).le h).trans_eq
    (WT.inv_mul_cancel hb.ne' v))

def price (k : R.raw.Heights) := Postcard.price Λ k (r.pixel L)

variable {k : R.raw.Heights}

lemma left (hΛ : 0 < Λ) (hk : R.raw.Candidate k) (z : S.X A) :
    (r.tens s).price L k (z ⊗ᵍ 0) ≤ r.price L k z := by
  unfold price Postcard.price
  rw [vol_tens r s L, ← mul_assoc]
  apply scale (mul_pos hΛ (r.pixel L).pos) (s.pixel L).pos
  rw [cut_ten_zero, pixel_left]
  exact hk.left r.shape s.shape _

lemma right (hΛ : 0 < Λ) (hk : R.raw.Candidate k) (w : S.X B) :
    (r.tens s).price L k (0 ⊗ᵍ w) ≤ s.price L k w := by
  unfold price Postcard.price
  rw [vol_tens r s L, mul_comm (R.model.obj r.shape).vol, ← mul_assoc]
  apply scale (mul_pos hΛ (s.pixel L).pos) (r.pixel L).pos
  rw [cut_zero_ten, pixel_right]
  exact hk.right r.shape s.shape _

def pow : ∀ n, Plate S (powReg A n)
  | 0 => bare S.F.unit
  | n+1 => r.tens (pow n)

lemma price_inPow (hΛ : 0 < Λ) (hk : R.raw.Candidate k) {z : S.X A} {n y}
    (h : Rig.InPow z n y) :
    (r.pow n).price L k y ≤ r.price L k z := by
  induction h with
  | here => rw [pow]; exact left _ _ L hΛ hk _
  | there _ ih => rw [pow]; exact (right _ _ L hΛ hk _).trans ih

lemma exact_price [Rig.API] (hw : Witnessed S.tests S.h) (hΛ : 0 < Λ)
    (hk : R.raw.Candidate k) (X : Obj (S.X A)) :
    k _ (r.pixel L X) = R.h _ (r.pixel L X) := by
  have h : S.h (ind X) ≤ r.price L k (ind X) := by
    apply Rig.API.rigid S hw (isInd_ind X)
    intro n B _
    exact ⟨_, (((r.pow n).tens (bare B)).card L).rival hΛ hk,
      fun y hy => ((r.pow n).left _ L hΛ hk y).trans (price_inPow r L hΛ hk hy)⟩
  refine (hk.le ..).antisymm ?_
  rw [(r.card L).h_cut]
  have hm := mul_pos hΛ (r.pixel L).pos
  rw [price, Postcard.price, cut_ind_one] at h
  exact (WT.mul_le hm.le h).trans_eq (WT.mul_inv_cancel hm.ne' _)

end Plate

public theorem rigid [Rig.API] [R.raw.Base] (L : RawLaunch S Λ R)
    (hw : Witnessed S.tests S.h) (hΛ : 0 < Λ) : R.raw.Rigid := by
  intro k hk
  apply L.coverage
  · intro I a z
    have e := Plate.exact_price ⟨I, a, .refl _⟩ L hw hΛ hk z
    simpa only [Plate.pixel, Pixel.pre_cut, Mount.refl_cut] using e
  · intro x y e X h eq
    exact (hk.iso e X).trans (eq.trans h.symm)
  · intro x y X Y hX hY
    have h : R.raw.Legal R.raw.h := (inferInstance : R.raw.Base).toLegal
    exact (hk.prod X Y).trans ((congrArg₂ (· + ·) hX hY).trans (h.prod X Y).symm)

end RawLaunch
end OAI.NumberTheory.BSD.C02
