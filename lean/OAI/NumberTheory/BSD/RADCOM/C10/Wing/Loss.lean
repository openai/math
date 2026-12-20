module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Zip
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Ranks
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Rank loss by a cylinder test

At a fixed legal covariance X, call a term readable if an external
quotient of rank one (a 'head') captures the term with no kernel.
Combining readable terms gives readable terms.

For a readable term C, loss of U means rank of U minus rank of
the zip with C (so nonnegative, projecting to a head).
Loss is submodular. And it dominates the sum of losses on projection
image and kernel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Term
open Sheet Ob Arr

variable {s : Kit} {I : Type} [Fintype I] {P : Pins I}
  {A B C D : s.N.Ob} {f g : s.N.Arr} {X : HMat I}
  {U U' : Term s P A} {V V' : Term s P B}

/-- Mapping externally with no loss of rank. -/
def Sends (X : HMat I) (U : Term s P A) (B : s.N.Ob) (f : s.N.Arr) : Prop :=
  (U.map B f).rk X = U.rk X

/-- Existence of a head. -/
def Readable (X : HMat I) (U : Term s P A) : Prop :=
  ∃ (B : s.N.Ob) (f : s.N.Arr), B.rk = 1 ∧ (f :ₒ A ⟶ B) ∧ f.Epi ∧ U.Sends X B f

/-- Rank lost to the cylinder test C. -/
def loss (X : HMat I) (U : Term s P A) (C : Term s P B) : ℝ :=
  U.rk X - (U.zip C).rk X

theorem Readable.cast (hu : U.Readable X) (e : A = B) :
    (U.cast e).Readable X := by cases e; exact hu

theorem loss_cast (X : HMat I) (U : Term s P A) (V : Term s P B)
    (e : A = C) (e' : B = D) :
    loss X (U.cast e) (V.cast e') = loss X U V := by cases e; cases e'; rfl

theorem Sends.comp (hf : f :ₒ A ⟶ B) (hg : g :ₒ B ⟶ C)
    (hu : U.Sends X B f) (hv : (U.map B f).Sends X C g) :
    U.Sends X C (g ⊚ f) := by
  rw [Sends, ← map_map U hf hg]; exact hv.trans hu

theorem readable_one (X : HMat I) (U : Term s P 1) : U.Readable X :=
  ⟨1, Ob.id 1, s.rk_one, by wt, by wt, by rw [Sends, map_id]⟩

variable [s.PPRank] (hx : P.Legal X)
include hx

theorem balance (U : Term s P A) (B : s.N.Ob) (f : s.N.Arr) :
    (U.map B f).rk X + (U.lost B f).rk X = U.rk X :=
  rk_map_add hx U B f

theorem sends_iff :
    U.Sends X B f ↔ (U.lost B f).rk X = 0 := by
  rw [Sends, ← balance hx U B f, left_eq_add]

theorem Sends.mono (h : U ≤ U') (hu : U'.Sends X B f) :
    U.Sends X B f :=
  (sends_iff hx).mpr (le_antisymm
    ((rk_mono hx (lost_mono h B f)).trans_eq ((sends_iff hx).mp hu)) (rk_nonneg hx _))

private theorem lamp_rk (U : Term s P A) (B : s.N.Ob) :
    (U.lamp B).rk X = U.rk X * B.rk := by
  rw [lamp, rk_map_of_mono hx (swap_on ..) (mono_swap ..), rk_amp hx]

theorem Sends.amp (hf : f :ₒ A ⟶ B) (hu : U.Sends X B f) (C : s.N.Ob) :
    (U.amp C).Sends X (B * C) (f * C.id) := by
  rw [Sends, ← amp_map _ hf, rk_amp hx, hu, rk_amp hx]

theorem Sends.lamp (hf : f :ₒ A ⟶ B) (hu : U.Sends X B f) (C : s.N.Ob) :
    (U.lamp C).Sends X (C * B) (C.id * f) := by
  rw [Sends, ← lamp_map _ hf, lamp_rk hx, hu, lamp_rk hx]

theorem Sends.zip (hf : f :ₒ A ⟶ C) (hg : g :ₒ B ⟶ D)
    (hu : U.Sends X C f) (hv : V.Sends X D g) :
    (U.zip V).Sends X (C * D) (f * g) := by
  have k : f * g = C.id * g ⊚ f * B.id := by rwₒ [← comp_mul_comp, id_comp, comp_id]
  rw [k]
  refine Sends.comp (B := C * B) (by wt) (by wt)
    ((hu.amp hx hf _).mono hx (zip_le_amp _ _))
    ((hv.lamp hx hg _).mono hx ((map_left_zip_le _ _ hf).trans (zip_le_lamp _ _)))

theorem Readable.zip (hu : U.Readable X) (hv : V.Readable X) :
    (U.zip V).Readable X := by
  obtain ⟨C,f,hc,hf,ef,sf⟩ := hu
  obtain ⟨D,g,hd,hg,eg,sg⟩ := hv
  exact ⟨_, _, by rw [s.rk_mul, hc, hd, one_mul], hf.mul hg, ef.mul eg,
    sf.zip hx hf hg sg⟩

theorem Readable.rk_le_one (hu : U.Readable X) : U.rk X ≤ 1 := by
  obtain ⟨C,f,hc,-,-,sf⟩ := hu
  rw [← sf, ← hc]
  exact rk_le hx _

theorem rk_zip_le (U : Term s P A) (hv : V.Readable X) :
    (U.zip V).rk X ≤ U.rk X := by
  obtain ⟨C,g,hc,hg,-,sg⟩ := hv
  rw [← (sg.lamp hx hg A).mono hx (zip_le_lamp U V)]
  apply (rk_mono hx ((map_right_zip_le U V hg).trans (zip_le_amp _ _))).trans_eq
  rw [rk_amp hx, hc, mul_one]

theorem loss_nonneg (U : Term s P A) (hv : V.Readable X) :
    0 ≤ loss X U V :=
  sub_nonneg.mpr (rk_zip_le hx U hv)

theorem loss_submod (U U' : Term s P A) (V : Term s P B) :
    loss X (U ⊓ U') V + loss X (U ⊔ U') V ≤ loss X U V + loss X U' V := by
  unfold loss
  rw [inf_zip, sub_add_sub_comm, sub_add_sub_comm (U.rk X), rk_val hx, ← rk_val hx
    (U.zip V)]
  exact sub_le_sub le_rfl (add_le_add le_rfl (rk_mono hx
    (sup_le (zip_mono le_sup_left le_rfl) (zip_mono le_sup_right le_rfl))))

theorem loss_balance (U : Term s P A) (V : Term s P B) (hf : f :ₒ A ⟶ C) :
    loss X (U.map C f) V + loss X (U.lost C f) V ≤ loss X U V := by
  unfold loss
  rw [sub_add_sub_comm, balance hx, ← lost_left_zip _ _ hf,
    ← balance hx (U.zip V) (C * B) (f * B.id)]
  exact sub_le_sub le_rfl (add_le_add (rk_mono hx (map_left_zip_le _ _ hf)) le_rfl)

theorem loss_map_le (U : Term s P A) (hv : V.Readable X) (hf : f :ₒ A ⟶ C) :
    loss X (U.map C f) V ≤ loss X U V :=
  (le_add_of_nonneg_right (loss_nonneg hx _ hv)).trans (loss_balance hx U V hf)

theorem loss_lost_le (U : Term s P A) (hv : V.Readable X) (hf : f :ₒ A ⟶ C) :
    loss X (U.lost C f) V ≤ loss X U V :=
  (le_add_of_nonneg_left (loss_nonneg hx _ hv)).trans (loss_balance hx U V hf)

theorem loss_map_of_mono (U : Term s P A) (V : Term s P B) (hf : f :ₒ A ⟶ C)
    (hm : f.Mono) : loss X (U.map C f) V = loss X U V := by
  unfold loss
  rwₒ [rk_map_of_mono hx, ← map_left_zip_of_mono, rk_map_of_mono hx]

theorem loss_lamp (U : Term s P A) (V : Term s P B) (C : s.N.Ob) :
    loss X (U.lamp C) V = loss X U V * C.rk := by
  unfold loss
  rw [lamp_rk hx, ← top_zip, zip_assoc, rk_cast, top_zip, lamp_rk hx, sub_mul]

theorem loss_amp (U : Term s P A) (V : Term s P B) (C : s.N.Ob) :
    loss X (U.amp C) V = loss X U V * C.rk := by
  rw [← loss_lamp hx, lamp, loss_map_of_mono hx _ _ (swap_on ..) (mono_swap ..)]

omit [s.PPRank] hx in
theorem loss_zip (X : HMat I) (U : Term s P A) (V : Term s P B) (W : Term s P C) :
    loss X U (V.zip W) = loss X U V + loss X (U.zip V) W := by
  unfold loss
  rw [zip_assoc, rk_cast]; abel

theorem rk_inf_diff_le (hu : U ≤ U') (V : Term s P A) :
    (U' ⊓ V).rk X - (U ⊓ V).rk X ≤ U'.rk X - U.rk X := by
  have := rk_mono hx (sup_le_sup_right hu V)
  linarith only [this, rk_val hx U V, rk_val hx U' V]

theorem rk_zip_left_sub_le (hu : U ≤ U') (V : Term s P B) :
    (U'.zip V).rk X - (U.zip V).rk X ≤ (U'.rk X - U.rk X) * B.rk := by
  rw [sub_mul, ← rk_amp hx, ← rk_amp hx]
  exact rk_inf_diff_le hx (amp_mono hu _) _

theorem rk_zip_right_sub_le (U : Term s P A) (hv : V ≤ V') :
    (U.zip V').rk X - (U.zip V).rk X ≤ (V'.rk X - V.rk X) * A.rk := by
  rw [sub_mul, ← lamp_rk hx, ← lamp_rk hx, zip, zip, inf_comm (U.amp B),
    inf_comm (U.amp B)]
  exact rk_inf_diff_le hx (lamp_mono hv _) _

theorem loss_sub_le (U U' : Term s P A) (V : Term s P B) :
    loss X U V - loss X U' V ≤ (1 + B.rk) * rdist X U U' := by
  rw [loss, loss, sub_sub_sub_comm, sub_eq_add_neg _ ((U.zip V).rk X - _),
    neg_sub, add_mul, one_mul, mul_comm B.rk, rdist]
  exact add_le_add
    (sub_le_sub (rk_mono hx le_sup_left) (rk_mono hx inf_le_right))
    ((sub_le_sub (rk_mono hx (zip_mono le_sup_right le_rfl))
      (rk_mono hx (zip_mono inf_le_left le_rfl))).trans
      (rk_zip_left_sub_le hx (inf_le_left.trans le_sup_left) V))

theorem loss_eq_right (h : V ≤ V') (eqn : V.rk X = V'.rk X) (U : Term s P A) :
    loss X U V = loss X U V' := by
  have sub := rk_zip_right_sub_le hx U h
  rw [eqn, sub_self, zero_mul, sub_nonpos] at sub
  rw [loss, loss, le_antisymm (rk_mono hx (zip_mono le_rfl h)) sub]

/-! ## Step of accumulation -/

/-- Lower test at U against W: valid on amplification, against all
nearby terms, with paid penalty. -/
def Tests (X : HMat I) (U : Term s P A) (W : Term s P B) (l t : ℝ) : Prop :=
  ∀ (Y : s.N.Ob) (V : Term s P (A * Y)),
    Y.rk * l - t * rdist X V (U.amp Y) ≤ loss X V W

variable {W : Term s P C} {l t : ℝ}

theorem Tests.le_loss (test : Tests X U W l t) : l ≤ loss X U W := by
  simpa [rdist, loss_amp hx, s.rk_one] using test 1 (U.amp _)

/-- Lower bound step. -/
theorem Tests.step_lower (test : Tests X U W l t)
    (hv : V.Readable X) (hw : W.Readable X) :
    l - t * loss X U V ≤ loss X (U.zip V) W := by
  obtain ⟨D,f,hd,hf,-,sf⟩ := hv
  let g := A.id * f
  have hg : g :ₒ A * B ⟶ A * D := by unfold g; wt
  let Z := (U.zip V).map (A * D) g
  have hz : Z ≤ U.amp D := (map_right_zip_le U V hf).trans (zip_le_amp _ _)

  have rz : Z.rk X = (U.zip V).rk X :=
    (sf.lamp hx hf A).mono hx (zip_le_lamp U V)
  have he : rdist X Z (U.amp D) = loss X U V := by
    rw [rdist, sup_eq_right.mpr hz, inf_eq_left.mpr hz, rz, rk_amp hx, hd, mul_one]
    rfl
  rw [← he, ← one_mul l, ← hd]
  exact (test D Z).trans (loss_map_le hx _ hw hg)

private theorem slice (U : Term s P A)
    (hv : V.Readable X) (rv : V.rk X = 1) :
    ∃ (K : s.N.Ob) (Y : Term s P (A * K)),
      K.rk = B.rk - 1 ∧ rdist X Y (U.amp K) = loss X U V ∧
      ∀ (W : Term s P C), W.Readable X →
        loss X Y W ≤ loss X (U.amp B ⊔ V.lamp A) W := by
  obtain ⟨D,f,hd,hf,ef,sf⟩ := hv
  let Z := U.amp B ⊔ V.lamp A
  let K := B.sub f.ker
  let i := B.incl f.ker
  have hi : i :ₒ K ⟶ B := by unfold K i; wt
  have mi : i.Mono := mono_incl ..
  have exactness : Exact i f := ⟨by wt, im_incl (by wt)⟩
  have rkK : K.rk = B.rk - 1 := by
    have seq : ShortExact i f := ⟨exactness, mi, ef⟩
    have eqn := seq.rk_eq
    rw [hi.src, hi.tgt, hf.tgt, hd] at eqn
    rw [eqn, add_sub_cancel_right]
  let g := A.id * f
  let j := A.id * i
  have hg : g :ₒ A * B ⟶ A * D := by unfold g; wt
  have hj : j :ₒ A * K ⟶ A * B := by unfold j; wt
  have mj : j.Mono := (mono_id _).mul mi
  let Y := Z.comap (A * K) j
  have imY : Y.map (A * B) j = Z.lost (A * D) g :=
    map_comap_exact Z hj hg (exactness.id_mul A)
  refine ⟨K, Y, rkK, ?_, ?_⟩
  · have full : (Z.map (A * D) g).rk X = (V.lamp A).rk X := by
      apply le_antisymm
      · rw [lamp_rk hx, rv, one_mul, ← mul_one A.rk, ← hd, ← s.rk_mul]
        exact rk_le hx _
      · rw [← sf.lamp hx hf A]
        exact rk_mono hx (map_mono le_sup_right _ _)
    have h : U.amp K ≤ Y := by
      rw [← comap_id_mul_amp U hi mi]
      exact comap_mono le_sup_left _ _
    have split := balance hx Z (A * D) g
    rw [full, ← imY, rk_map_of_mono hx hj mj] at split
    rw [rdist, sup_eq_left.mpr h, inf_eq_right.mpr h, rk_amp hx, rkK]
    have join : (U.zip V).rk X + Z.rk X =
        (U.amp B).rk X + (V.lamp A).rk X := rk_val hx _ _
    rw [rk_amp hx] at join
    rw [loss]
    linarith only [join, split]
  · intro W hw
    rw [← loss_map_of_mono hx Y W hj mj, imY]
    exact loss_lost_le hx Z hw hg

theorem rk_one_of_zip (hv : V.Readable X) (hw : W.Readable X)
    (h : 1 ≤ (V.zip W).rk X) : V.rk X = 1 :=
  le_antisymm (hv.rk_le_one hx) (h.trans (rk_zip_le hx V hw))

/-- Upper bound step. -/
theorem Tests.step_upper (test : Tests X U W l t)
    (hv : V.Readable X) (hw : W.Readable X)
    (h : 1 ≤ (V.zip W).rk X) :
    loss X (U.zip V) W ≤
      B.rk * loss X U W - (B.rk - 1) * l + t * loss X U V := by
  have rv := rk_one_of_zip hx hv hw h
  have l0 : loss X V W = 0 :=
    sub_eq_zero.mpr (le_antisymm (rv.le.trans h) (rk_zip_le hx V hw))
  obtain ⟨K,Y,hK,hd,hy⟩ := slice (C := C) hx U hv rv
  have low := (test K Y).trans (hy W hw)
  rw [hK, hd] at low
  have up := loss_submod hx (U.amp B) (V.lamp A) W
  rw [loss_amp hx, loss_lamp hx, l0, zero_mul, add_zero, ← zip] at up
  linarith only [low, up]

end OAI.NumberTheory.BSD.RADCOM.C10.Term
