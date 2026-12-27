module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose.Film
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DWt.Decaying
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Film error pricing
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose

open CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Slice P3.Vol P3.Stars

variable {P : Probe} [P.Saturated]

variable {I J : Type}

def Temp {X : I → PropCat (Ban ℂ P)} (w e : I → ℝ) (f : ∀ i, X i ⟶ X i) : Prop :=
  ∃ l, Cruise w 0 0 l ∧ PWt w l e (fun i => (f i).mat)

variable {w : I → ℝ}

namespace Temp
variable {X : I → PropCat (Ban ℂ P)} {f g : ∀ i, X i ⟶ X i} {e e' : I → ℝ}

lemma reindex (h : Temp w e f) (u : J → I) :
    Temp (w ∘ u) (e ∘ u) (fun j => f (u j)) :=
  let ⟨_,hl,h⟩ := h; ⟨_,hl.reindex _,h.reindex u⟩

lemma congr (h : Temp w e f) (he : ∀ i, f i = g i) : Temp w e g := funext he ▸ h

lemma of_le (h : Temp w e f) (he : ∀ i, e i ≤ e' i) : Temp w e' f :=
  let ⟨_,hl,h⟩ := h; ⟨_,hl,h.of_le he⟩

lemma add (h : Temp w e f) (k : Temp w e g) : Temp w e (fun i => f i + g i) :=
  let ⟨_,hl,h⟩ := h; let ⟨_,hm,k⟩ := k; ⟨_,hl.sup hm,h.add_sup k⟩

lemma neg (h : Temp w e f) : Temp w e (fun i => -f i) :=
  let ⟨_,hl,h⟩ := h; ⟨_,hl,h.neg⟩

lemma sub (h : Temp w e f) (k : Temp w e g) : Temp w e (fun i => f i - g i) :=
  (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

lemma comp (h : Temp w e f) (k : Temp w e' g) :
    Temp w (e+e') (fun i => f i ≫ g i) := by
  obtain ⟨_,hl,h⟩ := h
  obtain ⟨_,hm,k⟩ := k
  exact ⟨_,(hl.mul hm (.const _ (Real.exp (-0)))).congr
    (fun _ => zero_add _) (fun _ => zero_add _), h.comp k⟩

lemma pre (h : Temp w 0 f) (k : Temp w e g) :
    Temp w e (fun i => f i ≫ g i) := by simpa using h.comp k

lemma post (h : Temp w e f) (k : Temp w 0 g) :
    Temp w e (fun i => f i ≫ g i) := by simpa using h.comp k

lemma smul (h : Temp w 0 f) (r : I → ℝ) :
    Temp w r (fun i => Real.exp (r i) • f i) :=
  let ⟨_,hl,h⟩ := h
  ⟨_,hl,(h.smul (e := r) (a := fun i => Real.exp (r i)) (by simp)).of_le (fun _ => by simp)⟩

lemma series {g : ∀ i, ℕ → (X i ⟶ X i)} (hs : ∀ i, HasSum (fun k => (g i k).mat) (f i).mat)
    (h : Temp (fun a : I × ℕ => w a.1) (fun a => e a.1 - 1*a.2) (fun a => g a.1 a.2)) :
    Temp w e f := by
  obtain ⟨_,hl,h⟩ := h
  obtain ⟨m,hm,hr,hle⟩ := Cruise.descend Prod.fst hl h.regular (.const _ 0) (.const _ 0)
    (fun _ => le_rfl)
  refine ⟨_,hm, (DWt.series_nat (f := fun i k => (g i k).mat) zero_lt_one ?_).2.congr
    (fun i => (hs i).tsum_eq)⟩
  exact (h.weaken (hr.reindex _) hle).mono (by growth_bound)

end Temp

/-! ## Unit-interval clocks -/

def Slow (w : I → ℝ) (f : I → Aff) :=
  ExpLin w (fun i => ell (f i).slope)

lemma Slow.zoom {f : I → Aff} (hf : Slow w f)
    {d : I → ℕ} (hd : ExpLin w (fun i => (d i : ℝ))) :
    Slow w (fun i => (f i).scale (2 ^ d i)) := by
  have h : ExpLin w (fun i => ell (2 ^ d i)) := by
    refine ((ExpLin.const _ 1).add (hd.mul (.const _ (Real.log 2))).abs).of_le' fun i => ?_
    rw [abs_of_nonneg (ell_nonneg _)]
    simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)] using
      ell_exp (d i * Real.log 2)
  refine (h.add hf).of_le' fun i => ?_
  rw [abs_of_nonneg (ell_nonneg _)]
  exact ell_mul _ _

variable {S : I → Slot P}

namespace Vent

variable {f : I → Aff}

lemma project (h : Vent S w) {U : I → Set ℝ} (hu : ∀ i, (U i).OrdConnected) :
    Temp w 0 (fun i => (S i).cap (U i)) :=
  h.cap id hu

private lemma pm (h : Vent S w) (hf : Slow w f) :
    ∃ l, Cruise w 0 0 l ∧ EWt w l 0 (fun i =>
      ((beam P).map ((h.lens i).fraction (f i)).clock.exp).mat) := by
  let x i := ((h.lens i).fraction (f i)).clock
  change ∃ l, Cruise w 0 0 l ∧ EWt w l 0 (fun i => ((beam P).map (x i).exp).mat)
  have hw : Clock.Wind w w (fun i => (x i).bits) := (h.digit id f hf).2
  have ht (i) : (x i).Touch 0 1 := by
    simpa only [show (x i).face = ClockFace.unit 0 from rfl, ClockFace.unit_lo,
      ClockFace.unit_hi,zero_add] using (x i).touch
  obtain ⟨_,hl,hx⟩ := hw.exp (.const _ (ClockFace.unit 0).width) (fun _ => zero_lt_one)
    (.const ..) ht
  exact ⟨_,hl,(hx.entire (.const _ 0) (.const _ 1)).map (EntCat.complexify_preserves P)⟩

lemma skin (h : Vent S w) (hf : Slow w f) {z : I → ℂ} {R : ℝ} (hz : ∀ i, ‖z i‖ ≤ R) :
    Temp w 0 (fun i => (h.lens i).skin (f i) (z i)) :=
  let ⟨_,hl,hx⟩ := h.pm hf
  ⟨_,hl,hx.eval_bounded hz⟩

def fee (d : ℕ) : ℝ := -(Real.log 2 * d)

private lemma fee_nonpos (d : ℕ) : fee d ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg d))

lemma skin_diff (h : Vent S w) (hf : Slow w f) {z : I → ℂ} {n : I → ℕ} {R : ℝ}
    (hz : ∀ i, ‖z i‖ ≤ Real.exp (fee (n i) + R)) :
    Temp w (fee ∘ n) (fun i => (h.lens i).skin (f i) (z i) - 𝟙 _) := by
  obtain ⟨_,hl,hx⟩ := h.pm hf
  have hz' (i) : ‖z i‖ ≤ Real.exp R :=
    (hz i).trans (Real.exp_le_exp.mpr (add_le_of_nonpos_left (fee_nonpos _)))
  refine ⟨_,hl, ((hx.eval_sub_head hz' hz).of_le_add (.const _ R) (fun _ => (zero_add _).le)).congr
    (fun i => ?_)⟩
  rw [← Mat.eval_zero (𝕜 := ℂ)]
  exact congrArg (fun g => ((h.lens i).skin (f i) (z i) - g).mat)
    (((h.lens i).fraction (f i)).clock.wheel_zero)

lemma residue (h : Vent S w) (hf : Slow w f)
    {n : I → ℕ} (hn : ExpLin w (fun i => (n i : ℝ))) (z : ℂ) :
    Temp w 0 (fun i => (h.lens i).residue (f i) (n i-1) z) ∧
    Temp w (fee ∘ n) (fun i => (h.lens i).residue (f i) (n i-1) z - 𝟙 _) := by
  have hd : ExpLin w (fun i => ((n i-1:ℕ):ℝ)) :=
    hn.of_le' fun i => by simp
  have hs := hf.zoom hd
  refine ⟨h.skin hs (R := ‖z‖) ?_, h.skin_diff hs (R := Real.log 2 + ell ‖z‖) ?_⟩
  · intro i
    rw [norm_neg, norm_div, norm_pow]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))
  · intro i
    rw [norm_neg, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    refine le_trans (by rw [exp_ell]; simp : ‖z‖ ≤ Real.exp (ell ‖z‖)) ?_
    rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [Real.log_exp, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold fee
    have : (n i : ℝ) ≤ ((n i-1:ℕ):ℝ) + 1 := by exact_mod_cast (show n i ≤ n i-1+1 by omega)
    linarith [mul_le_mul_of_nonneg_left this (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

lemma tail (h : Vent S w) (ha : Slow w (fun i => (S i).q.a)) (n : I → ℕ) :
    Temp w (fee ∘ n) (fun i => (h.lens i).tail (n i)) := by
  apply Temp.series (fun i => (h.lens i).tail_sum (n i))
  have hu := (h.reindex Prod.fst).project (fun p : I × ℕ =>
    Slot.unit_interval (S p.1).q.a ((p.2:ℤ) + (n p.1 : ℤ)))
  have hv := (h.skin ha (z := fun _ => 1) (fun _ => le_rfl)).reindex
    (Prod.fst : I × ℕ → I)
  refine ((hu.post hv).smul (fun p => -((p.2:ℝ) + n p.1))).of_le fun p => ?_
  rw [Function.comp_apply, fee]
  have : Real.log 2 * (n p.1) ≤ n p.1 :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  linarith

lemma error (h : Vent S w) (ha : Slow w (fun i => (S i).q.a))
    (hb : Slow w (fun i => (S i).q.b))
    {n : I → ℕ} (hn : ExpLin w (fun i => (n i : ℝ))) :
    Temp w (fee ∘ n) (fun i => (h.lens i).error (n i)) := by
  have A : Temp w 0 (fun i => (h.lens i).heart (S i).q.a 1) :=
    ((h.tail ha (fun _ => 0)).of_le (fun _ => fee_nonpos 0)).congr fun i => (h.lens i).tail_zero
  have B : Temp w 0 (fun i => (h.lens i).heart (S i).q.b τ) :=
    (h.skin hb (fun _ => norm_τ)).congr fun i => ((h.lens i).heart_tau _).symm
  have ra := h.residue ha hn 1
  have rb := h.residue hb hn τ
  have hg := h.project (fun i => (S i).q.gate_interval (n i))
  exact ((hg.pre (A.pre ((ra.2.post (B.post rb.1)).add (B.pre rb.2)))).sub
    ((h.tail ha n).post B)).congr fun i => ((h.lens i).error_eq _).symm

lemma image (h : Vent S w) (ha : Slow w (fun i => (S i).q.a))
    (hb : Slow w (fun i => (S i).q.b))
    {d : I → ℕ} (hd : ExpLin w (fun i => (d i : ℝ))) :
    Temp w (fee ∘ d) (fun i => (S i).image (d i)) := by
  have hs : ExpLin w (fun i => ((d i+1:ℕ):ℝ)) := by
    push_cast
    exact hd.add (.const ..)
  refine (((h.error ha hb hs).of_le ?_).sub (h.error ha hb hd)).congr
    fun i => ((h.lens i).image_eq _).symm
  intro i
  simp only [Function.comp_apply, fee]
  push_cast
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

private lemma telescope {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {e : ℕ → G} (h : Summable e) : HasSum (fun d => e (d+1) - e d) (-e 0) := by
  have : HasSum (fun d => e (d+1)) ((∑' n, e n) - e 0) := by
    rw [hasSum_nat_add_iff]
    simpa using h.hasSum
  simpa using this.sub h.hasSum

private lemma telescope_map {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (f : H → G)
    (hf : ∀ x y, f (x+y) = f x + f y)
    {e r : ℕ → H} {t : H} (hz : t = -(e 0)) (hr : ∀ d, r d = e (d+1) - e d)
    (h : Summable (fun d => f (e d))) :
    HasSum (fun d => f (r d)) (f t) := by
  let g := AddMonoidHom.mk' f hf
  change HasSum (fun d => g (r d)) (g t)
  simp only [hz,hr,map_sub,map_neg]
  exact telescope h

private lemma sandwich {A X D : PropCat (Ban ℂ P)}
    {e r : ℕ → (X ⟶ X)} {t : X ⟶ X} (h : Temp (fun d : ℕ => ell d) fee e)
    (hz : t = -(e 0)) (hr : ∀ d, r d = e (d+1) - e d) (f : A ⟶ X) (g : X ⟶ D) :
    HasSum (fun d => (f ≫ r d ≫ g).mat) (f ≫ t ≫ g).mat := by
  obtain ⟨_, -, he⟩ := h
  let u (d : ℕ) := ell d
  obtain ⟨_,hf⟩ := f.pbound
  obtain ⟨_,hg⟩ := g.pbound
  have hs : Summable (fun d => (f ≫ e d ≫ g).mat) :=
    DWt.summable_of_decay (Real.log_pos (by norm_num : (1:ℝ)<2))
      (((hf.pconst u).comp (he.comp (hg.pconst u))).of_le (fun _ => by simp [fee]))
  exact telescope_map (fun x => (f ≫ x ≫ g).mat)
    (fun _ _ => by rw [Preadditive.add_comp,Preadditive.comp_add,MatSystem.mat_add]) hz hr hs

lemma exact_series {S : Slot P} (h : Vent (fun _ : ℕ => S) (fun d => ell d))
    {A D : PropCat (Ban ℂ P)} (f : A ⟶ S.Y) (g : S.Y ⟶ D) :
    HasSum (fun d => (f ≫ S.image d ≫ g).mat) (f ≫ S.target ≫ g).mat := by
  let L := h.lens 0
  let u (d : ℕ) := ell d
  have hd : ExpLin u (fun d => (d:ℝ)) := (Poly.refl _).expLin_ell
  have he : Temp u fee L.error :=
    h.error (ExpLin.const _ _) (ExpLin.const _ _) hd
  refine sandwich he ?_ L.image_eq f g
  rw [Slot.Lens.error, L.plate_zero, zero_sub, neg_neg]

end Vent
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pose
