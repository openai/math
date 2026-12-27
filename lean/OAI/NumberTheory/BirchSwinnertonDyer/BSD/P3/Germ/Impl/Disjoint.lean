module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.BoxCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ProductVol
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

private lemma rect (hX : X.Finite) (A : X.obj.Part)
    (T : X ⟶ X) (hT : IsIso T.hom) (hD : logDet T.hom = 0)
    (r : ℝ) (hr : 0 < r)
    (cross : ∀ x : X.E, x ∈ₑ A → ∀ y : X.E, y.Bd 1 → (x + T.act y).Bd r) :
    volAt X.ballOrigin A ≤ ↑(2 * X.dim * log r - X.dim * log 2) := by
  let w := lift (fst X X + snd X X) (fst X X - snd X X)
  have sq : w ≫ w = (2:ℂ) • 𝟙 _ := by
    apply prod_ext <;> simp [w,two_smul]
  have iso : IsIso w := by
    refine ⟨((2:ℂ)⁻¹) • w, ?_, ?_⟩ <;>
      simp only [Linear.comp_smul,Linear.smul_comp,sq,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have wiso : IsIso w.hom := inferInstance
  have wd : logDet w.hom = X.dim * log 2 := by
    have c := (hX.prod hX).lc.logDet_comp w.hom w.hom
    rw [← comp_hom,sq,smul_hom] at c
    rw [id_hom,Category.id_comp,(hX.prod hX).logDet_scalar (by norm_num),dim_prod hX hX,
      Complex.norm_ofNat] at c
    linarith
  let B := (X.ball 1).image T.hom
  have hB : volAt X.ballOrigin B = 0 := by
    rw [hX.lc.volAt_image _ X.ballOrigin,hX.ball_norm,hD]; simp
  have bound : (A.prod B).image w.hom ≤ (X.prod X).ball r := by
    rw [le_iff_emem]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (E.mem_image (f := w)).mp hx
    change y ∈ₑ A.preimage (fst X X).hom ⊓ B.preimage (snd X X).hom at hy
    rw [E.mem_inf,E.mem_preimage,E.mem_preimage] at hy
    obtain ⟨z,hz,e⟩ := E.mem_image.mp hy.2
    simp only [w,lift_act,add_act,sub_act,← e]
    have h := cross _ hy.1 (-z) (hz.bd zero_le_one).neg
    rw [map_neg, ← sub_eq_add_neg] at h
    exact ((cross _ hy.1 _ (hz.bd zero_le_one)).prod h).mem
  have u := volAt_mono (X.prod X).ballOrigin bound
  rw [(hX.prod hX).volAt_ball hr,(hX.prod hX).lc.volAt_image _ (X.prod X).ballOrigin,
    ballOrigin_prod hX hX,hX.lc.volAt_prod hX.lc,hB,add_zero,add_sub_cancel_right,
    wd,dim_prod hX hX] at u
  rwa [two_mul,EReal.coe_sub,EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))]

private lemma tail_exhaust (X : Ban ℂ S) :
    ⨆ n, ((box X).ball (1/8)).preimage (drop n X).hom = ⊤ := by
  let F n := ker (drop n X)
  have mono : Monotone F := by
    intro m n h
    have e : drop n X = drop m X ≫ drop (n-m) X := by
      apply coeff_ext
      simp [Nat.add_assoc,Nat.sub_add_cancel h]
    rw [show F n = ker (drop n X) from rfl,e,le_ker_iff,← Category.assoc]
    simp [F]
  have dense : ⨆ n, F n = ⊤ := by
    apply top_unique
    rw [← dense_unit X]
    refine iSup_le fun n => le_iSup_of_le (n+1) (range_le_ker_iff.mpr ?_)
    apply coeff_ext
    simp [unit_coeff,show ∀ k : ℕ, ¬k+(n+1) = n by omega]
  apply top_unique
  rw [← Space.part_top,← dense, Space.part_iSup F mono.directed_le]
  refine iInf₂_le_of_le (1/8) (by norm_num) ?_
  rw [RAb.Part.iSup_add]
  refine iSup_mono fun n => le_iff_emem.mpr fun x hx => ?_
  obtain ⟨p,hp,y,hy,rfl⟩ := E.mem_add.mp hx
  have hp : (drop n X).act p = 0 :=
    E.mem_part_kernel.mp hp
  rw [E.mem_preimage,map_add,hp,zero_add]
  exact ((hy.bd (by norm_num)).contract (ocost_drop ..)).mem

omit [S.Saturated] in
private lemma bd_sub {D : X.Space} {x : D.obj.E} {c : ℝ} :
    x.Bd c ↔ (D.ι.act x).Bd c := by
  exact ⟨fun h => ⟨h.nonneg,E.mem_preimage.mp h.mem⟩,
    fun h => ⟨h.nonneg,E.mem_preimage.mpr h.mem⟩⟩

private lemma disjoint (n : ℕ) (x y : (box X).E)
    (hx : x.Bd (9/8)) (h : ((drop n X).act x).Bd (1/8))
    (hy : y.Bd (9/8)) : (x + (shift n X).act y).Bd (5/4) := by
  rw [bd_sub,E.bd_bpi (by norm_num)]
  intro k
  rw [← comp_act]
  change ((coeff X k).act _).Bd _
  rw [map_add,← comp_act,shift_coeff]
  split
  next hk =>
    have t := h.contract (ocost_coeff _ (k-n))
    rw [← comp_act,drop_coeff,Nat.sub_add_cancel hk] at t
    exact (t.add (hy.contract (ocost_coeff ..))).mono (by norm_num)
  · rw [zero_act,add_zero]
    exact (hx.contract (ocost_coeff ..)).mono (by norm_num)

/-- Suppose we have a finite-rank subspace of a quotient of the coefficient box,
and the coefficient shifts act volume-preservingly on this subspace.
Then its rank is zero. Use two blocks with essentially disjoint coefficients. -/
lemma disjoint_rank (K : (box X).Space) (D : K.quot.Space) (hD : D.obj.Finite)
    (action : ∀ n : ℕ, ∃ (F : K.quot ⟶ K.quot) (T : D.obj ⟶ D.obj),
      K.π ≫ F = shift n X ≫ K.π ∧ T ≫ D.ι = D.ι ≫ F ∧
      IsIso T.hom ∧ logDet T.hom = 0) : D.obj.rank = 0 := by
  let B n := ((box X).ball (1/8)).preimage (drop n X).hom
  let A n := (((box X).ball (9/8) ⊓ B n).image K.π.hom).preimage D.ι.hom
  have q := K.quot_le_image (by norm_num : (1 : ℝ) < 9/8)
  have cov : D.obj.ball 1 ≤ ⨆ n, A n := by
    unfold A B
    rw [← RAb.Part.preimage_iSup,← RAb.Part.image_iSup,← inf_iSup_eq,tail_exhaust,inf_top_eq]
    exact RAb.Part.preimage_mono _ q
  have hc : 0 ≤ 2 * D.obj.dim * log (5/4) - D.obj.dim * log 2 := by
    rw [← EReal.coe_le_coe_iff,EReal.coe_zero,← hD.ball_norm]
    refine (volAt_mono _ cov).trans ?_
    rw [volAt_iSup]
    refine iSup_le fun n => ?_
    obtain ⟨F,T,fo,ti,iso,v⟩ := action n
    refine rect hD (A n) T iso v _ (by norm_num) ?_
    intro x hx y hy
    obtain ⟨p,hp,ep⟩ := E.mem_image.mp (E.mem_preimage.mp hx)
    obtain ⟨p',hp',ep'⟩ := E.mem_image.mp ((bd_sub.mp hy).mem.mono q)
    obtain ⟨h1,h2⟩ := E.mem_inf.mp hp
    rw [bd_sub,map_add,← comp_act,ti,comp_act,← ep,← ep',← comp_act,fo,comp_act,← map_add]
    exact (disjoint n p p' (h1.bd (by norm_num))
      ((E.mem_preimage.mp h2).bd (by norm_num)) (hp'.bd (by norm_num))).contract K.ocost_π
  have g : 0 < log 2 - 2 * log (5/4) := by
    rw [two_mul,← Real.log_mul (by norm_num) (by norm_num)]
    exact sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
  rw [← hD.ofReal_dim, ENNReal.ofReal_eq_zero]
  apply nonpos_of_mul_nonpos_left _ g
  linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
