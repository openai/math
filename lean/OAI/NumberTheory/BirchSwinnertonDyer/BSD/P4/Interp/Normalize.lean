module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Compose

/-! # Normalizing charts at window centers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open BSD.P2 Filter DiskSeries PowerSeries

variable {T : Tower} {n : ℕ+} {K : Type} [NormedField K]
  {σ : AlgebraicClosure ℚ →+* K} {d : ℕ}

namespace Chart

open LineBundle

variable (c : Chart T n σ)

def disk : ((T.line n).bc σ).Total (algebraMap K (DiskSeries K c.radius)) :=
  ⟨c.pt,c.frame⟩

def arc (φ : DiskSeries K c.radius →ₐ[K] K⟦X⟧) :
    ((T.line n).bc σ).Total C :=
  mapTotal _ φ.toRingHom φ.comp_algebraMap c.disk

lemma arc_coord (φ : DiskSeries K c.radius →ₐ[K] K⟦X⟧) (u : T.L.Section) :
    (c.arc φ).coord ((T.liftSection n u).bc σ) = φ (c.series u) :=
  mapTotal_coord ..

lemma arc_R (φ : DiskSeries K c.radius →ₐ[K] K⟦X⟧) :
    (c.arc φ).coord ((T.liftSection n T.R).bc σ) = 1 := by
  rw [arc_coord, series, coord_R, map_one]

lemma arc_read (φ : DiskSeries K c.radius →ₐ[K] K⟦X⟧)
    (s : (((T.line n).bc σ)^d).Section) :
    (c.arc φ).read s = φ (c.disk.read s) :=
  Total.map_read ..

lemma arc_center [CompleteSpace K] (φ : DiskSeries K c.radius →ₐ[K] K⟦X⟧)
    (z : K) (hz : ‖z‖ < c.radius)
    (h : ∀ f, constantCoeff (φ f) = DiskSeries.eval z hz f)
    {p : (T.X n).pts Ω} (hp : c.eval z hz = (T.X n).map σ rfl p) :
    ((T.X n).toSch.bc σ).center (c.arc φ).point = (T.X n).bcPoint σ p := by
  let Y := (T.X n).toSch.bc σ
  unfold Sch.center
  change Y.map _ _ (Y.map φ.toRingHom (show _ = C from φ.comp_algebraMap) c.disk.point) = _
  rw [Sch.map_map]
  have he := (DiskSeries.eval z hz).comp_algebraMap
  refine Eq.trans (b := Y.map (DiskSeries.eval z hz).toRingHom (show _ = .id K from he) c.disk.point) ?_ hp
  apply Sch.map_congr
  exact RingHom.ext h

end Chart

namespace DivTable

open LineBundle
open Real (exp)

lemma read_sections (S : DivTable T)
    {R : Type} [CommRing R] [Algebra K R] (u : ((T.line n).bc σ).Total (algebraMap K R))
    (z : S.Mon n d → K) :
    u.read (S.sections σ z) =
      ∑ m, z m •
        (u.read (((S.data n).split m.1.gen).bc σ) *
          u.coord ((S.sec n).bc σ) ^ m.1.x *
          u.coord ((T.liftSection n T.R).bc σ) ^ m.1.y) := by
  rw [sections, GPencilData.sectionsBC_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Total.read_smul, GPencilData.basisBC_apply, Algebra.smul_def,
    Total.read_bc, GPencilData.read_basis]
  rfl

variable [CompleteSpace K] {U S : DivTable T} {M : ℕ} {β b : ℝ}
  {c : Chart T n σ} {a : U.Index n}

private lemma GoodChart.radius_lt (hc : GoodChart c a S β) (hb : β < b) :
    exp (-b) < c.radius := (Real.exp_lt_exp.mpr (neg_lt_neg hb)).trans_le hc.radius

lemma Windows.swapTables (h : U.Windows S n σ M β) : S.Windows U n σ M β :=
  ⟨h.nonneg,h.arch,h.denom,h.ref_cap,h.cap,h.ref_chart,h.chart⟩

lemma Windows.selfTables (h : U.Windows S n σ M β) : U.Windows U n σ M β := by
  have hc (a : U.Index n) := (h.chart a).imp fun _ hc =>
    show GoodChart _ a U β from { hc with cross := hc.upper }
  exact ⟨h.nonneg,h.arch,h.denom,h.cap,h.cap,hc,hc⟩

lemma Windows.exp_two (h : U.Windows S n σ M β) (hb : β < b)
    (hu : ¬ IsUltrametricDist K) : 2 ≤ exp b :=
  (Real.add_one_le_exp b).trans' (by linarith only [h.arch hu,hb])

omit [CompleteSpace K] in
lemma reverse_cost {e : ℕ} (he : e ≤ M) (hb : 0 ≤ b) :
    200*(e+1)*b ≤ fee M b := by
  refine mul_le_mul_of_nonneg_right ?_ hb
  calc
    _ ≤ 200 * amp M ^ 1 := by
      have : (e:ℝ) ≤ M := by exact_mod_cast he
      rw [pow_one,amp]; linarith
    _ ≤ _ := amp_up ((amp_const M).trans' (by norm_num)) (by decide)

lemma Windows.normalize (h : U.Windows S n σ M β) (hb : β < b)
    (hc : GoodChart c a S β) :
    ∃ θ : K⟦X⟧, constantCoeff θ = 0 ∧
      Bound θ (exp (-fee M b)) (exp (-b)) ∧
      ∀ d (s : (((T.line n).bc σ)^d).Section),
        a.jet σ s = subst θ (c.disk.read s).val := by
  let v := c.arc DiskSeries.val
  obtain ⟨ψ,hψ,hu,hj⟩ := a.reparam σ v
    (c.arc_center _ _ _ (fun f => (eval_at_zero f _).symm) hc.center) (c.arc_R _)
  have he : a.mult ≤ M := h.cap _
  have hb' := h.nonneg.trans_lt hb
  have hψ0 : constantCoeff ψ = 0 := isNilpotent_iff_eq_zero.mp hψ
  have hpow : ψ ^ a.mult = (c.series U.U).val := hu.symm.trans (c.arc_coord _ _)
  obtain ⟨θ,hθ,heq,hB⟩ := reverse_root hb' (h.exp_two hb) a.mult a.pos
    ((h.mono hb.le).denom a.mult a.pos he) hψ0
    (by rw [hpow]; exact (hc.mono hb.le).upper)
    (by rw [hpow]; exact (hc.mono hb.le).lower)
  refine ⟨θ,hθ,hB.mono (Real.exp_le_exp.mpr (by linarith only [reverse_cost he hb'.le])),
    fun d s => ?_⟩
  rw [show (c.disk.read s).val = _ from (c.arc_read _ s).symm.trans (hj d s),
    subst_comp_subst_apply hψ (HasSubst.of_constantCoeff_zero' hθ), heq, X_subst]

lemma Windows.assay (h : U.Windows S n σ M β) (hb : β < b) :
    U.Assay S n σ M (fee M b) := by
  have hb' := h.nonneg.trans_lt hb
  have hb'' := fee_ge M hb'.le
  refine ⟨hb'.trans_le hb'', fun hu => ?_, h.cap, fun a g => ?_, fun a => ?_⟩
  · exact (Real.add_one_le_exp _).trans' (by
      have := reverse_cost (Nat.zero_le M) hb'.le
      norm_num at this
      linarith only [h.arch hu,hb,this])
  · obtain ⟨c,hc⟩ := h.chart a
    obtain ⟨θ,hθ,hB,he⟩ := h.normalize hb hc
    let s := ((S.data n).split g).bc σ
    obtain ⟨A,hA⟩ := (c.disk.read s).converges.exists_bound (Real.exp_pos _).le (hc.radius_lt hb)
    rw [Index.gen, ← a.jet_bc, he]
    exact ⟨A, hA.subst hθ hB⟩
  · obtain ⟨c,hc⟩ := h.chart a
    obtain ⟨θ,hθ,hB,he⟩ := h.normalize hb hc
    have he' := he 1 (((S.sec n).bc σ).pow 1)
    rw [Index.jet_eq, Total.read_pow, Total.read_pow, pow_one, pow_one, Index.ev_cross] at he'
    rw [he']
    exact ((hc.mono hb.le).cross.subst hθ hB).of_le (Real.exp_le_exp.mpr hb'')

lemma Windows.almost (h : U.Windows S n σ M β) : U.Almost S n σ M β :=
  ⟨h.nonneg, fun _ hb => ⟨h.selfTables.assay hb, h.assay hb,
    h.swapTables.assay hb, h.swapTables.selfTables.assay hb⟩⟩

lemma GoodChart.forward (hc : GoodChart c a S β) (hb : β < b) (hb' : 0 < b) :
    ∀ᶠ d in atTop, ∀ z : S.Mon n d → K,
      Bound (c.disk.read (S.sections σ z)).val (exp (-b)) (exp (2*b*d) * ‖z‖) := by
  let f (g : S.Gen n) := (c.disk.read (((S.data n).split g).bc σ)).val
  have hf (g) : ∃ B, Bound (f g) (exp (-b)) B :=
    (DiskSeries.converges _).exists_bound (Real.exp_pos _).le (hc.radius_lt hb)
  have hR : c.disk.coord ((T.liftSection n T.R).bc σ) = 1 := c.coord_R
  filter_upwards [forward_general hb' (hc.mono hb.le).cross hf] with d hd z
  rw [read_sections]
  simp only [hR, one_pow, mul_one, map_sum, map_smul, map_mul, map_pow]
  exact hd z

lemma Windows.suppression (h : U.Windows S n σ M β) (hb : β < b)
    {p : (T.X n).pts Ω} {H : ℝ} (hp : Close S σ a p β H) (hH : 3*b < H) :
    ∀ᶠ d in atTop, ∀ (z : S.Mon n d → K) (D : ℕ),
      D ≤ (S.sections σ z).order ((T.X n).bcPoint σ p) →
      ∀ i : ℕ, ‖(a.read S σ z).coeff i‖ ≤
        exp ((H+fee M b)*i + (-H+3*b)*D + 2*b*d) * ‖z‖ := by
  obtain ⟨c,hc,y,hy,hy',hp⟩ := hp
  obtain ⟨θ,hθ,hbθ,hj⟩ := h.normalize hb hc
  have hb' := h.nonneg.trans_lt hb
  obtain ⟨φ,hφv,hφ⟩ := shift_arc b H hb' (h.exp_two hb) (hc.radius_lt hb) hH y hy hy'
  have hφp := c.arc_center φ y hy hφv hp
  have hbθ' : Bound θ (exp (-(H+fee M b))) (exp (-H)) := by
    have := hbθ.shrink hθ (Real.exp_pos _).le (Real.exp_pos (-H)).le
      (Real.exp_le_one_iff.mpr (by linarith))
    rw [← Real.exp_add, ← neg_add, ← Real.exp_add] at this
    exact this.of_le (Real.exp_le_exp.mpr (by linarith))
  filter_upwards [hc.forward hb hb'] with d hd z D hz i
  let s := S.sections σ z
  have hord : (D:ℕ∞) ≤ (φ (c.disk.read s)).order := by
    rw [← c.arc_read]
    exact hz.trans (s.order_le _ hφp ((c.arc φ).frame.pow d))
  have hw := hφ _ _ (hd z) D fun j hj => coeff_of_lt_order _
    (lt_of_lt_of_le (by exact_mod_cast hj) hord)
  have hcoeff := (hw.subst hθ hbθ').norm_coeff_le_mul (Real.exp_pos _).le i
  rw [← hj, ← Real.exp_nat_mul, mul_comm (i:ℝ), neg_mul, Real.exp_neg,
    mul_inv_le_iff₀' (Real.exp_pos _)] at hcoeff
  simpa only [Index.read_eq, Real.exp_add, mul_assoc] using hcoeff

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
