module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab

/-!
# Laboratory supply

Turn any eventual lab property into the scale quantifiers of the gate interface.
Take γ=β/4, s=R/k^(2γ).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Cal Real Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} {a : Arc t.base B.one}
  {b : Batch B t a} {T : Tile}

namespace Lab

structure Scaled (C : ℝ) (U : OpenSubgroup B.G) (c β D : ℝ)
    (W : Lab b T) : Prop where
  window : W.U = U
  level : W.L = 2*π * (c*(T.k:ℝ)^β)
  degree : W.D = D
  finite : FiniteDimensional ℚ W.K
  height (j) : C * W.ink j ≤ T.R / (T.k:ℝ)^(β/4)
  error (j) : C * W.wear j - W.gain ≤ -((T.k:ℝ)^(β/4) * T.R)

private lemma grown (A C : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, C * (1 + A * max 1 (log x) + log (x+2)^2) ≤ x^g := by
  have ht : Tendsto (fun x => (C*(1+A+4)) * (log x)^2 / (x^g)) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using
      (isLittleO_log_rpow_rpow_atTop 2 hg).tendsto_div_nhds_zero.const_mul (C*(1+A+4))
  filter_upwards [eventually_ge_atTop 2, tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually_le_const zero_lt_one] with x hx hl h
  have hs : log x ≤ (log x)^2 := by nlinarith
  have hu : log (x+2) ≤ 2*log x := by
    have hh := log_le_log (by linarith : 0 < x+2) (by nlinarith : x+2 ≤ x^2)
    simpa [log_pow] using hh
  have hu' := sq_le_sq₀ (log_nonneg (by linarith : 1 ≤ x+2)) (by linarith) |>.mpr hu
  refine le_trans ?_ ((div_le_one (rpow_pos_of_pos (by linarith) _)).mp h)
  rw [max_eq_right hl,mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hs ha]) hc

private lemma window {u : Set B.G} (hu : u ∈ 𝓝 (1:B.G)) :
    ∃ U : OpenSubgroup B.G, (↑U : Set B.G) ⊆ u := by
  have e : 𝓝 (1 : B.G) = comap Subtype.val (𝓝 1) :=
    (nhds_subtype (B.G : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (1 : B.G) :)
  rw [e] at hu
  obtain ⟨v,hv,h⟩ := mem_comap.mp hu
  obtain ⟨K,hK,h'⟩ := (krullTopology_mem_nhds_one_iff ℚ (AlgebraicClosure ℚ) _).mp hv
  exact ⟨⟨K.fixingSubgroup.comap B.G.subtype,
    K.fixingSubgroup_isOpen.preimage continuous_subtype_val⟩,
    fun _ hg => h (h' hg)⟩

private lemma nominal (W : Lab b T) (j : ℕ) {x C : ℝ} (hx : 1 ≤ x)
    (hk : x^2 ≤ (T.k:ℝ)) (hC : 1 ≤ C) (hs : W.s = T.R / x^2)
    (hf : 2 * C * fee W.α ≤ x) (hD : C * W.D ≤ x) (hL : 3 * x ^ 3 ≤ W.L) :
    C * W.ink j ≤ T.R / x ∧ C * W.wear j - W.gain ≤ -(x * T.R) := by
  have hp := zero_lt_one.trans_le hx
  have hr := T.R_pos
  have c0 := zero_le_one.trans hC
  have hd : T.d j ≤ W.s := by
    rw [hs,le_div_iff₀' (by positivity)]
    exact (mul_le_mul_of_nonneg_right hk (T.d_pos j).le).trans (T.k_d_le _)
  have hi : C * W.ink j ≤ T.R / x := by
    calc
      _ ≤ C * (fee W.α * (W.s + W.s)) := by
        unfold ink; gcongr
        exact zero_le_one.trans W.fee_one
      _ = (2 * C * fee W.α) * W.s := by ring
      _ ≤ x * W.s := mul_le_mul_of_nonneg_right hf W.pos.le
      _ = T.R / x := by rw [hs]; field_simp
  refine ⟨hi, ?_⟩
  have hi' := hi.trans ((div_le_self hr.le hx).trans (le_mul_of_one_le_left hr.le hx))
  have hg : 3*x*T.R ≤ W.gain := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hL W.pos.le)
    rw [hs]; apply le_of_eq; field_simp
  rw [wear, mul_add, air, ← mul_assoc C]
  linarith only [hg,hi',mul_le_mul hD (T.k_d_le j)
    (mul_pos T.k_pos' (T.d_pos j)).le hp.le]

private lemma ferries {M : Set (Pier B t)} (hf : M.Finite) :
    ∀ᶠ L : ℝ in atTop, ∀ P ∈ M, ∀ Q ∈ M, ∀ c, Jump c P Q →
      ∀ d ≥ 2*L, ∀ k, Ferry k L (exp (-d)) P Q :=
  hf.eventually_all.mpr fun _ _ => hf.eventually_all.mpr fun _ _ =>
    eventually_all.mpr fun _ => eventually_all.mpr fun h => h.ferry

theorem supply {C : ℝ} (hC : 1 ≤ C) {P : Labs b → Prop} (h : ∀ᶠ L in course b, P L) :
    ∃ U : OpenSubgroup B.G, ∀ (l h : ℕ), 1 ≤ l →
      ∀ (c β : ℝ), 0 < c → β ∈ Set.Ioc (0:ℝ) 1 →
        ∀ᶠ D in atTop, ∀ᶠ m : ℕ in atTop, ∃ W : Lab b ⟨l,h,m⟩,
          W.Scaled C U c β D ∧ P ⟨_,W⟩ := by
  obtain ⟨M,hM,u,hu,h⟩ := course_iff.mp h
  obtain ⟨U,hU⟩ := window ((show ∀ᶠ g in 𝓝 (1:B.G), g ∈ u from hu).and
    (hM.eventually_all.mpr fun p _ => p.still_signet))
  obtain ⟨low,hrig⟩ := Rig.available b
  obtain ⟨F,hF,hv⟩ := Stock.vault low hM
  refine ⟨U,fun l h' hl c β hc hβ => ?_⟩
  let g := β/4
  have hg : 0 < g := div_pos hβ.1 (by norm_num)
  let A := ((l:ℝ) + h') * (Nat.card b.I : ℝ)^2
  have hpc : 0 < 2*π*c := by positivity
  filter_upwards [eventually_ge_atTop (2*(2*π*c)), eventually_ge_atTop (1:ℝ)]
    with D hd hd1
  have tk : Tendsto (fun m => ((Tile.mk l h' m).k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Tile.tendsto_k tendsto_id)
  have tx := (tendsto_rpow_atTop hg).comp tk
  have tl := ((tendsto_rpow_atTop hβ.1).comp tk).const_mul_atTop hpc
  filter_upwards [eventually_ge_atTop (1:ℕ), tx.eventually_ge_atTop (C*D),
    (tx.const_mul_atTop hpc).eventually_ge_atTop 3, tl.eventually (ferries hM),
    tk.eventually (grown A (2*C*F) (by positivity)
      (by have := zero_le_one.trans hC; have := zero_le_one.trans hF; positivity) hg)]
    with m hm hxD hx3 hferries hgr
  let T := Tile.mk l h' m
  obtain ⟨R,hr,hs⟩ := hrig T (by
    rw [Tile.B,band_width]
    exact Nat.mul_pos (Nat.add_pos_left hl _) hm)
  let x := (T.k:ℝ)^g
  let L := 2*π*c*(T.k:ℝ)^β
  have hx : 1 ≤ x := one_le_rpow T.k_one hg.le
  have xp : 0 < x := zero_lt_one.trans_le hx
  have x4 : x^4 = (T.k:ℝ)^β := by unfold x; rw [← rpow_mul_natCast T.k_pos'.le]; congr 1; dsimp [g]; ring
  have kb : (T.k:ℝ)^β ≤ (T.k:ℝ) := rpow_le_self_of_one_le T.k_one hβ.2
  have hL : 3*x^3 ≤ L := by
    unfold L
    rw [← x4,pow_succ' x 3,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx3 (by positivity)
  have hlD : 2*L ≤ D*T.k := by
    unfold L
    rw [← mul_assoc]
    exact mul_le_mul hd kb (rpow_nonneg T.k_pos'.le _) (zero_le_one.trans hd1)
  have xl : x ≤ L :=
    ((le_self_pow₀ hx (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 3))).trans hL
  have cc : 1 ≤ 2*C := by linarith only [hC]
  have hf : 2*C * (F * (R.S.weight + log (T.k+2)^2)) ≤ x := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right hs 1) _)
      (mul_nonneg (zero_le_one.trans cc) (zero_le_one.trans hF))).trans hgr
  have hf' : F * (R.S.weight + log (T.k+2)^2) ≤ L := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le cc)
    exact (hf.trans xl).trans (le_mul_of_one_le_left (xp.le.trans xl) cc)
  obtain ⟨K,α,β',hK,ha,ha',hb,hv⟩ := hv T.k R.S hr L hf' _ R.S.knobs_finite
  let W : Lab b T := ⟨R, U, K, α, β', L, D, T.R/x^2, ha, hb, xp.trans_le xl, hd1,
    div_pos T.R_pos (by positivity)⟩
  have cater p (hp : p ∈ M) : W.Serves p :=
    ⟨fun _ hg => (hU hg).2 p hp, hv p hp⟩
  have prepared : W.Prepared M :=
    fun p hp q hq _ hj => ⟨cater p hp, cater q hq, hferries p hp q hq _ hj _ hlD T.k⟩
  have x2 : x^2 ≤ (T.k:ℝ) :=
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 4)).trans (x4.trans_le kb)
  have n j := nominal W j hx x2 hC rfl
    ((mul_le_mul_of_nonneg_left ha' (zero_le_one.trans cc)).trans hf)
    hxD hL
  exact ⟨W, ⟨rfl,mul_assoc (2*π) c _,rfl,hK, fun j => (n j).1, fun j => (n j).2⟩,
    h _ W prepared (fun _ hg => (hU hg).1)⟩

end Lab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
