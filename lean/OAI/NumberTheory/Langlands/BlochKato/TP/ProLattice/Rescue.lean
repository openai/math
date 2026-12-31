module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rail
public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Duet

/-! # Quantitative reverse estimate for duets -/

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ProLattice

variable {E : Point}
variable {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]

variable (A : ProLattice E X) (B : ProLattice E Y) (T : TanShift E)


open scoped NNReal

private def jam (N : ℕ) : ℝ := (N:ℝ)^2 * 2^N

private lemma zoom_cost {W r s : ℝ} (hw : 0 ≤ W)
    (rank : (A.cloud T).rank ≤ .ofReal W) (hr : 0 ≤ r) (hs : 0 < s) :
    T.target.h (A.disk T r) (A.disk T s) ≤ .ofReal (r/s * W) := by
  let a : ℝ≥0 := @HDiv.hDiv ℝ≥0 ℝ≥0 ℝ≥0 _ ⟨r,hr⟩ ⟨s,hs.le⟩
  have eq : T.target.h (A.disk T r) (A.disk T s) = (A.cloud T).H a :=
    (A.cloud T).h_eq (a := ⟨s,hs.le⟩) hs ⟨r,hr⟩
  rw [eq,mul_comm,ENNReal.ofReal_mul hw]
  refine ((A.cloud T).H_upper _).trans (mul_le_mul' rank (ENNReal.ofReal_le_ofReal ?_))
  rw [NNReal.coe_add,NNReal.coe_one]
  have ea : (a : ℝ) = r/s := NNReal.coe_div _ _
  rw [← ea]
  simpa only [add_sub_cancel_left] using
    Real.log_le_sub_one_of_pos (show 0 < 1 + (a : ℝ) by positivity)


private lemma grid_cover {N : ℕ} {W : ℝ}
    (hn : A.C ≤ N) (hw : A.v ≤ W) (rank : (A.cloud T).rank ≤ .ofReal W)
    (s : ℝ≥0) (hs : 0 < s) :
    T.target.h univ {x | ∃ z ∈ (A.couple T).ball s, x-z ∈ A.grid T}
      ≤ .ofReal (2*(1 + jam N/s) * W) := by
  have wp := A.v_nn.trans hw
  have jp : 0 ≤ jam N := by unfold jam; positivity
  let p := ENNReal.ofReal ((1 + jam N/s) * W)
  have single (x : A.Fiber T) :
      T.target.cost {m | ∃ z ∈ A.disk T s, m • x-z ∈ LinearMap.range (A.lat T)} ≤ p := by
    unfold p
    rw [add_mul,one_mul,ENNReal.ofReal_add wp (by positivity)]
    refine T.target.payBind
      ((T.target.h_le.mp (A.lat_cover T le_rfl) x (mem_univ x)).trans
        (ENNReal.ofReal_le_ofReal (by linarith))) ?_
    rintro u ⟨y,hy⟩
    have s0 : 0 < (s : ℝ) := hs
    have mul : A.margin 2 ≤ jam N := by
      unfold margin jam
      gcongr; norm_num
    refine T.target.payMono (T.target.h_le.mp (A.zoom_cost T wp rank jp s0) _
      (A.disk_mono T mul hy)) ?_
    intro v hv
    refine ⟨_,hv,v • y,?_⟩
    rw [mul_smul,smul_sub,sub_sub_cancel,T.target.equivar_linearMap]
  have e : p+p = ENNReal.ofReal (2*(1 + jam N/s) * W) := by
    rw [mul_assoc,two_mul]
    exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm

  rw [← e,T.target.h_le]
  intro x _
  refine T.target.payBoth (single (x false)) (single (x true)) ?_
  rintro u ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
  refine ⟨(fun i => cond i b a),?_,?_⟩
  · rintro (_|_)
    · exact ha
    · exact hb
  · rintro (_|_) _
    · exact ea
    · exact eb

/-! ### Reverse inequality -/

variable (f g : X →ₗ[E.R] Y)

private def tinyRadius (N : ℕ) : ℝ := ((N:ℝ)^6)⁻¹/2

@[no_expose] def price (N : ℕ) (L : ℝ) : ℝ :=
  2*(1 + jam N / (tinyRadius N / L)) + 1


lemma price_nonneg (N : ℕ) {L} (h : 0 ≤ L) : 0 ≤ price N L := by
  unfold price tinyRadius jam
  positivity

/-- Given structural parameters and a chord, recovery costs
at most `price` times any bound for scalar rank, scalar covering volume
and the forward-map cost at a fixed Lip multiplier.
Kernel triviality only on tame vectors. -/
theorem rescue (lf : A.Lip B f) (lg : A.Lip B g) (h : A.Chord f g)
    {N : ℕ} (ha : A.C ≤ N) (hb : B.C ≤ N)
    {L W : ℝ} (hL : 2 ≤ L) (hw : A.v ≤ W)
    (rank : (A.cloud T).rank ≤ .ofReal W)
    (forward : ∀ r : ℝ≥0,
      T.target.h ((A.couple T).ball r) (A.duet B T f g ⁻¹' B.disk T (L*r)) ≤ .ofReal W) :
    (∀ r, T.target.h ((B.cloud T).ball r)
      (A.duet B T f g '' (A.couple T).ball r) ≤ .ofReal (price N L * W)) ∧
    ∀ x, (∀ i, x i ∈ (A.cloud T).tame) → A.duet B T f g x = 0 → x = 0 := by
  have wp := A.v_nn.trans hw
  have jp : 0 ≤ jam N := by unfold jam; positivity
  have cp := B.C_one
  have np : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hb)
  have ap : 0 < tinyRadius N := by unfold tinyRadius; positivity
  let a : ℝ≥0 := ⟨_,ap.le⟩
  let s : ℝ≥0 := ⟨tinyRadius N / L,by positivity⟩

  have hs0 : 0 < tinyRadius N / L := by positivity
  have hs : 0 < s := hs0
  have e : L*s = (a : ℝ) := mul_div_cancel₀ _ (by positivity)
  have hsa : s+s ≤ a := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,← e,← two_mul]
    gcongr
  have sep : ∀ y ∈ (B.cloud T).ball (a+a),
      y ∈ LinearMap.range (B.lat T) → y = 0 := by
    rintro y hy ⟨y,rfl⟩
    rw [show y = 0 from B.lat_small T (B.disk_mono T ?_ hy),map_zero]
    change (a : ℝ)+a ≤ _
    change tinyRadius N + tinyRadius N ≤ _
    rw [tinyRadius,add_halves,step]
    gcongr
  specialize forward s
  rw [e] at forward
  obtain ⟨p,q⟩ := Rail.run (A.couple T) (B.cloud T) (A.duet B T f g) _ _ hs hsa
    (A.duet_maps B T _ _ lf lg)
    (A.duet_onto B T _ _ lf lg h)
    (A.duet_inj B T _ _ lf lg h)
    sep (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)
    (A.grid_cover T ha hw rank s hs) forward
  refine ⟨fun r => ?_,fun x hx => q x ?_⟩
  · rw [price,add_mul,one_mul,ENNReal.ofReal_add (by positivity) wp]
    exact p _
  · apply ACloud.pi_tame_finite _ Finset.univ _ (fun i _ => hx i)
    simp


lemma duet_forward (lf : A.Lip B f) (lg : A.Lip B g)
    {K c L : ℝ} (hK : 0 < K)
    (big : 2*((B.C:ℝ)^2 * K * (A.C:ℝ)^4) ≤ L)
    (p : A.Bound B f K c) (q : A.Bound B g K c) (r : ℝ≥0) :
    T.target.h ((A.couple T).ball r) (A.duet B T f g ⁻¹' B.disk T (L*r)) ≤ .ofReal (2*c) := by
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [two_mul,T.target.h_le]
  intro x hx
  refine T.target.payBoth (T.target.h_le.mp (p.disk T hK lf le_rfl (NNReal.coe_nonneg r)) _ (hx false))
    (T.target.h_le.mp (q.disk T hK lg le_rfl (NNReal.coe_nonneg r)) _ (hx true)) ?_
  intro _ a b
  refine B.disk_mono T (mul_le_mul_of_nonneg_right big (NNReal.coe_nonneg r)) ?_
  rw [mul_assoc,two_mul]
  exact B.disk_add T a b

end ProLattice
end OAI.NumberTheory.Langlands.BlochKato.TP
