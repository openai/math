module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box.Budget
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Negative

/-!
# Room to the negative sum twist; boundary comparison
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
open ED ED.Torsion

/-- Cauchy--Schwarz as a PSD budget inequality. -/
private theorem psd {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x+y+z ≤ 1) :
    Width.Nonneg (Width.diag ![x⁻¹,y⁻¹,z⁻¹] - Width.sq (1 : I → P)) := by
  have h1 : (x : P) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (y : P) ≠ 0 := by exact_mod_cast hy.ne'
  have h3 : (z : P) ≠ 0 := by exact_mod_cast hz.ne'
  have : Width.diag ![x⁻¹,y⁻¹,z⁻¹] - Width.sq (1 : I → P) =
      x • Width.sq ![1 - (x : P)⁻¹,1,1] +
      y • Width.sq ![1,1 - (y : P)⁻¹,1] +
      z • Width.sq ![1,1,1 - (z : P)⁻¹] +
      (1 - (x+y+z)) • Width.sq 1 := by
    refine Width.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Width.diag_val,Rat.smul_def]
    all_goals field_simp; ring
  rw [this]
  exact ((((Width.nonneg_sq _).smul hx.le).add ((Width.nonneg_sq _).smul hy.le)).add
    ((Width.nonneg_sq _).smul hz.le)).add ((Width.nonneg_sq _).smul (sub_nonneg.mpr h))

private theorem room {u a b w : ℝ} (ha : a < b) (hw : 0 ≤ w) (hu : 0 ≤ u)
    {x : ℚ} (h : u * (w / (b - a)) < x) :
    0 < x ∧ a < b + (-u * (x : ℝ)⁻¹) * w := by
  have hba := sub_pos.mpr ha
  have hx : (0 : ℝ) < x := (mul_nonneg hu (div_nonneg hw hba.le)).trans_lt h
  rw [← mul_div_assoc] at h
  refine ⟨by exact_mod_cast hx, ?_⟩
  rw [show (-u * (x : ℝ)⁻¹) * w = -(u*w/x) by ring, ← sub_eq_add_neg,
    lt_sub_comm, div_lt_iff₀ hx, mul_comm (b-a)]
  exact (div_lt_iff₀ hba).mp h

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ]
  {b : Box E R Γ} {S : Slot E R Γ} {C : I → Γ} [Lattice Γ]
  [Division] [TorsionData]

theorem Valid.room (h : b.Valid) (l : Bill) (a : b.Admits S C l.total) :
    b.good S C (-charge l) := by
  obtain ⟨⟨ax,ay,az⟩,a⟩ := a
  let u := (l.total : ℚ)
  have hu : (0 : ℝ) ≤ l.total := by positivity
  let r := l.total * (b.height 0 / (b.x C - S.thresholdX))
  let s := l.total * (b.height 1 / (b.y C - S.thresholdY))
  let t := l.total * (b.height 2 / (b.z C - 0))
  have : r + s + t < 1 := by simpa [r,s,t,mul_add] using a
  obtain ⟨i,hir,hi⟩ := exists_rat_btwn (show r < 1-s-t by linarith only [this])
  obtain ⟨j,hjs,hj⟩ := exists_rat_btwn (show s < 1-i-t by linarith only [hi])
  obtain ⟨k,hkt,hk⟩ := exists_rat_btwn (show t < 1-i-j by linarith only [hj])
  obtain ⟨ii,dx⟩ := Box.room ax (h.height_nn 0) hu hir
  obtain ⟨jj,dy⟩ := Box.room ay (h.height_nn 1) hu hjs
  obtain ⟨kk,dz⟩ := Box.room az (h.height_nn 2) hu hkt
  have ijk : i+j+k ≤ 1 := by
    exact_mod_cast (show (i : ℝ)+j+k ≤ 1 by linarith only [hk])
  refine ⟨(-u) • ![i⁻¹,j⁻¹,k⁻¹], ?_, ?_⟩
  · rw [Wide,x,y,z,h.width_toll,h.width_toll,h.width_toll]
    simpa [u,x,y,z] using And.intro dx (And.intro dy dz)
  · change Width.Nonneg (-(u • Width.sq 1) - _)
    rw [Width.diag_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← smul_sub]
    exact (psd ii jj kk ijk).smul (by unfold u; positivity)

section

omit [Division] [TorsionData] [Lattice Γ]

def ratio (b : Box E R Γ) (C) (l : ℝ) :=
  l * (b.height 0 / b.x C + b.height 1 / b.y C + b.height 2 / b.z C)

theorem admits_rect (l : ℝ) :
    b.Admits rect C l ↔ b.Wide rect C ∧ b.ratio C l < 1 := by
  simp [Admits,ratio,rect]

theorem wide_rect :
    b.Wide rect C ↔ 0 < b.x C ∧ 0 < b.y C ∧ 0 < b.z C :=
  .rfl

lemma Wide.x0 (hc : b.Wide rect C) : 0 < b.x C := hc.1
lemma Wide.y0 (hc : b.Wide rect C) : 0 < b.y C := hc.2.1
lemma Wide.z0 (hc : b.Wide rect C) : 0 < b.z C := hc.2.2

theorem Wide.vol (hc : b.Wide rect C) :
    b.volume C = b.rate * b.x C * b.y C * b.z C := by
  rw [volume,max_eq_left hc.x0.le,max_eq_left hc.y0.le,max_eq_left hc.z0.le]

theorem volume_zero (hc : ¬ b.Wide rect C) :
    b.volume C = 0 := by
  contrapose! hc
  simp only [volume,mul_ne_zero_iff] at hc
  have : ∀ a : ℝ, max a 0 ≠ 0 → 0 < a :=
    fun _ h => lt_of_not_ge fun ha => h (max_eq_right ha)
  exact ⟨this _ hc.1.1.2,this _ hc.1.2,this _ hc.2⟩

theorem wallVolume_eq (l) :
    b.wallVolume C l = b.volume C * max (1 - b.ratio C l) 0 := rfl

theorem Admits.wallVolume {l} (hc : b.Admits rect C l) :
    b.wallVolume C l = b.volume C * (1 - b.ratio C l) := by
  rw [wallVolume_eq,max_eq_left (sub_nonneg.mpr (((admits_rect l).mp hc).2).le)]

end

variable [IsOrderedAddMonoid Γ] [PosSMulMono ℝ Γ]

private theorem enlarge (h : b.Valid) (l) {r : ℝ} (hr : 1 ≤ r) (hc : b.Wide rect C) :
    ∃ A ≥ C, b.Wide rect A ∧
      b.ratio A l = b.ratio C l / r ∧ b.volume A = r^3 * b.volume C := by
  have r0 := zero_lt_one.trans_le hr
  let A i := C i + ((r - 1) * b.width (C i)) • b.H
  have w (i) : b.width (A i) = b.width (C i) * r := by
    simp [A,h.H_width]
    ring
  have wx : b.x A = b.x C * r := w 0
  have wy : b.y A = b.y C * r := w 1
  have wz : b.z A = b.z C * r := w 2
  have ha : b.Wide rect A := by
    rw [wide_rect, wx, wy, wz]
    exact ⟨mul_pos hc.x0 r0, mul_pos hc.y0 r0, mul_pos hc.z0 r0⟩
  refine ⟨A, fun i => le_add_of_nonneg_right
    (smul_nonneg (mul_nonneg (sub_nonneg.mpr hr) ?_) h.H_nn), ha, ?_, ?_⟩
  · fin_cases i
    exact hc.x0.le
    exact hc.y0.le
    exact hc.z0.le
  · rw [ratio,ratio,wx,wy,wz]
    ring
  · rw [ha.vol,hc.vol,wx,wy,wz]; ring

open Filter
open scoped Topology

theorem Valid.boundary (h : b.Valid) (l : ℝ) (f : (I → Γ) → ENNReal)
    (mono : Monotone f) (bound : ∀ C, f C ≤ ENNReal.ofReal (b.volume C))
    (calcVol : ∀ C, b.Admits rect C l → Has (b.wallVolume C l) (f C)) :
    Has (b.wallVolume C l) (f C) := by
  by_cases hc : b.Wide rect C
  swap
  · have v := volume_zero hc
    have f0 := bound C
    rw [v, ENNReal.ofReal_zero] at f0
    simp [wallVolume_eq,v,Has, nonpos_iff_eq_zero.mp f0]
  by_cases g : b.ratio C l < 1
  · exact calcVol C ((admits_rect _).mpr ⟨hc, g⟩)
  replace g := not_lt.mp g
  rw [wallVolume_eq,max_eq_right (sub_nonpos.mpr g),mul_zero]
  refine ⟨le_rfl, le_antisymm ?_ (by simp)⟩
  let t := b.ratio C l
  have t0 : 0 < t := zero_lt_one.trans_le g
  let V (r : ℝ) := r^3 * b.volume C * (1 - t/r)
  have e : V t = 0 := by simp [V,t0.ne']
  have lim : Tendsto V (𝓝[>] t) (𝓝 0) := by
    rw [← e]
    have : ContinuousAt V t := by
      unfold V
      fun_prop (disch := exact t0.ne')
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (ENNReal.tendsto_ofReal lim) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change t < r at hr
  obtain ⟨A, ca, wa, ratio', vol⟩ := enlarge h l (g.trans hr.le) hc
  have ad : b.Admits rect A l :=
    (admits_rect _).mpr ⟨wa, ratio'.trans_lt ((div_lt_one (t0.trans hr)).mpr hr)⟩
  refine (mono ca).trans ?_
  rw [(calcVol A ad).2, ad.wallVolume, vol, ratio']

end OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Box
