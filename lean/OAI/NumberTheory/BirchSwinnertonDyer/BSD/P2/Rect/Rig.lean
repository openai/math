module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Comparison


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect

structure RigCore (τ : ℝ) where
  m : ℝ
  M : ℝ
  b : ℝ
  h : ℝ
  q : Seam

  pos : 0 < τ
  small : τ ≤ 1/100
  mpos : 0 < m
  mM : m ≤ M
  one : M ≤ 1
  bpos : 0 < b
  bh : b < h
  nn : 0 ≤ q
  nul : q ∈ nulls Seam
  near : q.mu ≤ (1+5*τ)*m
  cost : M * q.transpose.mu ≤ τ*m
  fst : q.mu ≤ M
  snd : q.transpose.mu ≤ M

structure Rig (τ : ℝ) extends RigCore τ where
  X : ℕ → Tick
  Z : ℕ → Tick
  wid (i) : (Z i).pole.width = m
  le (i) : (X i).pole ≤ (Z i).pole
  cov (i) : q.Covers (X i).pole (Z i).pole
  rev (i) : q.Covers (Z i).pole (X i).pole
  equal (i j) : (X i).pole.width = (X j).pole.width
  off : Pairwise fun i j => (X i).pole ⊓ (X j).pole = 0

namespace Rig
variable {τ : ℝ}

lemma Mpos (r : Rig τ) : 0 < r.M := r.mpos.trans_le r.mM

lemma hpos (r : Rig τ) : 0 < r.h := r.bpos.trans r.bh

/-- Band for moving a tick between axes. -/
structure Band (r : Rig τ) (c : TimeCell) where
  n : ℕ
  src : Fin n → TimeCell
  dst : Fin n → TimeCell
  left (k) : (src k).set ⊆ c.set
  right (k) : (dst k).set ⊆ c.set
  fits (k) : r.b * (src k).mass = r.m
  hits : ∑ k, (dst k).mass = (1-τ)*c.mass
  apart : Pairwise fun k l => Disjoint (dst k).set (dst l).set
  covers (k) {u v : ℝ} : 0 ≤ u → 0 ≤ v → u+v ≤ r.h →
    r.q.Covers (u • (src k).pole) (v • (dst k).pole)

inductive Mobile (r : Rig τ) : Pole → Prop
  | zero : Mobile r 0
  | add {A B} : Mobile r A → Mobile r B → Mobile r (A+B)
  | tick (x : Tick) (g : Band r x.cell) :
      (r.h * x.cell.mass)^2 ≤ τ*r.m*(x.depth*x.cell.mass) → Mobile r x.pole

theorem Mobile.nonneg {r : Rig τ} {A} (ha : r.Mobile A) : 0 ≤ A := by
  induction ha with
  | zero => exact le_rfl
  | add _ _ ih jh => exact add_nonneg ih jh
  | tick x => exact x.nonneg

theorem mobile_run {r : Rig τ} {s : TickRun} (h : ∀ i, r.Mobile (s.tick i).pole) :
    r.Mobile s.pole :=
  Finset.sum_induction _ r.Mobile (fun _ _ => Mobile.add) .zero (fun i _ => h i)

private def cell {F : Level} (g : F.G) (t : ℝ) {s : ℝ} (hs : 0 < s) : TimeCell :=
  ⟨F,g,t-s/2,t+s/2,by linarith⟩

@[simp] private lemma cell_dur {F : Level} (g : F.G) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    (cell g t hs).dur = s := by
  simp only [TimeCell.dur, cell]
  ring

private def Fits (q : Seam) (F : Level) (w h : ℝ) : Prop :=
  ∀ (g : F.G) (t : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r), s+r ≤ w →
    ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u+v ≤ h →
      q.Covers (u • (cell g t hs).pole) (v • (cell g t hr).pole)

private lemma thick_eval {c : TimeCell} {d : ℝ} {x : TimeAxis}
    (h : 0 < (d • c.pole).thick x) :
    x ∈ c.set ∧ (d • c.pole).thick x = d * x.R := by
  rw [Pole.thick_smul,Pole.thick,TimeCell.pole_inr] at h ⊢
  split at h
  · next hx => simp [hx]
  · simp at h

private lemma fits {F : Level} {w h : ℝ} {q : Seam}
    (hq : ∀ z : TimeAxis, |z.t| ≤ w / 2 → F.res z.g = 1 → 1 ≤ q z ∧ z.R⁻¹ ≤ q z) :
    Fits (h • q) F w h := by
  intro g t s r hs hr hl u v hu hv hd
  refine ⟨(TimeCell.isAnchor _).smul _, (TimeCell.isAnchor _).smul _, ?_⟩
  intro x y hx hy
  obtain ⟨mx,ex⟩ := thick_eval hx
  obtain ⟨my,ey⟩ := thick_eval hy
  simp only [TimeCell.mem_set,cell,Set.mem_Ico] at mx my
  obtain ⟨h1,h2⟩ := hq (x/y)
    (by rw [TimeType.div_t,abs_le]; constructor <;> linarith [mx.1,my.1])
    (by rw [TimeType.div_g,map_div,mx.2,my.2,div_self'])
  rw [TimeType.div_R,inv_div,div_le_iff₀ x.R_pos,mul_comm] at h2
  have h1' := mul_le_mul_of_nonneg_left h1 x.R_pos.le
  rw [mul_one] at h1'
  rw [ex,ey,Seam.toProfile_smul,Profile.thick_smul,Profile.thick]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (x.R_pos.le.trans h1'))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1' hu) (mul_le_mul_of_nonneg_left h2 hv)

@[simp] private lemma cell_mass {F : Level} (g : F.G) (t : ℝ) {s : ℝ} (hs : 0 < s) :
    (cell g t hs).mass = s / F.degree := by rw [TimeCell.mass,cell_dur]; rfl

private lemma cells_off {F : Level} (g : F.G) {s : ℝ} (hs : 0 < s) {I : Type} [LinearOrder I]
    {t : I → ℝ} (ht : ∀ k l, k < l → t k + s ≤ t l) :
    Pairwise fun k l => Disjoint (cell g (t k) hs).set (cell g (t l) hs).set := by
  intro k l h
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [TimeCell.mem_set,cell,Set.mem_Ico] at hx hy
  rcases lt_or_gt_of_ne h with h | h
  · linarith [ht _ _ h,hx.1,hy.1]
  · linarith [ht _ _ h,hx.1,hy.1]

private lemma band {r : Rig τ} {c : TimeCell} {w : ℝ} (hw : 0 < w) (hc : w ≤ τ*c.dur)
    (hq : Fits r.q c.F w r.h)
    (hm : r.b * ((1-τ)*w / c.F.degree) = r.m) :
    Nonempty (Band r c) := by
  have hτ := r.pos
  have h1 : 0 < 1-τ := by linarith [r.small]
  have hd := c.dur_pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-τ)*c.dur / (τ*w))
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ (by positivity), mul_comm (n : ℝ)] at hn
  let s := (1-τ)*c.dur / n
  have hs : 0 < s := by unfold s; positivity
  have hsn : (n:ℝ)*s = (1-τ)*c.dur := mul_div_cancel₀ _ hn0.ne'
  have hsw : s ≤ τ*w := (div_le_iff₀ hn0).mpr hn.le
  have hp : 0 < (1-τ)*w := mul_pos h1 hw
  let t (k : Fin n) := c.a + τ*c.dur/2 + k*s + s/2
  have sub (k : Fin n) {d : ℝ} (hd : 0 < d) (hdw : d ≤ w) :
      (cell c.g (t k) hd).set ⊆ c.set := by
    intro x hx
    simp only [TimeCell.mem_set, cell, t, Set.mem_Ico] at hx ⊢
    refine ⟨⟨?_,?_⟩,hx.2⟩
    · linarith [hx.1,mul_nonneg (Nat.cast_nonneg k.val) hs.le]
    · have h : (k.val : ℝ)+1 ≤ n := by exact_mod_cast k.isLt
      linarith [hx.1,mul_le_mul_of_nonneg_right h hs.le, show c.dur = c.b-c.a from rfl]
  refine ⟨⟨n, fun k => cell c.g (t k) hp, fun k => cell c.g (t k) hs,
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun k => sub k hp (by linarith)
  · exact fun k => sub k hs (by linarith)
  · simp [hm]
  · simp only [cell_mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_div_assoc,hsn,TimeCell.mass]
    ring
  · refine cells_off _ _ (fun k l h => ?_)
    have hl : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val < l.val from h)
    unfold t
    linarith [mul_le_mul_of_nonneg_right hl hs.le]
  · intro k u v
    exact hq c.g _ hp hs (by linarith)

structure Fresh (r : Rig τ) (T : ℝ) (K : Level) (δ : ℝ) : Prop where
  after (i) : (r.Z i).pole.After T
  level (i) : K ≤ (r.Z i).cell.F
  thin (i) : (r.Z i).Thin δ

private lemma probes (T : ℝ) {K F : Level} (hK : K ≤ F) {δ w : ℝ}
    (hw : 0 < w) (hwδ : w ≤ δ)
    (r : RigCore τ) (hq : Fits r.q F w r.h)
    (hhδ : r.h ≤ δ)
    (hb : r.h ≤ 2 * r.b)
    (hm : r.b * ((1-τ)*w / F.degree) = r.m) :
    ∃ r' : Rig τ, r'.toRigCore = r ∧ r'.Fresh T K δ := by
  have hu := sub_pos.mpr r.bh
  have hv := r.bpos
  have hx := mul_pos r.pos hw
  have hz : 0 < (1-τ)*w := mul_pos (by linarith [r.small]) hw
  let g : F.G := 1
  let t (i : ℕ) := T + w + i * w
  let X (i : ℕ) : Tick := ⟨cell g (t i) hx, _, hu⟩
  let Z (i : ℕ) : Tick := ⟨cell g (t i) hz, _, hv⟩
  refine ⟨⟨r,X,Z,?_,?_,?_,?_,?_,?_⟩, rfl, ?_⟩
  · simp [Z,Tick.width,hm]
  · intro i
    simp only [Tick.pole_le_pole,X,Z]
    refine ⟨?_,by linarith⟩
    intro a ha
    simp only [TimeCell.mem_set,cell,Set.mem_Ico] at ha ⊢
    have := mul_le_mul_of_nonneg_right r.small hw.le
    exact ⟨⟨by linarith [ha.1],by linarith [ha.1]⟩,ha.2⟩
  · exact fun i => hq g (t i) hx hz (by linarith) hu.le hv.le (by linarith)
  · exact fun i => hq g (t i) hz hx (by linarith) hv.le hu.le (by linarith)
  · simp [X,Tick.width]
  · simp only [Tick.pole_inf,X]
    apply cells_off
    intro k l h
    have h' : (k:ℝ)+1 ≤ l := by exact_mod_cast h
    unfold t
    linarith [mul_le_mul_of_nonneg_right h' hw.le]
  · refine ⟨fun i => ⟨(Z i).isAnchor,?_⟩,fun _ => hK, fun i => ?_⟩
    · intro a ha
      change (Z i).pole _ ≠ 0 at ha
      have hm := Tick.pole_inr_pos.mp (((Z i).nonneg _).lt_of_ne ha.symm)
      simp only [Z,TimeCell.mem_set,cell,t,Set.mem_Ico] at hm
      linarith [mul_nonneg (Nat.cast_nonneg i) hw.le,hm.1]
    · change (Z i).Thin δ
      simp only [Tick.Thin,Z,cell_dur]
      constructor <;> linarith

open Filter Topology

private lemma tiny (x : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h in 𝓝 (0:ℝ), h*x ≤ b :=
  (continuous_id' |>.mul continuous_const).continuousAt.eventually
    (Iic_mem_nhds (by simpa))

variable {I : Type*} [Finite I]

private lemma constants (hτ : 0 < τ) (ht : τ ≤ 1/100)
    {F : Level} {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (x : I → Tick)
    {q : Seam} (hq : 0 ≤ q) (hn : q ∈ nulls Seam) (hf : q.mu ≤ (1+τ)*w/F.degree) :
    ∃ r : RigCore τ, r.q = r.h • q ∧ r.h ≤ δ ∧ r.h ≤ 2*r.b ∧
      r.b * ((1-τ)*w / F.degree) = r.m ∧
      ∀ i, (r.h * (x i).cell.mass)^2 ≤ τ*r.m*((x i).depth*(x i).cell.mass) := by
  let d := w / F.degree
  let m := (1-τ)^2*d
  let k := max m (max q.mu q.transpose.mu)
  have h1 : 0 < 1-τ := by linarith
  have hd : 0 < d := div_pos hw (by exact_mod_cast F.degree_pos)
  have hm : 0 < m := by unfold m; positivity
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, h*((x i).cell.mass)^2 ≤
      τ*m*((x i).depth*(x i).cell.mass) :=
    eventually_all.mpr fun i =>
      tiny _ (mul_pos (mul_pos hτ hm) (mul_pos (x i).pos (x i).cell.mass_pos))
  obtain ⟨h,hh,h1',hc,hhδ,hx⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((tiny k one_pos).and
      ((tiny (k*q.transpose.mu) (mul_pos hτ hm)).and
        ((show ∀ᶠ h in 𝓝 (0:ℝ), h ≤ δ from Iic_mem_nhds hδ).and he)))).exists
  have ff : (h • q).mu = h*q.mu := Profile.mu_smul ..
  have ss : (h • q).transpose.mu = h*q.transpose.mu := by
    rw [Seam.toProfile_transpose,Seam.toProfile_smul,Profile.transpose_smul,Profile.mu_smul]
    rfl
  let r : RigCore τ :=
    { m := h*m
      M := h*k
      b := h*(1-τ)
      h := h
      q := h • q
      pos := hτ
      small := ht
      mpos := mul_pos hh hm
      mM := mul_le_mul_of_nonneg_left (le_max_left ..) hh.le
      one := h1'
      bpos := mul_pos hh h1
      bh := by linarith [mul_pos hh hτ]
      nn := smul_nonneg hh.le hq
      nul := Seam.smul_mem_nulls _ hn
      near := by
        rw [ff,mul_left_comm]
        refine mul_le_mul_of_nonneg_left (hf.trans ?_) hh.le
        rw [mul_div_assoc]
        unfold m
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hd.le
        linarith [mul_le_mul_of_nonneg_left ht hτ.le,pow_pos hτ 3]
      cost := by rw [ss]; linarith only [mul_le_mul_of_nonneg_left hc hh.le]
      fst := by
        rw [ff]; exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left ..)) hh.le
      snd := by
        rw [ss]; exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right ..)) hh.le }
  refine ⟨r,rfl,hhδ,?_,?_,?_⟩
  · change h ≤ 2 * (h*(1-τ))
    linarith [mul_le_mul_of_nonneg_left ht hh.le]
  · simp only [r,m,d]
    ring
  · simp only [r]
    intro i
    linarith only [mul_le_mul_of_nonneg_left (hx i) hh.le]

private lemma ticks (hτ : 0 < τ) (ht : τ ≤ 1/100)
    (T : ℝ) {K F : Level} (hK : K ≤ F) {δ : ℝ} (hδ : 0 < δ)
    (x : I → Tick) (hx : ∀ i, (x i).cell.F = F) :
    ∃ r : Rig τ, r.Fresh T K δ ∧ ∀ i, r.Mobile (x i).pole := by
  have e : ∀ᶠ w in 𝓝 (0:ℝ), ∀ i, w ≤ τ*(x i).cell.dur :=
    eventually_all.mpr fun i => Iic_mem_nhds (mul_pos hτ (x i).cell.dur_pos)
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp e
  obtain ⟨w,hw,hw',q,hq,hn,-,hf,hb⟩ := Seam.exists_comparison_small F hτ (lt_min hδ hη)
  obtain ⟨hwδ,hwη⟩ := lt_min_iff.mp hw'
  obtain ⟨core,eq,hh,hb',hm,hc⟩ := constants hτ ht hw hδ x hq hn hf
  have fits_core : Fits core.q F w core.h := eq.symm ▸ fits hb
  obtain ⟨r, rfl, hr⟩ := probes T hK hw hwδ.le core fits_core hh hb' hm
  refine ⟨r,hr,fun i => ?_⟩
  have h : dist w 0 < η := by simpa [Real.dist_eq,abs_of_pos hw]
  obtain ⟨g⟩ := band (r := r) hw (he h i)
    ((hx i).symm ▸ fits_core) ((hx i).symm ▸ hm)
  exact .tick _ g (hc i)

theorem make (hτ : 0 < τ) (ht : τ ≤ 1/100)
    (T : ℝ) (K : Level) {δ : ℝ} (hδ : 0 < δ)
    (P : I → Pole) (hn : ∀ i, 0 ≤ P i) (ha : ∀ i, (P i).IsAnchor) :
    ∃ r : Rig τ, r.Fresh T K δ ∧ ∀ i, r.Mobile (P i) := by
  choose L hL using fun i => (P i).exists_atLevel
  obtain ⟨G,hG⟩ := Finite.exists_le L
  let F := G ⊔ K
  have hf (i) : (P i).AtLevel F := (hL i).mono ((hG i).trans le_sup_left)
  choose s eq hs using fun i => (ha i).level_run (hn i) (hf i) hδ
  obtain ⟨r,hr,h⟩ := ticks hτ ht T (show K ≤ F from le_sup_right) hδ
    (fun z : Σ i, Fin (s i).n => (s z.1).tick z.2) (fun z => (hs z.1 z.2).1)
  refine ⟨r,hr,fun i => ?_⟩
  rw [← eq]
  exact mobile_run (fun j => h ⟨i,j⟩)

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect
