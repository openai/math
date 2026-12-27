module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof.ThinApprox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof.ThinRuns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof

open Set Real Filter Topology

variable {p q r s : Profile} {F : Level} {δ : ℝ}


def rangeT (C : ℝ) := {z : TimeAxis | |z.t| ≤ C}

lemma range_compact (C) : IsCompact (rangeT C) := by
  simp only [rangeT,abs_le]
  exact
    (TimeType.isCompact_preimage_t (G := GQ) (isCompact_Icc (a := -C) (b := C)))

/-- After reset, this thickness in centre units is invariant. -/
lemma reset (p : Profile) (a b c : TimeAxis) :
    p.thick (a/c) (b/c) = p.thick a b / c.R := by
  rw [Profile.thick,Profile.thick,TimeType.div_R, div_div_div_cancel_right,
    div_mul_eq_mul_div]

lemma reset_one (p : Profile) (a b : TimeAxis) :
    p.thick 1 (b/a) = p.thick a b / a.R := by
  simpa only [div_self'] using reset p a b a

def Narrow (p : Profile) (C : ℝ) : Prop :=
  ∀ u, 0 < p.thick 1 u → u ∈ rangeT C

lemma narrow (h : p.Compact) : ∃ C, Narrow p C := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun u hu => ?_⟩
  change |u.t| ≤ C
  simpa using hC (1/u) ((Profile.thick_pos ..).mp hu).ne'

section side
variable {C : ℝ} {x : Tick}

/-- Required leaf depths from active pairs. -/
def depths (p : Profile) (x : Tick) (c : TimeCell) : Set ℝ :=
  {d | ∃ a ∈ x.cell.set, ∃ b ∈ c.set,
    0 < p.thick 1 (b/a) ∧ d = (p.thick 1 (b/a) + x.depth) / (b/a).R}

lemma bounded_depths (hp : Narrow p C) (x c) : BddAbove (depths p x c) := by
  obtain ⟨M,hM⟩ := p.bounded
  refine ⟨(M+x.depth)/exp (-C),?_⟩
  rintro _ ⟨a,_,b,_,h,rfl⟩
  have h' := hp _ h
  have : p.thick 1 (b/a) ≤ M := by
    rw [Profile.thick,TimeType.one_R,one_mul]
    exact (le_abs_self _).trans (hM _)
  exact div_le_div₀ (add_pos (h.trans_le this) x.pos).le (add_le_add this le_rfl) (exp_pos _)
    (exp_le_exp.mpr (abs_le.mp h').1)


lemma lower_sup (hp : Narrow p C)
    {a b : TimeAxis} {c : TimeCell} (ha : a ∈ x.cell.set) (hb : b ∈ c.set)
    (h : 0 < p.thick 1 (b/a)) :
    p.thick a b + x.pole.thick a ≤ b.R * sSup (depths p x c) := by
  have hi := le_csSup (bounded_depths hp x c) ⟨a,ha,b,hb,h,rfl⟩
  rw [reset_one, TimeType.div_R] at hi
  rw [Tick.thick_eq ha, ← div_le_iff₀' b.R_pos]
  refine le_trans (le_of_eq ?_) hi
  field_simp [a.R_ne_zero, b.R_ne_zero]

lemma upper_sup {c : TimeCell}
    (h : 0 < sSup (depths p x c))
    (u : TimeAxis) (hd : x.depth ≤ δ)
    (hc : ∀ a ∈ x.cell.set, ∀ b ∈ c.set, CloseTime F (δ+δ) (b/a) u)
    {B : ℝ}
    (hB : ∀ w, 0 < p.thick 1 w → CloseTime F (δ+δ) w u →
      exp (δ+δ) * (p.thick 1 w + δ) ≤ B) :
    u.R * sSup (depths p x c) ≤ B := by
  have hne : (depths p x c).Nonempty := by
    by_contra! e
    simp [e] at h
  rw [← le_div_iff₀' u.R_pos]
  apply csSup_le hne
  rintro _ ⟨a,ha,b,hb,hp,rfl⟩
  have hw := hc a ha b hb
  rw [le_div_iff₀' u.R_pos, mul_div_assoc', ← div_mul_eq_mul_div]
  exact (mul_le_mul (by
    rw [TimeType.R,TimeType.R, ← exp_sub]
    exact exp_le_exp.mpr (abs_le.mp hw.symm.time).2)
    (add_le_add le_rfl hd) (add_pos hp x.pos).le (exp_pos _).le).trans (hB _ hp hw)

structure Leaf (p : Profile) (x : Tick) (F : Level) (δ : ℝ) (J : Pole) : Prop where
  nonneg : 0 ≤ J
  side : p.Side x.pole J
  upper (b : TimeAxis) (h : 0 < J.thick b) {B : ℝ}
    (hB : ∀ w, 0 < p.thick 1 w → CloseTime F (δ+δ) w (b/x.cell.center) →
      exp (δ+δ) * (p.thick 1 w + δ) ≤ B) :
    J.thick b / x.cell.center.R ≤ B

lemma leaf (hp : Narrow p C) (hδ : 0 < δ) (hF : F ≤ x.cell.F) (hx : x.Thin δ) :
    ∃ J, Leaf p x F δ J := by
  let s := Ico (x.cell.a-C) (x.cell.b+C)
  obtain ⟨J,hj,_,h₀,h₁⟩ := band (x.cell.a-C) (x.cell.b+C) F hδ
    (fun c => sSup (depths p x c))
  refine ⟨J, ?_, ⟨x.isAnchor,hj,?_⟩, ?_⟩
  · rintro (w|b)
    · exact (hj w).ge
    by_cases hs : b.t ∈ s
    · obtain ⟨c,_,_,_,he⟩ := h₁ _ hs
      rw [Pole.zero_apply, he]
      apply Real.sSup_nonneg
      rintro _ ⟨a,_,b,_,h,rfl⟩
      exact (div_pos (add_pos h x.pos) (b/a).R_pos).le
    · exact (h₀ _ hs).ge
  · intro a b ht ha
    have ha' := Tick.thick_pos.mp ha
    have h : 0 < p.thick 1 (b/a) := by
      rw [reset_one]; exact div_pos ht a.R_pos
    have hs : b.t ∈ s := by
      have h' := abs_le.mp (show |(b/a).t| ≤ C from hp _ h)
      rw [TimeType.div_t] at h'
      exact ⟨by linarith only [ha'.1.1,h'.1], by linarith only [ha'.1.2,h'.2]⟩
    obtain ⟨c,hb,_,_,he⟩ := h₁ _ hs
    change _ ≤ b.R * J (.inr b)
    rw [he]
    exact lower_sup hp ha' hb h
  · intro b hb B hB
    have hpos := (Pole.thick_pos _ _).mp hb
    have hs : b.t ∈ s := by_contra fun hn => hpos.ne' (h₀ _ hn)
    obtain ⟨c,hb',hf,hd,he⟩ := h₁ _ hs
    rw [he] at hpos
    rw [Pole.thick, he, ← div_mul_eq_mul_div, ← TimeType.div_R]
    refine upper_sup hpos _ hx.2 ?_ hB
    intro a ha b' hb''
    exact ((CloseTime.cell (subset_closure hb'') (subset_closure hb')).mono hf.ge hd).div
      ((CloseTime.cell (subset_closure ha) (subset_closure x.center_mem)).mono hF hx.1)
end side

/-- A uniform mesh and error parameter. -/
lemma uniform₂ {K : Set (TimeAxis × TimeAxis)} (hK : IsCompact K)
    (P : (TimeAxis × TimeAxis) → (TimeAxis × TimeAxis) → ℝ → Prop)
    (h : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x,x,(0 : ℝ)), P z.1 z.2.1 z.2.2) :
    ∃ (F : Level) (δ : ℝ), 0 < δ ∧ ∀ x ∈ K, ∀ y : TimeAxis × TimeAxis,
      CloseTime F (δ+δ) x.1 y.1 → CloseTime F (δ+δ) x.2 y.2 → P x y δ := by
  let Q (x : TimeAxis × TimeAxis) F δ := ∀ y : TimeAxis × TimeAxis,
    CloseTime F (δ+δ) x.1 y.1 → CloseTime F (δ+δ) x.2 y.2 → ∀ d, |d| ≤ δ → P x y d
  have hmono : ∀ x {F E : Level} {δ ε}, F ≤ E → ε ≤ δ → Q x F δ → Q x E ε :=
    fun _ {_ _ _ _} hF hd hq y h₁ h₂ d h' =>
      hq y (h₁.mono hF (add_le_add hd hd)) (h₂.mono hF (add_le_add hd hd)) d (h'.trans hd)
  have hloc : ∀ x ∈ K, ∃ F δ, 0 < δ ∧ ∀ᶠ y in 𝓝[K] x, Q y F δ := by
    intro x hx
    obtain ⟨U,hU,V,hV,h₀⟩ := mem_nhds_prod_iff.mp (h x hx)
    obtain ⟨W,hW,D,hD,h₁⟩ := mem_nhds_prod_iff.mp hV
    obtain ⟨F,s,hs,h₂⟩ := CloseTime.exists_subset₂ hW
    obtain ⟨r,hr,h₃⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
    let δ := min (s/3) r
    have hδ : 0 < δ := lt_min (by positivity) hr
    have he : δ+(δ+δ) ≤ s := by linarith only [show δ ≤ s/3 from min_le_left ..]
    refine ⟨F,δ,hδ,?_⟩
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hU, continuous_fst.continuousAt (CloseTime.mem_nhds x.1 F hδ),
      continuous_snd.continuousAt (CloseTime.mem_nhds x.2 F hδ)] with y hy hc hc'
    intro z hz hz' d hd
    apply h₀ (a := (y,z,d))
    exact ⟨hy,h₁ ⟨h₂ ⟨(CloseTime.trans hc hz).mono le_rfl he,
      (CloseTime.trans hc' hz').mono le_rfl he⟩, h₃ (by
        simpa using hd.trans (min_le_right ..))⟩⟩
  obtain ⟨F,δ,hδ,hq⟩ := CloseTime.uniform_local hK Q hmono hloc
  exact ⟨F,δ,hδ,fun x hx y h₁ h₂ => hq x hx y h₁ h₂ δ (abs_of_pos hδ).le⟩

def Pays (C D : ℝ) (r s : Profile) (F : Level) (δ : ℝ) : Prop :=
  ∀ u ∈ rangeT C, ∀ v ∈ rangeT D, ∀ u' v',
    CloseTime F (δ+δ) u u' → CloseTime F (δ+δ) v v' →
    exp (δ+δ) * (r.thick u v + δ+δ) ≤ s.thick u' v'

lemma pays (C D : ℝ) (hr : Continuous (r : TimeAxis → ℝ))
    (hs : Continuous (s : TimeAxis → ℝ))
    (h : ∀ u ∈ rangeT C, ∀ v ∈ rangeT D, r.thick u v < s.thick u v) :
    ∃ F δ, 0 < δ ∧ Pays C D r s F δ := by
  obtain ⟨F,δ,hδ,hf⟩ := uniform₂ ((range_compact C).prod (range_compact D))
    (fun x y d => exp (d+d) * (r.thick x.1 x.2 + d+d) < s.thick y.1 y.2)
    (fun x hx => (isOpen_lt (by unfold Profile.thick; fun_prop)
      (by unfold Profile.thick; fun_prop)).mem_nhds (by simpa using h _ hx.1 _ hx.2))
  exact ⟨F,δ,hδ,fun u hu v hv u' v' h₁ h₂ => (hf (u,v) ⟨hu,hv⟩ (u',v') h₁ h₂).le⟩

lemma covers {C D : ℝ} (h : p.Triangle q r)
    (hp : Narrow p C) (hq : Narrow q D)
    (hs : Pays C D r s F δ)
    {x : Tick} {J K : Pole}
    (hj : Leaf p x F δ J) (hk : Leaf q x F δ K) :
    s.Covers J K := by
  refine ⟨hj.side.right,hk.side.right,?_⟩
  intro a b ha hb
  rw [← div_le_div_iff_of_pos_right x.cell.center.R_pos, ← reset,
    add_div, ← le_sub_iff_add_le]
  apply hj.upper a ha
  intro u hu h₁
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply hk.upper b hb
  intro v hv h₂
  rw [le_sub_iff_add_le', ← mul_add]
  exact (mul_le_mul_of_nonneg_left (by linarith only [h 1 u v hu hv]) (exp_pos _).le).trans
    (hs u (hp u hu) v (hq v hv) _ _ h₁ h₂)

public theorem triangle_thin (h : p.Triangle q r)
    (hp : p.Compact) (hq : q.Compact)
    (hr : Continuous (r : TimeAxis → ℝ)) :
    ∃ s : Seam, 0 ≤ s ∧ s.Compact ∧
      ∀ ε : ℝ, 0 < ε → ∃ (F : Level) (δ : ℝ), 0 < δ ∧
      ∀ x : Tick, F ≤ x.cell.F → x.Thin δ →
      ∃ J K : Pole, 0 ≤ J ∧ 0 ≤ K ∧ p.Side x.pole J ∧ q.Side x.pole K ∧
        (r + ε • s.toProfile).Covers J K := by
  obtain ⟨C,hC⟩ := narrow hp
  obtain ⟨D,hD⟩ := narrow hq
  obtain ⟨s,hn,hsm,hc,_,hb⟩ := Profile.exists_bump
    (range_compact (C+D)) isOpen_univ (subset_univ _)
  refine ⟨⟨s,hsm⟩,hn,hc,fun ε hε => ?_⟩
  have hs : Continuous (r + ε • s : Profile) :=
    hr.add (continuous_const.mul hsm.continuous)
  have hlt (u) (hu : u ∈ rangeT C) (v) (hv : v ∈ rangeT D) :
      r.thick u v < (r + ε • s).thick u v := by
    rw [Profile.thick_add, Profile.thick_smul]
    have hw : u/v ∈ rangeT (C+D) := by
      change |(u/v).t| ≤ _
      rw [TimeType.div_t]
      exact (abs_sub _ _).trans (add_le_add hu hv)
    exact lt_add_of_pos_right _ (mul_pos hε (mul_pos u.R_pos
      (zero_lt_one.trans_le (hb _ hw))))
  obtain ⟨F,δ,hδ,hf⟩ := pays C D hr hs hlt
  refine ⟨F,δ,hδ,fun x hF hx => ?_⟩
  obtain ⟨J,hj⟩ := leaf hC hδ hF hx
  obtain ⟨K,hk⟩ := leaf hD hδ hF hx
  exact ⟨J,K,hj.nonneg,hk.nonneg,hj.side,hk.side,covers h hC hD hf hj hk⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinProof
