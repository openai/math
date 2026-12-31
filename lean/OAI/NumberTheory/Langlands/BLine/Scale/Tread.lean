module

public import OAI.NumberTheory.Langlands.BLine.Hurdle
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! Trap for an annulus with the shallow boundary circle EXCLUDED. -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BLine.Scale

open Filter Set Topology

variable (s : Scale) {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K] {b a A : ℝ}

lemma tread (hb : b < a) (ha : a < A) {ε : ℝ} (he : 0 < ε) :
    let Ring (t : ℝ) : Set (BLine K) :=
      {x | 0 < x 0 ∧ s.v x ∈ Ioo t A}
    ∃ T : Set K, IsCompact T ∧ T ⊆ pt ⁻¹' Ring a ∧
      ∀ f : K → ℝ, WPSHOn (Ring b) f →
        ∀ r M : ℝ, 0 ≤ M → (∀ z, pt z ∈ Ring b → f z ≤ r + M) →
          (∀ z ∈ T, f z ≤ r) → extend f (gauss 0 (s.rad a)) ≤ r + ε * M := by
  intro Ring
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  have hd := sub_pos.mpr hc'
  obtain ⟨h,hh,ha',hh'⟩ : ∃ h, a < h ∧ h ≤ A ∧ h ≤ a + ε/2 * (a-c) :=
    ⟨min A _, lt_min ha (lt_add_of_pos_right _ (by positivity)),
      min_le_left .., min_le_right ..⟩
  let x := gauss (0 : K) (s.rad a)
  let S : Set (BLine K) := {y | y 0 ≤ s.rad c} ∩ {y | s.rad a ≤ y 0}
  let U : Set (BLine K) := {y | y 0 ∈ Ioo (s.rad h) (s.rad b)}
  have xe : x 0 = s.rad a := gauss_self _ (s.rad_pos _).le
  have xs : x ∈ S := ⟨xe.trans_le (s.rad_anti hc').le, xe.ge⟩
  have sk : IsCompact S := (compact_eval_le _ _).inter_right
    (isClosed_le continuous_const (continuous_eval _))
  have uo : IsOpen U := isOpen_Ioo.preimage (continuous_eval _)
  have su : S ⊆ U := fun y hy =>
    ⟨(s.rad_anti hh).trans_le hy.2, lt_of_le_of_lt hy.1 (s.rad_anti hc)⟩
  have roof (y) (hy : y ∈ U) : s.v y < h :=
    (s.dep_lt (s.rad_pos _) hy.1).trans_eq (s.dep_rad _)
  have ur : U ⊆ Ring b := by
    intro y hy
    have hpos := (s.rad_pos _).trans hy.1
    exact ⟨hpos,(s.dep_rad _).symm.trans_lt (s.dep_lt hpos hy.2),(roof y hy).trans_le ha'⟩
  obtain ⟨T,tk,ts,w⟩ := hurdle uo sk su xs (half_pos he)
  refine ⟨T ∩ {z | pt z 0 ≤ s.rad c}, tk.inter_right
    (isClosed_le ((continuous_eval _).comp continuous_pt) continuous_const), ?_, ?_⟩
  · intro z hz
    obtain ⟨u,n⟩ := ts hz.1
    have m := ur u
    exact ⟨m.1,(s.dep_rad _).symm.trans_lt
      (s.dep_lt m.1 (not_le.mp fun e => n ⟨hz.2,e⟩)),m.2.2⟩
  intro f hf r M hm hfM hr
  let L := M / (a-c)
  have hl : 0 ≤ L := div_nonneg hm hd.le
  have lc : L * (a-c) = M := div_mul_cancel₀ _ hd.ne'
  let g (z : K) := L * (s.v (pt z) - h)
  have gn (z) (hz : pt z ∈ U) : g z ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr (roof _ hz).le)
  have gv : WPSHOn U g := fun y hy =>
    (((s.harm (ur hy).1).sub (harmAt_const _)).const_mul _).wpshAt
  have gr (z) (hz : z ∈ T) : f z + g z ≤ r := by
    have u := (ts hz).1
    by_cases he : pt z 0 ≤ s.rad c
    · exact (add_le_of_nonpos_right (gn _ u)).trans (hr z ⟨hz,he⟩)
    have v : s.v (pt z) < c :=
      (s.dep_lt (s.rad_pos _) (not_le.mp he)).trans_eq (s.dep_rad _)
    have gm : g z ≤ -M := calc
      _ ≤ L * (-(a-c)) := mul_le_mul_of_nonneg_left
        (by rw [neg_sub]; exact sub_le_sub v.le hh.le) hl
      _ = -M := by rw [mul_neg, lc]
    exact (add_le_add (hfM _ (ur u)) gm).trans (by simp)
  have htest := w _ ((hf.mono ur).add gv) r M hm
    (fun z hz => (add_le_of_nonpos_right (gn z hz)).trans (hfM _ (ur hz))) gr
  have ge : extend g x = L * (a-h) := by
    have xv : s.v x = a := by rw [v,xe,s.dep_rad]
    apply extend_eq_of_tendsto
    have hu := (s.cont (ur (su xs)).1).tendsto.comp (tendsto_pt_cn x)
    rw [xv] at hu
    exact (hu.sub_const h).const_mul L
  rw [(hf _ (ur (su xs))).extend_add (gv _ (su xs)),ge] at htest
  rw [← add_le_add_iff_left (L * (a-h))]
  calc
    _ = extend f x + L * (a-h) := add_comm ..
    _ ≤ r + ε/2*M := htest
    _ ≤ L * (a-h) + (r + ε*M) := by
      have bound : L * (h-a) ≤ ε/2*M := calc
        _ ≤ L * (ε/2 * (a-c)) := mul_le_mul_of_nonneg_left
          (sub_le_iff_le_add'.mpr hh') hl
        _ = _ := by rw [mul_left_comm,lc]
      linarith only [bound]

end OAI.NumberTheory.Langlands.BLine.Scale
