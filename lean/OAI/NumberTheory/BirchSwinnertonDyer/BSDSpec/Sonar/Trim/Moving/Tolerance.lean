module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Stability

/-!
# Tolerance thresholds, impossibility and decision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

variable {I : Type} [Fintype I] {X : I → Voice} {a : I → ℂ}
variable {P : Profile} {J C p K : ℝ} {q : Pitch} {B y : ℝ}
variable {r e : ℝ} {A : Sq (N J q)}

def focus (g : ℕ) := 4*(g:ℝ)+1

lemma focus_one (g : ℕ) : 1 ≤ focus g := le_add_of_nonneg_left (by positivity)

/-- A δ tolerance for dimension parameter g. -/
def Fine (p K : ℝ) (g : ℕ) (δ : ℝ) :=
  2*δ ≤ p ∧ K * curve (2/3) (1/2) 1 δ (2*δ) (2*δ) * (focus g)^2 ≤ 1/16

theorem fine (hp : 0 < p) (K : ℝ) (g : ℕ) : ∃ δ : ℝ, 0 < δ ∧ Fine p K g δ := by
  let F := fun x => K * curve (2/3) (1/2) 1 x (2*x) (2*x) * (focus g)^2
  have z : F 0 < 1/16 := by norm_num [F,curve]
  have c : Continuous F := by unfold F curve; fun_prop (disch := norm_num)
  have : ∀ᶠ δ in 𝓝[>] 0, 0 < δ ∧ Fine p K g δ := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos hp)),
      mem_nhdsWithin_of_mem_nhds ((c.tendsto 0).eventually (ge_mem_nhds z))] with δ h b l
    exact ⟨h, (le_div_iff₀' (by norm_num)).mp b,l⟩
  exact this.exists

/-- Small errors relative to a norm scale s. -/
theorem Stable.zoom (st : Stable P J C p K) (hT : Tuned P J q X B y) (hd : Deep q)
    (m : Noisy P J C q X B y a r e A) {g : ℕ} {δ : ℝ} (f : Fine p K g δ)
    {s : ℝ} (ha : h X a ≤ s) (hr : r ≤ 2*δ) (he : e ≤ s*(2*δ))
    (hb : staticFloor q B ≤ δ) :
    |reading 10 A - h X a| * (focus g)^2 ≤ s*(1/16) := by
  have h₁ := (st.bound hT hd m (hr.trans f.1)).1
  have := staticFloor_pos (B:=B) hT.range.valid
  have : 0 < δ := lt_of_lt_of_le this hb
  have h₂ := curve_mono (α := 2/3) (β := 1/2) (by norm_num) (by norm_num)
    (h_nonneg X a) (staticFloor_pos hT.range.valid).le (m.r_nonneg hT.range.valid)
    (m.e_nonneg st.one_le) (show h X a ≤ s*1 by simpa using ha) hb hr he
  have hs := (h_nonneg ..).trans ha
  rw [curve_homo (by norm_num) zero_le_one (by positivity) hs] at h₂
  have := st.constant
  grw [h₁,h₂, mul_left_comm K s, mul_assoc, f.2]

private theorem erase {W : Set ℂ} {ρ : ℂ → ℂ}
    (hf : (W ∩ Function.support ρ).Finite) :
    Fits W ρ (spots W ρ) 0 0 (fun _ => 0) := by
  refine ⟨by positivity, le_rfl,le_rfl, by simp, ?_⟩
  refine ⟨hf.toFinset,-ρ,?_,?_,?_⟩
  · simp
  · simp [spots, ncard_eq_toFinset_card _ hf]
  · intro _ _ _ _ f t
    rw [tsum_eq_sum (s:=hf.toFinset)]
    · simp
    · intro z hz
      simp only [hf.mem_toFinset,mem_inter_iff, Function.mem_support] at hz
      by_cases hw : z ∈ W
      · simp [show ρ z = 0 by tauto]
      · rw [t.zero z hw,mul_zero]

theorem Stable.impossible (st : Stable P J C p K) (t : Tuned P J q X B y)
    (hd : Deep q) (ha : 0 < h X a)
    {δ v b : ℝ} (f : Fine p K 0 δ) (small : staticFloor q B ≤ δ)
    (hr : r ≤ δ * q.D) (he : v + q.L*b ≤ δ*q.D*h X a) :
    ¬ Fits (W q B y) (mix X a) r v b (fun _ => 0) := by
  intro fit
  have sig : Receives P J q B y (mix X a) r (δ*h X a) 0 := by
    refine ⟨_,_,_,fit,?_⟩
    change nuclear ((0 : Sq (N J q)) - 0) + _ ≤ _
    rw [sub_self,nuclear_zero, zero_add,div_le_iff₀ t.range.valid.D_pos]
    exact he.trans (by ring_nf; exact le_rfl)
  have d := (staticFloor_pos t.range.valid).le.trans small
  have l := st.zoom t hd (st.noise t sig) f (s := h X a) le_rfl
    (((div_le_iff₀ t.range.valid.D_pos).mpr hr).trans (by linarith))
    (by nlinarith) small
  rw [reading_zero (by norm_num),zero_sub, abs_neg, abs_of_pos ha] at l
  norm_num [focus] at l
  linarith

theorem Stable.spots (st : Stable P J C p K) (t : Tuned P J q X B y)
    (hd : Deep q) (ha : 0 < h X a)
    {δ : ℝ} (f : Fine p K 0 δ) (small : staticFloor q B ≤ δ) :
    δ*q.D ≤ spots (W q B y) (mix X a) := by
  by_contra! h
  refine st.impossible t hd ha f small h.le ?_ (erase (finite_box (mix_cloud X a)))
  have := (staticFloor_pos t.range.valid).le.trans small
  have := t.range.valid.D_pos
  rw [mul_zero,add_zero]
  positivity

private theorem near_square {z H s : ℝ} (h : |z-H| * s^2 ≤ s*(1/16))
    (hs : 1 ≤ s) (hH : 0 ≤ H) (hHs : H ≤ s) : |z^2 - H^2| ≤ 3/16 := by
  rw [sq_sub_sq,abs_mul]
  have u : |z-H| * s ≤ 1/16 :=
    le_of_mul_le_mul_left (by nlinarith) (by linarith : 0 < s)
  have : |z-H| ≤ s := by
    nlinarith [abs_nonneg (z-H)]
  have : |z+H| ≤ 3*s := by
    rw [abs_le] at this ⊢
    constructor <;> linarith
  grw [this]
  linarith

open Abelian

/-- Two signals from AVs with identity projectors:
polarization, isogeny gap and dimension bound. -/
structure Relation (X : I → Voice) (i j : I) (a b : I → ℂ) : Prop where
  mix_left : mix X a = fun z => ((X i).m z : ℂ)
  mix_right : mix X b = fun z => ((X j).m z : ℂ)
  pol : (h X a ^ 2 + h X b ^ 2 - h X (a-b) ^ 2) / 2 = (X i).A.homDim (X j).A
  gap :
    ((X i).A.Isogenous (X j).A ∧ h X (a-b) = 0) ∨
    (¬ (X i).A.Isogenous (X j).A ∧ 1 ≤ h X (a-b))
  left : h X a ≤ 2 * (X i).A.dim
  right : h X b ≤ 2 * (X j).A.dim

theorem Stable.decision (st : Stable P J C p K) (t : Tuned P J q X B y)
    (hd : Deep q)
    {i j : I} {b : I → ℂ} (rel : Relation X i j a b)
    {A' : Sq (N J q)}
    (m : Receives P J q B y (fun z => (X i).m z) r e A)
    (m' : Receives P J q B y (fun z => (X j).m z) r e A')
    {g : ℕ} {δ : ℝ} (f : Fine p K g δ)
    (hw : staticFloor q B + r/q.D + e ≤ δ) :
    ((X i).A.Isogenous (X j).A ↔ reading 10 (A - A') < 1/2) ∧
      ((X i).A.dim ≤ g → (X j).A.dim ≤ g →
        |predict A A' - (X i).A.homDim (X j).A| < 1/2) := by
  rw [← rel.mix_left] at m
  rw [← rel.mix_right] at m'
  have n := st.noise t m
  have n' := st.noise t m'
  have hr := n.r_nonneg t.range.valid
  have he := n.e_nonneg st.one_le
  have := staticFloor_pos (B:=B) t.range.valid
  have hv : 0 ≤ 2*δ := by linarith
  have small : staticFloor q B ≤ δ := by linarith
  have hr2 : r/q.D ≤ 2*δ := by linarith
  have hg := focus_one g
  have hg2 : 1 ≤ focus g ^ 2 := one_le_pow₀ hg
  have diff (s : ℝ) (hs : 1 ≤ s) (h : h X (a-b) ≤ s) :=
    st.zoom t hd (n.sub t n') f h (by linarith)
      (le_trans (by linarith) (le_mul_of_one_le_left hv hs)) small
  constructor
  · have er (s : ℝ) (hs : 1 ≤ s) (h : h X (a-b) ≤ s) :=
      abs_le.mp ((le_mul_of_one_le_right (abs_nonneg _) hg2).trans (diff s hs h))
    rcases rel.gap with ⟨hi,hz⟩|⟨hi,hz⟩
    · exact iff_of_true hi (by linarith [(er 1 le_rfl (by rw [hz]; norm_num)).2])
    · exact iff_of_false hi (by linarith [(er _ hz le_rfl).1])
  · intro l r'
    have h₁ : h X a ≤ 2*(g:ℝ) :=
      rel.left.trans (by gcongr)
    have h₂ : h X b ≤ 2*(g:ℝ) :=
      rel.right.trans (by gcongr)
    have x : h X a ≤ focus g := h₁.trans (by unfold focus; linarith)
    have y' : h X b ≤ focus g := h₂.trans (by unfold focus; linarith)
    have z : h X (a-b) ≤ focus g := by
      rw [← h_write,map_sub]
      refine (norm_sub_le ..).trans ?_
      rw [h_write,h_write,focus]
      linarith
    have he2 : e ≤ focus g * (2*δ) := le_trans (by linarith) (le_mul_of_one_le_left hv hg)
    have e1 := abs_le.mp (near_square (st.zoom t hd n f x hr2 he2 small) hg (h_nonneg ..) x)
    have e2 := abs_le.mp (near_square (st.zoom t hd n' f y' hr2 he2 small) hg (h_nonneg ..) y')
    have e3 := abs_le.mp (near_square (diff _ hg z) hg (h_nonneg ..) z)
    rw [predict, ← rel.pol, abs_lt]
    constructor <;> linarith only [e1,e2,e3]

def Pairs : Prop :=
  ∀ (I : Type) [Fintype I] (X : I → Voice) (i j : I),
    (X i).e = 1 → (X j).e = 1 → ∃ a b, Relation X i j a b

private lemma threshold (J δ : ℝ) (hd : 0 < δ) :
    ∃ D₀, 0 < D₀ ∧ 8*J ≤ D₀ ∧ ∀ q : Pitch, D₀ ≤ q.D →
      Deep q ∧ ∀ B, D₀ ≤ B → staticFloor q B ≤ δ := by
  obtain ⟨d,h⟩ := eventually_atTop.mp
    (((curve_late 3).and ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).eventually
      (ge_mem_nhds (half_pos hd)))).and
      ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_neg_of_pos speed_pos))).eventually (ge_mem_nhds (half_pos hd))))
  refine ⟨max (max 1 (8*J)) d, by positivity, by simp, fun q hq => ?_⟩
  have l := (h _ ((le_max_right ..).trans hq)).1
  rw [← neg_div] at l
  exact ⟨l.1, fun B hB => add_halves δ ▸
    add_le_add l.2 (h _ ((le_max_right ..).trans hB)).2⟩

theorem Pairs.recovery (pairs : Pairs) : Recovery where
  trimming := Trim.trimming
  queries := Moving.queries
  window P J hs' := by
    obtain ⟨C,p,K,st⟩ := stable hs'
    choose δ hp f using fine st.pos K
    obtain ⟨d,hd,hj,h⟩ := threshold J _ (hp 0)
    let R : Rates :=
      ⟨d,δ 0,speed,K,δ,hd,hp 0,speed_pos,st.constant,hp⟩
    refine ⟨R, fun θ ht m hm he I _ X => ?_⟩
    obtain ⟨c,H⟩ := tuned_event X hs' ht hm he
    refine ⟨c,?_⟩
    filter_upwards [H] with T G q hv eq dq B hb
    obtain ⟨E,hE,cE,t⟩ := G q eq ⟨⟨hs',hv⟩, hj.trans dq⟩ B hb
    obtain ⟨dep,sm⟩ := h q dq
    refine ⟨E,hE,cE,fun y hy => ?_⟩
    have g := t y hy.2
    refine ⟨g.locks.reference g.range.toRange, ?_, ?_, ?_, ?_⟩
    · intro a r e A m l
      exact st.bound g dep (st.noise g m)
        (((div_le_iff₀ hv.D_pos).mpr l).trans
          ((show δ 0 ≤ 2*δ 0 by linarith [hp 0]).trans (f 0).1))
    · intro a ha b
      exact st.spots g dep ha (f 0) (sm B b)
    · intro a ha b _ _ _
      exact st.impossible g dep ha (f 0) (sm B b)
    · intro i j _ _ _ _ hi hj' m m' _ _ _
      obtain ⟨_,_,rel⟩ := pairs I X i j hi hj'
      exact ⟨fun hw => (st.decision g dep rel m m' (f 0) hw).1,
        fun n hw => (st.decision g dep rel m m' (f n) hw).2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
