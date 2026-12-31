module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Dial

/-!
# Choice of scales

η small for the final output budget and error margin.
δ much smaller for the certificate tolerance, spatial seed placement,
and contact order payments. e (aspect) then fixed. Finally L large,
N ≥ L^100 as provided by certificate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open Filter Topology

namespace Dial

variable {ι T : Type} [Fintype ι]

/-- η and δ with the required inequalities. -/
structure Base (B : T → Band ι) (wide : Set T) (K C : ℕ)
    (η δ ζ : ℝ) : Prop where
  eta : 0 < η
  unit : η ≤ 1
  tol : 0 < δ
  small : δ ≤ η/8
  shift : K*(axes ι * δ) ≤ η
  axes_small : axes ι * δ ≤ 1
  special : C*(axes ι * δ) ≤ η/8
  margin : 0 < ζ
  clear (t : wide) (j) : 2*ζ ≤ |caption B K η t.val j|

theorem base (B : T → Band ι) (wide : Set T) [Finite wide] (K C : ℕ) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ δ ζ, Base B wide K C η δ ζ := by
  have tid : Tendsto (fun δ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ne : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ t : wide, ∀ j, caption B K η t.val j ≠ 0 := by
    refine eventually_all.mpr (fun t => eventually_all.mpr (fun j => ?_))
    unfold caption
    generalize edges .. = x
    by_cases hx : x = 0
    · filter_upwards [eventually_mem_nhdsWithin] with η he
      exact ne_of_gt (by rw [hx,zero_add]; exact he)
    · exact ((tendsto_const_nhds.add tid).eventually
        (isOpen_ne.mem_nhds (by simpa)))
  filter_upwards [ne, Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η hn he
  obtain ⟨z,hz,hz'⟩ := lower_pos (fun i : wide × Face ι => abs_pos.mpr (hn i.1 i.2))
  have he' : 0 < η/8 := by linarith [he.1]
  apply Eventually.exists (f := 𝓝[>] (0:ℝ))
  have td : Tendsto (fun δ => axes ι * δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using tid.const_mul (axes ι)
  filter_upwards [Ioo_mem_nhdsGT he',
    (td.const_mul (K:ℝ)).eventually (gt_mem_nhds (a := η) (by simpa using he.1)),
    td.eventually (gt_mem_nhds zero_lt_one),
    (td.const_mul (C:ℝ)).eventually (gt_mem_nhds (a := η/8) (by simpa using he.1))]
    with δ hd hk h₁ hc
  refine ⟨z/2,he.1,he.2.le,hd.1,hd.2.le,le_of_lt hk,le_of_lt h₁,le_of_lt hc,
    by positivity, fun t j => ?_⟩
  rw [show 2*(z/2)=z by ring]
  exact (hz' (t,j)).le

variable {B : T → Band ι} {wide : Set T} {K C L N : ℕ} {η δ ζ : ℝ}

def pick (e : Aspect) (η ζ : ℝ) (C L : ℕ) (h : 0 < (L:ℝ)) : Dial where
  e := e
  η := η
  ζ := ζ
  a := 1/(L:ℝ)^99
  d := 1/(L:ℝ)^97
  D := 1/(L:ℝ)^31
  P := 1/(L:ℝ)^3
  g := 1/(L:ℝ)^25
  γ := 1/(L:ℝ)
  W := (L:ℝ)^64
  r := ⟨1/(L:ℝ)^64,(L:ℝ)^(C+100),by positivity,by positivity⟩
  n := C+200
  m := L^(C+100)

private theorem drift {x y n : ℝ} (hx : 4 ≤ x) (hy : y ≤ x) (hn : x^100 ≤ n) :
    y * (x * (2/n)) + x*(1/x^31) < 1/x^25 := by
  have xp : 0 < x := by linarith
  have x₁ : 1 ≤ x := by linarith
  have np := (pow_pos xp _).trans_le hn
  calc
    _ ≤ x * (x * (2/n)) + x*(1/x^31) := by gcongr
    _ ≤ x * (x * (2/x^32)) + x*(1/x^31) := by
      have hr : x^32 ≤ n := le_trans (by gcongr; norm_num) hn
      gcongr
    _ = 3/x^30 := by field_simp; ring
    _ < _ := by
      have h₅ : 3 < x^5 :=
        (show 3 < x by linarith).trans_le (le_self_pow₀ x₁ (by decide))
      field_simp
      exact h₅

theorem Base.tune (h : Base B wide K C η δ ζ) (e : Aspect)
    (hL : 4 ≤ (L:ℝ)) (heta : 8/L ≤ η) (hz : 2/L ≤ ζ)
    (hax : axes ι ≤ L)
    (hb : ∀ t : wide, ∀ j, 1 - caption B K η t.val j ≤ L)
    (hn : L^100 ≤ N) :
    (pick e η ζ C L (by linarith)).Tuned B wide K C L N δ := by
  have hp : 0 < (L:ℝ) := by linarith
  have h₁ : 1 ≤ (L:ℝ) := by linarith
  have hN : (L:ℝ)^100 ≤ N := by exact_mod_cast hn
  have hN' := (pow_pos hp _).trans_le hN
  have pow4 (n : ℕ) (npos : 0 < n) : 2 < (L:ℝ)^n :=
    (show 2 < (L:ℝ) by linarith).trans_le (le_self_pow₀ h₁ (by omega))
  have inv (n : ℕ) : 1/(L:ℝ)^n ≤ 1 := by field_simp; exact one_le_pow₀ h₁
  have he : 2*(1/(L:ℝ)) ≤ η/4 := by
    rw [show (8:ℝ)/L = 8*(1/L) by ring] at heta
    linarith only [heta]
  constructor
  case L_one => exact h₁
  case N_pos => exact_mod_cast hN'
  case tol => exact h.tol
  case tol_le => linarith only [h.small,h.unit]
  case eta => exact h.eta
  case ζ => exact h.margin
  case shift => exact h.shift
  case special => exact h.special
  case drift => exact drift hL hax hN
  all_goals dsimp [pick]
  case a => positivity
  case D => positivity
  case g => positivity
  case γ => positivity
  case m => exact pow_pos (by exact_mod_cast hp) _
  case narrow =>
    have hv : L*(1/(L:ℝ)^3) ≤ 1/L := by field_simp; exact h₁
    linarith only [h.small,h.special,h.eta,hv,he]
  case price =>
    rw [div_le_div_iff₀ hN' (by positivity), one_mul]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h.axes_small (pow_pos hp 100).le]) hN
  case gain => field_simp; linarith only [pow4 2 (by decide)]
  case DP => field_simp; exact one_le_pow₀ h₁
  case floor => field_simp; exact (pow4 _ (by decide)).le
  case rate => field_simp; exact (pow4 _ (by decide)).le
  case driver => field_simp; exact one_le_pow₀ h₁
  case DW => exact (inv _).trans (one_le_pow₀ h₁)
  case far =>
    refine (show η/4 ≤ 1 by linarith [h.unit]).trans ?_
    field_simp
    exact h₁
  case reach =>
    simp only [pow_add]
    field_simp
    exact one_le_pow₀ h₁
  case shell => linarith only [he,h.eta]
  case shell_charge =>
    exact (mul_le_of_le_one_left (by positivity) (inv _)).trans he
  case clearance =>
    intro t j
    rw [show (2:ℝ)/L = 2*(1/L) by ring] at hz
    linarith only [h.clear t j,hz]
  case within =>
    intro t j
    exact (le_trans (by linarith only [he,h.unit]) (hb t j)).trans
      (le_self_pow₀ h₁ (by decide))
  case many =>
    rw [Nat.cast_pow,pow_add]
    field_simp
    exact (pow4 _ (by decide)).le
  case trunc =>
    rw [Nat.cast_pow]
    field_simp
    exact h₁
  case win =>
    field_simp
    exact one_le_pow₀ h₁

/-- Cost as a function of 1/L. -/
private def price (ι : Type) [Fintype ι] (wide : Set T) (C : ℕ)
    (η ζ M x : ℝ) : ℝ :=
  let A := (C+(200:ℝ)+1) * (M*4)
  Fintype.card (Face ι) *
    ((A*x^6 + M*8*x^7) +
      Nat.card wide * (A*x^126 + M * (2*(η/4))^2 * (2*x) / ζ^3))

private theorem price_eq (e : Aspect) (hL : 0 < (L:ℝ)) (M : ℝ) :
    (pick e η ζ C L hL).cost ι wide L M =
      price ι wide C η ζ M (1/L) := by
  dsimp [price,cost,pick,stairs,passenger,wideShell]
  push_cast
  congr 1
  congr 1
  · congr 1 <;> field_simp <;> ring
  · congr 2
    field_simp
    ring

/-- Once η,δ and aspect are chosen, for all large L tune estimates and costs.
V: total output box measure; R: budget surplus. W larger than the finitely many
output weights and trial precision. -/
theorem Base.choose [Finite wide] (h : Base B wide K C η δ ζ) (e : Aspect)
    (M V W : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ L in atTop, ∀ N, L^100 ≤ N →
      ∃ p : Dial, p.e = e ∧ p.η = η ∧ p.Tuned B wide K C L N δ ∧
      W*p.β L < p.d ∧ p.cost ι wide L M + 2*p.d*V < R := by
  have top : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small (b : ℝ) {ε : ℝ} (he : 0 < ε) : ∀ᶠ L : ℕ in atTop, b/L ≤ ε :=
    (top.const_div_atTop b).eventually (ge_mem_nhds he)
  have hb : ∀ᶠ L : ℕ in atTop,
      ∀ t : wide, ∀ j, 1 - caption B K η t.val j ≤ L :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => top.eventually (eventually_ge_atTop _)
  let f x := price ι wide C η ζ M x + 2*x^97*V
  have hf : Continuous f := by
    dsimp [f,price]
    simp only [div_eq_mul_inv]
    fun_prop
  have h₀ : f 0 < R := by simpa [f,price]
  have hc : ∀ᶠ L : ℕ in atTop, f (1/L) < R :=
    ((hf.tendsto _).comp (top.const_div_atTop 1)).eventually (gt_mem_nhds h₀)
  filter_upwards [top.eventually (eventually_ge_atTop 4), small 8 h.eta, small 2 h.margin,
    top.eventually (eventually_ge_atTop (axes ι)), hb, hc, top.eventually (eventually_gt_atTop W)]
    with L hL heta hz hax hb hc hw N hn
  have hp : 0 < (L:ℝ) := by linarith
  refine ⟨_, rfl,rfl, h.tune e hL heta hz hax hb hn, ?_, ?_⟩
  · dsimp [pick, β]
    field_simp
    exact hw
  · rw [price_eq]
    unfold f at hc
    rw [one_div_pow] at hc
    exact hc

end Dial
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
