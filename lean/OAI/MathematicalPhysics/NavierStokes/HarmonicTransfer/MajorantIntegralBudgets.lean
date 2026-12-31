module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.SmoothSawtooth
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Ultrametric


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol
variable [Scale]

/-- A nonnegative integral budget for the profile `a`: dominated by the
valuation of a nonnegative, nearly internal function with this integral bound.
Only values on the closed interval matter. -/
def Budget (l r : 𝓡) (a : 𝓡 → ℝ) (b : ℝ) : Prop :=
  ∃ f : 𝓡 → 𝓡, NearlyInternalOn f (uIcc l r) ∧
    (∀ x ∈ uIcc l r, 0 ≤ f x ∧ a x ≤ ‖f x‖) ∧ ‖intervalIntegral l r f‖ ≤ b

namespace Budget

variable {l r : 𝓡} {a b : 𝓡 → ℝ} {A B : ℝ}

theorem nonneg (h : Budget l r a A) : 0 ≤ A := by
  obtain ⟨_, _, _, k⟩ := h
  exact (norm_nonneg _).trans k

theorem mono (h : Budget l r a A) (hle : A ≤ B) : Budget l r a B := by
  obtain ⟨f, hf, hx, hb⟩ := h
  exact ⟨f, hf, hx, hb.trans hle⟩

theorem of_le (h : Budget l r a A) (hle : ∀ x ∈ uIcc l r, b x ≤ a x) : Budget l r b A := by
  obtain ⟨f, hf, hx, hb⟩ := h
  exact ⟨f, hf, fun x hx' => ⟨(hx x hx').1, (hle x hx').trans (hx x hx').2⟩, hb⟩

theorem symm (h : Budget l r a A) : Budget r l a A := by
  obtain ⟨f, hf, hx, hb⟩ := h
  refine ⟨f, by rwa [uIcc_comm], by rwa [uIcc_comm], ?_⟩
  rwa [intervalIntegral_symm hf, norm_neg]

theorem const (l r : 𝓡) (hA : 0 ≤ A) : Budget l r (fun _ => A) (‖r - l‖ * A) := by
  obtain ⟨x, hx, rfl⟩ := exists_col_nonneg hA
  refine ⟨fun _ => x, .const _, fun _ _ => ⟨hx, le_rfl⟩, ?_⟩
  rw [intervalIntegral_const, norm_smul]

theorem const_mul (h : Budget l r a A) (hB : 0 ≤ B) :
    Budget l r (fun x => B * a x) (B * A) := by
  obtain ⟨b, hb, rfl⟩ := exists_col_nonneg hB
  obtain ⟨f, hf, hx, h⟩ := h
  refine ⟨fun x => b • f x, (NearlyInternalOn.const b).mul hf, ?_, ?_⟩
  · intro x hm
    obtain ⟨h0, hx⟩ := hx x hm
    rw [norm_smul]
    exact ⟨mul_nonneg hb h0, mul_le_mul_of_nonneg_left hx hB⟩
  · rw [intervalIntegral_smul hf, norm_smul]
    exact mul_le_mul_of_nonneg_left h hB

theorem mul_const (h : Budget l r a A) (hB : 0 ≤ B) :
    Budget l r (fun x => a x * B) (A * B) := by
  simpa only [mul_comm _ B] using h.const_mul hB

theorem max (h : Budget l r a A) (k : Budget l r b B) :
    Budget l r (fun x => max (a x) (b x)) (max A B) := by
  obtain ⟨f, hf, hx, h⟩ := h
  obtain ⟨g, hg, hy, k⟩ := k
  refine ⟨fun x => f x + g x, hf.add hg, ?_, ?_⟩
  · intro x hm
    obtain ⟨h0, hx⟩ := hx x hm
    obtain ⟨k0, hy⟩ := hy x hm
    exact ⟨add_nonneg h0 k0, max_le
      (hx.trans (norm_mono h0 (le_add_of_nonneg_right k0)))
      (hy.trans (norm_mono k0 (le_add_of_nonneg_left h0)))⟩
  · rw [intervalIntegral_add hf hg]
    exact um_add' h k

theorem intervalIntegral_le (h : Budget l r a A) {Y : Type} {Y₀ : ℕ → Type}
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
    {f : 𝓡 → Y} (hf : NearlyInternalOn f (uIcc l r)) (hx : ∀ x ∈ uIcc l r, ‖f x‖ ≤ a x) :
    ‖intervalIntegral l r f‖ ≤ A := by
  obtain ⟨g, hg, hy, k⟩ := h
  refine le_trans ?_ k
  simpa only [one_mul] using norm_intervalIntegral_le_norm_intervalIntegral hf hg
    (fun x hm => (hy x hm).1)
    zero_le_one (fun x hm => by rw [one_mul]; exact (hx x hm).trans (hy x hm).2)

end Budget

/-!
## Parameter integrals

Given an integral budget, estimate a parameter integral in CJet at a
parameter `x`. Also after a reparameterization germ (identity at `x`,
jacobian costs 1 in CJet).
-/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {x : X} {S D : Set X} {I : Set 𝓡} {a b : 𝓡}
    {f : X → 𝓡 → Y} {φ : X → 𝓡 → 𝓡}
    {m : 𝓡 → ℝ} {A : ℝ}

/-- Regularity on a germ of product neighborhoods in the parameter. -/
def Across (f : X → 𝓡 → Y) (x : X) (I : Set 𝓡) : Prop :=
  ∃ S, IsOpen S ∧ x ∈ S ∧ RegularOn (Function.uncurry f) (S ×ˢ I)

theorem Across.atParam (hf : Across f x I) {t : 𝓡} (ht : t ∈ I) :
    RegularAt (fun y => f y t) x := by
  obtain ⟨_, ho, hx, hf⟩ := hf
  exact (hf.comp (RegularOn.id.prod (.const _)) (fun _ hy => ⟨hy, ht⟩)).regAt (ho.mem_nhds hx)

theorem Across.of_mem {S : Set X} (hs : S ∈ 𝓝 x)
    (hf : RegularOn (Function.uncurry f) (S ×ˢ I)) : Across f x I :=
  ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr hs,
    hf.mono (prod_mono interior_subset subset_rfl)⟩

namespace Across

theorem comp {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {g : E → X} {u : E}
    (hf : Across f x I) (hg : RegularAt g u) (he : g u = x) :
    Across (fun y => f (g y)) u I := by
  subst x
  obtain ⟨S, hS, hx, hf⟩ := hf
  have hy := hg.diff.continuousAt (hS.mem_nhds hx)
  obtain ⟨T, hT, hu, hg⟩ := hg
  exact of_mem (inter_mem hy (hT.mem_nhds hu))
    (hf.comp ((hg.comp RegularOn.id.fst (fun _ h => h.1.2)).prod RegularOn.id.snd)
      (fun _ h => ⟨h.1.1, h.2⟩))

theorem eventually (hf : Across f x I) : ∀ᶠ y in 𝓝 x, RegularOn (f y) I := by
  obtain ⟨S, hS, hx, hf⟩ := hf
  filter_upwards [hS.mem_nhds hx] with y hy
  exact hf.comp ((RegularOn.const y).prod .id) fun _ ht => ⟨hy, ht⟩

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] [ModelVectorSpace Y Y₀]

theorem complete (hf : Across f x I) (hab : uIcc a b ⊆ I)
    (hb : Budget a b m A) (hk : ∀ t ∈ uIcc a b, JetBound D (fun y => f y t) x (m t)) :
    JetBound D (fun y => intervalIntegral a b (f y)) x A := by
  obtain ⟨S, hS, hx, hf⟩ := hf
  have hi : RegularOn (fun p : X × 𝓡 => f p.1 p.2) (S ×ˢ uIcc a b) :=
    hf.mono (prod_mono subset_rfl hab)
  refine ⟨(hi.intervalIntegral_const_open hS).regAt (hS.mem_nhds hx), fun vs hvs => ?_⟩
  rw [hi.cds_intervalIntegral_const_open hS hx]
  refine hb.intervalIntegral_le ?_ (fun t ht => (hk t ht).bound vs hvs)
  exact (hi.sliceCds_left_prod hS vs).ni.comp
    ((NearlyInternalOn.const x).prod .id) (fun _ ht => ⟨hx, ht⟩)

end Across

/-- Regularity of parameter-dependent integrands together with last-variable
derivative. -/
theorem regularOn_deriv {U : Set (X × 𝓡)} (ho : IsOpen U)
    (hf : RegularOn (Function.uncurry f) U) :
    RegularOn (fun p => deriv (f p.1) p.2) U := by
  simpa only [cds_singleton, dirDerivWithin_one,
    derivWithin_univ] using! hf.sliceCds_right_open ho [1]

/-- Variable reparametrization of an integration path. Regular on `I`,
identity at the parameter. -/
structure Warp (φ : X → 𝓡 → 𝓡) (x : X) (I : Set 𝓡) : Prop where
  reg : Across φ x I
  id : ∀ t ∈ I, φ x t = t

def Jac (φ : X → 𝓡 → 𝓡) (D : Set X) (x : X) (t : 𝓡) : Prop :=
  JetBound D (fun y => deriv (φ y) t) x 1

section

variable [ModelVectorSpace X X₀]

private theorem Warp.eventually_maps {B : Tile 𝓡} (hg : Warp φ x B.dom)
    (hab : uIcc a b ⊆ B.dom) :
    ∀ᶠ y in 𝓝 x, MapsTo (φ y) (uIcc a b) B.dom := by
  obtain ⟨S, ho, hx, h⟩ := hg.reg
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp B.cap_mem
  obtain ⟨δ, hδ, h⟩ := h.ni.kuniform (kSet_singleton.prod kSet_uIcc)
    (prod_mono (singleton_subset_iff.mpr hx) hab) hε
  filter_upwards [ho.mem_nhds hx, Metric.ball_mem_nhds x hδ] with y hy hxy t ht
  have hh := h (x, t) ⟨rfl, ht⟩ (y, t) ⟨hy, hab ht⟩
    (by simpa [Prod.dist_eq, hδ] using (Metric.mem_ball.mp hxy))
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, hg.id t (hab ht)] at hh
  have hd := hs (show φ y t - t ∈ _ by simpa [dist_eq_norm] using hh)
  simpa using B.step (hab ht) hd (t := 1) (by simp)

variable [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

/-- Budget with a reparameterization. -/
theorem Budget.warp {B : Tile 𝓡} (h : Budget a b m A) (ho : B.dom.OrdConnected)
    (hf : Across f x B.dom) (hg : Warp φ x B.dom) (ha : a ∈ B.dom) (hb : b ∈ B.dom)
    (hj : ∀ t ∈ uIcc a b, Jac φ D x t)
    (hk : ∀ t ∈ uIcc a b, JetBound D (fun y => f y (φ y t)) x (m t)) :
    JetBound D (fun y => intervalIntegral (φ y a) (φ y b) (f y)) x A := by
  let F (y t) := deriv (φ y) t • f y (φ y t)
  have hab := ho.uIcc_subset ha hb
  have hev := hg.eventually_maps hab
  have hF : Across F x (uIcc a b) := by
    obtain ⟨S, hS, hx, hf⟩ := hf
    obtain ⟨T, hT, hy, hr⟩ := hg.reg
    let U := S ∩ T ∩ {y | MapsTo (φ y) (uIcc a b) B.dom}
    have hUT : U ×ˢ uIcc a b ⊆ T ×ˢ B.dom := prod_mono (fun _ hu => hu.1.2) hab
    refine .of_mem (inter_mem (inter_mem (hS.mem_nhds hx) (hT.mem_nhds hy)) hev)
      (((regularOn_deriv (hT.prod B.isOpen) hr).mono hUT).smul ?_)
    exact hf.comp (RegularOn.id.fst.prod (hr.mono hUT)) fun _ hp => ⟨hp.1.1.1, hp.1.2 hp.2⟩
  have hs' := hF.complete subset_rfl h fun t ht => by
    simpa only [one_mul] using (hj t ht).smul (hk t ht)
  refine hs'.congr ?_
  filter_upwards [hf.eventually, hg.reg.eventually, hev] with y hy hφ hm
  exact (intervalIntegral_substitution ho hy.ni (hφ.ni.mono hab) hm fun t ht =>
      (((hφ.diff t (hab ht)).differentiableAt
        (B.isOpen.mem_nhds (hab ht))).hasDerivAt.hasDerivWithinAt)).symm

end

/-!
### Partial integrals

A method of estimating a parameter integral with moving endpoint.
We pay for derivative corrections by comparing with the integral
to a convenient endpoint (say, fixed). On the straight interpolation
we then only need jets at collapsed length.
-/

variable {B r : ℝ}

namespace Across

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X] [ModelVectorSpace Y Y₀]

/-- Correction by a collapsed integration interval. -/
theorem correct {p q : X → 𝓡}
    (hf : Across f x I) (ho : IsOpen I) (hi : I.OrdConnected) (ha : a ∈ I)
    (hc : JetBound D (fun y => intervalIntegral a (p y) (f y)) x A)
    (hx : q x ∈ I) (he : p x = q x)
    (hp : CJetOffset D p x r) (hq : CJetOffset D q x r)
    (hk : ∀ t ∈ uIcc 0 1, JetBound D (fun y => f y (p y + t * (q y - p y))) x B) :
    JetBound D (fun y => intervalIntegral a (q y) (f y)) x (max A (r * B)) := by
  have hg := hp.reg.prod hq.reg
  have hv : ∀ᶠ y in 𝓝 x, p y ∈ I ∧ q y ∈ I :=
    hg.diff.continuousAt ((ho.prod ho).mem_nhds ⟨he.symm ▸ hx, hx⟩)
  let g y t := f y (p y + t * (q y - p y))
  have hg' : Across g x (uIcc 0 1) := by
    obtain ⟨S, hS, hx, hf⟩ := hf
    obtain ⟨T, hT, hx', hg⟩ := hg
    refine of_mem (inter_mem (inter_mem (hS.mem_nhds hx) (hT.mem_nhds hx')) hv) ?_
    refine hf.comp (f := fun z : X × 𝓡 => (z.1, p z.1 + z.2 * (q z.1 - p z.1)))
      (RegularOn.id.fst.prod ?_)
      (fun _ h => ⟨h.1.1.1, hi.convex.add_smul_sub_mem (𝕜 := 𝓡) h.1.2.1 h.1.2.2
        ((uIcc_of_le (zero_le_one (α := 𝓡))) ▸ h.2)⟩)
    exact (hg.fst.comp RegularOn.id.fst (fun _ h => h.1.1.2)).add
      (RegularOn.id.snd.mul ((hg.snd.sub hg.fst).comp RegularOn.id.fst (fun _ h => h.1.1.2)))
  have hh := hg'.complete subset_rfl (Budget.const _ _ (hk 0 left_mem_uIcc).nonneg) hk
  rw [sub_zero, norm_one, one_mul] at hh
  have hd := hq.sub hp
  rw [max_self] at hd
  refine (hc.add ((hd.cjet (by simpa [he] using hd.nonneg)).smul hh)).congr ?_
  filter_upwards [hf.eventually, hv] with y hr hv
  have hy := hr.ni
  rw [← hy.intervalIntegral_adjacent hi ha hv.1 hv.2,
    intervalIntegral_unit (hy.mono (hi.uIcc_subset hv.1 hv.2))]

theorem endpt (hf : Across f x I) (ho : IsOpen I) (hi : I.OrdConnected)
    (ha : a ∈ I) (hb : b ∈ I) (hm : Budget a b m A) (hD : 0 ∈ D) (hr : 0 ≤ r)
    (hk : ∀ t ∈ uIcc a b,
      JetBound (D ×ˢ {d | ‖d‖ ≤ r}) (Function.uncurry f) (x, t) (m t)) :
    JetBound (D ×ˢ {d | ‖d‖ ≤ r}) (fun p => intervalIntegral a p.2 (f p.1))
      (x, b) (max A (r * m b)) := by
  have hz : (0 : 𝓡) ∈ {d | ‖d‖ ≤ r} := by simp [hr]
  have hj := PositiveOrderJetBound.id (x := (x, b))
    (show 0 ∈ D ×ˢ {d | ‖d‖ ≤ r} from ⟨hD, hz⟩) subset_rfl
  have h := hf.comp (u := (x, b)) RegularAt.id.fst rfl
  refine h.correct (p := fun _ => b) (q := Prod.snd) ho hi ha
    (h.complete (hi.uIcc_subset ha hb) hm ?_) hb rfl ((CJetOffset.const _).mono hr)
    (hj.snd.toOffset hr) ?_
  · intro t ht
    exact (hk t ht).comp (x := (x, b)) (f := fun p => (p.1, t))
      (hj.fst.prod (.const _ hz))
  · intro t ht
    have hj' := (((hj.snd.toOffset hr).sub_const b).const_mul t).const_add b
    rw [uIcc_of_le zero_le_one] at ht
    have hm : ‖t‖ ≤ 1 := by simpa using norm_mono ht.1 ht.2
    refine JetBound.comp (g := Function.uncurry f) ?_
      (hj.fst.prod (hj'.mono (mul_le_of_le_one_left hr hm)).toMap)
    simpa using hk b right_mem_uIcc

end Across
end

/-!
## Concentration
For the long-flight estimates.

The kernel estimate behind long-flight mixing. The usual inverse-distance
budget works in one sector (one centered half-turn in either direction).
Then charge complete turns using periodicity.
-/

variable {p : 𝓡}

private theorem turns (hp : 0 < p) {f : 𝓡 → 𝓡} (hf : NearlyInternal f)
    (per : Function.Periodic f p)
    (a : 𝓡) (h : ∀ x ∈ Icc a (a+p), ‖intervalIntegral a x f‖ ≤ 1)
    (l r : 𝓡) : ‖intervalIntegral l r f‖ ≤ max 1 (‖r-l‖ / ‖p‖) := by
  have n (x y) := hf.mono (subset_univ (uIcc x y))
  let m := intervalIntegral 0 p f / p
  have e : p * m = intervalIntegral 0 p f := mul_div_cancel₀ _ hp.ne'
  have charge (x) : ‖x*m‖ ≤ ‖x‖ / ‖p‖ := by
    rw [le_div_iff₀ (norm_pos_iff.mpr hp.ne'), ← norm_mul, mul_assoc,
      mul_comm m p, e, ← intervalIntegral_period hf per a, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h _ ⟨le_add_of_nonneg_right hp.le, le_rfl⟩)
  let g (x) := intervalIntegral a x f - (x-a)*m
  have k (x y) : g y - g x = intervalIntegral x y f - (y-x)*m := by
    dsimp only [g]
    rw [← intervalIntegral_add_adjacent (n a x) (n x y)]
    ring
  have pg : Function.Periodic g p := by
    intro x
    rw [← sub_eq_zero, k, intervalIntegral_period hf per, add_sub_cancel_left, e, sub_self]
  have ng : NearlyInternal g :=
    (NearlyInternalOn.ci (F := fun _ => f) (hf.after NearlyInternalOn.id.snd) (.const a) .id).sub
      ((NearlyInternalOn.id.sub (.const a)).mul (.const m))
  have one (x) : ‖g x‖ ≤ 1 := by
    obtain ⟨y, ⟨lo, hi⟩, hy⟩ := exists_Ico_period ng pg hp a x
    rw [hy]
    refine um_sub (h y ⟨lo, hi.le⟩) ?_
    refine (charge _).trans ((div_le_one (norm_pos_iff.mpr hp.ne')).mpr ?_)
    exact norm_mono (sub_nonneg.mpr lo) (sub_le_iff_le_add'.mpr hi.le)
  rw [← eq_sub_iff_add_eq.mp (k l r)]
  exact um_add' (um_sub (one r) (one l)) (charge _)

private theorem central (hp : 0 < p) (x : 𝓡) (hx : x ∈ Icc (-(p/2)) (-(p/2)+p)) :
    ‖cbar p x‖ = ‖x‖ := by
  obtain ⟨lo, hi⟩ := hx
  rcases hi.eq_or_lt with rfl | lt
  · have h : -(p/2) ∈ Ico (-(p/2)) (p/2) :=
      ⟨le_rfl, neg_lt_self (half_pos hp)⟩
    rw [cbar_periodic hp.le, cbar_of_mem h, norm_neg, show -(p/2)+p = p/2 by ring]
  · rw [show -(p/2)+p = p/2 by ring] at lt
    rw [cbar_of_mem ⟨lo, lt⟩]

private theorem sector_bound (hp : 0 ≤ p) {f : 𝓡 → 𝓡} (hf : NearlyInternal f)
    (per : Function.Periodic f p)
    (h : ∀ x, ‖cbar p x‖ * ‖f x‖ ≤ 1)
    (l r : 𝓡) : ‖intervalIntegral l r f‖ ≤ max 1 (‖r - l‖ / ‖p‖) := by
  have k (a b) (h' : ∀ x ∈ uIcc a b, ‖cbar p x‖ = ‖x‖) :
      ‖intervalIntegral a b f‖ ≤ 1 :=
    norm_intervalIntegral_le_of_center (hf.mono (subset_univ _)) 0 (fun x hx => by
      simpa only [h' x hx, sub_zero] using h x)
  rcases hp.eq_or_lt with rfl | hp
  · exact le_max_of_le_left (k l r (by simp))
  refine turns hp hf per (-(p/2)) (fun x hx => k _ _ ?_) l r
  rw [uIcc_of_le hx.1]
  exact fun y hy => central hp y ⟨hy.1, hy.2.trans hx.2⟩

/-- Inverse-distance profile repeated each turn (period zero: one profile; division by
zero yields zero). -/
theorem Budget.sectors (hp : 0 ≤ p) (l r b : 𝓡) {d : 𝓡} (hd : d ≠ 0) {R : ℝ} (hR : 0 < R) :
    Budget l r (fun x => (Max.max R ‖cbar p (b+x*d)‖)⁻¹)
      (Max.max 1 (‖r-l‖ * ‖d‖ / ‖p‖) / ‖d‖) := by
  obtain ⟨z, hz, nz⟩ := exists_col_pos hR
  let w (x) := Max.max z |cbar p x|
  have pos (x) : 0 < w x := hz.trans_le (le_max_left ..)
  have n (x) : ‖w x‖ = Max.max R ‖cbar p x‖ := by
    rw [← nz, ← norm_abs_eq_norm (cbar p x)]
    have h : MonotoneOn (@norm 𝓡 _) (Ici 0) := fun _ ha _ _ => norm_mono ha
    exact h.map_max hz.le (abs_nonneg _)
  let f (x) := (w x)⁻¹
  have ni : NearlyInternal f :=
    ((NearlyInternalOn.const z).max (ni_abs_cbar p)).inv (fun x _ => (pos x).ne')
  have per : Function.Periodic f p := (cbar_periodic hp).comp (fun x => (Max.max z |x|)⁻¹)
  have gain x : ‖cbar p x‖ * ‖f x‖ ≤ 1 := by
    dsimp only [f]
    rw [norm_inv, n, ← div_eq_mul_inv]
    exact (div_le_one (hR.trans_le (le_max_left ..))).mpr (le_max_right ..)
  refine ⟨_,
    ni.after ((NearlyInternalOn.const b).add (NearlyInternalOn.id.mul (.const d))), ?_, ?_⟩
  · intro x _
    exact ⟨(inv_pos.mpr (pos _)).le, by dsimp only [f]; rw [norm_inv, n]⟩
  · rw [le_div_iff₀' (norm_pos_iff.mpr hd), ← norm_smul,
      intervalIntegral_affine (ni.mono (subset_univ _))]
    simpa only [add_sub_add_left_eq_sub, ← sub_mul, norm_mul] using
      sector_bound hp ni per gain (b+l*d) (b+r*d)

variable {l r : 𝓡} {w : 𝓡 → ℝ} {A : ℝ}

/-- A regularized inverse-distance pointwise estimate suffices for an integral
budget (valuation absorbs the log cost). -/
theorem Budget.decay (x₀ : 𝓡) (R : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (h : ∀ x ∈ uIcc l r, Max.max R ‖x - x₀‖ * w x ≤ A) : Budget l r w A := by
  have kern : Budget l r (fun x => (Max.max R ‖x - x₀‖)⁻¹) 1 := by
    simpa [add_comm (-x₀), sub_eq_add_neg] using
      Budget.sectors (le_refl 0) l r (-x₀) one_ne_zero hR
  have hk := kern.mul_const hA
  rw [one_mul] at hk
  exact hk.of_le fun x hx =>
    (le_inv_mul_iff₀ (hR.trans_le (le_max_left ..))).mpr (h x hx)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
