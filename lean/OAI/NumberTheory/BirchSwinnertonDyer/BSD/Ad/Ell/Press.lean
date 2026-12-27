module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Paper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell.HeatScale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.D2
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Api
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy

/-!
# Energy comparison, finite window

Compare heat iterates against the trial, after mask and doubling.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.Ell

open RS RS.Modular CAT Surgery
open scoped Real NNReal UpperHalfPlane

section

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
  {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

private lemma double_energy {t : X → X → Y} (hp : W.Preserves₂ t) (ht : IsTensor t)
    {f} (hf : arena.Reg f) :
    arena.Reg (fun z => t (f z) (f z)) ∧ arena.J (fun z => t (f z) (f z)) = 2*arena.J f := by
  rw [two_mul]
  have h := fun x x' y y' => ht.dist_sq x y x' y'
  exact ⟨(hf.prodMk hf).post (W.tensor_lip h), hf.J_tensor hf hp h⟩

private lemma heat_push {p C B ε L δ k r D : ℝ} (hL : 2 ≤ L)
    (pay : PaysHeat p Surgery.fee coeff C B ε L δ k r)
    {i : X → Y} (hp : W.Preserves i) (hi : Isometry i)
    {F b} (hF : arena.Reg F) {K} (kl : LipschitzWith K F)
    (hb : arena.Reg b) (jb : arena.J b ≤ B)
    (db : ∀ z, dist (F z) (b z) ≤ D+B*√r)
    {ψ} (hψ : arena.Reg ψ) (jψ : arena.J ψ ≤ p/k)
    (core : ∀ z ∉ arena.tail L, dist (i (F z)) (ψ z) ≤ D + δ*√r)
    (T : ℕ) :
    d2sq (prox T F) F + T * arena.J (prox T F) ≤ ε*r + C*(D^2 + T/k) := by
  have hf := hF.post hi.lipschitzWith
  have hf' := hi.lipschitzWith.comp kl
  have ev := prox_evi hf' hf hψ T
  have reg := prox_reg hf' hf T
  have hard := hardy hf hψ (hb.post hi.lipschitzWith) hL core
    (fun z => (hi.dist_eq ..).trans_le (db z))
  have goal := pay.bound D T (by positivity) (d2sq_nonneg ..) (d2sq_triangle reg hf hψ)
    hard ev jψ ((hb.J_isometry hp hi).trans_le jb) reg.J_nonneg
  rw [(cool_finite kl hF).prox_comp hp hi, (prox_reg kl hF T).J_isometry hp hi] at goal
  simpa only [d2sq,d2measure, Function.comp_apply,hi.dist_eq] using goal

end


namespace Layer
open World Neb

/-- Finite-band heat inequality. -/
@[expose] def Discount (l : Layer) (S : World) (H C B B' ε : ℝ) : Prop :=
  ∀ F b : ℍ → l.Wide S, arena.Reg F → (∃ K, LipschitzWith K F) →
    arena.Reg b → arena.J b ≤ B →
    ∀ D : ℝ, (∀ z, dist (F z) (b z) ≤ D+B*√S.r) →
    (∀ s : Sheet H, ∃ x, l.Aims S s x B' ∧ dist (F s.point) (Sky.pairBand l.duo x x) ≤ D) →
    ∀ T : ℕ, d2sq (prox T F) F + T * arena.J (prox T F) ≤ ε*S.r + C*(D^2 + T/S.k)

private lemma discount {l : Layer} {S : World} {H L C B B' ε p δ : ℝ} (hL : 2 ≤ L)
    (cov : ∀ z ∉ arena.tail L, ∃ s : Sheet H, s.point = z)
    (pay : PaysHeat (2*p) Surgery.fee coeff C B ε L δ S.k S.r)
    (lock : l.Locks S H B' (δ/2)) {ψ} (hum : l.Hums S L p ψ) :
    l.Discount S H C B B' ε := by
  obtain ⟨f,hf,h⟩ := lock.print hum
  have rg := hum.reg.post hf.lip
  have jg := hum.reg.J_contracts hf
  obtain ⟨ru,ju⟩ := double_energy preserves_couple isTensor_couple rg
  rintro F b hF ⟨K,kl⟩ hb jb D db hd
  refine heat_push hL pay (l.preserves_showTwo S) (l.isometry_showTwo S) hF kl hb jb db ru ?_ ?_
  · rw [ju,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (jg.trans hum.budget) (by norm_num)
  · intro z hz
    obtain ⟨s,rfl⟩ := cov z hz
    obtain ⟨x,hx,d⟩ := hd s
    apply (dist_triangle _ (l.showTwo S (Sky.pairBand l.duo x x)) _).trans
    rw [(l.isometry_showTwo S).dist_eq]
    exact add_le_add d ((h s hz x hx).trans_eq (by ring))


/-- Discount for every sufficiently wide window. -/
theorem press :
    ∃ C > 0, ∀ (B : ℝ), ∀ ε > 0, ∃ H, ∀ B', ∃ k₀,
      ∀ S : World, k₀ ≤ S.k → ∀ l : Layer, S.k = l.P^2 → 2*l.p ≤ l.h →
        l.Discount S H C B B' ε := by
  obtain ⟨p,hp,trial⟩ := trial
  obtain ⟨C,hC,h⟩ := chooseHeat (by positivity : 0 < 2*p) fee_pos coeff_pos
  refine ⟨C,hC,fun B ε he => ?_⟩
  obtain ⟨L,hL,δ,hδ,r,hr⟩ := h B ε he
  obtain ⟨H,cov⟩ := sheets_cover hL.le
  obtain ⟨k₁,h₁⟩ := large_r r
  obtain ⟨k₂,h₂⟩ := trial L hL.le
  refine ⟨H,fun B' => ?_⟩
  obtain ⟨k₃,h₃⟩ := locks H B' (half_pos hδ)
  refine ⟨max k₁ (max k₂ k₃), fun S hk l eq wide => ?_⟩
  rw [max_le_iff,max_le_iff] at hk
  obtain ⟨ψ,hψ⟩ := h₂ S hk.2.1 l (l.lit S)
  exact discount hL.le cov (hr _ _ (h₁ S hk.1) (by exact_mod_cast S.hk))
    (h₃ S hk.2.2 l eq wide) hψ

end Layer
end BSD.Ad.Ell

namespace BSD.Ad.Ell
open _root_.Matrix Matrix World RS RS.Modular _root_.Filter Filter
open scoped MatrixGroups UpperHalfPlane Real

variable {S : World}

private abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ

-- Pad representation law and compatible frame action
private lemma perm_act {b} (A : S.Pad .unit (Fin 2)) {u v : Plane}
    (h : FitsBands u b b) (hv : v.det = 1) :
    ((A.act v).view b).perm h.map.toEquiv = (A.act (u*v)).view b := by
  rw [Pad.act_mul h.det (by rw [hv]; exact one_ne_zero)]
  exact (Pad.view_act h _).symm

private lemma aims {A : S.Pad .unit (Fin 2)} {H B : ℝ}
    (ha : A.Passes (ell UpperHalfPlane.I).toLinearMap (frames H) S.r B) :
    ∀ᶠ n : ℕ in atTop, ∀ l : Layer, l.h = n → ∀ s : Sheet H,
      l.Aims S s ((A.act (labelSL s.spin).val).view l.bs) B := by
  filter_upwards [ha] with n hn
  rintro l rfl s
  dsimp only [Layer.Aims]
  rw [perm_act A _ (labelSL s.spin).property, s.change_spin]
  exact ⟨((A.act s.frame).caps_view l.bs).lower, (hn _ s.frame_mem).symm⟩

variable {A : S.Pad .unit (Fin 2)} {F b : ℍ → S.Pad .unit (Fin 2 ⊕ Fin 2)}
  {D M H : ℝ}

private lemma Tether.view (h : Tether A F D) (l : Layer) (s : Sheet H) :
    let x := (A.act (labelSL s.spin).val).view l.bs
    dist ((F s.point).view l.duo) (Sky.pairBand l.duo x x) ≤ D := by
  let a := A.act (labelSL s.spin).val
  change dist _ (Sky.pairBand l.duo (a.view _) (a.view _)) ≤ _
  have hk := (Pad.lipschitz_view l.duo).dist_le_mul (F s.point) (a.ten a)
  rw [Pad.view_ten,NNReal.coe_one,one_mul] at hk
  exact hk.trans (by rw [← s.spin_smul]; exact h s.spin)

private lemma Tether.compare (h : Tether A F D) (hb : Tether A b M) (n : ℕ) (z : ℍ) :
    dist ((F z).view (window _ n)) ((b z).view (window _ n)) ≤ D+M := by
  have hk := (Pad.lipschitz_view (window _ n)).dist_le_mul (F z) (b z)
  rw [NNReal.coe_one,one_mul] at hk
  apply hk.trans
  rw [← UpperHalfPlane.toSL2R_smul_I z]
  exact (dist_triangle_right ..).trans (add_le_add (h z.toSL2R) (hb z.toSL2R))


theorem preheat :
    ∃ C > 0, ∀ (B : ℝ), ∀ ε > 0, ∃ K : Set (Matrix (Fin 2) (Fin 2) ℝ),
    IsCompact K ∧ (∀ g ∈ K, g.det = 1) ∧
    ∀ B', ∃ k₀, ∀ (S : World), k₀ ≤ S.k → (∃ p : ℕ, S.k = (2^p)^2) →
      ∀ A : S.Pad .unit (Fin 2), A.Passes (ell UpperHalfPlane.I).toLinearMap K S.r B' →
      ∀ F b D, Tether A F D → Tether A b (B*√S.r) →
      ∀ᶠ n in atTop,
        let F' := Pad.view (window _ n) ∘ F
        let b' := Pad.view (window _ n) ∘ b
        arena.Reg F' → (∃ L, LipschitzWith L F') →
        arena.Reg b' → arena.J b' ≤ B →
        ∀ T : ℕ, d2sq (prox T F') F' + T * arena.J (prox T F') ≤ ε*S.r + C*(D^2 + T/S.k) := by
  obtain ⟨C,hC,h⟩ := Layer.press
  refine ⟨C,hC,fun B ε he => ?_⟩
  obtain ⟨H,h⟩ := h B ε he
  refine ⟨frames H,frames_compact _,fun _ h => frames_det h,fun B' => ?_⟩
  obtain ⟨k₀,h⟩ := h B'
  refine ⟨k₀,?_⟩
  rintro S hk ⟨p,hp⟩ A ha F b D hf hb
  filter_upwards [eventually_ge_atTop (2*p), aims ha] with n hn han
  intro F' b' rF lF rb jb
  let l : Layer := ⟨p,n,by omega⟩
  exact h S hk l hp hn F' b' rF lF rb jb D (hf.compare hb n)
    (fun s => ⟨_, han l rfl s, hf.view l s⟩)

/-- Transfer preheat to pads by widening windows. -/
theorem heat_impl : HeatBound := by
  obtain ⟨C,hC,h⟩ := preheat
  refine ⟨C,hC,fun B ε he => ?_⟩
  obtain ⟨K,hK,det,h⟩ := h B ε he
  refine ⟨K,hK,det,fun B' => ?_⟩
  obtain ⟨k,h⟩ := h B'
  refine ⟨k,?_⟩
  rintro S hk dy A ha F b D hf hb ρ σ vF ⟨L,kl⟩ vb jb T
  apply vF.mon.transfer kl (by positivity)
  filter_upwards [h S hk dy A ha F b D hf hb] with n hn
  exact hn (vF.reg_view _) ⟨_,(Pad.lipschitz_view _).comp kl⟩
    (vb.reg_view _) ((vb.J_view_le _).trans jb) T

end BSD.Ad.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
