module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Blend

/-!
Deduce motion/lights from sector blending and an enveloping flag.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon
open Polar Coh Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Zonal] {G : Type} [AddCommGroup G] {D d : ℕ} {σ : Type}

/-- A sector candidate from a lens and a grid. -/
def Lens.sector (L : Lens W G d) (w : ℝ) {n : ℕ} {U : Type} [AddCommGroup U]
    (e : Grid G n U) (t : Fin d → G) : Sector W (Fin d → U) where
  E := L.L
  part u := L.rect (site e t u) (fun _ => w / (n:ℝ)^2)

/-- The sectors are uniformly spanning. -/
structure Lens.Stacks (L : Lens W G d) (D : ℕ) (w : ℝ) : Prop where
  grid {n : ℕ} [NeZero n] {U : Type} [AddCommGroup U] [Fintype U]
    (e : Grid G n U) (hn : n ∣ D) (t : Fin d → G) : (L.sector w e t).Even

def Lens.Envelops (L : Lens W G d) (J w : ℝ) (A : W.C.Ob)
    (S : Set (Fin d → G)) (x : (Fin d → G) → Fl W) (F : Fl W) : Prop :=
  ∀ a ∈ Set.Ioc 0 0.1, ∀ g ∈ S, ∀ t : Fin d → ℝ, (∀ i, 0 < t i) → ∑ i, t i ≤ a →
    ∀ s, let K := (x g).cut s * L.rect g t
      K ≤ F.cut (s - loss J d w a) ∧
      (-1 ≤ s → loss J d w a ≤ 1 → W.Affordable (A * L.L) 3 K)

/-- One envelope simultaneously handles all rectangle depths. -/
structure Lens.Illuminates (L : Lens W G d) (J w : ℝ) (p : Polar W G D σ) : Prop where
  stacksGrid : L.Stacks D w
  envelop {q A b S} {x : (Fin d → G) → σ → Fl W} (hx : p.Glows q A b S x) :
    ∃ F : Fl W, F.host = W.H (A * L.L) ∧ F.mean ≤ eta q J d b w ∧
      L.Envelops J w A S (fun g => p.P A (x g)) F

namespace Lens.Illuminates
variable [BackAPI] {L : Lens W G d} {J w : ℝ} {p : Polar W G D σ}
variable (h : L.Illuminates J w p) (hp : p.P.Valid) (hJ : 1 ≤ J) (hw : 1 ≤ w)
include h hp hJ hw

private lemma below {q A b S} {x : (Fin d → G) → σ → Fl W}
    (hx : p.Glows q A b S x)
    {n : ℕ} [NeZero n] {U : Type} [AddCommGroup U] [Fintype U]
    (e : Grid G n U) (hn : n ∣ D) (hg : depth d w n ∈ Set.Ioc 0 0.1) :
    ∃ Y : Fl W, Y.mean ≤ fee q J d b w n ∧
      L.Envelops J w A S (fun g => p.P A (x g)) Y ∧
      ∀ t, (∀ u, site e t u ∈ S) →
        Blend.Below A (L.sector w e t) (fun u => p.P A (x (site e t u))) Y := by
  obtain ⟨F,hF,hm,env⟩ := h.envelop hx
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hx.dpos
  have nn := loss_nonneg (zero_le_one.trans hJ) hd hw ⟨hg.1,hg.2.trans (by norm_num)⟩
  refine ⟨F.shift (loss J d w (depth d w n)), ?_, ?_, fun t hs => ?_⟩
  · have pos : 0 < (W.H (A * L.L)).rk := by
      rw [rk_H, r_mul]
      exact mul_pos hx.reg.pos (h.stacksGrid.grid e hn 0).pos
    rw [NFlag.mean_shift hF pos, fee]
    linarith
  · intro a ha g hg' t ht hsum s
    obtain ⟨le,af⟩ := env a ha g hg' t ht hsum s
    rw [NFlag.cut_shift]
    exact ⟨le.trans (F.anti (by linarith)), af⟩
  · refine {
      pos := hx.reg.pos
      even := h.stacksGrid.grid e hn t
      host := fun _ => hp.host (hx.good _).toFamily
      mean := fun _ => hp.mean (hx.good _)
      total := hF
      le := fun s => ?_ }
    rw [NFlag.cut_shift]
    refine Finset.sup_le fun u _ => ?_
    have : 0 < w := by linarith
    have hn0 : 0 < n := NeZero.pos _
    exact (env _ hg _ (hs u) (fun _ => w / (n:ℝ)^2) (fun _ => by positivity)
      (by simp [depth]) s).1

lemma motion : p.Motion J w d where
  transfer {_ _ _ _ _} hx {_} _ {_} _ _ e hn hg f ht hi t t' m m' hs hs' hm hm' := by
    obtain ⟨Y,hy,-,bl⟩ := h.below hp hJ hw hx e hn hg
    have h₁ := (abs_le.mp ((bl t hs).motion ht hi hm)).2
    have h₂ := (abs_le.mp ((bl t' hs').motion ht hi hm')).1
    simp only [sector] at h₁ h₂
    linarith

lemma lights [Fintype G] [Nonempty σ] [NeZero D] : p.Lights J w L where
  bound {q A b x} hx {a err} fit s θ hs _ thin := by
    let e : Grid G D G := Grid.top (p.c (Classical.ofNonempty)).kill_self
    obtain ⟨Y,hy,env,bl⟩ := h.below hp hJ hw hx e dvd_rfl fit.grid
    refine ⟨Y.cut (s - loss J d w a), ?_, ?_⟩
    · obtain ⟨r,hr,hr'⟩ := fit.small
      have hd : (1:ℝ) ≤ d := by exact_mod_cast hx.dpos
      have nn := loss_nonneg (zero_le_one.trans hJ) hd hw ⟨fit.deep.1,fit.deep.2.trans (by norm_num)⟩
      have hcut := bl 0 (fun _ => Set.mem_univ _)
      apply (hcut.bound hr (θ := θ + (1e-21:ℝ)⁻¹ * (loss J d w a + r)) ?_).trans
      · have pos : 0 < W.r (A * L.L) := by
          rw [r_mul]
          exact mul_pos hx.reg.pos hcut.even.pos
        apply mul_le_mul_of_nonneg_left _ pos.le
        rw [add_assoc]
        exact add_le_add le_rfl ((add_le_add le_rfl (div_le_div_of_nonneg_right hy hr.le)).trans hr')
      · intro i
        rw [sub_sub]
        exact thin _ _ (add_nonneg nn hr.le)
    · intro g t ht ht'
      obtain ⟨le,af⟩ := env _ fit.deep g (Set.mem_univ _) t ht ht' s
      exact ⟨af hs fit.low,le⟩

end Lens.Illuminates
end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
