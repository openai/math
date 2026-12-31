module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull

-- internal

/-!
# Symbols along points and changes of variables

Symbol comparisons used particularly for [V] L–N. E.g., for tensors
with estimates on varying domains we can compare pullbacks by two
nearby charts, using comparisons at corresponding points (rather
than assuming a common neighborhood of estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false
open scoped Accelerate

public section
open scoped EO

variable {E F H ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {G : Gauge} {k : ℕ∞} {f f' : ℋ (E → F)} {x y : ℋ E}
  {c : ℋ (ι → ℝ)} {s : ℋ ℝ}

-- Unmasked versions of the rules.

/-- Post-compose a unit-drift symbol by a fixed function regular at the limit. -/
theorem Drift.along_cv [FiniteDimensional ℝ F] {g : F → H} {a : F}
    (hf : G.Drift k f x c 1) (hg : CAt k g a) (hx : Cv (f x) a) :
    G.Sym k (g ∘ f) x c 1 := /-impl-/
  hf.post_smooth_cv hx hg

/-- If two such symbols converge in value to the same limit, an
estimate on their difference is preserved by post-composition
(given one extra derivative). -/
theorem Sym.along_sub [FiniteDimensional ℝ F] [CompleteSpace H]
    {g : F → H} {a : F} (h : G.Sym k (f' - f) x c s)
    (hf : G.Drift k f x c 1) (hf' : G.Drift k f' x c 1)
    (hg : CAt (k+1) g a) (hx : Cv (f x) a) (hx' : Cv (f' x) a) :
    G.Sym k (g ∘ f' - g ∘ f) x c s := /-impl-/
  Sym.compare_cv h hf' hf hx' hx hg

theorem Sym.along_move (h : G.Sym k f x c s) (he : Ev (x = y)) :
    G.Sym k f y c s := /-impl-/
  ⟨fun n hn => by evt [he, h.uc _ hn] with e h; rwa [← e],
    fun w hw hm => (h.bound w hw hm).congr (by evt [he]; rw [he])⟩

theorem Sym.along_trans {f'' : ℋ (E → F)} (h : G.Sym k (f - f') x c s)
    (h' : G.Sym k (f' - f'') x c s) : G.Sym k (f - f'') x c s := /-impl-/ by
  simpa only [Pi.sub_apply, sub_add_sub_cancel] using! h.add h'

theorem Sym.along_add (h : G.Sym k (f - f') x c s) (h' : G.Sym k f' x c s) :
    G.Sym k f x c s := /-impl-/ by
  simpa only [Pi.sub_apply, sub_add_cancel] using h.add h'

-- Convenient versions with unit cost and no mask.

theorem Sym.along_bound (h : G.Sym k f x 1 s) (w : List ι) (hw : w.length ≤ k) :
    G.Dom (pds w f x) s := /-impl-/
  h.bound_one w hw

theorem Sym.along_mk (hu : UCAt k f x)
    (hb : ∀ w : List ι, w.length ≤ k → G.Dom (pds w f x) s) :
    G.Sym k f x 1 s := /-impl-/
  .of_one_cost hu fun w hw _ => hb w hw

variable {K : Scale}

theorem Sym.along_bd {b : ℝ} (h : K.g.Sym k f x 1 (K.val ^ b))
    (w : List ι) (hw : w.length ≤ k) :
    K.Bd b (pds w f x) := /-impl-/
  Scale.bd_iff_dom.mpr (h.along_bound w hw)

/-!
## Tensor pullback
-/

open ER

section

-- After composition with the chart but before applying its Jacobian.

variable {d e : ℕ} {m : Mask ι} {t r : ℋ ℝ}
  {g h : ℋ (E → Mat d)} {A B : ℋ (E → Mat d e)}

/-- No loss for a bounded matrix. -/
theorem Sym.pull_bounded (hg : G.Sym k g x c s m) (hA : G.Sym k A x c 1 m) :
    G.Sym k (fun y => (g y).pull (A y)) x c s m := /-impl-/ by
  simpa only [mul_one, one_mul] using hg.pull hA

/-- Changing the pullback matrix. -/
theorem Sym.pull_change_bounded (hg : G.Sym k g x c s m)
    (hA : G.Sym k A x c 1 m) (hB : G.Sym k B x c 1 m)
    (hd : G.Sym k (A - B) x c t m) :
    G.Sym k (fun y => (g y).pull (A y) - (g y).pull (B y)) x c (s*t) m := /-impl-/ by
  have i := hA.tp.mm (hg.mm hd)
  have j := hd.tp.mm (hg.mm hB)
  simp only [one_mul, mul_one] at i j
  have j' := j.mono (Dom.refl.congr_right (Ev.all (mul_comm t s)))
  simpa only [Pi.sub_apply, Mat.mm_sub, Mat.tp_sub, Mat.sub_mm, sub_add_sub_cancel] using!
    i.add j'

/-- Changing both inputs. -/
theorem Sym.pull_delta_bounded (hgap : G.Sym k (g - h) x c r m)
    (hh : G.Sym k h x c s m) (hA : G.Sym k A x c 1 m) (hB : G.Sym k B x c 1 m)
    (hd : G.Sym k (A - B) x c t m) (hr : G.Dom (s*t) r) :
    G.Sym k (fun y => (g y).pull (A y) - (h y).pull (B y)) x c r m := /-impl-/ by
  have i := hgap.pull_bounded hA
  have j := (hh.pull_change_bounded hA hB hd).mono hr
  simpa only [Pi.sub_apply, Mat.sub_pull, sub_add_sub_cancel] using! i.add j

end

theorem Sym.along_unpack {a : ℋ (E → Ten ℝ)} (h : G.Sym k a x c s) :
    G.Sym k (unpack ∘ a) x c s := /-impl-/
  h.clm unpackCLM

theorem Sym.along_pack {a : ℋ (E → Mat 4)} (h : G.Sym k a x c s) :
    G.Sym k (pack ∘ a) x c s := /-impl-/
  h.clm packCLM

variable {φ ψ : ℋ VecF} {p : ℋ (X 4)} {u v : ℋ TenF} {l : ℕ∞}

theorem Sym.along_pull (h : G.Sym k u (φ p) 1 s)
    (hφ : G.Drift l φ p 1 1) (hk : k+1 ≤ l) :
    G.Sym k (pullTen φ u) p 1 s := /-impl-/ by
  have H := h.comp (hφ.lower (by enat_omega)).fits_one
  exact (H.along_unpack.pull_bounded (hφ.along_jac hk)).along_pack

/-- Compare pullbacks via a bound on the tensor components' difference
at corresponding points, and drift bounds on the charts and their
difference. -/
theorem Sym.along_pull_sub {a b : ℋ ℝ}
    (h : G.Sym k (u ∘ φ - v ∘ ψ) p 1 s)
    (hv : G.Sym k (v ∘ ψ) p 1 a)
    (hφ : G.Drift l φ p 1 1) (hψ : G.Drift l ψ p 1 1)
    (he : G.Drift l (φ - ψ) p 1 b)
    (hk : k+1 ≤ l) (hab : G.Dom (a*b) s) :
    G.Sym k (pullTen φ u - pullTen ψ v) p 1 s := /-impl-/ by
  have A := hφ.along_jac hk
  have B := hψ.along_jac hk
  have J := he.along_jac_sub hψ.uc hk
  have gap : G.Sym k ((unpack ∘ u ∘ φ) - (unpack ∘ v ∘ ψ)) p 1 s := by
    simpa only [Function.comp_def, Pi.sub_apply, unpack_sub] using! h.along_unpack
  have S := (gap.pull_delta_bounded hv.along_unpack A B J hab).along_pack
  simpa only [Function.comp_def, pack_sub] using! S

theorem Sym.along_unpull (h : G.Sym k (pullTen φ u) p 1 s)
    (hψ : G.Drift l ψ (φ p) 1 1) (hk : k+1 ≤ l)
    (hφ : Ev (Differentiable ℝ φ))
    (hli : Ev (Function.LeftInverse ψ φ)) (hri : Ev (Function.RightInverse ψ φ)) :
    G.Sym k u (φ p) 1 s := /-impl-/ by
  refine ((h.along_move (hli.mono fun h => (h _).symm)).along_pull hψ hk).congr ?_
  evt [hφ, hri, hψ.uc 1 (by enat_omega)] with hφ hr hψ
  filter_upwards [hψ.ev_nat] with _ hy
  rw [← pullTen_comp (hφ _) (hy.diff le_rfl),
    show φ ∘ ψ = id from funext hr, pullTen_id]

/-- To compare `u` to `w`, work via `v` in two charts:
`u` and `v` compare on pullback; `w` and `v` compare in components
after composition. We need `φ` invertible, and the drift charge
for the chart change, times the component charge, within target. -/
theorem Sym.along_transfer {a b : ℋ ℝ} {χ : ℋ VecF} {w : ℋ TenF}
    (hu : G.Sym k (pullTen φ u - pullTen χ v) p 1 s)
    (hw : G.Sym k (w ∘ φ - v ∘ χ) p 1 s)
    (hv : G.Sym k (v ∘ χ) p 1 a)
    (hφ : G.Drift l φ p 1 1) (hχ : G.Drift l χ p 1 1)
    (he : G.Drift l (φ - χ) p 1 b)
    (hψ : G.Drift l ψ (φ p) 1 1)
    (hd : Ev (Differentiable ℝ φ))
    (hli : Ev (Function.LeftInverse ψ φ)) (hri : Ev (Function.RightInverse ψ φ))
    (hk : k+1 ≤ l) (hab : G.Dom (a*b) s) :
    G.Sym k (u - w) (φ p) 1 s := /-impl-/ by
  refine Sym.along_unpull ?_ hψ hk hd hli hri
  have h := hw.along_pull_sub hv hφ hχ he hk hab
  simpa only [Pi.sub_apply, pullTen_sub, sub_sub_sub_cancel_right] using! hu.sub h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
