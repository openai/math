module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Symbol differences and Taylor polynomials

* `sym_step`, `sym_difference`: first differences via Taylor.
* `sym_comp_sub`: differences after composition; `Drift` of the outer
  function on the segment suffices (match scales with `Fits`).
  For unit scales see `Sym.comp_sub_one`.
* `radPoly_map`: Taylor polynomial is a polynomial in the sense
  `Poly.Map`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology Set
open scoped FastAdditive

variable {E F D ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ]

theorem tape_zero_evalAt [Fintype ι] (f : E → F) (x y : E) :
    (tape 0 f x).evalAt x y = f x := by
  simp [Tape.evalAt, Tape.eval, HTape.eval, Tape.part, tape]

namespace Gauge

variable [Fintype ι]
  {P : Gauge} {x : ℋ E} {c : ℋ (ι → ℝ)} {r s : ℋ ℝ} {m : Mask ι} {k : ℕ∞}

theorem sym_step (H : ℋ (E × ℝ → F))
    (hh : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → UCAt (k+1) H (x, t))
    (hb : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      P.Sym k (fun z => deriv (fun u => H (z, u)) t) x c s m) :
    P.Sym k (fun z => H (z, 1) - H (z, 0)) x c s m := by
  have h := sym_path (n := 1) (g := fun z => z)
    (UCAt.of_ev (Ev.all contDiffAt_id)) hh hb
  simpa only [pathRem, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul] using! h

variable {a b : ℋ (E → D)} {f : ℋ (E → D → F)} {d : ℋ (κ → ℝ)}

theorem sym_difference [Fintype κ]
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) →
      UCAt (k+1) (Function.uncurry f) (x, b x+t • (a x-b x)))
    (hb : UCAt k b x) (hv : UCAt k (fun z => a z-b z) x)
    (ha : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 1) → ∀ i : κ,
      P.Sym k (fun z => Axes.coord i (a z-b z) • pd i (f z) (b z+t • (a z-b z))) x c s m) :
    P.Sym k (fun z => f z (a z) - f z (b z)) x c s m := by
  have h := sym_taylor_terms (n := 0) (c := c) (s := s) (m := m)
    (v := fun z => a z-b z) hf hb hv
    (fun t ht i => by simpa using! ha t ht (i 0))
  simpa only [tape_zero_evalAt, add_sub_cancel] using h

omit [Fintype ι] in
theorem Drift.smul_const {g : ℋ (E → F)} (hg : P.Drift k g x c s m)
    {t : ℋ ℝ} (ht : P.Dom t 1) : P.Drift k (fun z => t • g z) x c s m := by
  have hd : P.Dom (t • ContinuousLinearMap.id ℝ F) 1 := by
    simpa using ht.smul (Dom.const (ContinuousLinearMap.id ℝ F))
  simpa only [one_mul] using! hg.map hd

omit [Fintype ι] in
theorem Fits.line_mix (ha : P.Fits k a x c d m) (hb : P.Fits k b x c d m)
    {t : ℋ ℝ} (ht : P.Dom t 1) :
    P.Fits k (fun z => b z + t • (a z-b z)) x c d m := by
  refine hb.add (of_scaled ((ha.sub hb).uc.clm (t • ContinuousLinearMap.id ℝ D)) fun j => ?_)
  simp_rw [map_smul, mul_smul_comm]
  exact ((ha.sub hb).scaled j).smul_const ht

theorem sym_comp_sub [Fintype κ] {g : ℋ (D → F)} {e : ℋ (κ → ℝ)}
    (hg : ∀ y : ℋ D, Ev (y ∈ segment ℝ (b x) (a x)) → P.Drift (k+1) g y d s)
    (ha : P.Fits k a x c d m) (hb : P.Fits k b x c d m)
    (hd : ∀ j, P.Sym k (fun z => Axes.coord j (a z-b z)) x c (e j) m)
    (hr : ∀ j, P.Dom (e j * (s * d j)) r) :
    P.Sym k (fun z => g (a z) - g (b z)) x c r m := by
  have hg' (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 1)) : P.Drift (k+1) g (b x + t • (a x-b x)) d s :=
    hg _ (ht.mono fun h => by rw [segment_eq_image']; exact ⟨t, h, rfl⟩)
  refine sym_difference (f := fun _ => g) (a := a) ?_ hb.uc (ha.sub hb).uc ?_
  · intro t ht
    exact (hg' t ht).uc.comp (f := Prod.snd) (x := (x, b x+t • (a x-b x)))
      (UCAt.of_ev (Ev.all contDiffAt_snd))
  · intro t ht i
    have ht' : P.Dom t 1 := Dom.of_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)
    exact ((hd i).smul (((hg' t ht).pd i le_rfl).comp (x := x)
      (f := fun z => b z + t • (a z - b z)) (ha.line_mix hb ht'))).mono (hr i)

theorem Sym.comp_sub_one [Fintype κ] {g : ℋ (D → F)}
    (hd : P.Sym k (fun z => a z-b z) x c r m)
    (ha : P.Drift k a x c 1 m) (hb : P.Drift k b x c 1 m)
    (hg : ∀ y : ℋ D, Ev (y ∈ segment ℝ (b x) (a x)) →
      P.Drift (k+1) g y (fun _ => 1) 1) :
    P.Sym k (fun z => g (a z) - g (b z)) x c r m :=
  sym_comp_sub hg ha.fits_one hb.fits_one (fun i => hd.coord i) (fun _ => by simpa using Dom.refl)

end Gauge

open Poly

omit [Axes E ι] in
theorem diagonal_map (n : ℕ) (L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    Map n (fun v => L (fun _ => v)) := by
  rintro m x ⟨c, h⟩
  simp_rw [h, ContinuousMultilinearMap.map_sum]
  refine Uni.sum _ fun a _ => ?_
  simp_rw [ContinuousMultilinearMap.map_smul_univ]
  refine Uni.smul_const ?_ _
  rw [show m*n = ∑ _ : Fin n, m by simp [mul_comm]]
  refine Uni.finprod _ fun i _ => ?_
  have h := Uni.id.pow (a i).val
  exact h.mono (by simpa using Nat.le_of_lt_succ (a i).isLt)

omit [Axes E ι] in
theorem radPoly_map (n : ℕ) (f : E → F) (x : E) :
    Map (n-1) (radPoly n f x) :=
  Map.sum _ fun j hj => ((diagonal_map j _).mono
    (by have := Finset.mem_range.mp hj; omega)).const_smul _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
