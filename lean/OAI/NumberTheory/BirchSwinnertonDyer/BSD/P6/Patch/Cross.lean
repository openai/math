module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pilot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Induction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Derivative

/-!
Crossing a singular pilot: model derivative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

open Brand IsLocalRing
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {S : Finset Primes} {ρ : RepMat Γ ι ℤ_[p]} {τ : Branch p}
    {P : Primes → Polynomial ℤ_[p]}
    {D : Screen (Λ p) (Γ × ι)} {i j : ι}

namespace Pilot

variable (c : Pilot ρ τ i j)
    (frame : Frame S ρ P (sign τ))
    (d : Model S (lead ρ τ) D)

variable {E : Screen (Board p {c.w}) (G × ι)}
    (up : Flat (arena S {c.w}) (sail ρ τ {c.w}) E)

include frame up

/-- The forced row. -/
lemma forced {M : Type} [AddCommGroup M] [Module (Board p {c.w}) M]
    (y : G × ι → M) (hy : E.Accepts y) :
    c.X • y c.f = 0 := by
  have r := (up.accepts (curry y)).mp hy
  have h := r.toTrail.frob_mul (frame.sail c.mob).light c.ret c.frob (tau_inertia p c.w)
  have e := r.law.ft_scalar (f := c.raw) c.tame_raw 1 (pow_one _)
    (by rw [pow_one]; exact h) c.u (by rw [pow_one])
  rw [add_sub_cancel_left] at e
  exact (congrFun e j).trans (c.stroke_sail.act_sub _)

include d

lemma include_lower {M : Type} [AddCommGroup M] [Module (Λ p) M]
    (y : G × ι → M) (hy : D.fog.Accepts y) :
    (E.map (trimTo p {c.w})).Accepts y ∧ y c.t = 0 := by
  have lo := d.flat (frame.ready.lead τ frame.mem) frame.mem
  have r := (lo.accepts (curry y)).mp hy
  have h := up.map (trimTo_surjective p {c.w})
  rw [trimTo_sail] at h
  refine ⟨(h.accepts (curry y)).mpr (r.mono (grid_sub_arena ..)), ?_⟩
  have ht := tau_inertia p c.w
  have e := r.law.conj_eq
    ((r.quiet c.w (c.ret.moving.away S) _ ht).trans r.law.one.symm)
    (by rw [map_one,blurM_apply,ht.blur_eq_one c.ret.moving,map_one]) c.u
  rw [map_one,r.law.one] at e
  exact congrFun e i

omit d frame up

/-- The downstairs pilot is seen by residual solutions. -/
def Seen (D : Screen (Λ p) (Γ × ι)) : Prop :=
  ∃ y : _ → ResidueField (Λ p), D.fog.Accepts y ∧ y c.f ≠ 0

variable {L : Type} [Fintype L] (size : Fintype.card L = Fintype.card ι)

include frame d up size

/-- If upstairs tame-coordinate Plücker divides X·u,
downstairs Frobenius-coordinate Plücker divides augmentation of u. -/
theorem derivative (seen : c.Seen D)
    (T F : L → G × ι) (l : L) (ht : T l = c.t) (hf : F l = c.f)
    (he : ∀ k ≠ l, T k = F k)
    (u) (dvd : E.psi T ∣ c.X * u) :
    D.fog.psi F ∣ trimTo p {c.w} u := by
  obtain ⟨y,hy,ny⟩ := seen
  obtain ⟨yu,-⟩ := c.include_lower frame d up _ hy
  let g := trimTo p {c.w}
  let π := (residue (Λ p)).comp g
  have sp : Surjective π := residue_surjective.comp (trimTo_surjective _ _)
  have : IsLocalHom π := IsLocalHom.of_surjective _ sp
  have simple := key_simple p (Finset.mem_singleton_self c.w)
  have nz : c.X ≠ 0 := fun e => simple (by change c.X ∈ _; rw [e]; exact Ideal.zero_mem _)
  obtain ⟨B,sz,accept,eq⟩ := E.derivative c.X T F l he (by rw [size]; exact up.size)
    (fun z hz => by rw [hf]; exact c.forced frame up z hz)
    π sp (by rwa [ker_eq_maximalIdeal π sp]) (z := y) yu (by rwa [hf])
  rw [eq, mul_dvd_mul_iff_left nz] at dvd
  apply dvd_trans (D.fog.psi_dvd (B.map g) (by rw [size]; exact d.size) (sz.map g) ?_ F)
  · rw [B.psi_map]; exact map_dvd g dvd
  · intro M _ _ z hz
    obtain ⟨zu,zt⟩ := c.include_lower frame d up z hz
    let := Module.compHom M g
    exact accept z zu (by rwa [ht])

end Pilot

variable {L : Type} [Fintype L] {x : L → Γ × ι → Λ p}

/-- Divisibility by crossing a singular pilot. Require a derivative identity
for the columns of the voyage on a stack testing downstairs nonvanishing,
whenever some downstairs column is detected at singular Frobenius. -/
theorem Window.cross (h : Window S ρ τ P i j) (d : Model S (lead ρ τ) D)
    (v : Voyage S ρ τ P L) (hx : ∀ l, D.Accepts (x l))
    (identity : wedge x ≠ 0 → ∀ c : Pilot ρ τ i j,
      (∃ l, x l (blur c.F, j) ≠ 0) →
      ∃ (T F : L → G × ι) (l : L),
        T l = c.t ∧ F l = c.f ∧ (∀ k ≠ l, T k = F k) ∧
        wedge x (Prod.map blur id ∘ F) ≠ 0 ∧
        ∃ u, due S P τ {c.w} * wedge (v.cols {c.w}) T = c.X * u ∧
          trimTo p {c.w} u = -(wedge x (Prod.map blur id ∘ F))) :
    ∃ a, D.Credit x a := by
  by_cases ne : wedge x = 0
  · exact ⟨0,fun u => by rw [ne,zero_mul]; rfl⟩
  obtain ⟨g,hg,s,det,y,hy,ny⟩ := h.detect d v.size hx ne
  obtain ⟨c,rfl⟩ := Pilot.exists_of (closedComm_le (κ_continuous p) hg) s
  have seen : c.Seen D := ⟨y ∘ Prod.map blur id,(show D.Accepts y from hy).restrict _,ny⟩
  obtain ⟨T,F,l,ht,hf,he,hn,u,hu,der⟩ := identity ne c det
  obtain ⟨E,up⟩ := (h.frame.sail c.mob).exists_flat
  obtain ⟨b,hb⟩ := (v.returning _ c.ret _ (fun _ => h.vertical) E up).integral
  have dv := c.derivative h.frame d up v.size seen T F l ht hf he u (by
    rw [← hu]; exact ⟨b,(hb T).trans (mul_comm ..)⟩)
  rw [der, dvd_neg] at dv
  change D.psi (Prod.map blur id ∘ F) ∣ _ at dv
  have nz := ne_zero_of_dvd_ne_zero hn dv
  obtain ⟨a,ha⟩ := dv
  exact ⟨a,D.credit_of hx nz (ha.trans (mul_comm ..))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
