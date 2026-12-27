module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Drift.Wedge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Kummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.DriftSeries


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Brand Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Finset Primes} {τ : Branch p}
    {σ : RepMat Γ ι (PowerSeries (Λ p))} {v : ι → ℤ_[p]} {z : Γ → ι → PowerSeries (Λ p)}

open scoped MvPowerSeries.WithPiTopology

namespace Drift

variable {m n : Finset Tape} (d : Drift S τ σ v z)

variable {k : Type} [Field k]

section
variable {R : Type} [CommRing R] {S : Finset Tape} {ρ : RepMat G ι R}
    {D : Screen R (G × ι)} {E : Screen R (Marks (grid ∅) ι)}

private theorem le_dim (π : R →+* k) (f : Flat S ρ D) (e : Marked S ρ (grid ∅) E) :
    (D.map π).dim ≤ (E.map π).dim := by
  let := Module.compHom k π
  have : IsEmpty (grid ∅) := by
    unfold grid
    rw [Finset.image_empty]
    exact ⟨fun x => Finset.notMem_empty _ x.2⟩
  let j : (D.map π).space k →ₗ[k] (E.map π).space k :=
    { toFun := fun x => ⟨marks (curry x.val) 0, (e.accepts _).mpr
        ⟨(f.accepts _).mp x.property, fun q => isEmptyElim q⟩⟩
      map_add' := fun _ _ => Subtype.ext (marks_ext rfl (Subsingleton.elim ..))
      map_smul' := fun _ _ => Subtype.ext (marks_ext rfl (Subsingleton.elim ..)) }
  exact LinearMap.finrank_le_finrank_of_injective (f := j)
    (fun _ _ h => Subtype.ext (congrArg (uncurry ∘ path ∘ Subtype.val) h))

end

/-- A principal point to follow on the zero slice. -/
private structure Focus (π : Board p m →+* k) : Prop where
  principal : (RingHom.ker π).IsPrincipal
  vert : (p.val : k) = 0 ↔ d.Vertical

private theorem exists_focus (l : Finset Tape) :
    ∃ (K : Type) (_ : Field K) (ψ : Board p l →+* K), d.Focus ψ ∧
      ∀ (R : Type) [Field R] (φ : Board p l →+* R), (d.Vertical → (p.val : R) = 0) →
        RingHom.ker ψ ≤ RingHom.ker φ := by
  let A := Board p l
  by_cases v : d.Vertical
  · let I := Ideal.span {(p.val : A)}
    have : I.IsPrime := (Ideal.span_singleton_prime MPS.prime_p.ne_zero).mpr MPS.prime_p
    let ψ := algebraMap A I.ResidueField
    have e : RingHom.ker ψ = I := I.ker_algebraMap_residueField
    refine ⟨_, _, ψ, ⟨⟨⟨_, e⟩⟩, fun _ => v, fun _ => ?_⟩, fun R _ φ h => ?_⟩
    · rw [← map_natCast ψ, ← RingHom.mem_ker, e]
      exact Ideal.mem_span_singleton.mpr dvd_rfl
    rw [e]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr (by rw [map_natCast, h v]))
  · let ψ := algebraMap A (⊥ : Ideal A).ResidueField
    have e : RingHom.ker ψ = ⊥ := Ideal.ker_algebraMap_residueField _
    refine ⟨_, _, ψ, ⟨?_, ?_⟩, fun _ _ _ _ => by rw [e]; exact bot_le⟩
    · rw [e]; infer_instance
    rw [← map_natCast ψ, ← RingHom.mem_ker, e, Ideal.mem_bot]
    exact iff_of_false MPS.prime_p.ne_zero v

variable {π : Board p m →+* k}

variable (hm : Mobile p m) (hg : Guarded p m)
    {E : Screen (Board p m) (Marks (grid ∅) ι)}

include hm hg in
private theorem minimum (focus : d.Focus π)
    (e : Marked (arena S m) (sail d.slice τ m) (grid ∅) E)
    (small : (E.map π).dim ≤ Fintype.card ι) :
    d.Target hm := by
  intro D f
  apply cloud_pay p MPS.prime_p
  · let F := (D.map (evalY p none _)).map π
    have flat := f.map (evalY_surjective p none (Board p m))
    rw [d.eval_sailY d.eval_none] at flat
    have size : F.Size (Fintype.card ι) := flat.size.map π
    have vol : F.volume = ⊤ := (F.volume_dim size).mpr
      (le_antisymm ((le_dim π flat e).trans small) (F.le_dim size))
    obtain ⟨u, hu⟩ := (F.volume_ne (L := Fin 2) (by rw [d.size]; exact size)).mp
      (vol.symm ▸ top_ne_bot)
    have nu : π (PowerSeries.constantCoeff (D.psi u)) ≠ 0 := by
      rwa [← evalY_none p, ← D.psi_map, ← Screen.psi_map]
    refine ⟨u, fun z => nu (by rw [z, map_zero]), fun v dv => nu ?_⟩
    simpa [focus.vert.mpr v] using map_dvd π dv
  · refine d.view fun j w => ?_
    have flat := f.map (evalY_surjective p (some j) (Board p m))
    rw [d.eval_sailY w.eval_rep] at flat
    apply Pay.of_tests
    intro K _ φ _ le
    have hp : (p.val : K) ≠ 0 := by
      rw [← map_natCast φ]
      exact le (Submonoid.mem_powers _)
    have h := (d.trip w).guarded hm hg φ (fun z => (hp z).elim) _ flat
    rw [show due S (fun _ => 1) τ m = 1 by simp [due_eq], one_smul] at h
    simpa only [comp_def, d.eval_wedge w, ← D.psi_map] using h

private theorem two {x : Bool → Tape} (hn : Mobile p (enlarge m x))
    (hc : ∀ i, cost d.slice τ m (x i) ≠ 0) (up : d.Target hn) :
    d.Target hm := by
  refine d.descend hn (sub_enlarge ..) ?_ up
  intro q hq
  obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨i, rfl⟩ := (mem_enlarge.mp hq).resolve_left hn
  exact hc i

include hm hg in
private theorem induct (focus : d.Focus π)
    (e : Marked (arena S m) (sail d.slice τ m) (grid ∅) E)
    {n : ℕ} (bound : (E.map π).dim < n) : d.Target hm := by
  -- As in Voyage.principal, now only following the chosen point.
  induction n generalizing m k with
  | zero => exact (Nat.not_lt_zero _ bound).elim
  | succ n ih =>
    rcases le_or_gt (E.map π).dim (Fintype.card ι) with small | excess
    · exact d.minimum hm hg focus e small
    have mark : MapMarks S d.slice (fun _ => 1) τ π ∅ := by
      by_cases hp : (p.val : k) = 0
      · exact .vertical (fun _ hq =>
          vertical_cost_ne focus.principal hp _ _ (Finset.mem_erase.mp hq).1)
      exact ⟨Finset.empty_subset _, by simp,
        fun _ _ _ => .inr ⟨by rwa [map_natCast], by simp [fee]⟩⟩
    have fr := d.frame
    have hc := mark.clear fr hm (fun _ hq => hg.test hm focus.principal hq _ _)
    obtain ⟨β, b⟩ := e.excess (fr.sail hm) (mark.qual _) hc excess
    have launch : Launch S d.slice τ π (E.map π).sight β :=
      letI := Module.compHom k π
      ⟨e.sight, b.1.toPeace, excess, e.sight_zero hc, b.2.1⟩
    obtain ⟨y, x, h⟩ := launch.advance fr focus.vert.mp hm hg focus.principal
    have ystep := sub_enlarge m y
    have xstep := sub_enlarge (enlarge m y) x
    apply d.two hm (h.mobile.subset xstep) h.cost_y
    apply d.two _ h.mobile h.cost_x
    obtain ⟨E', e'⟩ := (fr.sail h.mobile).exists_marked (mark.qual _)
    obtain ⟨K, _, ψ, v', pass⟩ := d.exists_focus (enlarge (enlarge m y) x)
    have le := pass k (π.comp (dropTo p (ystep.trans xstep))) focus.vert.mpr
    have drop := h.drop fr b e e' ψ v'.principal le
    exact ih h.mobile h.guarded v' e' (drop.trans_le (Nat.le_of_lt_succ bound))

include hg in
private theorem guarded : d.Target hm := by
  obtain ⟨K, _, ψ, v', -⟩ := d.exists_focus m
  have qual : Qualified p (arena S m) (grid ∅) := ⟨by simp [grid], by simp [grid]⟩
  obtain ⟨E, e⟩ := (d.frame.sail hm).exists_marked qual
  exact d.induct hm hg v' e (Nat.lt_succ_self _)

theorem empty : d.Target (Mobile.empty p) := by
  obtain ⟨w, hw, hc⟩ := d.latch.first τ
  apply d.descend (Mobile.singleton hw) (Finset.empty_subset _) (by simpa)
  obtain ⟨q, -, hm, hg, hd⟩ := returning_second hw
  refine d.descend hm (Finset.subset_insert ..) ?_ (d.guarded hm hg)
  intro r hr
  obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hr
  obtain rfl := (Finset.mem_insert.mp hr).resolve_right hn
  exact hd.cost_ne (hm.ret hr) _ _

end Drift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
