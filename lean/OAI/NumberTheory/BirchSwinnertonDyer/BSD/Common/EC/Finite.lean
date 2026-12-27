module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unique
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin

/-!
# Finitely many pages of bounded conductor
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Complex Filter Set Topology
open scoped ComplexOrder
open BSDSpec.Taylor Page

open Modular CongruenceSubgroup IsCuspForm

private theorem test {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : ℕ → V →ₗ[ℂ] ℂ) :
    ∃ k, ∀ x y, (∀ i < k, f i x = f i y) → ∀ i, f i x = f i y := by
  let W (n : ℕ) := ⨅ i, ⨅ _ : i < n, LinearMap.ker (f i)
  have mem (x y n) : x-y ∈ W n ↔ ∀ i < n, f i x = f i y := by
    simp [W, Submodule.mem_iInf, sub_eq_zero]
  have h : Antitone W := fun _ _ h =>
    iInf_le_iInf_of_subset (f := fun i => LinearMap.ker (f i)) (Iio_subset_Iio h)
  obtain ⟨k,hk⟩ := IsArtinian.monotone_stabilizes
    (R:=ℂ) (M:=V) ⟨fun n => OrderDual.toDual (W n),h⟩
  refine ⟨k,fun x y e i => ?_⟩
  have eq : W k = W (k+i+1) := hk _ (by omega)
  exact (mem x y (k+i+1)).mp (eq ▸ (mem ..).mpr e) i (by omega)

private theorem an_ext (E F : EC ℚ) (h : E.an = F.an) : E.page = F.page := by
  refine page_ext E F fun s hs => ?_
  rw [E.entireL_eq_L hs, F.entireL_eq_L hs]
  apply (E.hasSum_an hs).unique
  rw [h]
  exact F.hasSum_an hs

private theorem finite_level (N : ℕ) [NeZero N] :
    Set.Finite {P : Page | ∃ E : EC ℚ, E.conductor = N ∧ E.page = P} := by
  let S := {P : Page | ∃ E : EC ℚ, E.conductor = N ∧ E.page = P}
  change S.Finite
  choose E hN hp using (fun P : S => P.prop)
  have hf := finite_two N
  let f (n : ℕ) := (LinearMap.proj (N*n)).comp (qmap N)
  let F (P : S) : submodule (CongruenceSubgroup.Gamma N) 2 := ⟨(E P).form, by
    have h := (E P).cusp_form
    rw [hN] at h
    exact h.mono (gamma_le_gamma0 N)⟩
  have eq (P : S) (n) : f n (F P) = (E P).an n := by
    change qmap N (F P) (N*n) = _
    rw [qmap_eq N (f:=F P) (E P).qSeries_form]
    simp [Nat.mul_div_cancel_left _ (NeZero.pos N)]
  obtain ⟨k,hk⟩ := test f
  let short (P : S) (i : Fin k) : Icc (- (i.val : ℤ)) i.val :=
    ⟨(E P).an i, abs_le.mp ((E P).abs_an_le i)⟩
  refine finite_coe_iff.mp (Finite.of_injective short (fun P Q h => ?_))
  apply Subtype.ext
  rw [← hp, ← hp]
  have e : ∀ i, f i (F P) = f i (F Q) := hk _ _ fun i hi => by
    rw [eq, eq]
    exact congrArg (fun z => (z.val:ℂ)) (congrFun h ⟨i,hi⟩)
  apply an_ext
  funext i
  simpa [eq] using e i

theorem finite_bounded (N : ℕ) :
    Set.Finite {P : Page | ∃ E : EC ℚ, E.page.N < N ∧ E.page = P} := by
  have h (n : ℕ) (hn : n ∈ Ioo 0 N) := @finite_level n ⟨hn.1.ne'⟩
  apply ((finite_Ioo 0 N).biUnion h).subset
  rintro P ⟨E,hE,rfl⟩
  exact mem_biUnion (show E.conductor ∈ Ioo 0 N from ⟨E.conductor_pos,hE⟩)
    ⟨E,rfl,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
