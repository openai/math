module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Centers

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

open Metric OAI.NumberTheory.Transcendence.Schanuel.CAT

class PivotKit (M : World) : Prop extends CenterKit M where
  pivot_zero (w : CircleFactor) : w.pivot 0 = w
  hub_pivot {a : ★ Arena} {A : Wire} (u : A.Rim a) (z : ★ ℂ) :
    ∃ v : A.Rim a, (∀ w, v w = u (w.pivot z)) ∧ v.hub = u.film z
  film_w {a : ★ Arena} {A : Wire} (u : A.Rim a) : u.film.WireDisk 1
  rim_film {a : ★ Arena} {A : Wire} (x : A.Field a) :
    x.WireDisk 1 → ∃ u : A.Rim a, (∀ w, u w = x w.z) ∧ ∀ z, cnorm z ≤ 1 → u.film z = x z
  disk_rescale {a : ★ Arena} {A : Wire} (x : A.Field a) (R S : ★ ℝ) (c : ★ ℂ) :
    x.WireDisk S → cnorm c * R ≤ S → ∃ y : A.Field a, y.WireDisk R ∧ ∀ z, y z = x (c*z)

open Arena DigitWindows.PairedData in
theorem PivotKit.event : ∀ᵂ M, PivotKit M := by
  eventually M =>
  refine' { toCenterKit := ‡CenterKit.event, .. }
  all_goals transfer

  · intro w
    rw [pivotCircle,dite_eq_left (mem_ball_self one_pos)]
    exact Subtype.ext (OAI.Analysis.Harmonic.discMove.zero w)
  · exact fun _ _ => ⟨_,fun _ => rfl,(fill_pivot ..).symm⟩
  · intros; exact wholo_fill _
  · intro a A x h
    have hc := h.continuousOn.comp_continuous
      (show Continuous (fun w : Circle => (w:ℂ)) from continuous_subtype_val)
      (fun w => sphere_subset_closedBall w.property)
    exact ⟨⟨_,hc⟩,fun _ => rfl,fun _ hz => (h.eq_fill _ (fun _ => rfl) (by simpa using hz)).symm⟩

  · intro a A x R S c h p
    refine ⟨_,h.comp (g := fun z => c*z) (by fun_prop) (by fun_prop) ?_,fun _ => rfl⟩
    intro z hz
    simp at hz ⊢
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans p

namespace RegisterModel
open ValuedLattice ComplexAPI

variable [M : World] [Arith M] [PivotKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}
variable {b : RegisterModel ρ a t} {X : ★ ℂ → b.Obj A}

lemma diskRep_unit : b.DiskRep 1 X ↔
    ∀ z, cnorm z ≤ 1 → b.Centers (fun w => X (w.pivot z).z) (X z) := by
  constructor
  · rintro ⟨x,d,h⟩ z hz
    obtain ⟨u,k,f⟩ := PivotKit.rim_film x d
    obtain ⟨v,m,l⟩ := PivotKit.hub_pivot u z
    refine ⟨v,fun w => ?_,?_⟩
    · rw [m,k]; exact h _ (RimKit.spoke_norm _).le
    · rw [l,f z hz]; exact h z hz
  · intro h
    obtain ⟨u,k,_⟩ := h 0 (by rw [cnorm_zero]; exact zero_le_one)
    simp only [PivotKit.pivot_zero] at k
    refine ⟨u.film,PivotKit.film_w u,fun z hz => ?_⟩
    obtain ⟨v,m,l⟩ := PivotKit.hub_pivot u z
    rw [← l]
    exact (h z hz).rep_hub (fun w => by rw [m]; exact k _)

variable {R S : ★ ℝ} {X' : ★ ℂ → b.Obj A}

lemma DiskRep.congr (h : b.DiskRep R X) (k : ∀ z, cnorm z ≤ R → X z = X' z) :
    b.DiskRep R X' := by
  obtain ⟨x,d,l⟩ := h
  exact ⟨x,d,fun z hz => k z hz ▸ l z hz⟩

lemma DiskRep.rescale (h : b.DiskRep S X) (c : ★ ℂ) (p : cnorm c * R ≤ S) :
    b.DiskRep R (fun z => X (c*z)) := by
  obtain ⟨x,d,k⟩ := h
  obtain ⟨y,e,r⟩ := PivotKit.disk_rescale x R S c d p
  refine ⟨y,e,fun z hz => ?_⟩
  rw [r]
  apply k
  rw [cnorm_mul]
  exact (mul_le_mul_of_nonneg_left hz (cnorm_nonneg _)).trans p

lemma DiskRep.mono (h : b.DiskRep S X) (l : R ≤ S) : b.DiskRep R X := by
  simpa using h.rescale 1 (R := R) (by rwa [cnorm_one,one_mul])

lemma DiskRep.const (R : ★ ℝ) (Y : b.Obj A) : b.DiskRep R (fun _ => Y) := by
  have h : b.DiskRep 1 (fun _ => Y) := diskRep_unit.mpr (fun _ _ => .const Y)
  exact h.rescale 0 (by rw [cnorm_zero,zero_mul]; exact zero_le_one)

lemma diskRep_nonpos (p : R ≤ 0) : b.DiskRep R X := by
  refine (DiskRep.const R (X 0)).congr fun z hz => ?_
  rw [cnorm_eq_zero.mp ((hz.trans p).antisymm (cnorm_nonneg _))]

end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid
