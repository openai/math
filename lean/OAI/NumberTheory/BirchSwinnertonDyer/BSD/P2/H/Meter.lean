module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Carries
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-!
# Meter and depth-local component
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open Subobject Filter Topology
open scoped Classical

/-- Part of total torsion length. -/
structure Meter (A : Arith.{u}) where
  /-- Length of a torsion object. Takes value 0 off torsion. -/
  fee : A.C → ℝ
  nonneg (X : A.C) : 0 ≤ fee X
  le_deg (X : A.C) [Torsion X] : fee X ≤ deg X
  off {X : A.C} : ¬ Torsion X → fee X = 0
  fee_epi {X Y : A.C} [Torsion X] (p : X ⟶ Y) [Epi p] :
    fee X = fee (kernelSubobject p) + fee Y
  fee_tensor (X Y : A.C) [Bundle X] [Torsion Y] : fee (X⊗Y) = mass X * fee Y

namespace Meter

variable (m n : Meter A)

lemma injective : Function.Injective (fee : Meter A → _) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ e
  cases e
  rfl

instance : PartialOrder (Meter A) := PartialOrder.lift fee injective

lemma fee_mono {m n : Meter A} (h : m ≤ n) (X : A.C) : m.fee X ≤ n.fee X := h X

lemma le_of (h : ∀ (X : A.C) [Torsion X], m.fee X ≤ n.fee X) : m ≤ n := by
  intro X
  by_cases hx : Torsion X
  · exact h X
  rw [m.off hx, n.off hx]

@[ext] lemma ext (h : ∀ (X : A.C) [Torsion X], m.fee X = n.fee X) : m = n :=
  le_antisymm (le_of _ _ fun X _ => (h X).le) (le_of _ _ fun X _ => (h X).ge)

def ofFee (r : A.C → ℝ)
    (nn : ∀ (X : A.C) [Torsion X], 0 ≤ r X)
    (le : ∀ (X : A.C) [Torsion X], r X ≤ deg X)
    (e : ∀ {X Y : A.C} [Torsion X] (p : X ⟶ Y) [Epi p], r X = r (kernelSubobject p) + r Y)
    (t : ∀ (X Y : A.C) [Bundle X] [Torsion Y], r (X⊗Y) = mass X * r Y) : Meter A where
  fee X := if Torsion X then r X else 0
  off h := _root_.ite_eq_right h
  nonneg _ := by split; exact nn _; exact le_rfl
  le_deg _ h := by rw [_root_.ite_eq_left h]; exact le _
  fee_epi {X Y} h p _ := by
    have : Torsion Y := h.of_epi p
    rw [_root_.ite_eq_left h, _root_.ite_eq_left this, _root_.ite_eq_left (inferInstanceAs (Torsion (kernelSubobject p : A.C)))]
    exact e p
  fee_tensor X Y _ h := by
    rw [_root_.ite_eq_left (inferInstanceAs (Torsion (X⊗Y))), _root_.ite_eq_left h, t]

instance : Top (Meter A) := ⟨ofFee deg (fun _ h => h.deg_nonneg) (fun _ _ => le_rfl)
  (by
    intro X Y h p hp
    symm
    apply eq_sub_iff_add_eq'.mp
    simpa [push_top, image_eq_top_iff.mpr hp] using subdeg_push p ⊤)
  (by
    intro X Y _ hy
    rw [deg_tensor, hy.mass_zero, mul_zero, add_zero])⟩

@[simp] lemma top_fee (X : A.C) [h : Torsion X] : (⊤ : Meter A).fee X = deg X :=
  _root_.ite_eq_left h

instance : Bot (Meter A) where
  bot := {
    fee := fun _ => 0
    nonneg := fun _ => le_rfl
    le_deg := fun _ h => h.deg_nonneg
    off := fun _ => rfl
    fee_epi := by simp
    fee_tensor := by simp
  }

@[simp] lemma bot_fee (X : A.C) : (⊥ : Meter A).fee X = 0 := rfl

instance : BoundedOrder (Meter A) where
  le_top m := le_of _ _ fun X _ => (m.le_deg X).trans_eq (top_fee X).symm
  bot_le m := m.nonneg

/-- Complementary meter (residual fee). -/
instance : Compl (Meter A) where
  compl m := {
    fee := fun X => (⊤ : Meter A).fee X - m.fee X
    nonneg := fun X => sub_nonneg.mpr (fee_mono le_top X)
    le_deg := fun X _ => by rw [top_fee]; exact sub_le_self _ (m.nonneg _)
    off := fun h => by rw [off _ h, off _ h, sub_self]
    fee_epi := by
      intro X Y h p _
      rw [fee_epi ⊤ p, fee_epi m p]
      ring
    fee_tensor := by
      intro X Y _ _
      rw [fee_tensor, fee_tensor, mul_sub]
  }

lemma compl_fee (X : A.C) : mᶜ.fee X = (⊤ : Meter A).fee X - m.fee X := rfl

@[simp] lemma compl_compl : mᶜᶜ = m := by ext; simp [compl_fee]

lemma compl_le_compl {m n : Meter A} (h : m ≤ n) : nᶜ ≤ mᶜ :=
  fun X => sub_le_sub_left (fee_mono h X) _

/-- Cost of a depth shift. -/
def cost (d : Depth A) : ℝ := m.fee (d.red (𝟙_ A.C))

@[simp] lemma top_cost (d : Depth A) : (⊤ : Meter A).cost d = d.cost := by
  simp [cost, Depth.deg_red]

end Meter

namespace Depth

variable (d e : Depth A)

def bandFee (X : A.C) : ℝ := deg (d.red X)

lemma bandFee_eq (X : A.C) : d.bandFee X = deg X - subdeg (d.down X) :=
  deg_quot _

lemma bandFee_nonneg (X : A.C) : 0 ≤ d.bandFee X :=
  (inferInstance : Torsion (d.red X)).deg_nonneg

lemma bandFee_le (X : A.C) [Torsion X] : d.bandFee X ≤ deg X :=
  (bandFee_eq ..).trans_le (sub_le_self _ (size_nonneg (d.down X)))

lemma bandFee_mono {d e : Depth A} (h : d ≤ e) (X : A.C) : d.bandFee X ≤ e.bandFee X := by
  rw [bandFee_eq, bandFee_eq]
  have i := onSub_anti h (⊤ : Subobject X)
  simp only [onSub_top] at i
  exact sub_le_sub_left (subdeg_le i (by simp)) _

def levy (d : Depth A) (X : A.C) : ℝ := ⨆ n : ℕ, (n • d).bandFee X

lemma tends_levy (X : A.C) [Torsion X] :
    Tendsto (fun n : ℕ => (n • d).bandFee X) atTop (𝓝 (d.levy X)) :=
  tendsto_atTop_ciSup
    (fun _ _ h => bandFee_mono (nsmul_le_nsmul_left d.nonneg h) X)
    ⟨deg X, Set.forall_mem_range.mpr fun _ => bandFee_le _ _⟩

private lemma subMono [Torsion X] {S T : Subobject X} (h : S ≤ T) : subdeg S ≤ subdeg T :=
  size_mono h

/-- Acting by the shift on an inclusion loses less on the smaller object. -/
private lemma onSub_loss [Torsion X] {S T : Subobject X} (h : S ≤ T) :
    subdeg S - subdeg (d.onSub S) ≤ subdeg T - subdeg (d.onSub T) := by
  have e (P : Subobject X) : subdeg (P.fmap d.functor) = subdeg P := by
    rw [fmap_eq_mk, subdeg_mk]
    change deg ((P : A.C) ⊗ d.obj) = _
    rw [deg_tensor_right, d.mass_obj, Torsion.mass_zero inferInstance]
    simp
  let f : d.functor.obj X ⟶ X := d.transition.app X
  have u (P : Subobject X) : d.onSub P = (P.fmap d.functor).push f := onSub_eq_push_fmap ..
  rw [u, subdeg_push, e, sub_sub_cancel,
      u, subdeg_push, e, sub_sub_cancel]
  have : Torsion (d.functor.obj X) := inferInstanceAs (Torsion (X⊗d.obj))
  exact subMono (inf_le_inf_right _ (fmap_mono _ h))

/-- Pointwise inequality proving additivity in the limit. -/
lemma bandFee_epi [Torsion X] (p : X ⟶ Y) [Epi p] :
    d.bandFee X ≤ d.bandFee (kernelSubobject p) + d.bandFee Y ∧
    d.bandFee (kernelSubobject p) + d.bandFee Y ≤ (d+d).bandFee X := by
  let S := kernelSubobject p
  have tot : deg Y = deg X - subdeg S := by
    simpa [push_top, image_eq_top_iff.mpr (inferInstance : Epi p), S]
      using subdeg_push p ⊤
  have sx : d.bandFee S = subdeg S - subdeg (d.onSub S) := by
    rw [bandFee_eq, onSub, subdeg_push_mono]
  rw [show kernelSubobject p = S from rfl, sx, bandFee_eq, bandFee_eq, tot,
    ← push_down_of_epi d p, subdeg_push, bandFee_eq, add_down]
  constructor
  · have le : subdeg (d.onSub S) ≤ subdeg (d.down X ⊓ S) :=
      subMono (le_inf (onSub_le_down ..) (onSub_le ..))
    linarith!
  · have le : subdeg (d.onSub (d.down X ⊓ S)) ≤ subdeg (d.onSub S) :=
      subMono (d.onSub_mono inf_le_right)
    have lt := d.onSub_loss (show d.down X ⊓ S ≤ d.down X from inf_le_left)
    linarith!

lemma bandFee_tensor (X Y : A.C) [Bundle X] :
    d.bandFee (X⊗Y) = mass X * d.bandFee Y := by
  rw [bandFee, deg_iso (d.redRight X Y), deg_tensor,
      Torsion.mass_zero (inferInstance : Torsion (d.red Y)), mul_zero, add_zero]
  rfl

/-- Meter localized to the part detected by a depth. -/
def zone : Meter A :=
  Meter.ofFee d.levy
    (fun X _ => ge_of_tendsto' (d.tends_levy X) fun _ => bandFee_nonneg ..)
    (fun X _ => le_of_tendsto' (d.tends_levy X) fun _ => bandFee_le ..)
    (by
      intro X Y h p _
      have : Torsion Y := h.of_epi p
      have l := (d.tends_levy (kernelSubobject p)).add (d.tends_levy Y)
      refine le_antisymm (le_of_tendsto_of_tendsto' (d.tends_levy X) l
        (fun n => ((n • d).bandFee_epi p).1)) ?_
      have t : Tendsto (fun n : ℕ => n+n) atTop atTop :=
        tendsto_atTop_mono (f := id) (fun n => Nat.le_add_right ..) tendsto_id
      refine le_of_tendsto_of_tendsto' l ((d.tends_levy X).comp t) ?_
      intro n
      simpa only [Function.comp_apply, add_smul] using ((n • d).bandFee_epi p).2)
    (by
      intro X Y _ _
      have t := d.tends_levy (X⊗Y)
      simp_rw [bandFee_tensor] at t
      exact tendsto_nhds_unique t ((d.tends_levy Y).const_mul _))

lemma tends_zone (X : A.C) [h : Torsion X] :
    Tendsto (fun n : ℕ => (n • d).bandFee X) atTop (𝓝 (d.zone.fee X)) := by
  simpa [zone, Meter.ofFee, h] using d.tends_levy X

lemma bandFee_le_zone (X : A.C) [Torsion X] : d.bandFee X ≤ d.zone.fee X := by
  apply ge_of_tendsto (d.tends_zone X)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact bandFee_mono (by simpa using nsmul_le_nsmul_left d.nonneg hn) X

lemma zone_mono_nsmul {d e : Depth A} (k : ℕ) (h : d ≤ k • e) : d.zone ≤ e.zone := by
  apply Meter.le_of
  intro X _
  apply le_of_tendsto' (d.tends_zone X)
  intro n
  calc
    _ ≤ ((n*k) • e).bandFee X :=
      bandFee_mono (by rw [mul_smul]; exact nsmul_le_nsmul_right h n) X
    _ ≤ _ := by
      apply ge_of_tendsto (e.tends_zone X)
      filter_upwards [eventually_ge_atTop (n*k)] with t ht
      exact bandFee_mono (nsmul_le_nsmul_left e.nonneg ht) X

lemma zone_mono {d e : Depth A} (h : d ≤ e) : d.zone ≤ e.zone :=
  zone_mono_nsmul 1 (by simpa)

end Depth

namespace Shift

variable (v : Shift A) {s t : ℝ}

/-- Local meter at a shift place. -/
def zone : Meter A := (v 1).zone

private lemma apply_natmul (hs : 0 ≤ s) (n : ℕ) : v (n * s) = n • v s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, v.map_add (by positivity) hs, ih, succ_nsmul]

private lemma zone_le' (hs : 0 < s) (t : ℝ) : (v t).zone ≤ (v s).zone := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / s)
  exact Depth.zone_mono_nsmul n (by
    rw [← apply_natmul v hs.le]
    exact v.monotone ((div_lt_iff₀ hs).mp hn).le)

lemma zone_le (t : ℝ) : (v t).zone ≤ v.zone := zone_le' v one_pos t

lemma zone_eq (ht : 0 < t) : (v t).zone = v.zone :=
  le_antisymm (zone_le v _) (zone_le' v ht 1)

end Shift

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
