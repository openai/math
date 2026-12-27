module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Tate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Dual
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Signal operators as transports
-/

@[expose] public section


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Hodge

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {H : Hodge V} {K : Hodge X} {L : Hodge Y}

/-- Signal operator for the Deligne splitting. Using also the one from
the opposite splitting, these detect morphisms of mixed Hodge structures. -/
def dial (H : Hodge V) : Bool → Module.End ℂ V
  | false => H.op signal
  | true => H.swap.op signal

theorem Good.dial_bijective (h : H.Good) (c) : Function.Bijective (H.dial c) := by
  cases c
  · exact h.signal_bijective
  · exact h.swap.signal_bijective

theorem filtered_iff_dial (h : H.Good) (k : K.Good) {f : V →ₗ[ℂ] X} :
    H.Filtered K f ↔ ∀ c x, K.dial c (f x) = f (H.dial c x) := by
  simpa [dial] using filtered_iff_signal h k (f := f)

theorem product_iff_dial (h : H.Good) (k : K.Good) (l : L.Good)
    {f : V →ₗ[ℂ] X →ₗ[ℂ] Y} :
    H.Product K L f ↔ ∀ c x y, L.dial c (f x y) = f (H.dial c x) (K.dial c y) := by
  simpa [dial] using product_iff_signal h k l (u := f)

theorem Good.dial_twist (h : H.Good) (d : ℕ) (c) (x : V) :
    (H.twist (-d)).dial c x = (6:ℂ)^d • H.dial c x := by
  cases c with
  | false =>
    unfold dial
    simp [h.op_signal_twist]
  | true =>
    change (H.swap.twist _).op _ _ = (6:ℂ)^d • H.swap.op _ _
    simp [h.swap.op_signal_twist]

theorem dial_tate (d : ℕ) (c) (x : V) :
    (tate V (-d)).dial c x = (6:ℂ)^d • x := by
  cases c <;>
    change (tate _ _).op signal x = _ <;>
    simp [op_signal_tate]

theorem filtered_twist_source (h : H.Good) (k : K.Good) {d : ℕ}
    {f : V →ₗ[ℂ] X} (hf : ∀ c x, K.dial c (f x) = (6:ℂ)^d • f (H.dial c x)) :
    (H.twist (-d)).Filtered K f := by
  exact (filtered_iff_dial (h.twist _) k).mpr fun c x => by rw [hf, h.dial_twist, map_smul]

theorem filtered_twist_target (h : H.Good) (k : K.Good) {d : ℕ}
    {f : V →ₗ[ℂ] X} (hf : ∀ c x, f (H.dial c x) = (6:ℂ)^d • K.dial c (f x)) :
    H.Filtered (K.twist (-d)) f := by
  exact (filtered_iff_dial h (k.twist _)).mpr fun c x => by rw [hf, k.dial_twist]

theorem filtered_tate_target (h : H.Good) {d : ℕ}
    {f : V →ₗ[ℂ] X} (hf : ∀ c x, f (H.dial c x) = (6:ℂ)^d • f x) :
    H.Filtered (tate X (-d)) f := by
  exact (filtered_iff_dial h (good_tate ..)).mpr fun c x => by rw [hf, dial_tate]

theorem product_tate_target (h : H.Good) (k : K.Good) {d : ℕ}
    {f : V →ₗ[ℂ] X →ₗ[ℂ] Y} (hf : ∀ c x y, f (H.dial c x) (K.dial c y) = (6:ℂ)^d • f x y) :
    H.Product K (tate Y (-d)) f := by
  exact (product_iff_dial h k (good_tate ..)).mpr fun c x y => by rw [hf, dial_tate]

theorem Good.dial_line (h : H.Good) {x : V} (w : x ∈ H.W 2) (f : x ∈ H.F 1) (g : x ∈ H.G 1) (c) :
    H.dial c x = (6:ℂ) • x := by
  have e : signal 2 1 = 6 := by norm_num [signal]
  have a : Allowed 2 1 2 1 := by unfold Allowed; norm_num
  rw [← e]
  cases c
  · exact h.on_piece _ ⟨w,f, mem_side a w g⟩
  · exact h.swap.on_piece _ ⟨w,g, mem_side a w f⟩

end BSD.Plate.Hodge

namespace BSD.Plate

namespace DG.MH

variable {A : DG} [Module ℂ A] [A.Linear ℂ] {M : A.MH}

/-- If degree 1 is spanned by x with a real-line condition, and the weights
there are between 1 and 2, then x has type (1,1).

Indeed, by reality it suffices that x lies in F(1) or G(1). If neither,
both F(1) and G(1) have zero degree-1 part. Then Opp in weight 1
gives that W(1) also has zero degree-1 part (since W(0) does). Then
by Opp in weight 2 we are done. -/
theorem real_line (h : M.Good) (b : M.Bounds)
    {x} (d : A.Deg 1 x) (real : x ∈ M.F 1 ↔ x ∈ M.G 1)
    (line : ∀ y, A.Deg 1 y → ∃ c : ℂ, c • x = y) :
    x ∈ M.W 2 ∧ x ∈ M.F 1 ∧ x ∈ M.G 1 := by
  have w := b.w_top (n := 2) (by decide) d
  refine ⟨w, ?_⟩
  suffices x ∈ M.F 1 from ⟨this, real.mp this⟩
  by_contra nf
  have ng := mt real.mpr nf
  have vanish (S : Submodule ℂ A) {y} (dy : A.Deg 1 y)
      (hy : y ∈ S) (nx : x ∉ S) : y = 0 := by
    obtain ⟨c, rfl⟩ := line y dy
    by_cases hc : c = 0
    · subst c; simp
    · exact (nx ((S.smul_mem_iff hc).mp hy)).elim

  have step (n : ℤ) (hn : 1 ≤ n) (hw : x ∈ M.hodge.W n) : x ∈ M.hodge.W (n-1) := by
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (h.opp n 1 hw)
    obtain ⟨a,ha,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
    have az := vanish (M.hodge.F 1) (A.deg_part 1 a) ((M.into_part 1).f 1 ha.2) nf
    have uz := vanish (M.hodge.G 1) (A.deg_part 1 u)
      ((M.into_part 1).g 1 (h.g_anti (by omega) hu.2)) ng
    rw [← d, ← e, map_add, map_add, az, uz, zero_add, zero_add]
    exact (M.into_part 1).w _ hz
  have xz := b.w_bot (by decide) d (step 1 le_rfl (step 2 (by decide) w))
  exact nf (xz.symm ▸ (M.F 1).zero_mem)

/-- Signal operator as a graded map. -/
def dial (h : M.Good) (c : Bool) : A.Hom A where
  toAddMonoidHom := (M.hodge.dial c).toAddMonoidHom
  map_deg := by
    intro i x d
    rw [add_zero]
    have e := (Hodge.filtered_iff_dial h h (f := A.partLinear ℂ i)).mp (M.into_part i) c x
    rw [partLinear_apply, d] at e
    exact e.symm
  d_map x := by
    rw [tw_zero_apply]
    exact ((Hodge.filtered_iff_dial h h (f := A.dLinear ℂ)).mp M.into_d c x).symm

end DG.MH

namespace QP

open CategoryTheory Sing Filter
open scoped Common.Analytic

variable {R : Type} [CommRing R] (s : R →+* ℂ)

theorem MH_winding_core :
    (gmMark s).winding ℂ ∈ ((gm R).MH s).W 2 ∧
    (gmMark s).winding ℂ ∈ ((gm R).MH s).F 1 ∧
    (gmMark s).winding ℂ ∈ ((gm R).MH s).G 1 := by
  refine DG.MH.real_line ((gm R).MH_good s) ((gm R).MH_bounds s)
    (gmMark s).deg_winding ?_ (fun _ dy => ⟨_, (gmMark s).evalLoop_smul_winding dy⟩)
  have e := (gmMark s).bCoeff_winding (starRingEnd ℂ)
  constructor
  · intro h; rw [← e]; exact ((gm R).MH_real s).f 1 h
  · intro h; rw [← e]; exact ((gm R).MH_real s).g 1 h

variable (c : Bool)

def hodgeZip : Zip s s ℂ (pure ()) where
  move D _ := DG.MH.dial (D.MH_good s) c
  auto _ := .refl _
  semi D := map_smul ((D.MHS s).dial c)
  bij D := (D.MH_good s).dial_bijective c
  natural {D E} _ f := (Hodge.filtered_iff_dial (E.MH_good s) (D.MH_good s)
    (f := ((f.pt s).B_linear ℂ ℂ).map)).mp (f.MH_pull s) c
  cupping D E := (Hodge.product_iff_dial (D.MH_good s) (E.MH_good s)
    ((D.tensor E).MH_good s) (f := (D.ptCup_bilinear E s ℂ).map)).mp (D.MH_product E s) c

theorem hodgeGood : (hodgeZip s c).Good (fun _ => 6) := by
  let t := RingHom.id ℂ
  refine (hodgeZip t c).good_desc s (hodgeZip s c) (fun _ => .of_forall (fun _ => rfl)) rfl ?_
  obtain ⟨w,f,g⟩ := MH_winding_core t
  exact Zip.good_of_marked _ (((gm ℂ).MH_good t).dial_line w f g c)

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
