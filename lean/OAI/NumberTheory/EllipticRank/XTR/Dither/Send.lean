module
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Rank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

variable {W : C.Obj} (f : V ⟶ₕ W) (s : V.Sector)

/-- Feed a cut through f and back, down to a fixed pad sector. -/
def send (U : V.Sub) : s.obj.Sub :=
  s.down (f.preimage (f.image U))

@[legal] theorem legal_send : Legal (@send G κ C) := by unfold send; legal

theorem send_mono : Monotone (send f s) :=
  fun _ _ h => s.down_mono (f.preimage_mono (f.image_mono h))

theorem cost_bounds (U : V.Sub) :
    (U ⊓ f.ker).dim ≤ cost f U ∧ W.dim - (f.image U).dim ≤ cost f U ∧
      |U.dim - W.dim| ≤ cost f U := by
  unfold cost
  trop only [f.dim_inf_ker_add_image U, f.dim_image_le U, (f.image U).dim_le]

theorem leak_send (A B : V.Sub) : (send f s A).leak (send f s B) ≤ A.leak B := by
  rw [← s.leak_up,send,send,s.up_down,s.up_down]
  apply (Sub.leak_sup_le ..).trans
  rw [Sub.leak_self,add_zero]
  apply (Sub.leak_inf_le ..).trans
  rw [Sub.leak_self,add_zero]
  exact (f.leak_preimage_le ..).trans (f.leak_image_le ..)

theorem leak_image {A B U : V.Sub} (a : A ≤ U) (b : B ≤ U) :
    A.leak B ≤ (f.image A).leak (f.image B) + cost f U := by
  rw [Sub.leak_eq,Sub.leak_eq,← f.image_sup]
  have h : ((A ⊔ B) ⊓ f.ker).dim ≤ cost f U :=
    (Sub.dim_mono (inf_le_inf (sup_le a b) le_rfl)).trans (cost_bounds f U).1
  trop only [h, f.dim_inf_ker_add_image (A ⊔ B), f.dim_image_le B]

/-- Read when costs on U and on `L ⊔ s.hi` are both small.
Images f(A), f(B) preserve leakage up to the first cost.
And modulo f(L), the pad nearly covers the target, up to the second:
so this leakage is captured when feeding back. -/
theorem leak_send_lower {A B L U : V.Sub} (a : A ≤ U) (b : B ≤ U)
    (l : L ≤ A) (m : L ≤ B) (low : s.lo ≤ L) :
    A.leak B ≤ (send f s A).leak (send f s B) + (cost f U + cost f (L ⊔ s.hi)) := by
  let M := f.image (L ⊔ s.hi)
  have la : L ≤ f.preimage (f.image A) := Hom.image_le.mp (f.image_mono l)
  have lb : L ≤ f.preimage (f.image B) := Hom.image_le.mp (f.image_mono m)
  have sb : s.up (send f s B) ≤ f.preimage (f.image B) := by
    rw [send,s.up_down]; exact sup_le inf_le_left (low.trans lb)
  have h : (f.image A ⊓ M).leak (f.image B) ≤ (send f s A).leak (send f s B) := by
    unfold M
    rw [inf_comm,← Hom.image_inf_preimage,f.leak_image,sup_inf_assoc_of_le _ la]
    rw [Sub.sup_leak, Sub.leak_eq_zero.mpr (lb.trans le_sup_right), zero_add,← s.leak_up]
    refine le_trans ?_ (Sub.leak_anti_right _ sb)
    apply Sub.leak_mono_left
    rw [send,s.up_down,inf_comm]
    exact le_sup_left
  have q := Sub.leak_anti_right (f.image A)
    (inf_le_right (a := M) (b := f.image B))
  rw [Sub.leak_inf] at q
  have h' : (f.image A).leak M ≤ cost f (L ⊔ s.hi) := by
    apply (Sub.leak_mono_left le_top _).trans
    rw [Sub.top_leak]
    exact (cost_bounds ..).2.1
  trop only [leak_image f a b,h,q,h']

end OAI.NumberTheory.RankCircuits.XTR.Dither
