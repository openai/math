module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Gel.Emulsion
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Expanding stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Category Limits Subobject Gel

variable {C : Type*} [Category* C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
variable {p : Nat.Primes} {W H : C} (A : Slot p H)

/-- Shift bounds at each cell. -/
structure Exposure extends Dye p H where
  commute (i k) : A.x k ≫ e i = e i ≫ A.x k
  gain (i k r t) : MapsTo (A.x k ≫ e i) (A.U r t) (A.U r (t + 0.99*i.η*k))
  loss (i k r t) : MapsTo (e i ≫ inv (A.x k)) (A.U r (t + 1.01*i.η*k)) (A.U r t)

abbrev xt (r) (k) := (A.maps_x k r 0).restrict

lemma xt_arrow (r k) :
    A.xt r k ≫ (A.U r 0).arrow = (A.U r 0).arrow ≫ A.x k :=
  MapsTo.restrict_arrow _

lemma xt_zero (r) : A.xt r 0 = 𝟙 _ := by
  rw [← cancel_mono (A.U r 0).arrow,xt_arrow,x_zero,id_comp,comp_id]

lemma xt_add (r k l) : A.xt r (k+l) = A.xt r k ≫ A.xt r l := by
  rw [← cancel_mono (A.U r 0).arrow,assoc,xt_arrow,x_add,xt_arrow, ← assoc,
    ← xt_arrow,assoc]

lemma xt_fill (r) : Fill (fun k => imageSubobject (A.xt r k)) := by
  have id (k) : (imageSubobject (A.xt r k)).push (A.U r 0).arrow = (A.U r 0).push (A.x k) := by
    rw [← image_comp,xt_arrow,image_comp,imageSubobject_mono,mk_arrow]
  refine ((A.fill r).restrict (A.U r 0) 0 (by simp)).cofinal ?_ ?_ ?_
  · refine antitone_nat_of_succ_le fun n => ?_
    rw [add_comm, xt_add,image_comp]
    exact push_le_image ..
  · intro n
    refine ⟨n*p, ?_⟩
    rw [← push_le_iff_le_pull,id]
    convert A.push_x_le (n*p) r 0 using 2
    rw [zero_add,Nat.cast_mul,mul_div_cancel_right₀ _ (by exact_mod_cast p.2.pos.ne')]
  intro k
  refine ⟨k,?_⟩
  rw [← push_le_push_iff (A.U r 0).arrow,id,push_pull]
  apply le_trans inf_le_right
  simpa using A.le_push_x k r 0

lemma maps_unx (k : ℕ) (r t) : MapsTo (inv (A.x k)) (A.U r (t+k)) (A.U r t) := by
  rw [MapsTo, ← push_le_push_iff (A.x k), ← push_comp, IsIso.inv_hom_id,push_id]
  exact A.le_push_x k r t

/-- To split off constant coefficients, it suffices to split an
ordinary depth inclusion (before base depth). -/
lemma xt_split (r)
    (h : IsSplitMono (ofLE _ _ (A.anti r (show -1 ≤ 0 by norm_num)))) :
    IsSplitMono (A.xt r 1) := by
  let i := ofLE _ _ (A.anti r (show -1 ≤ 0 by norm_num))
  have : IsSplitMono i := h
  have u : MapsTo (inv (A.x 1)) (A.U r 0) (A.U r (-1)) := by
    simpa using A.maps_unx 1 r (-1)
  have j : A.xt r 1 ≫ u.restrict = i := by
    rw [← cancel_mono (A.U _ _).arrow, assoc,u.restrict_arrow, ← assoc,
      xt_arrow,assoc,IsIso.hom_inv_id,comp_id]
    exact (ofLE_arrow _).symm
  exact ⟨⟨⟨u.restrict ≫ retraction i,by rw [← assoc,j]; simp⟩⟩⟩

namespace Exposure

variable {A} (E : A.Exposure)

lemma maps (i r t) : MapsTo (E.e i) (A.U r t) (A.U r t) := by
  simpa using E.gain i 0 r t

abbrev emap (r i) := (E.maps i r 0).restrict

@[reassoc] lemma emap_arrow (r i) :
    E.emap r i ≫ (A.U r 0).arrow = (A.U r 0).arrow ≫ E.e i := MapsTo.restrict_arrow _

variable (b : ∀ r, SplitMono (A.xt r 1))

def emulsion (r) : Emulsion p (A.U r 0 : C) where
  e := E.emap r
  proj i j := by
    rw [← cancel_mono (A.U r 0).arrow, assoc,emap_arrow,emap_arrow_assoc,E.proj]
    split
    · exact (emap_arrow ..).symm
    · simp
  total := by
    rw [← cancel_mono (A.U r 0).arrow, id_comp,Preadditive.sum_comp]
    simp_rw [emap_arrow, ← Preadditive.comp_sum,E.total,comp_id]
  x := A.xt r
  zero := A.xt_zero r
  add := A.xt_add r
  fill := A.xt_fill r
  commute i k := by
    rw [← cancel_mono (A.U r 0).arrow,assoc,emap_arrow, ← assoc,xt_arrow,assoc,E.commute,
      ← emap_arrow_assoc, ← xt_arrow,assoc]
  b := (b r).retraction
  left := (b r).id

lemma blind {r} (f : W ⟶ (A.U r 0 : C)) (i) :
    (∀ k, f ≫ (E.emulsion b r).π i k = 0) ↔ (f ≫ (A.U r 0).arrow) ≫ E.e i = 0 := by
  rw [Emulsion.dark, ← cancel_mono (A.U r 0).arrow,assoc,zero_comp,assoc, ← emap_arrow]
  rfl

lemma emulsion_zoom {r t : ℝ} {f : W ⟶ (A.U r 0 : C)}
    (z : ∀ (i : Gel p) (k : ℕ), i.η*k < t → f ≫ (E.emulsion b r).π i k = 0) :
    (A.U r (0.99*t)).Factors (f ≫ (A.U _ _).arrow) := by
  have through (i : Gel p) :
      ∃ g, g ≫ (A.U r (0.99*t)).arrow = (f ≫ (A.U _ _).arrow) ≫ E.e i := by
    let n := ⌈t/i.η⌉₊
    obtain ⟨g,h⟩ := ((E.emulsion b r).silence f i n).mp fun k l =>
      z i k ((lt_div_iff₀' i.η_pos).mp (Nat.lt_ceil.mp l))
    change f ≫ E.emap _ _ = g ≫ A.xt _ _ at h
    have m : MapsTo (A.x n ≫ E.e i) (A.U r 0) (A.U r (0.99*t)) :=
      (E.gain i n r 0).mono_right (A.anti r (by
        rw [zero_add,mul_assoc]
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀' i.η_pos).mp (Nat.le_ceil _)) (by norm_num)))
    refine ⟨g ≫ m.restrict, ?_⟩
    rw [assoc,m.restrict_arrow, ← assoc (Subobject.arrow _), ← xt_arrow,
      ← assoc, ← assoc, ← h,assoc,assoc,emap_arrow_assoc,E.proj,_root_.ite_eq_left rfl,assoc]
  choose g h using through
  have j : ∑ i, g i ≫ (A.U _ _).arrow = f ≫ (A.U _ _).arrow := by
    simp_rw [h, ← Preadditive.comp_sum,E.total,comp_id]
  rw [← j, ← Preadditive.sum_comp]
  exact factors_comp_arrow _

lemma emulsion_crop {r t : ℝ} (ht : 0 ≤ t) (i : Gel p) (k : ℕ)
    (h : min (1.01*i.η*(k+1)) (k+1) ≤ t) :
    ofLE _ _ (A.anti r ht) ≫ (E.emulsion b r).π i k = 0 := by
  have m : MapsTo (E.e i ≫ inv (A.x (k+1))) (A.U r t) (A.U r 0) := by
    rcases min_le_iff.mp h with h|h
    · exact (E.loss i (k+1) r 0).mono_left (A.anti r (by simpa using h))
    exact (E.maps i r t).comp ((A.maps_unx _ _ _).mono_left (A.anti r (by simpa using h)))
  refine ((E.emulsion b r).silence (ofLE _ _ (A.anti r ht)) i (k+1)).mpr
    ⟨m.restrict, ?_⟩ k (by omega)
  change _ ≫ E.emap _ _ = _ ≫ A.xt _ _
  rw [← cancel_mono (A.U r 0).arrow, assoc,emap_arrow,ofLE_arrow_assoc,assoc,
    xt_arrow,m.restrict_arrow_assoc,assoc,IsIso.inv_hom_id,comp_id]

def film : A.Film where
  K r := (E.emulsion b r).K
  π r := (E.emulsion b r).π
  limit r := (E.emulsion b r).limit
  shift r := (E.emulsion b r).shift
  tune e _ z := (E.blind b ..).mpr (e ▸ (E.blind b ..).mp z)
  zoom := E.emulsion_zoom b
  crop := E.emulsion_crop b

end Exposure
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
