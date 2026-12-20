module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Realize

/-!
# Spin in a finite box

Changes out chart e for e'. We define the chart rotation on all charts d
(but only use it on those containing the affected addresses).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Atlas
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

def rotor (e e' : Chart W α) (t : Finset α) : W.C.Back.Arr :=
  (e'.arr ⊚ e.arr.inv) * (D.box (t \ e.supp)).back.id

def rotate (e e' d : Chart W α) : Chart W α :=
  ⟨d.supp, D.rotor e e' d.supp ⊚ d.arr⟩

theorem rotate_pre (e e' d : Chart W α) (u) :
    D.rotate e e' (d.pre u) = (D.rotate e e' d).pre u :=
  Chart.ext rfl (Arr.comp_assoc ..).symm

namespace Loc
open Arr

variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  {w : Finset α} {C : W.C.Ob} {c : Chart W α}
  {e' : Chart W α} (he : D.Loc s A e) (he' : D.Loc s A e')
include he he'

theorem rotor_on (sub : s ⊆ t) :
    D.rotor e e' t :ₒ (D.box t).back ⟶ (D.box t).back := by
  rw [rotor, he.supp]
  rw [← D.extend sub]
  wt

theorem rotate_loc (hd : D.Loc t B d) (sub : s ⊆ t) :
    D.Loc t B (D.rotate e e' d) := by
  have := he.rotor_on he' sub
  have i : (D.rotor e e' t).Iso := by unfold rotor; wt
  refine ⟨hd.supp, ?_, ?_⟩ <;> dsimp only [rotate] <;> rw [hd.supp] <;> wt

theorem rotate_eq : D.rotate e e' e = e' := by
  refine Chart.ext (he.supp.trans he'.supp.symm) ?_
  dsimp only [rotate, rotor]
  rwₒ [Finset.sdiff_self, D.empty, Ob.back_one, Ob.id_one, mul_one,
    comp_assoc, he.iso.inv_comp, comp_id]

omit he' in
theorem rotor_union (sub : s ⊆ t) (dj : Disjoint t w) :
    D.rotor e e' (t ∪ w) = D.rotor e e' t * (D.box w).back.id := by
  have eq : (t ∪ w) \ e.supp = (t \ e.supp) ∪ w := by
    rw [Finset.union_sdiff_distrib, he.supp,
      Finset.sdiff_eq_self_of_disjoint (dj.symm.mono_right sub)]
  rw [rotor, eq, D.union (dj.mono_left Finset.sdiff_subset),
    Ob.back_mul, Ob.id_mul, ← mul_assoc, rotor]

theorem rotate_mul (hd : D.Loc t B d) (hc : D.Loc w C c)
    (sub : s ⊆ t) (dj : Disjoint t w) :
    D.rotate e e' (d * c) = D.rotate e e' d * c := by
  refine Chart.ext rfl ?_
  have := he.rotor_on he' sub
  dsimp only [rotate, Chart.arr_mul]
  rwₒ [Chart.supp_mul, hd.supp, hc.supp, he.rotor_union sub dj,
    ← comp_mul_comp, id_comp]

theorem mul_rotate (hc : D.Loc w C c) (hd : D.Loc t B d)
    (sub : s ⊆ t) (dj : Disjoint w t) :
    D.rotate e e' (c * d) = c * D.rotate e e' d := by
  refine Chart.ext rfl ?_
  have := he.rotor_on he' sub
  have ap := (D.apart dj.symm).back
  have comm : Commute (D.rotor e e' t) (D.box w).back.id := by
    apply commute_of_apart <;> wt
  dsimp only [rotate, Chart.arr_mul]
  rwₒ [Chart.supp_mul, hd.supp, hc.supp, Finset.union_comm,
    he.rotor_union sub dj.symm, comm.eq, ← comp_mul_comp, id_comp]

end Loc

def Spinning (e e' : Chart W α) (r : RIso M M) : Prop :=
  ∀ {t B d}, D.Loc t B d → e.supp ⊆ t →
    D.Carries r B d (D.rotate e e' d)

def spin (e e' : Chart W α) : RIso M M :=
  let : Nonempty (RIso M M) := ⟨1⟩
  Classical.epsilon (D.Spinning e e')

namespace Loc

variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  {w : Finset α} {C : W.C.Ob} {c : Chart W α}
  {e' : Chart W α} (he : D.Loc s A e) (he' : D.Loc s A e')
include he he'

theorem spinning : D.Spinning e e' (D.spin e e') := by
  obtain ⟨r, hr⟩ := D.realize s id (D.rotate e e')
    (fun sub hd => he.rotate_loc he' hd sub) (D.rotate_pre _ _)
    (fun sub hd hc dj => ⟨dj, _, hc, he.rotate_mul he' hd hc sub dj⟩)
    (fun t h => ⟨t, h, rfl⟩)
  refine Classical.epsilon_spec (p := D.Spinning e e') ⟨r, ?_⟩
  intro t B d hd sub
  rw [he.supp] at sub
  exact hr sub hd

theorem spin_rotate (hd : D.Loc t B d) (sub : s ⊆ t) :
    D.Carries (D.spin e e') B d (D.rotate e e' d) :=
  he.spinning he' hd (by rwa [he.supp])

theorem spin_mul (hd : D.Loc t B d) (dj : Disjoint s t) :
    D.Carries (D.spin e e') (A * B) (e * d) (e' * d) := by
  simpa only [he.rotate_mul he' he hd (by rfl) dj, he.rotate_eq he'] using
    he.spin_rotate he' (he.mul hd dj) Finset.subset_union_left

theorem mul_spin (hd : D.Loc t B d) (dj : Disjoint t s) :
    D.Carries (D.spin e e') (B * A) (d * e) (d * e') := by
  simpa only [he.mul_rotate he' hd he (by rfl) dj, he.rotate_eq he'] using
    he.spin_rotate he' (hd.mul he dj) Finset.subset_union_right

theorem spin_chart : D.Carries (D.spin e e') A e e' := by
  simpa only [he.rotate_eq he'] using he.spin_rotate he' he (by rfl)

theorem spin_fix (hd : D.Loc t B d) (dj : Disjoint s t) :
    D.Carries (D.spin e e') B d d := by
  intro x hx
  rwₒ [← he.see_left hd dj hx, he.spin_mul he' hd dj,
    he.see_left hd dj hx, he'.see_left hd dj hx]

theorem spin_inv : (D.spin e e')⁻¹ = D.spin e' e := by
  apply inv_eq_of_mul_eq_one_left
  refine he.ext_tensor ?_
  intro t B d hd dj x hx
  rw [RIso.mul_apply, he.spin_mul he' hd dj _ hx,
    he'.spin_mul he hd dj _ hx, RIso.one_apply]

theorem spin_rotate_mul (hd : D.Loc t B d) (hc : D.Loc w C c)
    (sub : s ⊆ t) (dj : Disjoint t w) :
    D.Carries (D.spin e e') (B * C) (d * c) (D.rotate e e' d * c) := by
  rw [← he.rotate_mul he' hd hc sub dj]
  exact he.spin_rotate he' (hd.mul hc dj) (sub.trans Finset.subset_union_left)

theorem spin_mul_rotate (hc : D.Loc w C c) (hd : D.Loc t B d)
    (sub : s ⊆ t) (dj : Disjoint w t) :
    D.Carries (D.spin e e') (C * B) (c * d) (c * D.rotate e e' d) := by
  rw [← he.mul_rotate he' hc hd sub dj]
  exact he.spin_rotate he' (hc.mul hd dj) (sub.trans Finset.subset_union_right)

theorem spin_comm {d'} (hd : D.Loc t B d) (hd' : D.Loc t B d') (dj : Disjoint s t) :
    Commute (D.spin e e') (D.spin d d') := by
  refine (he.mul hd dj).ext_tensor ?_
  intro w C c hc dj' x hx
  rw [mul_assoc] at hx ⊢
  obtain ⟨dj₁, dj₂⟩ := Finset.disjoint_union_left.mp dj'
  have ds := Finset.disjoint_union_right.mpr ⟨dj, dj₁⟩
  have hdc := hd.mul hc dj₂
  have sub : t ⊆ t ∪ w := Finset.subset_union_left
  rw [RIso.mul_apply, RIso.mul_apply, hd.spin_mul_rotate hd' he hdc sub ds _ hx,
    he.spin_mul he' (hd.rotate_loc hd' hdc sub) ds _ hx, he.spin_mul he' hdc ds _ hx,
    hd.spin_mul_rotate hd' he' hdc sub ds _ hx]

end Loc
end OAI.NumberTheory.BSD.RADCOM.C14.Atlas
