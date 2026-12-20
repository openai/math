module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Ops
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Pattern calculations

In particular, invariance of rank under shifts within kinds
(`Frame.Valid.r_shift`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet

variable {p q : Finset Pos} {u v : HMat ℕ} {f g : Pos → Pos}
variable {Ω Ω' : Set Pos} {x y : Pos}

lemma union_sub (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω) :
    (↑(p ∪ q) : Set Pos) ⊆ Ω := by
  rw [Finset.coe_union]
  exact Set.union_subset hp hq

lemma pd_base (p : Finset Pos) : (base p).PD (marks p) :=
  (HMat.PD.diagId _).rat_smul (by norm_num)

lemma base_union (d : Disjoint p q) : base (p ∪ q) = base p + base q := by
  unfold base
  rw [marks_union, HMat.diagId_union (disjoint_marks d), smul_add]

@[simp] lemma base_empty : base ∅ = 0 := by simp [base]

lemma ren_base (h : Set.InjOn f p) : (base p).ren (axisMap f) = base (p.image f) := by
  unfold base
  rw [HMat.ren_rat_smul, HMat.ren_diagId (axisMap_injOn h), marks_image]

lemma scale_union (d : Disjoint p q) (u v t) :
    scale (p ∪ q) (u+v) t = scale p u t + scale q v t := by
  unfold scale
  rw [base_union d, add_add_add_comm u, smul_add, add_sub_add_comm]

@[simp] lemma scale_zero_left (p t) : scale p 0 t = radial p t := by simp [scale, radial]

@[simp] lemma scale_one (p u) : scale p u 1 = u := by simp [scale]

@[simp] lemma radial_one (p) : radial p 1 = 0 := by simp [radial]

lemma radial_union (d : Disjoint p q) (t) :
    radial (p ∪ q) t = radial p t + radial q t := by simpa using scale_union d 0 0 t

lemma ren_scale (h : Set.InjOn f p) (u t) :
    (scale p u t).ren (axisMap f) = scale (p.image f) (u.ren (axisMap f)) t := by
  simp [scale, ren_base h]

lemma ren_radial (h : Set.InjOn f p) (t) :
    (radial p t).ren (axisMap f) = radial (p.image f) t := by simp [radial, ren_base h]

lemma mem_box : u ∈ box p ↔ Ok p u := Iff.rfl

lemma ok_iff : Ok p u ↔ (u + base p).PD (marks p) :=
  ⟨Ok.pdf, fun h => ⟨by simpa using h.width.sub (pd_base p).width, h⟩⟩

@[simp] lemma ok_empty : Ok ∅ u ↔ u = 0 := by simp [ok_iff]

@[simp] lemma ok_sub_base : Ok p (u - base p) ↔ u.PD (marks p) := by simp [ok_iff]

lemma ok_radial (p : Finset Pos) {t : ℚ} (ht : 0 < t) : Ok p (radial p t) :=
  ok_sub_base.mpr ((pd_base p).rat_smul ht)

namespace Ok

@[simp] lemma zero : Ok p 0 := by simpa [ok_iff] using pd_base p

lemma mem (hu : Ok p u) : u ∈ box p := hu

lemma add (hu : Ok p u) (hv : Ok q v) (d : Disjoint p q) : Ok (p ∪ q) (u+v) := by
  rw [ok_iff, base_union d, marks_union, add_add_add_comm]
  exact hu.pdf.add_union hv.pdf

lemma mono (hu : Ok p u) (h : p ⊆ q) : Ok q u := by
  simpa [Finset.union_sdiff_of_subset h] using
    hu.add (q := q \ p) .zero Finset.disjoint_sdiff

lemma of_le (hu : Ok p u) (hv : v.Width (marks p)) (hle : u ≤ v) : Ok p v :=
  ok_iff.mpr (hu.pdf.of_le (hv.add (pd_base p).width) (by simpa using hle))

lemma of_nonneg (hv : v.Width (marks p)) (h : 0 ≤ v) : Ok p v := zero.of_le hv h

lemma add_nonneg (hu : Ok p u) (hv : v.Width (marks p)) (h : 0 ≤ v) : Ok p (u+v) :=
  hu.of_le (hu.width.add hv) (le_add_of_nonneg_right h)

lemma ren (hu : Ok p u) (hf : ∀ x ∈ p, (f x).src = x.src) (hi : Set.InjOn f p) :
    Ok (p.image f) (u.ren (axisMap f)) := by
  rw [ok_iff, ← ren_base hi, ← HMat.ren_add, marks_image]
  exact hu.pdf.ren (axisMap_color_on hf) (axisMap_injOn hi)

lemma shift (hu : Ok p u) (hf : Shift p Ω f) :
    Ok (p.image f) (u.ren (axisMap f)) :=
  hu.ren hf.src hf.inj

lemma shift_good (hu : Ok p u) (hf : Shift p Ω f) : Good Ω (u.ren (axisMap f)) :=
  (hu.shift hf).good hf.image_sub

lemma ren_congr (hu : Ok p u) (h : Set.EqOn f g p) :
    u.ren (axisMap f) = u.ren (axisMap g) :=
  hu.on.ren_congr (axisMap_eq_on h)

lemma recopy (hu : Ok p u) (σ : Equiv.Perm ℕ) :
    Ok (p.image (Pos.recopy σ)) (u.ren (recopyAxes σ)) :=
  hu.ren (fun _ _ => rfl) (Pos.recopy_injective σ.injective).injOn

lemma swap (hu : Ok p u) (s : Sw p x y) : Ok p (u.ren (swapAxes x y)) :=
  (hu.shift s.shift).mono (Finset.coe_subset.mp s.shift.image_sub)

lemma exists_le_radial (hu : Ok p u) : ∃ t : ℚ, 0 < t ∧ u ≤ radial p t := by
  obtain ⟨t, ht, hb⟩ := (pd_base p).exists_le_rat_smul hu.pdf.on
  exact ⟨t, ht, le_sub_iff_add_le.mpr hb⟩

lemma exists_scale_nonneg (hu : Ok p u) : ∃ t : ℚ, 0 < t ∧ 0 ≤ scale p u t := by
  obtain ⟨t, ht, hb⟩ := hu.pdf.exists_le_rat_smul (pd_base p).on
  exact ⟨t, ht, sub_nonneg.mpr hb⟩

lemma exists_scale_nonpos (hu : Ok p u) : ∃ t : ℚ, 0 < t ∧ scale p u t ≤ 0 := by
  obtain ⟨t, ht, hb⟩ := (pd_base p).exists_sub_rat_smul hu.pdf.width
  exact ⟨t, ht, sub_nonpos.mpr (sub_nonneg.mp hb.nonneg)⟩

lemma scale (hu : Ok p u) {t : ℚ} (ht : 0 < t) : Ok p (scale p u t) :=
  ok_sub_base.mpr (hu.pdf.rat_smul ht)

end Ok

lemma box_domain (p) : Pen.Domain (marks p) (box p) where
  width h := (mem_box.mp h).width
  upper h hv hle := ((mem_box.mp h).of_le hv hle).mem
  lower h := by
    obtain ⟨t, ht, hb⟩ := (mem_box.mp h).pdf.lower
    exact ⟨t, ht, mem_box.mpr (ok_iff.mpr (by rwa [sub_add_eq_add_sub]))⟩

namespace Good

@[simp] lemma zero : Good Ω 0 := Ok.zero.good (p := ∅) (by simp)

lemma bigger (hu : Good Ω u) (hq : (↑q : Set Pos) ⊆ Ω) :
    ∃ p : Finset Pos, (↑p : Set Pos) ⊆ Ω ∧ Ok p u ∧ q ⊆ p := by
  obtain ⟨p,hp,h⟩ := hu
  exact ⟨_, union_sub hp hq, h.mono Finset.subset_union_left, Finset.subset_union_right⟩

lemma pair (hu : Good Ω u) (hv : Good Ω v) :
    ∃ p : Finset Pos, (↑p : Set Pos) ⊆ Ω ∧ Ok p u ∧ Ok p v := by
  obtain ⟨q,hq,hv⟩ := hv
  obtain ⟨p,hp,hu,h⟩ := hu.bigger hq
  exact ⟨p,hp,hu,hv.mono h⟩

lemma bigger_swap (hu : Good Ω u) (s : Sw Ω x y) :
    ∃ p : Finset Pos, (↑p : Set Pos) ⊆ Ω ∧ Ok p u ∧ Sw p x y := by
  obtain ⟨p,hp,hu,h⟩ := hu.bigger (q := {x,y}) (by simp [Set.insert_subset_iff,s.left,s.right])
  exact ⟨p,hp,hu,h (by simp), h (by simp), s.kind⟩

lemma shift (hu : Good Ω u) (hf : Shift Ω Ω' f) : Good Ω' (u.ren (axisMap f)) := by
  obtain ⟨p,hp,h⟩ := hu
  exact h.shift_good (hf.mono_left hp)

lemma swap (hu : Good Ω u) (s : Sw Ω x y) : Good Ω (u.ren (swapAxes x y)) :=
  hu.shift s.shift

lemma recopy {σ : Equiv.Perm ℕ} (hu : Good Ω u)
    (hm : Set.MapsTo (Pos.recopy σ) Ω Ω') : Good Ω' (u.ren (recopyAxes σ)) := by
  obtain ⟨p,hp,h⟩ := hu
  refine (h.recopy σ).good ?_
  rw [Finset.coe_image]
  exact (hm.mono_left hp).image_subset

end Good

@[simp] lemma good_finset : Good p u ↔ Ok p u := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact h.mono (Finset.coe_subset.mp hq)
  · exact fun h => h.good subset_rfl

namespace Frame

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length] {F : Frame T C}

omit [C.Linear KB] in
lemma r_nonneg (F : Frame T C) (u) : 0 ≤ F.r u := Ob.rk_nonneg _

lemma Valid.r_swap (h : F.Valid Ω) (s : Sw Ω x y) (hu : Good Ω u) :
    F.r (u.ren (swapAxes x y)) = F.r u := by
  simpa using (h.sw_iso s hu).rk_eq.symm

lemma Valid.r_shift (h : F.Valid Ω) (hp : (↑p : Set Pos) ⊆ Ω) (hf : Shift p Ω f)
    (hu : Ok p u) : F.r (u.ren (axisMap f)) = F.r u := by
  obtain ⟨a,-,ha,he⟩ := hf.lift_swaps hp (fun a => F.r (u.ren (axisMap a)) = F.r u)
    (by simp) (by
      intro a x y ha e s
      rw [axisMap_comp, ← HMat.ren_ren]
      exact (h.r_swap s ((hu.good hp).shift ha)).trans e)
  rwa [← hu.ren_congr he]

lemma Ready.valid (h : F.Ready Ω) : F.Valid Ω := h.toValid
lemma Pure.ready (h : F.Pure Ω) : F.Ready Ω := h.toReady

lemma Pure.r_add (h : F.Pure Ω) (hp : (↑p : Set Pos) ⊆ Ω) (hq : (↑q : Set Pos) ⊆ Ω)
    (d : Disjoint p q) (hu : Ok p u) (hv : Ok q v) : F.r (u+v) = F.r u * F.r v := by
  rw [← F.v_sample ((hu.add hv d).good (union_sub hp hq)),
      ← F.v_sample (hu.good hp), ← F.v_sample (hv.good hq)]
  exact h.mult hp hq d hu hv

lemma Pure.mono (h : F.Pure Ω) (e : Ω' ⊆ Ω) : F.Pure Ω' where
  toReady := h.ready.mono e
  one := h.one
  mult _ _ hp hq d _ _ hu hv := by
    rw [F.v_sample ((hu.add hv d).good (union_sub hp hq)),
        F.v_sample (hu.good hp), F.v_sample (hv.good hq)]
    exact h.r_add (hp.trans e) (hq.trans e) d hu hv

end Frame
end OAI.NumberTheory.BSD.RADCOM.SF
