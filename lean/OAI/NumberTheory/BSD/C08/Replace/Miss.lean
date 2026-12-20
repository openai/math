module
public import OAI.NumberTheory.BSD.C08.Pose.Basic
public import OAI.NumberTheory.BSD.Cat.Slice

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose

variable {C : Stage} {A X B Y T : C.Obj} {P : A.Pose X} {Q : B.Pose Y}
variable {f : A ⟶ₒ B} {g : X ⟶ₒ Y}

/-- Passing from upper endpoints to intervals misses at most the
rank missed on the uppers. -/
theorem Desc.miss_le (d : P.Desc Q f g) :
    Y.vol - len g.range ≤ len Q.hi - len (f.map P.hi) := by
  rw [← add_sub_add_right_eq_sub Y.vol _ (len Q.lo), ← Q.len_hi, ← Q.len_pre, d.pre_range]
  exact sub_le_sub_left (len_mono le_sup_right) _

/-- If ambient map epic and there's an incoming radix in its kernel, the
missed rank on intervals is bounded using deficiencies of uppers and the
preimage of upper along the radix. -/
theorem Desc.miss_le_of_rad (d : P.Desc Q f g) (hf : Surjective f)
    (r : T ⟶ₒ A) (hr : f.comp r = 0) :
    Y.vol - len g.range ≤
      (A.vol - len P.hi) - (B.vol - len Q.hi) - (T.vol - len (r.comap P.hi)) := by
  refine d.miss_le.trans ?_
  have hr' : r.range ≤ f.ker := by
    intro a ha
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp ha
    rw [Hom.mem_ker]
    exact congrArg (fun (h : T ⟶ₒ B) => h x) hr
  have hrad := gap_mono_left hr' P.hi
  rw [← r.map_top, r.gap_map, gap_of_ge le_top, gap_eq, inf_comm] at hrad
  have hker := f.rank ⊤
  rw [top_inf_eq, Hom.map_top, Hom.range_eq_top.mpr hf] at hker
  change B.vol + len f.ker = A.vol at hker
  change T.vol - _ ≤ _ at hrad
  linarith only [hrad, hker, f.rank P.hi]

/-! ## Wrapping poses in a change of length -/

variable (s : Slice C) [s.Law]

theorem ok_bar (P : A.Pose X) (ha : s.ok A) : s.ok P.bar :=
  s.ok_surj ha P.π P.surjective

theorem ok_obj (P : A.Pose X) (ha : s.ok A) : s.ok X :=
  s.ok_inj (P.ok_bar s ha) P.ι P.injective

@[implicit_reducible] def wrap (P : A.Pose X) (ha : s.ok A) :
    (s.wrap A ha).Pose (s.wrap X (P.ok_obj s ha)) where
  bar := s.wrap _ (P.ok_bar s ha)
  π := s.wrapHom _ _ P.π
  ι := s.wrapHom _ _ P.ι
  surjective := P.surjective
  injective := P.injective

theorem Desc.wrap (d : P.Desc Q f g) (ha : s.ok A) (hb : s.ok B) :
    (P.wrap s ha).Desc (Q.wrap s hb) (s.wrapHom _ _ f) (s.wrapHom _ _ g) := d

theorem Desc.miss_le_of_rad_slice (d : P.Desc Q f g)
    (ha : s.ok A) (hb : s.ok B) (ht : s.ok T)
    (hf : Surjective f) (r : T ⟶ₒ A) (hr : f.comp r = 0) :
    s.wt Y - s.len g.range ≤
      (s.wt A - s.len P.hi) - (s.wt B - s.len Q.hi) - (s.wt T - s.len (r.comap P.hi)) := by
  rw [← s.len_wrapCut (Q.ok_obj s hb), ← s.len_wrapCut ha, ← s.len_wrapCut hb,
    ← s.len_wrapCut ht, ← s.vol_wrap Y (Q.ok_obj s hb), ← s.vol_wrap _ ha,
    ← s.vol_wrap _ hb, ← s.vol_wrap _ ht]

  exact (d.wrap s ha hb).miss_le_of_rad hf (s.wrapHom ht _ r)
    (congrArg (s.wrapHom ht hb) hr)

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Pose
