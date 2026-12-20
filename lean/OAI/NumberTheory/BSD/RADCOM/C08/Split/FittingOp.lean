module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SlotRank
public import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# The Fitting projector
On a rank-complete sheet an endomorphism has complementary limit kernel
(`nil`) and limit image (`stable`). The corresponding projector
commutes with the centralizer of the endomorphism.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Fitting
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {C : Sheet} {X : C.Ob}

attribute [local wt] Hom.src_arr Hom.tgt_arr

section
variable {f g : X.End}

theorem ker_stable (h : Commute f g) : g.arr.map f.arr.ker ≤ f.arr.ker := by
  rwₒ [Arr.map_le_iff_le_comap, ← ker_comp, ← Hom.arr_mul, h.eq, Hom.arr_mul]
  exact ker_le_ker_comp ..

theorem im_stable (h : Commute f g) : g.arr.map f.arr.im ≤ f.arr.im := by
  rw [← im_comp, ← Hom.arr_mul, ← h.eq, Hom.arr_mul]
  exact im_comp_le_im ..

theorem ker_pow_mono (f : X.End) : Monotone fun n : ℕ => (f ^ n).arr.ker :=
  monotone_nat_of_le_succ fun n => by
    rw [pow_succ', Hom.arr_mul]; exact ker_le_ker_comp ..

theorem im_pow_anti (f : X.End) : Antitone fun n : ℕ => (f ^ n).arr.im :=
  antitone_nat_of_succ_le fun n => by
    rw [pow_succ, Hom.arr_mul]; exact im_comp_le_im ..

end

variable (f : X.End)

def nil : C.Cut := ⨆ n : ℕ, (f ^ n).arr.ker

def stable : C.Cut := ⨅ n : ℕ, (f ^ n).arr.im

def nilProj : X.End := ⟨X.project (nil f) (stable f), by wt⟩

variable [C.Length] [C.Complete]

theorem tendsto_ker : Tendsto (fun n : ℕ => (f ^ n).arr.ker) atTop (𝓝 (nil f)) :=
  tendsto_atTop_ciSup (ker_pow_mono f)
    ⟨X.full, by rintro _ ⟨n, rfl⟩; wt⟩

theorem tendsto_im : Tendsto (fun n : ℕ => (f ^ n).arr.im) atTop (𝓝 (stable f)) :=
  tendsto_atTop_ciInf (im_pow_anti f) ⟨⊥, fun _ _ => bot_le⟩

@[wt] theorem nil_le_full : nil f ≤ X.full :=
  le_of_tendsto' (tendsto_ker f) fun _ => by wt

@[wt] theorem stable_le_full : stable f ≤ X.full :=
  le_of_tendsto' (tendsto_im f) fun _ => by wt

theorem ker_le_nil : f.arr.ker ≤ nil f := by
  simpa only [pow_one] using ge_of_tendsto (tendsto_ker f)
    ((eventually_ge_atTop 1).mono fun _ h => ker_pow_mono f h)

theorem lengths : len (stable f) + len (nil f) = len X.full := by
  exact tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_im f).len.add (tendsto_ker f).len) tendsto_const_nhds
    (.of_forall fun n => by
      have h := (f ^ n).arr.len_map_add (show X.full ≤ _ by wt)
      rw [map_full (by wt), inf_eq_right.mpr (by wt)] at h
      exact h)


theorem disjoint : Disjoint (nil f) (stable f) := by
  have e : len (stable f) + len (stable f ⊓ nil f) = len (stable f) := by
    have t : Tendsto (fun n : ℕ => n+n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
    exact tendsto_nhds_unique_of_eventuallyEq
      ((((tendsto_im f).len).comp t).add ((tendsto_im f).inf_nhds (tendsto_ker f)).len)
      (tendsto_im f).len (.of_forall fun n => by
        change len (f ^ (n+n)).arr.im + _ = _
        rw [pow_add, Hom.arr_mul, im_comp]
        exact Arr.len_map_add _ (by wt))
  rw [add_eq_left] at e
  apply Disjoint.symm
  rw [disjoint_iff]
  exact (eq_of_len_eq bot_le (e.trans Cut.len_bot.symm).symm).symm

theorem sup : nil f ⊔ stable f = X.full := by
  apply eq_of_len_eq (by wt)
  simpa only [(disjoint f).eq_bot, Cut.len_bot, zero_add, ← lengths f]
    using (len_val (nil f) (stable f)).trans (add_comm ..)

theorem isProj : (nilProj f).arr.ProjOn X (nil f) :=
  projOn_project (disjoint f) (sup f)

theorem ker : (nilProj f).arr.ker = stable f :=
  ker_project (disjoint f) (sup f)

theorem idem : IsIdempotentElem (nilProj f) :=
  Hom.ext (proj_iff.mp (isProj f).toProj).2


theorem commute {g : X.End} (h : Commute f g) : Commute (nilProj f) g := by
  apply Commute.symm
  apply Hom.ext
  rw [Hom.arr_mul, Hom.arr_mul, (isProj f).toProj.intertwine_iff (isProj f).toProj g.on,
    (isProj f).im, ker]
  constructor
  · exact le_of_tendsto_of_tendsto'
      ((g.arr.continuous_map.tendsto _).comp (tendsto_ker f)) (tendsto_ker f)
      (fun _ => ker_stable (h.pow_left _))
  · exact le_of_tendsto_of_tendsto'
      ((g.arr.continuous_map.tendsto _).comp (tendsto_im f)) (tendsto_im f)
      (fun _ => im_stable (h.pow_left _))

theorem le_stable {g : X.End} (h : Commute f g) (hu : IsUnit (g - f)) :
    g.arr.ker ≤ stable f := by
  have hb : (g - f).arr.ker = ⊥ := by
    obtain ⟨u, e⟩ := hu.exists_left_inv
    apply bot_unique
    refine (ker_le_ker_comp u.arr _).trans ?_
    rw [← Hom.arr_mul, e]
    simp
  have hd : g.arr.ker ⊓ f.arr.ker = ⊥ :=
    bot_unique ((le_ker_sub ..).trans hb.le)
  have he : f.arr.map g.arr.ker = g.arr.ker := by
    apply eq_of_len_eq (ker_stable h.symm)
    have h := f.arr.len_map_add (show g.arr.ker ≤ _ by wt)
    rwa [hd, Cut.len_bot, add_zero] at h

  apply ge_of_tendsto' (tendsto_im f)
  intro n
  induction n with
  | zero => rw [pow_zero, Hom.arr_one, im_id]; wt
  | succ n ih =>
    rw [pow_succ', Hom.arr_mul, im_comp, ← he]
    exact f.arr.map_mono ih

section Slot

variable [C.Tensor] [C.Rectangle] [C.ProductLength] {Y : C.Ob}

theorem natural (s : Slot X Y) : s.op (nilProj f) = nilProj (s.op f) := by
  have := ProductLength.flatRects (C := C)
  have c := s.uniformContinuous_cut.continuous
  have hn : s.cut (nil f) = nil (s.op f) :=
    tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp (tendsto_ker f))
      (tendsto_ker (s.op f)) (.of_forall fun n => by rw [Function.comp_apply,
        Slot.cut_ker, map_pow])
  have hs : s.cut (stable f) = stable (s.op f) :=
    tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp (tendsto_im f))
      (tendsto_im (s.op f)) (.of_forall fun n => by rw [Function.comp_apply,
        Slot.cut_im, map_pow])
  apply Hom.ext
  refine Proj.uniq (proj_iff.mpr ⟨(s.op (nilProj f)).on,
    congrArg Hom.arr ((idem f).map s.op)⟩) (isProj (s.op f)).toProj ?_ ?_
  · rw [← Slot.cut_im, (isProj f).im, hn, (isProj _).im]
  · rw [← Slot.cut_ker, ker, ker, hs]

end Slot

end OAI.NumberTheory.BSD.RADCOM.Split.Fitting
