module

public import OAI.Geometry.PlaneColoring.Cover.CrownWinding

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover

open Filter Set _root_.Topology
open scoped InnerProductSpace

/-!
## Seams through the crown
-/

section

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

namespace Compass

open Polar
variable (C : Compass H x 1)

lemma shift_mid (i) : C.mid (i+C.n) = C.mid i + 6 := by simpa using C.shift i

private lemma bounds (i) : ∃ s t, ∀ j,
    (closeMid (C.mid j) s → j ≤ i) ∧ (closeMid (C.mid j) t → i < j) := by
  have hn : 0 < (C.n:ℤ) := by rcases C.toCircuit.card with h|h <;> omega
  have hfin := (finite_Ico i (i+(C.n:ℤ))).image C.mid
  obtain ⟨l,hl⟩ := hfin.bddBelow
  obtain ⟨r,hr⟩ := hfin.bddAbove
  refine ⟨l-3,r+3,fun j => ?_⟩
  obtain ⟨u,hu,k,rfl⟩ : ∃ u ∈ Ico i (i+C.n), ∃ k, j = u+(C.n:ℤ)*k := by
    have := Int.emod_nonneg (j-i) hn.ne'
    have := Int.emod_lt_of_pos (j-i) hn
    have := Int.emod_add_mul_ediv (j-i) (C.n:ℤ)
    exact ⟨i+(j-i)%(C.n:ℤ), ⟨by omega,by omega⟩, (j-i)/(C.n:ℤ), by omega⟩
  rw [shift_mul C.shift_mid]
  have hl := hl (mem_image_of_mem _ hu)
  have hr := hr (mem_image_of_mem _ hu)
  constructor
  · intro h
    have hk : k < 0 := by exact_mod_cast (show (k:ℝ) < 0 by linarith [(abs_lt.mp h).2])
    have := mul_nonpos_of_nonneg_of_nonpos hn.le (show k+1 ≤ 0 by omega)
    linarith [hu.2]
  · intro h
    have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith [(abs_lt.mp h).1])
    exact hu.1.trans_lt (lt_add_of_pos_right _ (mul_pos hn hk))

lemma seam (i) : ∃ K, H.Seam x (C.color i) (C.color (i+1)) K := by
  obtain ⟨s,t,hb⟩ := C.bounds i
  let Q := H (C.color i) ∩ H (C.color (i+1))
  refine (hex (H := H) (x := x) (s := s) (t := t)
    (C.Indexed (Iic i)) (· ∈ Q) ?_ ?_ ?_).elim ?_
  · filter_upwards [C.eventually_indexed] with r hr a ha
    obtain ⟨j,-,rfl,hj⟩ := hr _ _ ha
    exact ⟨_,(hb j).1 hj,rfl,hj⟩
  · exact Eventually.of_forall fun _ _ _ ⟨j,hj,_,ht⟩ => ((hb j).2 ht).not_ge hj
  · filter_upwards [C.eventually_spot] with r hr u
    refine ⟨fun _ => C.indexed_stable _ (hr u), ?_⟩
    rintro _ b he ⟨j, (hj : j ≤ i), rfl, ht⟩ hn
    obtain ⟨k,hk,rfl,ht'⟩ := C.step (hr u) he ht
    have hk' : i < k := not_le.mp (fun hh => hn ⟨_,hh,rfl,ht'⟩)
    obtain rfl : i = j := by omega
    obtain rfl : k = i+1 := by omega
    exact ⟨H.mem_M.mp he.left,H.mem_M.mp he.right⟩
  · rintro K ⟨hc,hx,hnt,hQ⟩
    have hsub := closure_minimal (fun _ => hQ _) ((H.closed _).inter (H.closed _))
    refine ⟨_,hx,hsub,?_,hc.closure,hnt⟩
    exact (H.component_compact (C.color i) x).of_isClosed_subset isClosed_closure
      (hc.closure.subset_connectedComponentIn hx (fun _ hz => (hsub hz).1))

end Compass

namespace Seam
variable {K : Set ℂ}

lemma swap (h : H.Seam x a b K) : H.Seam x b a K :=
  ⟨h.mem, inter_comm .. ▸ h.subset, h.compact, h.preconnected, h.nontrivial⟩

lemma in_component (h : H.Seam x a b K) : K ⊆ connectedComponentIn (H a) x :=
  h.preconnected.subset_connectedComponentIn h.mem (fun _ hy => (h.subset hy).1)

lemma tangent (h : H.Seam x a b K) :
    ∃ t, H.ThroughTangent x a t ∧ H.ThroughTangent x b t := by
  obtain ⟨t,ht⟩ := freq_beam_of_nhdsNE (freq_ne_of_connected h.preconnected h.nontrivial h.mem)
  exact ⟨_,ht.mono (fun _ hy => h.in_component hy),ht.mono (fun _ hy => h.swap.in_component hy)⟩

end Seam

lemma Compass.through (C : Compass H x 1) (i) : H.Through x (C.color i) := by
  obtain ⟨_,h⟩ := C.seam i
  exact h.tangent.imp fun _ => And.left

variable [H.Good] [H.HasParity]

theorem Crown.seam (h : H.Crown x) (he : H.Edge x a b) : ∃ K, H.Seam x a b K := by
  obtain ⟨C⟩ := h.compass
  obtain ⟨i,hi⟩ := C.toCircuit.edge_iff.mp he
  rcases Palette.pair_eq hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact C.seam i
  · exact (C.seam i).imp fun _ => Seam.swap

end

/-!
## Through-tangent intervals and the sector construction
-/

section

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

namespace Compass

variable (C : Compass H x 1) {i : ℤ}

private lemma dot_mid (h : H.ThroughTangent x (C.color i) t) :
    0 < ⟪ray (C.mid i), ray t⟫_ℝ := by
  rw [C.ray_mid]
  exact C.dot h.tangent

private def tips (i : ℤ) : Set ℝ := {t | H.ThroughTangent x (C.color i) t ∧ closeMid (C.mid i) t}

private def lo (i) := sInf (C.tips i)
private def hi (i) := sSup (C.tips i)

private lemma lift_tip (h : H.ThroughTangent x (C.color i) t) :
    ∃ u ∈ C.tips i, ray u = ray t := by
  have hd := C.dot_mid h
  rw [real_inner_comm] at hd
  obtain ⟨u,eu,hu⟩ := closeMid.lift hd
  exact ⟨u, ⟨h.congr eu.symm,hu.symm⟩, eu⟩

private lemma tips_nonempty (i) : (C.tips i).Nonempty := by
  obtain ⟨t,h⟩ := C.through i
  obtain ⟨_,hu,-⟩ := C.lift_tip h
  exact ⟨_,hu⟩

private lemma tips_compact (i) : IsCompact (C.tips i) := by
  rw [show C.tips i = Icc (C.mid i - 3) (C.mid i + 3) ∩ {t | H.ThroughTangent x (C.color i) t}
      from ?_]
  · exact isCompact_Icc.inter_right (H.isClosed_throughTangent ..)
  ext t
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨⟨by linarith [(abs_lt.mp hc).2], by linarith [(abs_lt.mp hc).1]⟩, h⟩
  · rintro ⟨⟨h₁,h₂⟩,h⟩
    exact ⟨h,(inner_ray_pos (abs_le.mpr ⟨by linarith, by linarith⟩)).mp (C.dot_mid h)⟩

private lemma bounds_tip (h : t ∈ C.tips i) : C.lo i ≤ t ∧ t ≤ C.hi i :=
  ⟨csInf_le (C.tips_compact i).bddBelow h, le_csSup (C.tips_compact i).bddAbove h⟩

private lemma lo_tip (i) : C.lo i ∈ C.tips i :=
  (C.tips_compact i).sInf_mem (C.tips_nonempty i)

private lemma hi_tip (i) : C.hi i ∈ C.tips i :=
  (C.tips_compact i).sSup_mem (C.tips_nonempty i)

private lemma ordered (i) : C.lo i ≤ C.hi i := (C.bounds_tip (C.lo_tip i)).2

private lemma short (i) : C.hi i < C.lo i + 3 := by
  linarith [(abs_lt.mp (C.lo_tip i).2).2,(abs_lt.mp (C.hi_tip i).2).1]

private lemma inHull (h : t ∈ Icc (C.lo i) (C.hi i)) : H.ThroughHull x (C.color i) t :=
  ⟨_,_,(C.lo_tip i).1,(C.hi_tip i).1,h.1,h.2,C.short i⟩

private lemma solid_iff (i) : H.Solid x (C.color i) ↔ C.lo i < C.hi i := by
  refine ⟨?_,fun h => ⟨_,_,(C.lo_tip i).1,(C.hi_tip i).1,
    noncollinear_of_lt h (C.short i)⟩⟩
  rintro ⟨_,_,ht,hs,hne,-⟩
  obtain ⟨u,hu,eu⟩ := C.lift_tip ht
  obtain ⟨v,hv,ev⟩ := C.lift_tip hs
  by_contra! hn
  have e : u = v := by linarith [C.bounds_tip hu,C.bounds_tip hv]
  exact hne (by rw [← eu,← ev,e])

private lemma shift_bounds (i) :
    C.lo (i+C.n) = C.lo i + 6 ∧ C.hi (i+C.n) = C.hi i + 6 := by
  have forward {t} (h : t ∈ C.tips i) : t+6 ∈ C.tips (i+C.n) := by
    unfold tips
    rw [C.toCircuit.period, C.shift_mid]
    exact ⟨h.1.congr (ray_add_six t).symm,h.2.add 6⟩
  have backward {t} (h : t ∈ C.tips (i+C.n)) : t-6 ∈ C.tips i := by
    unfold tips at h
    rw [C.toCircuit.period, C.shift_mid] at h
    exact ⟨h.1.congr (ray_sub_six t).symm,
      by simpa [sub_eq_add_neg] using h.2.add (-6)⟩
  constructor
  · linarith [(C.bounds_tip (forward (C.lo_tip _))).1,
      (C.bounds_tip (backward (C.lo_tip _))).1]
  · linarith [(C.bounds_tip (forward (C.hi_tip _))).2,
      (C.bounds_tip (backward (C.hi_tip _))).2]

private lemma overlap (i) : C.lo i ≤ C.hi (i+1) ∧ C.lo (i+1) ≤ C.hi i := by
  obtain ⟨_,h⟩ := C.seam i
  obtain ⟨t,ht,ht'⟩ := h.tangent
  obtain ⟨u,hu,eu⟩ := C.lift_tip ht
  have hu' := ht'.congr eu.symm
  have hu'' : u ∈ C.tips (i+1) := ⟨hu',hu.2.step (C.gap _) (C.dot_mid hu')⟩
  constructor <;> linarith [C.bounds_tip hu,C.bounds_tip hu'']

private lemma overlap_left (i) : C.lo (i-1) ≤ C.hi i ∧ C.lo i ≤ C.hi (i-1) := by
  simpa using C.overlap (i-1)

private lemma diagonal_order [H.Good] (h : H.Blocker x {C.color i, C.color (i+2)}) :
    C.hi i < C.lo (i+2) := by
  -- Since we gain less than 3 across any one interval,
  -- and must go once around with at most two intervening intervals.
  have hw : C.lo i < C.hi (i+2) := by
    have h₂ := (C.overlap (i+2)).2
    have h₃ := (C.overlap (i+3)).2
    have h₄ := (C.overlap (i+4)).2
    rw [show i+2+1=i+3 by omega] at h₂
    rw [show i+3+1=i+4 by omega] at h₃
    have he := (C.shift_bounds i).1
    rcases C.toCircuit.card with hn|hn
    · rw [show i+4 = i+C.n by omega] at h₃
      linarith [C.short (i+3)]
    · rw [show i+4+1 = i+C.n by omega] at h₄
      linarith [C.short (i+3),C.short (i+4)]
  by_contra! hn
  exact h.hull_disjoint (C.through _) (C.through _)
    (C.inHull ⟨le_max_left ..,max_le (C.ordered _) hn⟩).hull
    (C.inHull ⟨le_max_right ..,max_le hw.le (C.ordered _)⟩).hull

-- Cut between previous and current sector. Staying in the overlap,
-- use the lo endpoint of current if it is later than that of previous;
-- otherwise go as high as possible.
private def cut (i) :=
  if C.lo (i-1) < C.lo i then C.lo i else min (C.hi (i-1)) (C.hi i)

private lemma cut_inside (i) :
    C.cut i ∈ Icc (C.lo (i-1)) (C.hi (i-1)) ∧ C.cut i ∈ Icc (C.lo i) (C.hi i) := by
  obtain ⟨h,h'⟩ := C.overlap_left i
  unfold cut
  split
  next hl => exact ⟨⟨hl.le,h'⟩,le_rfl,C.ordered _⟩
  exact ⟨⟨le_min (C.ordered _) h,min_le_left ..⟩,le_min h' (C.ordered _),min_le_right ..⟩

private lemma cut_next (i) : C.cut (i+1) ≤ C.hi i := by
  simpa using (C.cut_inside (i+1)).1.2

private lemma cut_shift (i) : C.cut (i+C.n) = C.cut i + 6 := by
  unfold cut
  rw [show i+C.n-1=i-1+C.n by omega,
    (C.shift_bounds _).1,(C.shift_bounds _).1,(C.shift_bounds _).2,(C.shift_bounds _).2]
  simp only [add_lt_add_iff_right]
  split
  · rfl
  · rw [min_add_add_right]

variable [H.Good]

private lemma cut_lt (i) : C.cut i < C.cut (i+1) := by
  by_cases hb : H.Blocker x {C.color (i-1), C.color (i-1+2)}
  · have hd := C.diagonal_order hb
    rw [show i-1+2=i+1 by omega] at hd
    exact lt_of_le_of_lt (C.cut_inside i).1.2
      (hd.trans_le (C.cut_inside (i+1)).2.1)
  -- In case of the missing blocker, lo(i-1)<lo(i) and hi(i)<hi(i+1).
  obtain ⟨hc,hz,-,hs⟩ := C.missing _ hb
  have aux {j} (h : C.color j ≠ C.color (i-1)) : C.hi j < C.lo (j+2) := by
    apply C.diagonal_order
    by_contra hn
    exact h ((C.missing j hn).2.1.trans hz.symm)
  have hl : C.lo (i-1) < C.lo i := by
    apply lt_of_le_of_lt (C.overlap_left (i-1)).2
    have h := aux (j := i-1-1) (C.toCircuit.distinct (by omega) (by omega))
    rwa [show i-1-1+2=i by omega] at h
  have hr : C.hi i < C.hi (i+1) := by
    refine (aux (C.toCircuit.distinct ?_ ?_).symm).trans_le ?_
    · omega
    · omega
    · rw [show i+2=i+1+1 by omega]
      exact (C.overlap _).2
  unfold cut
  rw [ite_eq_left hl,add_sub_cancel_right]
  split
  next h => exact h
  have hw := (C.solid_iff i).mp (hs _ (C.toCircuit.mem i))
  exact lt_min hw (hw.trans hr)

lemma solid (i) : H.Solid x (C.color i) :=
  (C.solid_iff i).mpr (lt_of_le_of_lt (C.cut_inside i).2.1 ((C.cut_lt i).trans_le (C.cut_next i)))

include C in
lemma sectors : Nonempty (H.Sectors x) :=
  ⟨{ n := C.n
     n_eq := C.n_eq
     crown := C.crown
     color := C.color
     eq_iff := C.eq_iff
     mem_iff := C.mem_iff
     edge_iff := C.toCircuit.edge_iff
     angle := C.cut
     ang_mono := strictMono_int_of_lt_succ C.cut_lt
     short := fun i => by linarith [C.short i, (C.cut_inside i).2.1, C.cut_next i]
     per := C.cut_shift
     inHull := fun i _ ht =>
       C.inHull ⟨(C.cut_inside i).2.1.trans ht.1, ht.2.trans (C.cut_next i)⟩ }⟩

end Compass

theorem Sectors.card (S : H.Sectors x) : S.n = 4 ∨ S.n = 5 := S.n_eq ▸ S.crown.card

theorem Sectors.mem (S : H.Sectors x) (i : ℤ) : S.color i ∈ H.M x :=
  S.mem_iff.mpr ⟨i,rfl⟩

theorem Sectors.period (S : H.Sectors x) (i : ℤ) : S.color (i + S.n) = S.color i :=
  S.eq_iff.mpr (by simp [Int.ModEq])

theorem Sectors.edge (S : H.Sectors x) (i : ℤ) : H.Edge x (S.color i) (S.color (i+1)) :=
  S.edge_iff.mpr ⟨_,rfl⟩

theorem Sectors.cover (S : H.Sectors x) (t : ℝ) :
    ∃ i, t ∈ Icc (S.angle i) (S.angle (i+1)) := by
  have hi : ∃ i, S.angle i ≤ t := by
    obtain ⟨n,hn⟩ := exists_int_lt ((t - S.angle 0)/6)
    exact ⟨0 + S.n*n, by rw [shift_mul S.per]; linarith⟩
  have hb : ∃ i, ∀ j, S.angle j ≤ t → j ≤ i := by
    obtain ⟨n,hn⟩ := exists_int_gt ((t - S.angle 0)/6)
    refine ⟨0 + S.n*n, fun j hj => S.ang_mono.le_iff_le.mp ?_⟩
    rw [shift_mul S.per]
    linarith
  obtain ⟨i,h,h'⟩ := Int.exists_greatest_of_bdd hb hi
  refine ⟨_,h,le_of_not_gt fun hn => ?_⟩
  exact (lt_add_one i).not_ge (h' _ hn.le)

variable [H.Good] [H.HasParity]

theorem Crown.exists_sectors (h : H.Crown x) : Nonempty (H.Sectors x) := by
  obtain ⟨C⟩ := h.compass
  exact C.sectors

def Crown.sectors (h : H.Crown x) : H.Sectors x :=
  Classical.choice h.exists_sectors

theorem Crown.solid (h : H.Crown x) (ha : a ∈ H.M x) : H.Solid x a := by
  obtain ⟨C⟩ := h.compass
  obtain ⟨i,rfl⟩ := C.mem_iff.mp ha
  exact C.solid i

theorem Crown.signed (h : H.Crown x) (hc : H.Contact x y a) : H.Near x y a ∨ H.Far x y a :=
  hc.signed (h.solid hc.2.1)

theorem Sectors.blocker_four (S : H.Sectors x) (h : S.n = 4) (i : ℤ) :
    H.Blocker x {S.color i, S.color (i+2)} := by
  have hd : H.D x := S.crown.resolve_right (by rw [← S.n_eq,h]; decide)
  have hn : S.color i ≠ S.color (i+2) := by
    rw [Ne, S.eq_iff, h, Int.modEq_iff_dvd]
    omega
  refine (hd.blocker_iff hn (S.mem _) (S.mem _)).mpr fun he => ?_
  obtain ⟨j,hj⟩ := S.edge_iff.mp he
  have := Palette.pair_eq hj
  simp only [S.eq_iff,h,Int.modEq_iff_dvd] at this
  omega

end

end OAI.Geometry.PlaneColoring.Cover
