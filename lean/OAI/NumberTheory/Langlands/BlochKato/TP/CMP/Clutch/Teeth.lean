module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Bite
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.StarRay
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.PatchLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.TrayFinite
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Finite-depth leaf kernels and lifts

-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-! ## Simultaneous leaf restriction kernel via trim cube -/

section

section

variable {R : Type} [Ring R] {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D} {I : Finset ℕ} {X : Posts D I} {z : Post D} {n : ℤ}

private lemma killed {u v w : Post D} (e : v = w)
    (f : Inc F u v) (g : Inc F u w) (x) :
    f.map.H n x = 0 ↔ g.map.H n x = 0 := by subst w; rfl

lemma Sew.pit (p : Sew F X z) (c : Clear p.sheet.cell n)
    {A : Post D} (e : X ∅ (Finset.empty_subset _) = A)
    (B : ℕ → Post D) (h : ∀ i (hi : ({i} : Finset ℕ) ⊆ I), X {i} hi = B i)
    (f : Inc F z A) (g : ∀ i ∈ I, Inc F A (B i)) :
    Injective (f.map.H n) ∧ ∀ x,
      (∃ y, f.map.H n y = x) ↔ ∀ i (hi : i ∈ I), (g i hi).map.H n x = 0 := by
  subst A
  refine ⟨p.injective c, fun x => (p.exact c x).trans ?_⟩
  constructor
  · intro a i hi
    exact (killed (h i (by simpa)) _ _ x).mp (a i _)
  · intro a i hi
    exact (killed (h i hi) _ _ x).mpr (a i (by simpa using hi))

end

lemma chew_of {E : Point} {F : Fabric E.R (Paint K)} (reg : Regular F)
    {X : Fan} {v : ℕ → Win} (hv : Inside X v) (d)
    (hp : ∀ s, ((hub K (X.trim v s) d).slot F).Pure 1) :
    Chew F X v hv d := by
  obtain ⟨a,b⟩ := (sew_trim reg hv d .off).pit (n := 1) (fun s _ => hp s)
    (congrArg (fun X => hub K X d) (X.trim_empty v))
    (fun i => hub K (X.atLeaf i (v i)) d)
    (fun i _ => congrArg (fun X => hub K X d) (X.trim_singleton ..))
    (bite_inc F X v d) (fun _ hi => drop_inc F hv d hi)
  exact ⟨a,b⟩

end

/-! ## Root depth comparison -/

section

variable {E : Point} {F : Fabric E.R (Paint K)}
  (reg : Regular F) {b ν} (star : StarPower F b ν)
  {B : Bunch K} (g : B.Closed b)

include reg g

lemma pinch_depth {d e} (h : d ≤ e) :
    Pinch F (base B e) (base B d)
      ⟨insert (tack K B.i (jet (e-d))) B.cut, B.twist d⟩ := by
  have m := g.arbor.mono_dot reg (fun hi => g.root (g.sub hi)) (jet_nonneg (sub_nonneg.mpr h))
  have eq : B.twist d - tack K B.i (jet (e-d)) = B.twist e := by
    change B.twist d - drip K B.i (e-d) = _
    unfold Bunch.twist
    rw [map_sub]
    abel
  simpa only [eq] using pinch_cut m (B.twist d)

include star

lemma surj_depth (o : B.out = ∅) {d e} (h : d ≤ e)
    (i : Inc F (base B e) (base B d)) :
    Surjective (i.map.H 1) :=
  surj_of_van ((pinch_depth reg g h).short.exact_H 1)
    ((star.tagged _ g d _ (jet_nonneg (sub_nonneg.mpr h))).1 _ (by simp [o]))

lemma paid_two (o : B.out = ∅) (d) : (B.sx F d).Van 2 := by
  obtain ⟨T,f⟩ := star.frozen _ g (by simp [o])
  obtain ⟨e,h,q⟩ := charge_deeper d _ (le_max_left _ T)
  exact (pinch_depth reg g h).short.van_mid _
    (f _ ((le_max_right ..).trans q.ge) _ (by simp [o]))
    ((star.tagged _ g d _ (jet_nonneg (sub_nonneg.mpr h))).1 _ (by simp [o]))

lemma one_length (o : B.out = ∅)
    {C : Set (Seam K)} {m T} (r : Room F b C m T) (s : B.Small b C m)
    (d : Holes) (h : -T ≤ charge d) :
    E.length ((B.sx F d).H 1) ≤ ENNReal.ofReal (ν * B.weight b * (charge d + T)) := by
  obtain ⟨e,le,q⟩ := charge_lower d _ h
  have l := (star.tagged _ g e _ (jet_nonneg (sub_nonneg.mpr le))).2
  rw [jet_width, map_sub charge, q, sub_neg_eq_add, o, Finset.card_empty, Nat.cast_zero] at l
  exact le_trans (E.length_le_of_surjective _
    (surj_of_van ((pinch_depth reg g le).short.exact_δ_H 0 1 rfl)
      (r.hot _ g s e q.le _ (by simp [o])))) l.le

end

/-! ## Surjectivity for nested windows -/

section

open scoped Classical

variable {E : Point} {F : Fabric E.R (Paint K)}

section

/-- Depth-surjective on H¹, and on H⁰ at sufficiently large poles. -/
private structure Sound (F : Fabric E.R (Paint K))
    (f g : Holes → Post (Paint K)) : Prop where
  arrow (d) : Inc F (f d) (g d)
  one (d) : Surjective ((arrow d).map.H 1)
  zero : ∃ T, ∀ d, charge d ≤ -T → Surjective ((arrow d).map.H 0)

lemma epi_comp {p q r : Post (Paint K)} {i : Inc F p q} {j : Inc F q r} {n}
    (a : Surjective (i.map.H n)) (b : Surjective (j.map.H n)) :
    Surjective ((i.trans j).map.H n) := by
  have e : j.map.comp i.map = (i.trans j).map := by ext; exact i.map_trans j _
  rw [← e, Hom.comp_H]
  exact b.comp a

private lemma Sound.trans {f g h} (a : Sound F f g) (b : Sound F g h) :
    Sound F f h where
  arrow d := (a.arrow d).trans (b.arrow d)
  one d := epi_comp (a.one d) (b.one d)
  zero := by
    obtain ⟨T,r⟩ := a.zero
    obtain ⟨U,s⟩ := b.zero
    exact ⟨max T U, fun d hd => epi_comp
      (r d (hd.trans (neg_le_neg (le_max_left ..))))
      (s d (hd.trans (neg_le_neg (le_max_right ..))))⟩

lemma epi_id {p : Post (Paint K)} {i : Inc F p p} {n} : Surjective (i.map.H n) := by
  have e : i.map = DC.id _ := by ext; exact i.map_self _
  rw [e, id_H]
  exact surjective_id

private lemma sound_eq {f g} (e : ∀ d, f d = g d) : Sound F f g := by
  obtain rfl : f = g := funext e
  exact ⟨fun _ => F.to_up _ le_rfl, fun _ => epi_id, 0, fun _ _ => epi_id⟩

end

variable (reg : Regular F) {b : ℕ → ℝ} {ν : ℝ} (star : StarPower F b ν)
  {X Y : Fan} {v : ℕ → Win}

include reg

lemma pinch_leaf (g : Inside X v) (h : X.Shrink Y) {i : ℕ} (hi : i ∈ X.leaves)
    (e : ∀ j ∈ X.leaves, j ≠ i → Y.win j = X.win j)
    (d : Holes) :
    Pinch F (bite K Y (update v i (X.win i)) d) (bite K Y v d) (bite K X v d) := by
  let P : Fan := { X with
    face := X.face.erase i,
    rooted := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, X.rooted⟩ }
  have lp : P.leaves = X.leaves.erase i := Finset.erase_right_comm ..
  have ni : i ∉ P.face := Finset.notMem_erase _ _
  have g' : Inside P v := by rw [Inside, lp]; exact fun j hj => g j (Finset.mem_of_mem_erase hj)
  have xl : X.leaves = insert i P.leaves := by rw [lp, Finset.insert_erase hi]
  have yl := h.leaves.symm.trans xl
  have agree : ∀ j ∈ P.leaves, Y.win j = P.win j := by
    rw [lp]
    intro j hj
    exact e j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  have same : ∀ j ∈ P.leaves, update v i (X.win i) j = v j := by
    rw [lp]
    exact fun j hj => update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have nl : i ∉ P.leaves := by simp [lp]
  have yr : Y.root = P.root := h.root.symm
  rw [bite_extends nl yr yl agree same, update_self,
    bite_extends nl yr yl agree (fun _ _ => rfl),
    bite_extends nl (show X.root = P.root from rfl) xl (fun _ _ => rfl) (fun _ _ => rfl)]
  have p := pinch_pair (g'.mono reg ni (gap_bud (g i hi)))
    (seam_nonneg (i := i) (j := P.root) (gap_bud (h.le_win i hi)).1)
    ((jaw K P v).twist d - seam i P.root ((v i).run K))
  rw [add_comm, ← map_add, sub_add_sub_cancel, sub_sub, ← map_add, add_sub_cancel] at p
  exact p

include star

private lemma sound_leaf (g : Inside X v) (h : X.Shrink Y) {i : ℕ} (hi : i ∈ X.leaves)
    (e : ∀ j ∈ X.leaves, j ≠ i → Y.win j = X.win j) :
    Sound F (bite K Y v) (bite K X v) := by
  have gd : Inside Y (update v i (X.win i)) := by
    intro j hj
    obtain rfl | ne := eq_or_ne j i
    · simpa using h.le_win j hi
    rw [update_of_ne ne]
    exact g.shrink h j hj
  have p := pinch_leaf reg g h hi e
  obtain ⟨T,q⟩ := star_hot star gd.closed
  refine ⟨fun d => (p d).snd, fun d => ?_, T, fun d hd => ?_⟩
  · exact (p d).second_surj (paid_two reg star gd.closed jaw_out _)
  · exact (p d).second_surj (q d hd _ (by simp))

private lemma sound (g : Inside X v) (h : X.Shrink Y) :
    Sound F (bite K Y v) (bite K X v) := by
  suffices hy : ∀ s : Finset ℕ, ∀ Z, X.Shrink Z →
      (∀ j ∈ X.leaves, j ∉ s → Z.win j = X.win j) →
      Sound F (bite K Z v) (bite K X v) from
    hy X.leaves Y h (fun j hj n => (n hj).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Z h e
    exact sound_eq (bite_eq h.root.symm h.leaves.symm (fun j hj => e j hj (by simp)))
  | @insert i s _ ih =>
    intro Z h e
    by_cases hi : i ∈ X.leaves
    · let W := Z.atLeaf i (X.win i)
      have xw : X.Shrink W := by
        refine ⟨h.face,h.root,fun j hj => ?_⟩
        obtain rfl|ne := eq_or_ne j i
        · simp [W,Fan.atLeaf]
        simpa [W,Fan.atLeaf,ne] using h.le_win j hj
      have wz : W.Shrink Z := .atLeaf (h.le_win _ hi)
      refine (sound_leaf reg star (g.shrink xw) wz
        (xw.leaves ▸ hi : i ∈ W.leaves)
        (by intro j _ ne; simp [W,Fan.atLeaf,ne])).trans (ih W xw ?_)
      intro j hj nj
      obtain rfl|ne := eq_or_ne j i
      · simp [W,Fan.atLeaf]
      simpa [W,Fan.atLeaf,ne] using e j hj (by simp [ne,nj])
    · exact ih Z h (by grind)

theorem hot_shrink (h : X.Shrink Y) :
    ∃ T, ∀ d, charge d ≤ -T → Surjective ((shrink_inc F h d).map.H 0) := by
  have s := sound reg star (inside_zero X) h
  have e (Z : Fan) : bite K Z 0 = hub K Z := funext (bite_zero _)
  rw [e,e] at s
  exact s.zero

theorem lower_shrink (g : Inside X v) (h : X.Shrink Y) {d e} (l : d ≤ e) :
    Surjective ((lower_inc F g h l).map.H 1) :=
  epi_comp ((sound reg star g h).one e)
    (surj_depth reg star g.closed jaw_out l (pinch_depth reg (b := b) g.closed l).fst)

end

/-! ## Critical leaf pair gives an exact square -/

section

variable {X : Fan} {i j : ℕ} {v : ℕ → Win} {b : ℕ → ℝ}

lemma grow_leaves (hi : i ∉ X.face) :
    (grow X i).leaves = insert i X.leaves := by
  have e : i ≠ X.root := fun q => hi (q ▸ X.rooted)
  unfold Fan.leaves
  simp [grow,Finset.erase_insert_of_ne,e]

lemma bite_grow (hi : i ∉ X.face) (vi : v i = 0) (d) :
    bite K (grow X i) v d =
      ⟨insert (seam i X.root ((X.win i).run K)) (jaw K X v).cut,
        (jaw K X v).twist d⟩ := by
  rw [bite_extends (X := X) (Y := grow X i) (i := i) (by simp [Fan.leaves, hi]) rfl (grow_leaves hi)
    (fun _ _ => rfl) (fun _ _ => rfl)]
  simp [vi,grow]

variable {E : Point} {F : Fabric E.R (Paint K)} {ν : ℝ}

lemma critical_kernel (star : StarPower F b ν)
    (ne : i ≠ j) (hi : i ∉ X.face) (hj : j ∉ X.face)
    (wi : (X.win i).mass = b i) (wj : (X.win j).mass = b j) (g : Inside X v)
    (d : Holes) (n : ℤ) :
    (F.slot (jaw K X v).cut ((jaw K X v).twist d -
      seam i X.root ((X.win i).run K) - seam j X.root ((X.win j).run K))).Van n := by
  let B := { jaw K X v with
    leaves := insert j (insert i X.leaves)
    p := fun k => if k ∈ X.leaves then (v k).run K else (X.win k).run K }
  have ii : i ∉ X.leaves := by simp [Fan.leaves,hi]
  have jj : j ∉ X.leaves := by simp [Fan.leaves,hj]
  have out : B.out = {j,i} := by
    simp only [Bunch.out, B, jaw]
    grind
  have w k (hk : k ∈ B.out) : b k = (B.p k).mass := by
    rw [out, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [B,ii,jj,wi,wj]
  have h : B.Closed b := by
    have ri : X.root ≠ i := fun q => hi (q ▸ X.rooted)
    have rj : X.root ≠ j := fun q => hj (q ▸ X.rooted)
    exact ⟨by simp [B,jaw,ri,rj,Fan.leaves],
      (Finset.subset_insert ..).trans (Finset.subset_insert ..),
      fun k hk => gap_bud (g k hk),
      by simp only [B]; intros; split <;> exact run_bud _,
      fun k hk => (w k hk).le⟩
  have eq : B.twist d = (jaw K X v).twist d -
      seam i X.root ((X.win i).run K) - seam j X.root ((X.win j).run K) := by
    simp only [Bunch.twist,B,jaw]
    rw [pricks_insert (by simp [ne.symm,jj]),pricks_insert ii,ite_eq_right ii,ite_eq_right jj]
    have e : pricks X.root X.leaves B.p = pricks X.root X.leaves (fun k => (v k).run K) :=
      pricks_congr (by intro k hk; simp [B,hk])
    simp only [B] at e
    rw [e]
    abel
  rw [← eq]
  exact star.twins B h (by simp [out,ne.symm]) w d n

theorem critical (reg : Regular F) (star : StarPower F b ν)
    (ne : i ≠ j) (hi : i ∉ X.face) (hj : j ∉ X.face)
    (wi : (X.win i).mass = b i) (wj : (X.win j).mass = b j) (g : Inside X v)
    (vi : v i = 0) (vj : v j = 0) (d : Holes)
    (hp : ((bite K (grow (grow X j) i) v d).slot F).Van 0) :
    Patch F (bite K X v d) (bite K (grow X i) v d) (bite K (grow X j) v d)
      (bite K (grow (grow X j) i) v d) 1 := by
  have n : i ∉ insert j X.face := by simp [ne,hi]
  have e : bite K (grow (grow X j) i) v d =
      ⟨insert (seam i X.root ((X.win i).run K)) (bite K (grow X j) v d).cut,
        (bite K (grow X j) v d).twist⟩ := bite_grow n vi d
  rw [e, bite_grow hj vj] at hp ⊢
  rw [bite_grow hi vi]
  exact patch_insert
    (g.mono reg hi (run_bud _)) (g.mono reg hj (run_bud _))
    ((g.arbor.add X.rooted hj (run_bud _)).mono_arc reg
      (Finset.mem_insert_of_mem X.rooted) n (run_bud _))
    (critical_kernel star ne hi hj wi wj g d)
    (paid_two reg star g.closed jaw_out d)
    hp

end

/-! ## Assemble the finite-depth star bounds -/

section

variable {E : Point} {F : Fabric E.R (Paint K)}
    {b : ℕ → ℝ} {ν : ℝ}
    {C : Set (Seam K)} {m T : ℝ} {X : Fan} {v : ℕ → Win}

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma Wear.small (h : Wear b C m X v) : (jaw K X v).Small b C m :=
  ⟨h.num, by rw [jaw_axes]; exact h.bnd, h.gap, h.lower⟩

private lemma Wear.cold (h : Wear b C m X v) (r : Room F b C m T) {d}
    (hd : T ≤ charge d) :
    ((bite K X v d).slot F).Pure 1 :=
  r.cold _ h.inside.closed h.small jaw_out _ hd

private lemma trim_cold (h : Wear b C m X v) (r : Room F b C m T) {d}
    (hd : T ≤ charge d) (s : Finset ℕ) :
    ((hub K (X.trim v s) d).slot F).Pure 1 := by
  let Y := X.trim v s
  rw [← bite_zero]
  refine r.cold _ (inside_zero Y).closed ?_ jaw_out _ hd
  refine ⟨h.num, by rw [jaw_axes]; exact h.bnd, ?_, fun j _ => h.zero⟩
  intro j hj
  change (Y.win j).run K - Win.run K 0 ∈ C
  rw [Win.run_zero, sub_zero]
  rw [show Y = X.trim v s from rfl, Fan.win_trim]
  split
  · exact h.lower j hj
  · exact h.upper j hj

public theorem bite_of_power (reg : Regular F) (star : StarPower F b ν) :
    Bite F b ν where
  hot := hot_shrink reg star
  lower hv h := lower_shrink reg star hv h
  teeth r tn d hd := {
    pure := by
      intro X v h
      simpa using trim_cold h r hd ∅
    chew h := chew_of reg h.inside d (trim_cold h r hd)
    length h := one_length reg star h.inside.closed jaw_out r h.small d
      ((neg_nonpos.mpr tn).trans (tn.trans hd))
    critical := by
      intro X i j v ne hi hj wi wj h vi vj
      refine critical reg star ne hi hj wi wj ?_ vi vj d (h.cold r hd 0 (by decide))
      intro k hk
      exact h.inside k (by simp [grow,Fan.leaves] at hk ⊢; grind)
  }

end

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
