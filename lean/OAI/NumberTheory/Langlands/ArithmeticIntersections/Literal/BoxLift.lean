module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Bridge

/-!
# Transfer of boxes and coordinates
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {A : S.Star}
variable {N : ℕ}

lemma val_surj (a : Cp p) (N : ℕ) : ∃ x : K, x.val N = a := by
  choose rt h using fun x : Cp p => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
  let x : K := ⟨fun i => rt^[i] a, fun n => by rw [Function.iterate_succ_apply', h]⟩
  refine ⟨x ^ p ^ N, ?_⟩
  rw [Tilt.val_pow]
  change _ = x.val 0
  simpa using x.val_pow_p_pow N 0

lemma val_alg_close (x : K) (hx : ‖x‖ ≤ 1) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : K, dist x y < ε ∧ y.val N ∈ algField p := by
  have hm : ∀ᶠ i in atTop, 3/4 < sheetScale p i ε :=
    (tendsto_sheetScale hε).eventually (lt_mem_nhds (by norm_num))
  obtain ⟨i,hi,hN⟩ := (hm.and (eventually_ge_atTop N)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨a,ha,hd⟩ := exists_alg (x.val (N+j)) (show (0 : ℝ) < 3/4 by norm_num)
  obtain ⟨y, rfl⟩ := val_surj a (N+j)
  have hy := Ultra.via ((dist_comm ..).trans_le (hd.le.trans (by norm_num))) (val_one.mpr hx)
  refine ⟨y, (scale_lt dist_nonneg hε.le).mp ((le_max_left _ _).trans_lt (?_ : max
    (sheetScale p (N+j) (dist x y)) (3/4) < _)), ?_⟩
  · rw [← dist_capped hx (val_one.mp hy)
        (a := x.val (N+j)) (b := y.val (N+j))
        (by rw [dist_self]; norm_num) (by rw [dist_self]; norm_num)]
    exact max_lt (hd.trans hi) hi
  · rw [← y.val_pow_p_pow j N]
    exact (algField p).pow_mem ha _

namespace DiskLift

lemma exists_lift (d : Disk K) : ∀ᶠ N in atTop, ∃ e, DiskLift p N d e := by
  have ht : ∀ᶠ i in atTop, 3/4 < sheetScale p i d.r :=
    (tendsto_sheetScale d.pos).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [ht] with N hn
  obtain ⟨a,ha,hd⟩ := exists_alg (d.c.val N) (show (0:ℝ) < 3/4 by norm_num)
  obtain ⟨z,hz⟩ := d.strict
  refine ⟨⟨a, _, lt_trans (by norm_num) hn, z.val N, ?_⟩,
    ha, (dist_comm ..).trans_le hd.le, rfl, hn⟩
  rw [← hz, sheetScale_val]

variable {d : Disk (Tilt p (Cp p))} {e : Disk (Cp p)} (h : DiskLift p N d e)
include h

lemma norm_c (hc : ‖d.c‖ ≤ 1) : ‖e.c‖ ≤ 1 :=
  Ultra.via (h.dist_le.trans (by norm_num)) (val_one.mpr hc)

lemma r_le (hr : d.r ≤ 1) : e.r ≤ 1 := by
  rw [h.r_eq, ← scale_one (N := N) (p := p)]
  exact (scale_le d.pos.le zero_le_one).mpr hr

lemma cut (hc : ‖d.c‖ ≤ 1) {x : K} (hx : ‖x‖ ≤ 1)
    {a : Cp p} (ha : dist a (x.val N) ≤ 3/4) :
    (dist a e.c ≤ e.r ↔ dist x d.c ≤ d.r) ∧
    (e.r ≤ dist a e.c ↔ d.r ≤ dist x d.c) := by
  have h₁ : dist a e.c ≤ e.r ↔ sheetScale p N (dist x d.c) ≤ e.r := by
    simpa [h.thick.le] using ((by rw [dist_capped hx hc ha h.dist_le]) :
      max (dist a e.c) (3/4) ≤ e.r ↔ max (sheetScale p N (dist x d.c)) (3/4) ≤ e.r)
  have h₂ : e.r ≤ dist a e.c ↔ e.r ≤ sheetScale p N (dist x d.c) := by
    simpa [not_le.mpr h.thick] using ((by rw [dist_capped hx hc ha h.dist_le]) :
      e.r ≤ max (dist a e.c) (3/4) ↔ e.r ≤ max (sheetScale p N (dist x d.c)) (3/4))
  rw [h₁, h₂, h.r_eq, scale_le dist_nonneg d.pos.le, scale_le d.pos.le dist_nonneg]
  exact ⟨Iff.rfl, Iff.rfl⟩

end DiskLift

lemma star_hole {d} (hd : d ∈ A.base.holes) : ‖d.c‖ ≤ 1 :=
  Ultra.via ((A.base.inside _ hd).1.trans A.outer_le) A.center_le

lemma star_outer {x : K} (h : pt x ∈ A.base.set) : ‖x‖ ≤ 1 :=
  Ultra.via (h.1.trans A.outer_le) A.center_le

structure BaseLift (A : S.Star) (N : ℕ) where
  base : Box (Cp p)
  holes : {d // d ∈ A.base.holes} ≃ {d // d ∈ base.holes}
  outer : DiskLift p N A.base.outer base.outer
  hole (d) : DiskLift p N d.val (holes d).val

lemma BaseLift.maps (L : BaseLift A N) (x : K) :
    pt (x.val N) ∈ L.base.set ↔ pt x ∈ A.base.set := by
  by_cases hx : ‖x‖ ≤ 1
  · have ha : dist (x.val N) (x.val N) ≤ 3/4 := by rw [dist_self]; norm_num
    have o := (L.outer.cut A.center_le hx ha).1
    have t d := ((L.hole d).cut (star_hole d.2) hx ha).2
    constructor
    · exact fun h => ⟨o.mp h.1, fun d hd =>
        (t ⟨d,hd⟩).mp (h.2 _ (L.holes _).2)⟩
    · refine fun h => ⟨o.mpr h.1, fun e he => ?_⟩
      obtain ⟨d,hd⟩ := L.holes.surjective ⟨e,he⟩
      have := (t d).mpr (h.2 _ d.2)
      rw [hd] at this
      exact this
  · refine iff_of_false (fun h => hx ((val_one (N := N)).mp ?_)) (fun h => hx (star_outer h))
    exact Ultra.via (h.1.trans (L.outer.r_le A.outer_le)) (L.outer.norm_c A.center_le)

lemma baseLift (A : S.Star) : ∀ᶠ N in atTop, Nonempty (BaseLift A N) := by
  classical
  let I := {d // d ∈ A.base.holes}
  have : ∀ᶠ N in atTop, ∀ i : I, ∃ e, DiskLift p N i.val e :=
    eventually_all.mpr fun i => DiskLift.exists_lift _
  filter_upwards [this, DiskLift.exists_lift A.base.outer] with N h ho
  obtain ⟨o,ho⟩ := ho
  choose f hf using h
  have sep (i j : I) (hne : i ≠ j) : (f i).r ≤ dist (f i).c (f j).c := by
    rw [dist_comm]
    apply ((hf i).cut (star_hole i.2) (star_hole j.2) (hf j).dist_le).2.mpr
    rw [dist_comm]
    exact A.base.sep _ i.2 _ j.2 (fun he => hne (Subtype.ext he))
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    have := sep i j hn
    rw [he, dist_self] at this
    exact not_le.mpr (f j).pos this
  let b : Box (Cp p) :=
    { outer := o
      holes := Finset.univ.image f
      inside := by
        intro _ hd
        obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨h₁,h₂⟩ := A.base.inside _ i.2
        refine ⟨(ho.cut A.center_le (star_hole i.2) (hf i).dist_le).1.mpr h₁, ?_⟩
        rw [(hf i).r_eq, ho.r_eq]
        exact (scale_le i.val.pos.le A.base.outer.pos.le).mpr h₂
      sep := by
        intro _ hd _ he hne
        obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp he
        exact sep i j (fun e => hne (congrArg _ e)) }
  let g (i : I) : {d // d ∈ b.holes} :=
    ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ he => inj (congrArg Subtype.val he), ?_⟩
    rintro ⟨d,hd⟩
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨i,rfl⟩
  exact ⟨b, Equiv.ofBijective g bij, ho, hf⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
