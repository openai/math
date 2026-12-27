module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dephase

/-! Width control by path length; geometry of vertical taps. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row Filter Topology
open scoped Classical


namespace Long

theorem coord_sq (x y z w) :
    dist (coord x y) (coord z w) ^ 2 = (x-z)^2+(y-w)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp +decide [Fin.sum_univ_succ, coord, PiLp.single_apply, Real.dist_eq]

theorem coord_second (x y) : coord x y 1 = y := by simp [coord]

theorem coord_distX (y x z) : dist (coord x y) (coord z y) = |x-z| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _),coord_sq]
  simp

theorem coord_distY (x y z) : dist (coord x y) (coord x z) = |y-z| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _),coord_sq]
  simp

/-- Horizontal end with vertical offset. `true` = probe from the right. -/
def hub (d : Bool) (h y : ℝ) : Base :=
  coord (if d then h else -h) y

theorem hub_zero (d y) : hub d 0 y = coord 0 y := by simp [hub]

theorem hub_sq (d h y z w) :
    dist (hub d h y) (hub d z w) ^ 2 = (h-z)^2+(y-w)^2 := by
  unfold hub
  rw [coord_sq]
  split <;> ring

theorem hub_dist (d h h' y) :
    dist (hub d h y) (hub d h' y) = |h-h'| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _),hub_sq]
  simp

theorem hub_not (d h y) : hub (!d) h y = hub d (-h) y := by
  cases d <;> simp [hub]

/-- Busemann calculation. -/
theorem hub_buse (d z w y) :
    Tendsto (fun h => dist (hub d h y) (hub d z w) - h)
      atTop (𝓝 (-z)) := by
  have hi := (tendsto_const_nhds (x:=(y-w)^2)).div_atTop
    (tendsto_atTop_add_const_right _ (-z) tendsto_id)
  rw [← zero_add (-z)]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=0 + -z)) (hi.add_const (-z))
  · filter_upwards with h
    nlinarith [hub_sq d h y z w,
      @dist_nonneg _ _ (hub d h y) (hub d z w)]
  · filter_upwards [eventually_gt_atTop z] with h hh
    simp only [id,← sub_eq_add_neg]
    rw [le_sub_iff_add_le, le_div_iff₀ (sub_pos.mpr hh)]
    nlinarith [hub_sq d h y z w,
      sq_nonneg (dist (hub d h y) (hub d z w)-(h-z))]

variable {lam ρ : ℝ} {s : Finset Base}

/-- Set of taps contained in a vertical segment about 0. -/
def Thin (ρ : ℝ) (s : Finset Base) : Prop :=
  ∀ x ∈ s, ∃ y, |y| ≤ ρ ∧ x = coord 0 y

theorem Thin.insert_zero (h : Thin ρ s) (hr : 0 ≤ ρ) :
    Thin ρ (insert 0 s) := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact ⟨0,by simpa,coord_zero.symm⟩
  exact h _ hx

theorem Thin.union (h : Thin ρ s) {t} (g : Thin ρ t) : Thin ρ (s ∪ t) :=
  fun x hx => (Finset.mem_union.mp hx).elim (h x) (g x)

theorem Thin.subset (h : Thin ρ s) {t} (e : t ⊆ s) : Thin ρ t :=
  fun x hx => h x (e hx)

theorem thin_tags {p : Place} {A B : Slot} (R : p.Sheet A) (S : p.Sheet B)
    (hr : 0 < ρ) :
    ∀ᶠ i in p.u, Thin ρ ((R.rack i).tags (S.rack i)) := by
  filter_upwards [R.near ρ hr,S.near ρ hr] with i h g
  exact (Thin.union h g).insert_zero hr.le

/-- Metric width axioms. Offset zero for cold, lam/2 for warm. -/
structure Width (W : Finset Base → ℝ) (l : ℝ) : Prop where
  mono : Monotone W
  pair p q : W {p,q} = dist p q + l
  move (s : Finset Base) (x y : Base → Base) :
    W (s.image y) ≤ W (s.image x) + ∑ p ∈ s, dist (x p) (y p)

theorem width_price {P : Price Base lam} (h : P.Sharp) :
    Width P.width (lam/2) :=
  ⟨P.width_mono,h.width_pair,P.width_image_le⟩

theorem width_tf {K : Type} [Field K] {H : TF Base K} (h : H.Realizes) :
    Width H.width 0 :=
  ⟨H.width_mono,fun p q => by rw [H.width_pair,h,add_zero],
    fun s x y => by
      have := H.width_image_le s x y
      unfold TF.Realizes at h
      simp only [h] at this
      exact this⟩

namespace Width

variable {W : Finset Base → ℝ} {l : ℝ} (h : Width W l)

include h

theorem singleton (p) : W {p} = l := by simpa using h.pair p p

theorem lower {p q} (hp : p ∈ s) (hq : q ∈ s) :
    dist p q + l ≤ W s := by
  rw [← h.pair]
  exact h.mono (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))

theorem insert_le {p} (hp : p ∈ s) (q) :
    W (insert q s) ≤ W s + dist p q := by
  by_cases hq : q ∈ s
  · rw [Finset.insert_eq_of_mem hq]
    exact le_add_of_nonneg_right dist_nonneg
  let x r := if r=q then p else r
  have hx (r) (hr : r ∈ s) : x r = r := _root_.ite_eq_right (by rintro rfl; exact hq hr)
  have := h.move (insert q s) x id
  rw [Finset.image_id, Finset.image_insert, show x q = p by simp [x],
    show s.image x = s by rw [Finset.image_congr (g := id) hx,Finset.image_id],
    Finset.insert_eq_of_mem hp,Finset.sum_insert hq, Finset.sum_eq_zero,
    show x q = p by simp [x], add_zero] at this
  · exact this
  · intro r hr
    simp [hx _ hr]

theorem chain {a b : ℝ} (hab : a ≤ b) (t : Finset ℝ)
    (ht : ∀ x ∈ t, a ≤ x ∧ x ≤ b) :
    W (insert (coord 0 a) (t.image (coord 0))) ≤ b - a + l := by
  induction t using Finset.induction_on_min generalizing a with
  | empty =>
    rw [Finset.image_empty]
    change W {coord 0 a} ≤ _
    rw [h.singleton]; linarith
  | insert x t hlo ih =>
    obtain ⟨hx,hxb⟩ := ht x (Finset.mem_insert_self ..)
    have hx' := ih hxb (fun y hy => ⟨(hlo y hy).le,(ht y (Finset.mem_insert_of_mem hy)).2⟩)
    rw [Finset.image_insert]
    apply (h.insert_le (Finset.mem_insert_self ..) _).trans
    rw [coord_distY, abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith

theorem vertical (hr : 0 ≤ ρ) (hs : Thin ρ s) :
    W s ≤ 2 * ρ + l := by
  let t := s.image (fun x => x 1)
  have hst : s ⊆ t.image (coord 0) := by
    intro x hx
    obtain ⟨y,-,rfl⟩ := hs x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_image.mpr ⟨_,hx,coord_second ..⟩)
  rw [show 2 * ρ = ρ - (-ρ) by ring]
  apply le_trans _ (h.chain (by linarith) t ?_)
  · exact h.mono (hst.trans (Finset.subset_insert ..))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨y,hyy,rfl⟩ := hs x hx
    rw [coord_second]
    exact abs_le.mp hyy

omit h in
theorem hub_dist_zero (d t) : dist 0 (hub d t 0) = |t| := by
  simpa [hub_zero] using hub_dist d 0 t 0

theorem hub_lower (hs : 0 ∈ s) (d t) :
    t + l ≤ W (insert (hub d t 0) s) := by
  apply le_trans _ (h.lower (Finset.mem_insert_of_mem hs) (Finset.mem_insert_self ..))
  rw [hub_dist_zero]
  gcongr
  exact le_abs_self _

theorem hub_upper (hs : 0 ∈ s) (hr : 0 ≤ ρ) (hv : Thin ρ s)
    (d) {t} (ht : 0 ≤ t) :
    W (insert (hub d t 0) s) ≤ t + l + 2 * ρ := by
  apply (h.insert_le hs _).trans
  rw [hub_dist_zero,abs_of_nonneg ht]
  linarith [h.vertical hr hv]

end Width
end Long
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
