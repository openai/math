module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Plane.Triangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Buds


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat Common.Hodge Marker Set
open FM
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : Window p C}

/-- Product of linear factors; dummy linear factor for empty list. -/
def bouquet : List (TiltInt p) → Rod p
  | [] => .root 0
  | [b] => .root (bud b)
  | b :: b' :: l => .mul (.root (bud b)) (bouquet (b' :: l))

lemma bouquet_cons {l : List (TiltInt p)} (h : l ≠ []) (b) :
    bouquet (b :: l) = .mul (.root (bud b)) (bouquet l) := by
  cases l <;> simp_all [bouquet]


lemma bouquet_d {l : List (TiltInt p)} (h : l ≠ []) (n) :
    (bouquet l).d n = l.length := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    by_cases hl : l = []
    · simp [hl,bouquet]
    simp only [bouquet_cons hl,Rod.d,Rod.root_d,ih hl,List.length_cons,Nat.add_comm]

lemma bouquet_apply {l : List (TiltInt p)} (h : l ≠ []) (n z) :
    (bouquet l).apply n z = (l.map fun b => z - (bud b).val n).prod := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    by_cases hl : l = []
    · simp [hl,bouquet]
    simp only [bouquet_cons hl,Rod.apply,Rod.root_apply,ih hl,List.map_cons,List.prod_cons]

lemma bouquet_bound {l : List (TiltInt p)} {b} (hb : b ∈ l) {z n} (hz : Bound 0 z)
    {a} (ha : Bound a (z - (bud b).val n)) :
    Bound a ((bouquet l).apply n z) := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    by_cases hl : l = []
    · subst l; simp at hb; simpa [bouquet,hb] using ha
    simp only [bouquet_cons hl,Rod.apply,Rod.root_apply]
    rcases List.mem_cons.mp hb with rfl|h
    · simpa using ha.mul (((bouquet l).unit n z).mpr hz)
    · simpa using (hz.sub ((bud c).bound n)).mul (ih h)

namespace Plane

variable {ι : Type} [Fintype ι] (P : Plane W) (b : ι → TiltInt p)

def squares (r : ℝ) : Readout (ι × ι) W.room where
  source := P.box (Fintype.card ι * r) (Fintype.card ι * r)
  read ij := P.padX.tay (bud (b ij.1)).val r * P.padY.tay (bud (b ij.2)).val r

/-- Total high half-space in the product basis. -/
def upper (r : ℝ) :=
  let R := bouquet (Finset.univ.toList.map b)
  let q : ℝ := Fintype.card ι
  P.test (P.region (.rod R) R q⁻¹ q⁻¹) r

variable {r : ℝ} [Nonempty ι]

lemma upper_point (i j) : P.upper b r ≤ P.point (bud (b i)) (bud (b j)) r := by
  refine P.test_mono (Eventually.of_forall fun n x y h => ?_) le_rfl
  have hlen : (Finset.univ.toList.map b).length = Fintype.card ι := by simp
  have ne := List.length_pos_iff.mp (hlen.trans_gt Fintype.card_pos)
  simp only [region,Bow.apply,Bow.d,bouquet_d ne,hlen,inv_mul_eq_div,
    div_mul_cancel₀ _ (show (Fintype.card ι : ℝ) ≠ 0 by positivity)]
  have hx := h.1.mono (P.x.σ_pos p n).le
  have hy := h.2.mono (P.y.σ_pos p n).le
  exact ⟨bouquet_bound (by simp) ((((bud (b i)).bound n).sub_iff).mp hx) h.1,
    bouquet_bound (by simp) ((((bud (b j)).bound n).sub_iff).mp hy) h.2⟩

lemma upper_face (r) :
    let R := bouquet (Finset.univ.toList.map b)
    (P.rect R R).chart.Face (P.upper b r)
      (fun x => Fintype.card ι * r ≤ x false + x true) :=
  (Lens.test ..).congr (by
    intro x _
    rw [← mul_add,le_inv_mul_iff₀ (by positivity)])

lemma upper_blade (r) :
    let R := bouquet (Finset.univ.toList.map b)
    (P.rect R R).chart.Blade (P.total 1 (Fintype.card ι * r)) (P.upper b r) :=
  Chart.Face.blade (xy 1 1) (fun h => one_ne_zero (congrFun h false)) (Fintype.card ι * r)
    ((Lens.total_rod _ zero_le_one _).congr (by simp [dot_xy]))
    ((P.upper_face b r).congr (by simp [dot_xy]))

omit [Nonempty ι] in
lemma squares_point (r) (i j) :
    Pres ((P.squares b r).read (i,j)) (P.point (bud (b i)) (bud (b j)) r) := by
  intro x hx
  simp only [squares,mul_act]
  let l := P.rect (.root (bud (b i))) (.root (bud (b j)))
  exact (l.point _).take (mem_top _) (l.tayX (mem_top _) (l.tayY (mem_top _)
    ((l.point _).gives hx) _) _)

omit [Nonempty ι] in
lemma squares_box (r) (i x) : (P.squares b r).read i ❯ x ∈ P.box r r := by
  simp only [squares,box,mul_act,FM.mem_inf]
  exact ⟨P.padX.apply_tay ..,
    (W.pad_separate P.sep (P.padX.tay_mem _ _)).deg (P.padY.apply_tay ..)⟩

variable (ha : Pairwise fun i j => Apart (bud (b i)) (bud (b j))) (hr : 0 ≤ r)
    (hx : Fintype.card ι * r ≤ P.x.A) (hy : Fintype.card ι * r ≤ P.y.A)
include ha hr hx hy

lemma squares_fit : (P.squares b r).Fits (fun _ => P.box r r) := by
  refine (P.squares ..).fits ?_ ?_ ?_
  · intro x hm h
    simp only [squares,box,FM.mem_inf,mul_act] at hm h
    refine W.crt_same P.y _ ha hr hy hm.2 (fun j => P.padY.mem_van.mpr
      (W.crt_same P.x _ ha hr hx
        ((W.pad_separate P.sep.symm (P.padY.tay_mem _ _)).deg hm.1)
        (fun i => P.padX.mem_van.mpr (h (i,j)))))
  · exact fun i x _ => P.squares_box b r i x
  have hd : r ≤ Fintype.card ι * r :=
    le_mul_of_one_le_left hr (by exact_mod_cast Fintype.card_pos (α := ι))
  unfold squares
  rw [P.size_box (hr.trans hd) (hr.trans hd) hx hy,
    P.size_box hr hr (hd.trans hx) (hd.trans hy)]
  simp
  ring

lemma halves_fit :
    ((P.squares b r).limitTo (P.upper b r)).Fits (fun ij =>
      P.box r r ⊓ P.point (bud (b ij.1)) (bud (b ij.2)) r) := by
  refine Readout.fits _ ((P.squares_fit b ha hr hx hy).detect.limitTo _) ?_ ?_
  · rintro ⟨i,j⟩ x hm
    exact FM.mem_inf.mpr ⟨P.squares_box b r (i,j) x, P.squares_point b r i j
      (mem_of_le (P.upper_point b i j) (FM.mem_inf.mp hm).2)⟩
  change size (P.box (Fintype.card ι * r) (Fintype.card ι * r) ⊓ P.upper b r) = _
  have hd : r ≤ Fintype.card ι * r :=
    le_mul_of_one_le_left hr (by exact_mod_cast Fintype.card_pos (α := ι))
  have area (u v) := P.high_half _ _
    ((P.rect (.root u) (.root v)).point r) hr (hd.trans hx) (hd.trans hy)
  rw [P.high_half _ _ (P.upper_face b r) (hr.trans hd) hx hy]
  simp [area]
  ring

theorem grid {f} (hf : f ∈ P.total 1 (Fintype.card ι * r))
    (hv : ∀ i j, f ∈ P.point (bud (b i)) (bud (b j)) r) :
    f = 0 := by
  have hbox : f ∈ (P.squares b r).source := FM.mem_inf.mpr
    ⟨mem_of_le (P.total_le_degX _) hf, mem_of_le (P.total_le_degY zero_le_one _) hf⟩
  obtain ⟨g,hg,he⟩ := (P.halves_fit b ha hr hx hy).solve
    (fun ij => (P.squares b r).read ij ❯ f)
    (fun ij => FM.mem_inf.mpr ⟨P.squares_box b r ij f,
      P.squares_point b r ij.1 ij.2 (hv ..)⟩)
  obtain ⟨hg,hu⟩ := FM.mem_inf.mp hg
  obtain rfl := (P.squares_fit b ha hr hx hy).detect.unique hg hbox he
  exact (P.upper_blade b r).zero (mem_top _) hf hu

end Plane

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
