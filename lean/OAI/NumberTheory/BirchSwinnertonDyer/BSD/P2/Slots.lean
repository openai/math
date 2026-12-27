module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestThin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat


lemma TickRun.thin_outside (F : Level) {δ : ℝ} (hd : 0 < δ)
    {m : ℝ} (hm : 0 ≤ m)
    {ι : Type*} [Finite ι] {A : ι → Pole} (hn : ∀ i, 0 ≤ A i) :
    ∃ s : TickRun, s.pole.width = m ∧ (∀ i, A i ⊓ s.pole = 0) ∧
      ∀ j, (s.tick j).cell.F = F ∧ (s.tick j).Thin δ := by
  choose T hT using fun i => RefinesPole.after_const Pole (A i)
  obtain ⟨t,ht⟩ := (Set.finite_range T).bddAbove
  obtain ⟨s,e,hs,h⟩ := TickRun.exists_thin_after F hd t hm
  exact ⟨s,e,fun i => (Pole.apart_iff (hn i) s.nonneg).mp
    (hT i s.pole (hs.mono (ht ⟨_,rfl⟩))),h⟩

lemma exists_disjoint_decrement {X : Pole} (hx : 0 ≤ X) {m : ℝ} (hm : 0 ≤ m) :
    ∃ Y : Pole, 0 ≤ Y ∧ X ⊓ Y = 0 ∧ Y.width = m :=
  let ⟨s,e,h,_⟩ := TickRun.thin_outside (Classical.ofNonempty) one_pos hm (A := fun _ : Unit => X) (fun _ => hx)
  ⟨s.pole,s.nonneg,h (),e⟩

lemma Pole.IsAnchor.sup_pin {X Y : Pole}
    (h : X.IsAnchor) (k : Y.IsPin) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    X ⊔ Y = Y + X := by
  ext x
  cases x with
  | inl v => simpa [h v] using hy (.inl v)
  | inr z => simpa [k z] using hx (.inr z)


lemma TickRun.sup_induction (s : TickRun) (P : Pole → Prop)
    (zero : P 0)
    (sup : ∀ {X Y}, 0 ≤ X → 0 ≤ Y → P X → P Y → P (X ⊔ Y))
    (h : ∀ i, P (s.tick i).pole) : P s.pole := by
  let f (i) : Set.Ici (0 : Pole) := ⟨(s.tick i).pole,(s.tick i).nonneg⟩
  have e : s.pole = (Finset.univ.sup f).val := by
    apply le_antisymm
    · exact (s.le_iff (Finset.univ.sup f).property).mpr
        (fun i => Finset.le_sup (f := f) (Finset.mem_univ i))
    · exact show Finset.univ.sup f ≤ ⟨s.pole,s.nonneg⟩ from Finset.sup_le (fun i _ => s.tick_le i)
  rw [e]
  exact Finset.sup_induction (f := f) (p := fun x => P x.val) zero
    (fun x hx y hy => sup x.property y.property hx hy) (fun i _ => h i)

namespace RectModel

variable {L : Type*}

def lx (w : RectModel L) (D : Pole × Pole) (X : Pole) : L := w (D - (X,0))
def ly (w : RectModel L) (D : Pole × Pole) (Y : Pole) : L := w (D - (0,Y))

@[simp] lemma lx_zero (w : RectModel L) (D) : w.lx D 0 = w D := congrArg w (sub_zero _)
@[simp] lemma ly_zero (w : RectModel L) (D) : w.ly D 0 = w D := congrArg w (sub_zero _)

lemma testOn_eq [SemilatticeSup L] (w : RectModel L) (D X Y) :
    w.testOn D X Y = w.lx D X ⊔ w.ly D Y := rfl

namespace HasLawBelow


variable [CompleteLattice L] [MetricSpace L] [LengthLattice L]
variable {w : RectModel L} {D : Pole × Pole} {r : ℝ} (h : w.HasLawBelow r D)
variable {X X' Y Y' : Pole}

lemma dx (hx : 0 ≤ X) : D - (X,0) ≤ D := sub_le_self _ ⟨hx,le_rfl⟩
lemma dy (hy : 0 ≤ Y) : D - (0,Y) ≤ D := sub_le_self _ ⟨le_rfl,hy⟩

include h

lemma lx_le (hx : 0 ≤ X) : w.lx D X ≤ w D := h.mono (dx hx) le_rfl
lemma ly_le (hy : 0 ≤ Y) : w.ly D Y ≤ w D := h.mono (dy hy) le_rfl

lemma lx_inf (hx : 0 ≤ X) (hx' : 0 ≤ X') :
    w.lx D X ⊓ w.lx D X' = w.lx D (X ⊔ X') := by
  simp only [lx,h.meet (dx hx) (dx hx'), ← sub_sup]
  rw [show (X, (0 : Pole)) ⊔ (X', 0) = (X ⊔ X',0) from Prod.ext rfl (sup_idem _)]

lemma ly_inf (hy : 0 ≤ Y) (hy' : 0 ≤ Y') :
    w.ly D Y ⊓ w.ly D Y' = w.ly D (Y ⊔ Y') := h.swap.lx_inf hy hy'

lemma lx_inf_ly (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    w.lx D X ⊓ w.ly D Y = w (D - (X,Y)) := by
  rw [lx,ly,h.meet (dx hx) (dy hy), ← sub_sup,
    show (X,0) ⊔ (0,Y) = (X,Y) from Prod.ext (sup_eq_left.mpr hx) (sup_eq_right.mpr hy)]


lemma size_xy (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    size (w (D - (X,Y))) =
      r * ((D.1.width - X.width)⁺ * (D.2.width - Y.width)⁺) := by
  rw [h.lengths (sub_le_self _ ⟨hx,hy⟩)]
  simp

lemma size_lx (hx : 0 ≤ X) :
    size (w.lx D X) = r * ((D.1.width - X.width)⁺ * D.2.width⁺) := by
  simp [lx,h.size_xy hx le_rfl]

lemma size_ly (hy : 0 ≤ Y) :
    size (w.ly D Y) = r * (D.1.width⁺ * (D.2.width - Y.width)⁺) := by
  simp [ly,h.size_xy le_rfl hy]

lemma lx_bot (hx : 0 ≤ X) (he : D.1.width ≤ X.width) : w.lx D X = ⊥ := by
  rw [← size_eq_zero,h.size_lx hx,posPart_eq_zero.mpr (sub_nonpos.mpr he),zero_mul,mul_zero]

lemma ly_bot (hy : 0 ≤ Y) (he : D.2.width ≤ Y.width) : w.ly D Y = ⊥ := h.swap.lx_bot hy he

omit h in
private lemma spent (a x : ℝ) (hx : 0 ≤ x) : a⁺ - (a - x)⁺ = min x a⁺ := by
  rcases le_total 0 a with ha | ha
  · rw [posPart_eq_self.mpr ha]
    change a - ((a - x) ⊔ 0) = _
    rw [sub_sup, sub_zero, sub_sub_cancel]
  · rw [posPart_eq_zero.mpr ha,
      posPart_eq_zero.mpr (sub_nonpos.mpr (ha.trans hx)), min_eq_right hx,sub_zero]


/-- The length of the image of a vertical restriction in a horizontal slot. -/
lemma testOn_size (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    size (w.testOn D X Y) - size (w.lx D X) =
      r * min X.width D.1.width⁺ * (D.2.width - Y.width)⁺ := by
  rw [testOn_eq,
    show size (w.lx D X ⊔ w.ly D Y) - size (w.lx D X) =
      size (w.ly D Y) - size (w.lx D X ⊓ w.ly D Y) by
      linarith only [size_inf_add_size_sup (w.lx D X) (w.ly D Y)],
    h.lx_inf_ly hx hy,h.size_ly hy,h.size_xy hx hy,← spent _ _ (Pole.width_nonneg hx)]
  ring

lemma testOn_dirDist (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    dirDist (w.testOn D X Y) (w.lx D X) ≤
      r * X.width * (D.2.width - Y.width)⁺ := by
  rw [dirDist,inf_eq_right.mpr le_sup_left,h.testOn_size hx hy]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left ..) h.nonneg) (posPart_nonneg _)

/-- Choose a complement in all slots simultaneously. -/
lemma complement (hx : 0 ≤ X) :
    ∃ K : L, w.lx D X ⊓ K = ⊥ ∧ ∀ Y : Pole, 0 ≤ Y →
      w.testOn D X Y = w.lx D X ⊔ K ⊓ w.ly D Y := by
  obtain ⟨X',hx',hd,hw⟩ := exists_disjoint_decrement hx (posPart_nonneg (D.1.width - X.width))

  have he : w.lx D X ⊓ w.lx D X' = ⊥ := by
    rw [h.lx_inf hx hx']
    apply h.lx_bot (le_sup_of_le_left hx)
    rw [show X ⊔ X' = X + X' by simpa only [hd,zero_add] using inf_add_sup X X',
      Pole.width_add,hw]
    exact sub_le_iff_le_add'.mp (le_posPart _)
  have hm : (D.1.width - X'.width)⁺ = min X.width D.1.width⁺ := by
    have hb : X'.width ≤ D.1.width⁺ := by
      rw [hw]
      exact posPart_mono (sub_le_self _ (Pole.width_nonneg hx))
    have hs := spent D.1.width _ (Pole.width_nonneg hx')
    rw [min_eq_left hb] at hs
    linarith only [hs, hw, spent D.1.width _ (Pole.width_nonneg hx)]
  refine ⟨w.lx D X',he,fun Y hy => Eq.symm ?_⟩
  apply eq_of_le_of_size_eq (sup_le_sup le_rfl inf_le_right)
  have e := size_inf_add_size_sup (w.lx D X) (w.lx D X' ⊓ w.ly D Y)
  rw [← inf_assoc,he,bot_inf_eq,size_bot,zero_add] at e
  rw [e,h.lx_inf_ly hx' hy,h.size_xy hx' hy,hm,← mul_assoc,← h.testOn_size hx hy,
    add_sub_cancel]

  rfl

omit h in
private lemma inf_complement (A K B C : L) (hd : A ⊓ K = ⊥) :
    (A ⊔ K ⊓ B) ⊓ (A ⊔ K ⊓ C) = A ⊔ K ⊓ (B ⊓ C) := by
  rw [sup_inf_assoc_of_le _ le_sup_left, inf_comm K B, inf_assoc,
    ← inf_sup_assoc_of_le A inf_le_left, inf_comm K A, hd, bot_sup_eq, inf_left_comm]

lemma testOn_sup_right (hx : 0 ≤ X) (hy : 0 ≤ Y) (hy' : 0 ≤ Y') :
    w.testOn D X (Y ⊔ Y') = w.testOn D X Y ⊓ w.testOn D X Y' := by
  obtain ⟨K,hd,e⟩ := h.complement hx
  rw [e _ (le_sup_of_le_left hy),e _ hy,e _ hy',inf_complement _ _ _ _ hd,h.ly_inf hy hy']

lemma testOn_sup_left (hx : 0 ≤ X) (hx' : 0 ≤ X') (hy : 0 ≤ Y) :
    w.testOn D (X ⊔ X') Y = w.testOn D X Y ⊓ w.testOn D X' Y := by
  simpa only [testOn_swap,Prod.swap_swap] using h.swap.testOn_sup_right hy hx hx'


variable {A : L}

lemma le_lx_run (ha : A ≤ w D) (s : TickRun)
    (hh : ∀ i, A ≤ w.lx D (s.tick i).pole) : A ≤ w.lx D s.pole :=
  s.sup_induction (fun X => A ≤ w.lx D X) (by simpa)
    (fun hx hy fx fy => (le_inf fx fy).trans_eq (h.lx_inf hx hy)) hh

lemma dirDist_ly_run (ha : A ≤ w D) (s : TickRun) :
    dirDist A (w.ly D s.pole) ≤ ∑ i, dirDist A (w.ly D (s.tick i).pole) := by
  let f i := w.ly D (s.tick i).pole
  refine le_trans ?_ (dirDist_finset_inf_le _ (fun _ => A) f)
  have he : w D ⊓ Finset.univ.inf f ≤ w.ly D s.pole :=
    h.swap.le_lx_run inf_le_left s (fun i =>
      inf_le_of_right_le (Finset.inf_le (f := f) (Finset.mem_univ i)))
  refine (dirDist_mono le_rfl he).trans ?_
  rw [dirDist_inf,dirDist_of_le ha,zero_add,inf_eq_left.mpr ha]
  exact dirDist_mono (Finset.le_inf fun _ _ => le_rfl) le_rfl

lemma le_testOn_runs (ha : A ≤ w D) (s t : TickRun)
    (hh : ∀ i j, A ≤ w.test D (s.tick i) (t.tick j)) :
    A ≤ w.testOn D s.pole t.pole := by
  refine s.sup_induction (fun X => A ≤ w.testOn D X t.pole) ?_ ?_ ?_
  · rw [testOn_eq,lx_zero]; exact ha.trans le_sup_left
  · intro X Y hx hy fx fy
    rw [h.testOn_sup_left hx hy t.nonneg]; exact le_inf fx fy

  intro i
  refine t.sup_induction (fun Y => A ≤ w.testOn D (s.tick i).pole Y) ?_ ?_ (hh i)
  · rw [testOn_eq,ly_zero]; exact ha.trans le_sup_right
  intro X Y hx hy fx fy
  rw [h.testOn_sup_right (s.tick i).nonneg hx hy]; exact le_inf fx fy

lemma le_test_subdivides (ha : A ≤ w D) {x y : Tick}
    (hs : x.Subdivides y (fun x' y' => A ≤ w.test D x' y')) :
    A ≤ w.test D x y := by
  obtain ⟨s,t,es,et,hh⟩ := hs.runs
  rw [test,← es,← et]
  exact h.le_testOn_runs ha s t hh

variable {p q : Profile}

lemma vanish_sup_right (hq : Continuous q) :
    w.vanish D (p ⊔ q) = w.vanish D p ⊓ w.vanish D q := by
  apply le_antisymm (le_inf (w.vanish_antitone D le_sup_left)
    (w.vanish_antitone D le_sup_right))
  have ha : w.vanish D p ⊓ w.vanish D q ≤ w D := inf_le_of_left_le (w.vanish_le ..)
  refine le_vanish.mpr ⟨ha,fun x y hxy => h.le_test_subdivides ha ?_⟩
  apply (hxy.subdivide_sup hq).imp
  rintro x y (e|e)
  · exact inf_le_of_left_le (w.vanish_le_test _ _ e)
  · exact inf_le_of_right_le (w.vanish_le_test _ _ e)


open Filter Topology

lemma tendsto_lx (hx : 0 ≤ X) :
    Tendsto (fun t : ℝ => w.lx D (t • X)) (𝓝[<] 1) (𝓝 (w.lx D X)) := by
  let f (t : ℝ) := r * ((D.1.width - t * X.width)⁺ * D.2.width⁺)
  have hc : Continuous f := by simp only [f,posPart_def]; fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun t => f t - f 1) (𝓝[<] 1) (𝓝 0) := by
    rw [← sub_self (f 1)]
    exact (hc.continuousAt.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have hn := smul_nonneg ht.1.le hx
  have hu : t • X ≤ X := (smul_le_smul_of_nonneg_right ht.2.le hx).trans_eq (one_smul ..)
  have hle : w.lx D X ≤ w.lx D (t • X) :=
    h.mono (sub_le_sub_left (show (t • X, (0 : Pole)) ≤ (X, 0) from ⟨hu,le_rfl⟩) D) (dx hn)
  rw [dist_eq_size_sub hle,h.size_lx hx,h.size_lx hn,Pole.width_smul]
  simp [f]

lemma vanish_le_test_covers (hp : Continuous p) {x y : Tick} (hc : p.Covers x.pole y.pole) :
    w.vanish D p ≤ w.test D x y := by
  have ht : Tendsto (fun t : ℝ => w.testOn D (t • x.pole) (t • y.pole)) (𝓝[<] 1)
      (𝓝 (w.test D x y)) :=
    (h.tendsto_lx x.nonneg).sup_nhds (h.swap.tendsto_lx y.nonneg)

  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simpa only [test,Tick.scale_pole] using w.vanish_le_test D p (hc.qual_scale hp ht.1 ht.2)

lemma vanish_le_testOn_proof (hp : Continuous p) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : p.Covers X Y) :
    w.vanish D p ≤ w.testOn D X Y := by
  obtain ⟨s,rfl⟩ := hc.left.run hx
  obtain ⟨t,rfl⟩ := hc.right.run hy
  exact h.le_testOn_runs (w.vanish_le ..) s t (fun i j =>
    h.vanish_le_test_covers hp (Profile.covers_runs.mp hc i j))


lemma testOn_inf_ly (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Y') :
    w.testOn D X Y ⊓ w.ly D Y' =
      w (D - (X,Y')) ⊔ w.ly D (Y ⊔ Y') := by
  have hle : w.ly D (Y ⊔ Y') ≤ w.ly D Y' := by
    rw [← h.ly_inf hy hz]; exact inf_le_right
  calc
    _ = w.testOn D X (Y ⊔ Y') ⊓ w.ly D Y' := by
      rw [h.testOn_sup_right hx hy hz,inf_assoc,
        inf_eq_right.mpr (show w.ly D Y' ≤ w.testOn D X Y' from le_sup_right)]
    _ = _ := by
      rw [testOn_eq,sup_comm,sup_inf_assoc_of_le _ hle,h.lx_inf_ly hx hz,sup_comm]

lemma test_inf_pin (x y : Tick) (hy : 0 ≤ Y) (hpin : Y.IsPin) :
    w.test D x y ⊓ w.ly D Y = w.test (D - (0,Y)) x y := by
  rw [test,h.testOn_inf_ly x.nonneg y.nonneg hy,
    y.isAnchor.sup_pin hpin y.nonneg hy,test,testOn,ly,sub_sub,sub_sub]
  rw [show (0,Y) + (x.pole,0) = (x.pole,Y) from Prod.ext (zero_add _) (add_zero _),
      show ((0 : Pole),Y) + (0,y.pole) = (0,Y+y.pole) from Prod.ext (zero_add _) rfl]


lemma vanish_inf_pin (hy : 0 ≤ Y) (hpin : Y.IsPin) :
    w.vanish D p ⊓ w.ly D Y = w.vanish (D - (0,Y)) p := by
  apply eq_of_forall_le_iff
  intro A
  rw [le_inf_iff,le_vanish,le_vanish]
  simp_rw [← h.test_inf_pin _ _ hy hpin, le_inf_iff]
  exact ⟨fun ⟨⟨_,f⟩,ha⟩ => ⟨ha,fun x y e => ⟨f x y e,ha⟩⟩,
    fun ⟨ha,f⟩ => ⟨⟨ha.trans (h.ly_le hy),fun x y e => (f x y e).1⟩,ha⟩⟩

lemma vanish_inf_pin_left (hx : 0 ≤ X) (hpin : X.IsPin) :
    w.vanish D p ⊓ w.lx D X = w.vanish (D - (X,0)) p := by
  simpa only [vanish_swap,Profile.transpose_transpose] using!
    h.swap.vanish_inf_pin (p := p.transpose) hx hpin

lemma kernel_absorb_proof {P : Rx} (hn : 0 ≤ P.pins) (hp : P.Pinned) :
    w.kernel D P = w.vanish (D - P.pins) P.seam := by
  have e : D - P.pins = (D - (P.x,0)) - (0,P.y) := by
    rw [sub_sub, show (P.x,0) + (0,P.y) = P.pins from Prod.ext (add_zero _) (zero_add _)]
  have hx : 0 ≤ P.x := hn.1
  have hy : 0 ≤ P.y := hn.2
  rw [kernel, e, ← (h.smaller (dx hx)).vanish_inf_pin hy hp.y, ← h.vanish_inf_pin_left hx hp.x,
    inf_assoc]

  rw [inf_eq_right.mpr (show w.ly (D - (P.x,0)) P.y ≤ w.lx D P.x from
    (h.smaller (dx hx)).ly_le hy)]
  rfl

end HasLawBelow
end RectModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
