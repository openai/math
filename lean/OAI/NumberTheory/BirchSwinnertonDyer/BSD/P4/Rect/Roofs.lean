module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Plates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau

/-!
# Thick-star geometry

The small-box independence argument, and coexistence of thin and thick
readings after arbitrarily fine subdivision. We use all smooth windows up
to one fixed span bound. Since the bound is strict, for **each** star the
leaf bands needed in the thin regime can be taken suitably short, with no
smaller class of stars.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open P3.Stars

variable {p : Cfg} {A B : Plate}

private theorem window (l h : ℝ) (short : h - l < 200 * p.T) (z : ℝ) :
    ∃ w : Unit → Window, ShortWind (200*p.T) w ∧
      ∀ x ∈ Set.Icc l h, z < w () x := by
  let d := (200*p.T - (h-l))/4
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨M,hM⟩ := exists_gt (max z 0)
  let a := Window.plateau l h d
  let w : Window := {
    toFun := fun x ↦ M * a x
    smooth' := contDiff_const.mul a.smooth
    compact' := a.compact.mul_left
    nonneg' := fun x ↦ mul_nonneg ((le_max_right ..).trans hM.le) (a.nonneg x)
  }
  refine ⟨fun _ ↦ w, ⟨l-d,h+d, by dsimp [d]; linarith, ?_⟩, fun x hx ↦ ?_⟩
  · intro _ x hp
    have : 0 < a x := lt_of_le_of_ne (a.nonneg x) (by
      intro e
      exact hp.ne' (show M * a x = 0 by rw [←e, mul_zero]))
    exact Set.Ioo_subset_Icc_self ((Window.plateau_pos hd).mp this)
  · change z < M * Window.plateau l h d x
    rw [Window.plateau_one hd hx, mul_one]
    exact (le_max_left ..).trans_lt hM

private theorem depth (s : Scene) {i j} (hi : i ∈ s.face) (hj : j ∈ s.face)
    (ne : i ≠ j) : ∃ M, ∀ x ∈ s.mask, x.a i ≤ M := by
  obtain rfl | ei := eq_or_ne i s.root
  · let w := s.wind j ()
    let f := fun u ↦ Real.exp u * w u
    have hf : HasCompactSupport f := w.compact.mul_left
    obtain ⟨M,hM⟩ := hf.exists_bound_of_continuous
      (Real.continuous_exp.mul w.smooth.continuous)
    refine ⟨M, fun x hx ↦ ?_⟩
    have q := hx.2 j ⟨hj,ne.symm⟩
    replace q := le_trans (le_add_of_nonneg_left (hx.1 _ hj).le) q.le
    calc
      x.a _ = Real.exp (x.t j - x.t s.root) * (Real.exp (x.t s.root - x.t j) * x.a s.root) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ f (x.t j - x.t s.root) := mul_le_mul_of_nonneg_left q (Real.exp_pos _).le
      _ ≤ M := le_trans (le_abs_self _) (hM _)
  · let w := s.wind i ()
    obtain ⟨M,hM⟩ := w.compact.exists_bound_of_continuous w.smooth.continuous
    refine ⟨M, fun x hx ↦ ?_⟩
    have q := hx.2 i ⟨hi,ei⟩
    replace q := le_trans (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (hx.1 _ s.root_mem).le)) q.le
    exact q.trans ((le_abs_self _).trans (hM _))

/-- Make a thick star at one root, while also containing given
masks. Need the required offsets at each leaf to stay within a
short interval; then heights can be bounded together. -/
private theorem canopy (A : Plate) {r} (hr : r ∈ A.face)
    (S : Set Scene) (fin : S.Finite) (sub : ∀ s ∈ S, A.face ⊆ s.face)
    (fit : ∀ i ∈ A.face, i ≠ r →
      ∃ l h : ℝ, h-l < 200 * p.T ∧
       (∀ u ∈ Set.Icc (A.slab r).lo (A.slab r).hi,
        ∀ v ∈ Set.Icc (A.slab i).lo (A.slab i).hi, u-v ∈ Set.Icc l h) ∧
       (∀ s ∈ S, ∀ x ∈ s.mask, x.t i - x.t r ∈ Set.Icc l h)) :
    ∃ t : p.Plays, t.val.root = r ∧ Thick p.height t A ∧ ∀ s ∈ S, t.val ≤ s := by
  have mk (i : ℝ) (hi : i ∈ A.face) (ne : i ≠ r) :
      ∃ w : Unit → Window, ShortWind (200*p.T) w ∧
        (∀ u ∈ Set.Icc (A.slab r).lo (A.slab r).hi,
         ∀ v ∈ Set.Icc (A.slab i).lo (A.slab i).hi, 2 * (p.height : ℝ) * Real.exp v < w () (u-v)) ∧
        (∀ s ∈ S, ∀ x ∈ s.mask,
          x.a i + Real.exp (x.t r-x.t i) * x.a r < w () (x.t i-x.t r)) := by
    obtain ⟨l,h,short,q,q'⟩ := fit i hi ne
    let pay := fun x : Box ℝ Unit ↦ x.a i + Real.exp (x.t r-x.t i) * x.a r
    have bdd : BddAbove (⋃ s ∈ S, pay '' s.mask) := by
      refine fin.bddAbove_biUnion.mpr fun s hs ↦ ?_
      obtain ⟨M,hM⟩ := depth s (sub s hs hi) (sub s hs hr) ne
      obtain ⟨N,hN⟩ := depth s (sub s hs hr) (sub s hs hi) ne.symm
      refine ⟨M + Real.exp (-l) * N, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      refine add_le_add (hM x hx)
        (mul_le_mul (Real.exp_le_exp.mpr ?_) (hN x hx)
          (hx.1 r (sub s hs hr)).le (Real.exp_pos _).le)
      rw [← neg_sub]; exact neg_le_neg (q' s hs x hx).1
    obtain ⟨N,hN⟩ := bdd
    obtain ⟨w,sw,high⟩ := window l h short (max (2 * (p.height : ℝ) * Real.exp (A.slab i).hi) N)
    refine ⟨w,sw, fun u hu v hv ↦ ?_, fun s hs x hx ↦ ?_⟩
    · exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2)
        (by positivity)).trans (le_max_left ..)) (high _ (q u hu v hv))
    · have : pay x ≤ N := hN (Set.mem_iUnion₂.mpr ⟨s,hs,x,hx,rfl⟩)
      exact (this.trans (le_max_right ..)).trans_lt (high _ (q' s hs x hx))
  let : Nonempty Window := ⟨0⟩
  choose! w hw using mk
  let t : Scene := ⟨A.face,r,hr,w⟩
  have ok : p.Ok t := ⟨base_valid _, fun i hi ↦ (hw i hi.1 hi.2).1⟩
  exact ⟨⟨t,ok⟩, rfl, ⟨rfl, fun i hi ↦ (hw i hi.1 hi.2).2.1⟩,
    fun s hs ↦ ⟨sub s hs, fun x hx ↦
      ⟨fun i hi ↦ hx.1 _ (sub s hs hi), fun i hi ↦ (hw i hi.1 hi.2).2.2 s hs x hx⟩⟩⟩

/-- In particular we have ample room to find thick stars over boxes with
any root and width less than half the span bound. -/
public theorem Plate.Small.exists_thick_root {d} (h : A.Small d) (dlt : d < 100*p.T)
    {r} (hr : r ∈ A.face) :
    ∃ s : p.Plays, s.val.root = r ∧ Thick p.height s A := by
  obtain ⟨s,hs,th,_⟩ := canopy (p := p) A hr ∅ Set.finite_empty (by simp) (by
    intro i hi _
    refine ⟨(A.slab r).lo - (A.slab i).hi, (A.slab r).hi - (A.slab i).lo,
      by linarith only [dlt, h _ hr, h _ hi], ?_, by simp⟩
    exact fun _ hu _ hv ↦ ⟨sub_le_sub hu.1 hv.2, sub_le_sub hu.2 hv.1⟩)
  exact ⟨s,hs,th⟩


public theorem Plate.Small.exists_thick (p : Cfg) (h : A.Small 1) :
    ∃ s : p.Plays, Thick p.height s A :=
  let ⟨_,hr⟩ := A.nonempty
  let ⟨s,_,th⟩ := h.exists_thick_root (p := p) (by linarith [p.bound]) hr
  ⟨s,th⟩

private theorem mask_pos {s : Scene} {x} (hx : x ∈ s.mask) {i} (hi : s.Leaf i) :
    0 < s.wind i () (x.t i - x.t s.root) :=
  (add_pos (hx.1 i hi.1) (mul_pos (Real.exp_pos _) (hx.1 _ s.root_mem))).trans (hx.2 i hi)

private theorem focus {s : p.Plays} (th : Thick p.height s B) (small : B.Small 1) :
    ∃ t : p.Plays, Thick p.height t B ∧ s ≤ t ∧
      ∀ x ∈ t.val.mask, ∀ i ∈ B.face,
      |(x.t i - x.t t.val.root) -
        ((B.slab t.val.root).lo - (B.slab i).lo)| ≤ 2 := by
  let r := s.val.root
  have sr : r ∈ B.face := th.face ▸ s.val.root_mem
  let m := fun i ↦ (B.slab r).lo - (B.slab i).lo
  let cut := fun i ↦ Window.plateau (m i - 1) (m i + 1) 1
  let t : Scene := { s.val with wind := fun i g ↦ s.val.wind i g * cut i }
  have le (i g) : t.wind i g ≤ s.val.wind i g :=
    fun x ↦ mul_le_of_le_one_right ((s.val.wind i g).nonneg x) (Window.plateau_le_one ..)
  have ok : p.Ok t := ⟨base_valid _, fun i hi ↦ (s.property.2 i hi).of_le (le i)⟩
  refine ⟨⟨t,ok⟩, ⟨th.face, ?_⟩, Aster.le_root le_rfl rfl (fun i _ ↦ le i), ?_⟩
  · intro i hi u hu v hv
    change u ∈ Set.Icc (B.slab r).lo (B.slab r).hi at hu
    have ib : i ∈ B.face := th.face ▸ hi.1
    have on : cut i (u-v) = 1 := by
      apply Window.plateau_one one_pos
      dsimp [m]
      constructor
      · linarith only [hu.1,hv.2,small i ib]
      · linarith only [hu.2,hv.1,small r sr]
    change _ < s.val.wind i () (u-v) * cut i (u-v)
    rw [on, mul_one]
    exact th.lt i hi u hu v hv
  · intro x hx i hi
    change |(x.t i - x.t r) - m i| ≤ 2
    obtain rfl | ne := eq_or_ne i r
    · norm_num [m]
    have pos := mask_pos (s := t) hx (i := i) ⟨th.face.symm ▸ hi, ne⟩
    have pcut : 0 < cut i (x.t i - x.t r) :=
      pos_of_mul_pos_right pos ((s.val.wind i ()).nonneg _)
    have k := (Window.plateau_pos one_pos).mp pcut
    exact abs_le.mpr ⟨by linarith only [k.1], by linarith only [k.2]⟩

private theorem focus_from {s : p.Plays} (ab : A ≤ B) (live : B.Live)
    (a : A.Small 1) (b : B.Small 1) (th : Thick p.height s B) :
    ∃ t : p.Plays, Thick p.height t B ∧ s ≤ t ∧
      ∀ x ∈ t.val.mask, ∀ r ∈ A.face, ∀ i ∈ A.face,
      x.t i - x.t r ∈ Set.Icc ((A.slab r).lo - (A.slab i).lo - 5)
                              ((A.slab r).lo - (A.slab i).lo + 5) := by
  obtain ⟨t,k,l,h⟩ := focus th b
  refine ⟨t,k,l, ?_⟩
  intro x hx r hr i hi
  have e := ab.2 r hr
  have f := ab.2 i hi
  have lr := live _ (ab.1 hr)
  have li := live _ (ab.1 hi)
  have ri := abs_le.mp (h x hx i (ab.1 hi))
  have rr := abs_le.mp (h x hx r (ab.1 hr))
  constructor
  · linarith only [ri.1, rr.2, e.1, f.2, li, a i hi]
  · linarith only [ri.2, rr.1, e.2, f.1, lr, a r hr]

/-- Connect two thick stars over a small-plate arrow by focusing and putting
a common roof over the resulting masks. -/
public theorem Thick.bridge {s t : p.Plays} (hs : Thick p.height s A) (ht : Thick p.height t B)
    (ab : A ≤ B) (live : B.Live) (a : A.Small 1) (b : B.Small 1) :
    ∃ u v w : p.Plays, Thick p.height u A ∧ Thick p.height v B ∧ Thick p.height w A ∧
      s ≤ u ∧ t ≤ v ∧ w ≤ u ∧ w ≤ v := by
  obtain ⟨u,hu,su,fu⟩ := focus_from le_rfl (live.of_le ab) a a hs
  obtain ⟨v,hv,tv,fv⟩ := focus_from ab live a b ht
  obtain ⟨r,hr⟩ := A.nonempty
  obtain ⟨w,_,hw,c⟩ := canopy (p := p) A hr {u.val,v.val} (by simp)
    (by
      rintro _ (rfl|h)
      · exact hu.face.ge
      · obtain rfl : _ = v.val := h
        exact ab.1.trans hv.face.ge)
    (by
      intro i hi _
      refine ⟨(A.slab r).lo - (A.slab i).lo - 5, (A.slab r).lo - (A.slab i).lo + 5,
        by linarith only [p.bound], ?_, ?_⟩
      · intro x hx y hy
        constructor
        · linarith only [hx.1,hy.2,a i hi]
        · linarith only [hx.2,hy.1,a r hr]
      · rintro _ (rfl|h)
        · exact fun x hx ↦ fu x hx r hr i hi
        obtain rfl : _ = v.val := h
        exact fun x hx ↦ fv x hx r hr i hi)
  exact ⟨u,v,w,hu,hv,hw,su,tv,c _ (by simp), c _ (by simp)⟩

/-- For any sufficiently narrow thin slab we can choose generous bands,
and cover by a thick star over precisely this plate (after an elementary
enlargement). -/
public theorem gentle (s : p.Plays) :
    ∃ δ > (0 : ℝ), ∀ I : Slab, I.hi - I.lo ≤ δ → Thin s I.lo →
      ∃ (B : Plate) (t : p.Plays), Gen s B ∧ B.slab s.val.root = I ∧
        Thick p.height t B ∧ Elem t s := by
  have b (i) (hi : i ∈ s.val.face) : ∃ l h : ℝ,
      h-l < 200*p.T ∧
      (i ≠ s.val.root →
        tsupport (s.val.wind i () : ℝ → ℝ) ⊆ Set.Icc l h) := by
    by_cases e : i ≠ s.val.root
    · obtain ⟨l,h,k,m⟩ := s.property.2 i ⟨hi,e⟩
      refine ⟨l,h,k,fun _ ↦ closure_minimal (fun x hx ↦ ?_) isClosed_Icc⟩
      exact m _ x (lt_of_le_of_ne ((s.val.wind i ()).nonneg x) (Ne.symm hx))
    · exact ⟨0,0,by linarith only [p.bound], fun ne ↦ (e ne).elim⟩
  choose! l h bh using b
  obtain ⟨j,hj,M⟩ := Finset.exists_max_image s.val.face (fun i ↦ h i - l i) s.val.nonempty
  let d := (200*p.T - (h j - l j))/8
  have pos : 0 < d := by dsimp [d]; linarith only [(bh j hj).1]
  refine ⟨d,pos, fun I sm thin ↦ ?_⟩
  let slab (i) : Slab := ⟨I.lo - h i - d, I.hi - l i + d⟩
  let B : Plate := ⟨_,s.val.nonempty,Function.update slab s.val.root I⟩
  have center : B.slab s.val.root = I := by simp [B]
  have leaf {i} (ne : i ≠ s.val.root) : B.slab i = slab i :=
    by simp [B,ne]
  have g : Gen s B := by
    refine ⟨rfl, center.symm ▸ thin, fun i hi ↦ ?_⟩
    rw [center, leaf hi.2]
    intro x hx
    have supp := (bh i hi.1).2 hi.2 hx
    dsimp [slab]
    exact ⟨by linarith only [pos,supp.2], by linarith only [pos,supp.1]⟩
  obtain ⟨t,rt,th,c⟩ := canopy (p := p) B s.val.root_mem {s.val}
    (Set.finite_singleton _)
    (by simp only [Set.mem_singleton_iff]; rintro _ rfl; exact le_rfl)
    (by
      intro i hi ne
      refine ⟨l i - 2*d, h i + 2*d,
        by dsimp [d]; linarith only [(bh j hj).1, M i hi], ?_, ?_⟩
      · rw [center, leaf ne]; dsimp [slab]
        intro u hu v hv
        exact ⟨by linarith only [sm,hu.1,hv.2], by linarith only [sm,hu.2,hv.1]⟩
      · intro t ht x hx
        obtain rfl : t = s.val := ht
        have supp := (bh i hi).2 ne (subset_tsupport _ (mask_pos hx ⟨hi,ne⟩).ne')
        exact ⟨by linarith only [pos,supp.1], by linarith only [pos,supp.2]⟩)
  exact ⟨B,t,g,center,th,⟨c s.val rfl,rt⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
