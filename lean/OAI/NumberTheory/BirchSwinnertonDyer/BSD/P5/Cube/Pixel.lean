module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fired
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Monitor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharpEval
public import OAI.NumberTheory.BirchSwinnertonDyer.NProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Lat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cleft

/-!
# Cube functions in the rectangle

Behavior of a rectangle endomorphism on all small boxes near
almost every point. We need only the upper bound on rank by
support. Application: half-space operators.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Preadditive

namespace BSD.P5.Cube

public section

open P2 Filter MeasureTheory Depth RankCat
open scoped Topology

variable {ι : Type} [Fintype ι] {R : Realization} {D : R.Rect}

abbrev Board.inc (b : Board D ι) (J : Bin ι) :
    R.V (b.rect J.val) ⟶ R.V D :=
  Box.inc R.VDiagram (b.rect_le J.property)

/-- At almost every point, f behaves as the integer function
on sufficiently small nearby boxes. -/
@[expose]
def Pixel (b : Board D ι) (f : End (R.V D)) (a : (ι → ℝ) → ℤ) : Prop :=
  ∀ᵐ x ∂volume, (∀ᶠ y in 𝓝 x, a y = a x) ∧
    (∀ᶠ J in around x, b.inc J ≫ f = a x • b.inc J)

namespace Pixel
variable {b : Board D ι} {f g : End (R.V D)} {a c : (ι → ℝ) → ℤ}

lemma zero (b : Board D ι) : Pixel b 0 0 :=
  .of_forall fun _ => ⟨.of_forall fun _ => rfl,.of_forall fun _ => (comp_zero ..).trans (zero_smul _ _).symm⟩

lemma one (b : Board D ι) : Pixel b 1 1 := by simp [Pixel, End.one_def]

lemma add (h : Pixel b f a) (k : Pixel b g c) : Pixel b (f+g) (a+c) :=
  (h.and k).mono fun _ ⟨⟨u,v⟩,⟨w,z⟩⟩ =>
    ⟨(u.and w).mono fun _ ⟨l,r⟩ => congrArg₂ (·+·) l r,
      (v.and z).mono fun _ ⟨l,r⟩ => by erw [comp_add,l,r,Pi.add_apply,add_smul]⟩

lemma neg (h : Pixel b f a) : Pixel b (-f) (-a) :=
  h.mono fun _ ⟨u,v⟩ =>
    ⟨u.mono fun _ => congrArg Neg.neg,
      v.mono fun _ l => by erw [comp_neg,l,Pi.neg_apply,neg_smul]⟩

lemma sub (h : Pixel b f a) (k : Pixel b g c) : Pixel b (f-g) (a-c) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : Pixel b f a) (k : Pixel b g c) : Pixel b (f*g) (a*c) :=
  (h.and k).mono fun _ ⟨⟨u,v⟩,⟨w,z⟩⟩ =>
    ⟨(u.and w).mono fun _ ⟨l,r⟩ => congrArg₂ (·*·) l r,
      (v.and z).mono fun _ ⟨l,r⟩ => by
        rw [End.mul_def, ← Category.assoc,r,zsmul_comp,l,Pi.mul_apply,mul_comm,mul_smul]⟩

private lemma split {i : ℝ} {E F : R.Rect} (h : Box.Split i D E F)
    {Y} (f : R.VDiagram.obj D ⟶ Y) :
    rk f ≤ rk (Box.inc R.VDiagram h.left ≫ f) + rk (Box.inc R.VDiagram h.right ≫ f) := by
  calc
    rk f = rk ((h.proj R.VDiagram ≫ Box.inc R.VDiagram h.left ≫ f) +
        (h.symm.proj R.VDiagram ≫ Box.inc R.VDiagram h.right ≫ f)) := by
      rw [← Category.assoc, ← Category.assoc, ← add_comp, h.add_proj R.VDiagram, Category.id_comp]
    _ ≤ _ := (rk_add_le ..).trans (add_le_add (rk_comp_le_right ..) (rk_comp_le_right ..))

private lemma full (b : Board D ι) (f : End (R.V D)) :
    rk (b.inc ⟨unit ι,le_rfl⟩ ≫ f) = rk f := by
  suffices ∀ E (h : E = D) (j : E ≤ D), rk (Box.inc R.VDiagram j ≫ f) = rk f from
    this _ b.rect_unit _
  rintro _ rfl _
  erw [Box.inc_id,Category.id_comp]

lemma rank_le (h : Pixel b f a) :
    rk f ≤ D.volume * (prob ι).real {x | a x ≠ 0} := by
  classical
  let d (J : Window ι) := if j : J ≤ unit ι then rk (b.inc ⟨J,j⟩ ≫ f) else 0
  rw [prob_real, show rk f = d (unit ι) by rw [← full b f]; simp [d]]
  refine localize_support _ _ D.volume_nonneg ?_ ?_ ?_

  · intro i J K H j c
    simp only [d,_root_.dite_eq_left j,_root_.dite_eq_left (c.le_left.trans j),_root_.dite_eq_left (c.le_right.trans j)]
    have e := split (b.rect_cut c) (Box.inc R.VDiagram (b.rect_le j) ≫ f)
    erw [Box.inc_trans_assoc,Box.inc_trans_assoc] at e
    exact e
  · intro J j
    rw [← b.volume]
    simp only [d,_root_.dite_eq_left j]
    generalize (b.inc ⟨J,j⟩ ≫ f) = g
    rw [← Category.id_comp g, ← R.vol_volume, ← R.V_dim, ← P3.Vol.Lat.rank_id]
    exact rk_comp_le_left ..
  · filter_upwards [h] with x t
    by_cases e : a x = 0
    · obtain ⟨_,u,v⟩ := t.2
      refine ⟨_,u,fun J j sub => .inr ?_⟩
      rw [show d J = _ from _root_.dite_eq_left j,v _ sub,e,zero_smul]
      exact (rk_zero ..).le
    exact ⟨_,t.1, fun _ _ sub => .inl fun _ m => ne_of_eq_of_ne
      (sub (BoxIntegral.Box.coe_subset_Icc m)) e⟩

lemma unique (h : Pixel b f a) (k : Pixel b g a) : f = g := by
  have e : rk (f-g) ≤ 0 := by simpa using (h.sub k).rank_le
  exact sub_eq_zero.mp ((rk_eq_zero _).mp (le_antisymm e (rk_nonneg _)))

lemma comm (h : Pixel b f a) (k : Pixel b g c) : Commute f g :=
  (h.mul k).unique ((mul_comm a c).symm ▸ k.mul h)

lemma prod {K : Type*} {F : K → End (R.V D)} {A : K → (ι → ℝ) → ℤ}
    (h : ∀ i, Pixel b (F i) (A i)) (s : Finset K) :
    Pixel b (nprod s F) (∏ i ∈ s, A i) := by
  rw [nprod,← Finset.prod_map_toList]
  generalize s.toList = l
  induction l with
  | nil => exact one b
  | cons i _ ih => exact (h i).mul ih

end Pixel

open Probe Stone Privacy P3 Vol Real Subobject SharedCat

variable {b : Board D ι} {q : Score ι}

section
variable [R.World]

lemma Pixel.half (b : Board D ι) (n : q ≠ 0) :
    ∃ f, Pixel b f (bit {x | 0 ≤ q x}) ∧
      ∀ t, price f t (D.volume * exp (-t)) := by
  obtain ⟨S,T,h⟩ := sides b q
  obtain ⟨r,s,a,d,w⟩ := h.widths
  have g : R.Cleft D S T r s := ⟨h.left,h.right,h.inf,a,d,(R.rect_width D).unique w⟩
  refine ⟨g.gate,?_,fun t => ?_⟩
  · filter_upwards [score_ae n,(Ridge.one q n).ae] with x e u
    refine ⟨u,?_⟩
    rcases lt_or_gt_of_ne e with l|l
    · filter_upwards [h.neg x l] with J k
      rw [show bit {x | 0 ≤ q x} x = 0 by simp [bit,l.not_ge],zero_smul]
      exact (g.action _).2 k
    · filter_upwards [h.pos x l] with J k
      rw [show bit {x | 0 ≤ q x} x = 1 by simp [bit,l.le],one_smul]
      exact (g.action _).1 k
  · have c := g.branch.cost 0 t
    rw [zero_add,Lat.id_arch,ocost_id _ le_rfl,zero_add,R.vol_volume] at c
    have nn := D.volume_nonneg
    refine (price_iff_ocost (f:=g.gate.arch)).mpr ⟨by positivity,
      c.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ nn))⟩
    simpa using log_le_sub_one_of_pos (show 0 < 1 + exp (-t) by positivity)

private lemma Ridge.aux (b : Board D ι) {n} {a} (h : Ridge n a) :
    ∃ f, Pixel b f a ∧ (n = 0 → f = 0) ∧
      ∀ t, price f (t + log n) (D.volume * (n * exp (-t))) := by
  induction h with
  | zero =>
    refine ⟨_,.zero b,fun _ => rfl,fun t => ?_⟩
    rw [Nat.cast_zero,zero_mul,mul_zero]
    exact price_zero _
  | one q ne =>
    obtain ⟨f,h,p⟩ := Pixel.half b ne
    exact ⟨f,h,by simp,fun t => price_mono (p t) (by simp) (by simp)⟩
  | neg _ ih =>
    obtain ⟨f,h,z,p⟩ := ih
    exact ⟨_,h.neg,fun e => by rw [z e,neg_zero],fun t => price_neg (p t)⟩
  | @add n m _ _ _ _ l r =>
    obtain ⟨f,h,z,p⟩ := l
    obtain ⟨g,k,w,d⟩ := r
    refine ⟨_,h.add k,fun e => by rw [z (by omega),w (by omega),add_zero],fun t => ?_⟩
    rcases n.eq_zero_or_pos with e|e
    · rw [z e,e,zero_add,zero_add]; exact d _
    rcases m.eq_zero_or_pos with a|a
    · rw [w a,a,add_zero,add_zero]; exact p _
    rw [Nat.cast_add,add_mul,mul_add]

    refine price_add (p t) (d t) ?_
    rw [exp_add,exp_add,exp_add,
      exp_log (by positivity), exp_log (by positivity), exp_log (by positivity), mul_add]

/-- Cheap witness for any signed half-space sum on this cube. -/
lemma Ridge.pixel (b : Board D ι) {n} {a} (h : Ridge n a) :
    ∃ f, Pixel b f a ∧
      ∀ s, price f (s + 2 * log (1+n)) (D.volume * exp (-s)) := by
  obtain ⟨f, p, _, e⟩ := h.aux b
  refine ⟨f,p,fun s => price_mono (e (s + log (1+n))) ?_ ?_⟩
  · have h : log n ≤ log (1+n) := by
      rcases n.eq_zero_or_pos with rfl | h
      · simp
      · exact Real.log_le_log (by positivity) (by simp)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ D.volume_nonneg
    rw [neg_add,exp_add,exp_neg (log _),exp_log (by positivity),
      ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [exp_pos (-s)]

end

section Axis

open Set

/-- Test at an axis threshold. -/
@[expose] def led (i : ι) (t : ℝ) := bit {x : ι → ℝ | x i ≤ t}

private lemma led_rule (i : ι) (t : ℝ) (f : End (R.V D))
    (l : ∀ J : Bin ι, J.val.upper i < t → b.inc J ≫ f = b.inc J)
    (r : ∀ J : Bin ι, t < J.val.lower i → b.inc J ≫ f = 0) :
    Pixel b f (led i t) := by
  filter_upwards [clear (ι:=ι) (fun _ => t)] with x hx
  rcases lt_or_gt_of_ne (hx i) with a|a
  · have u : {y | y i < t} ∈ 𝓝 x := (continuous_apply i).continuousAt (gt_mem_nhds a)
    refine ⟨?_,?_⟩
    · filter_upwards [u] with y (hy : y i < t)
      simp [led,bit,hy.le,a.le]
    · filter_upwards [anytime x u] with J m
      rw [l J (m J.val.upper_mem_Icc)]; simp [led,bit,a.le]
  · have u : {y | t < y i} ∈ 𝓝 x := (continuous_apply i).continuousAt (lt_mem_nhds a)
    refine ⟨?_,?_⟩
    · filter_upwards [u] with y (hy : t < y i)
      simp [led,bit,hy.not_ge,a.not_ge]
    · filter_upwards [anytime x u] with J m
      rw [r J (m J.val.lower_mem_Icc)]; simp [led,bit,a.not_ge]

lemma led_price [R.World] (i : ι) (t : ℝ) {f : End (R.V D)}
    (h : Pixel b f (led i t)) (s : ℝ) :
    price f s (D.volume * exp (-s)) := by
  let q : Score ι := AffineMap.const ℝ _ t - (LinearMap.proj i).toAffineMap
  have e (x) : q x = t - x i := rfl
  have n : q ≠ 0 := by
    intro h
    simpa [h] using e (fun _ => t+1)
  obtain ⟨g,u,c⟩ := Pixel.half b n
  have g' : Pixel b g (led i t) := by simpa [e,led] using u
  exact g'.unique h ▸ c s

private lemma pixel_split (i : ι)
    {E F : R.Rect} (h : Box.Split (b.k i) D E F)
    {t : ℝ}
    (l : (b.s i).slice 0 t = E (b.k i))
    (r : (b.s i).slice t 1 = F (b.k i)) :
    Pixel b (h.fire R.VDiagram) (led i t) := by
  apply led_rule
  · intro J lt
    have e := b.win J.property i (BoxIntegral.Box.antitone_lower J.property i) lt.le l h.left_off
    unfold Board.inc Box.Split.fire
    erw [← Box.inc_trans R.VDiagram e h.left, Category.assoc,h.left_proj_assoc R.VDiagram]
  · intro J lt
    have e := b.win J.property i lt.le (BoxIntegral.Box.monotone_upper J.property i) r h.right_off
    unfold Board.inc Box.Split.fire
    erw [← Box.inc_trans R.VDiagram e h.right, Category.assoc,
      h.right_proj_assoc R.VDiagram,zero_comp,comp_zero]


private def lined (x : ℝ) (s : Plane (D x)) (f : End (R.V D)) : Prop :=
  f = 1 ∨ ∃ E F, ∃ h : Box.Split x D E F, f = h.fire R.VDiagram ∧
    ∃ t ∈ Icc (0:ℝ) 1, s.slice 0 t = E x ∧ s.slice t 1 = F x

private lemma lined_pixel (i : ι) {f : End (R.V D)}
    (h : lined (b.k i) (b.s i) f) :
    ∃ t ∈ Icc (0:ℝ) 1, Pixel b f (led i t) := by
  rcases h with rfl|⟨E,F,h,rfl,t,m,l,r⟩
  · refine ⟨1,right_mem_Icc.mpr zero_le_one, led_rule _ _ _
      (fun _ _ => Category.comp_id _) (fun J g => False.elim (g.not_ge ?_))⟩
    exact (J.val.lower_le_upper i).trans (BoxIntegral.Box.monotone_upper J.property i)
  exact ⟨t,m,pixel_split i h l r⟩

private lemma fill (w : 0 < D.volume)
    {k : ι ↪ ℝ} {f : ι → End (R.V D)}
    (hf : ∀ i, Box.Fired R.VDiagram (k i) (f i)) (x : ℝ) :
    ∃ s : Plane (D x), ∀ i, k i = x → lined x s (f i) := by
  have hw : 0 < (D x).width := lt_of_not_ge fun l => w.ne' (D.volume_zero x l)
  by_cases e : x ∈ range k
  swap
  · exact ⟨(Plane.exists_plane hw).some, fun i h => False.elim (e ⟨i,h⟩)⟩
  obtain ⟨i,rfl⟩ := e
  suffices ∃ s, lined (k i) s (f i) from this.imp fun _ h j ej => by
    rw [k.injective ej]; exact h
  rcases hf i with u|⟨E,F,h,z⟩
  · exact ⟨(Plane.exists_plane hw).some,.inl u⟩
  obtain ⟨s,l⟩ := Plane.of_split hw h.unary
  exact ⟨s,.inr ⟨_,_,h,z,l⟩⟩

lemma extend (w : 0 < D.volume)
    (k : ι ↪ ℝ) {f : ι → End (R.V D)}
    (hf : ∀ i, Box.Fired R.VDiagram (k i) (f i)) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Board D κ) (j : ι ↪ κ),
      ∀ i, ∃ t ∈ Icc (0:ℝ) 1, Pixel b (f i) (led (j i) t) := by
  let s := D.live ∪ range k
  have hs : s.Finite := D.finite_live.union (finite_range _)
  choose p e using fill w hf
  let := hs.fintype
  let b : Board D s :=
    ⟨Function.Embedding.subtype _, fun _ m => ⟨⟨_,.inl m⟩,rfl⟩, fun _ => p _⟩
  exact ⟨s,hs.fintype,b,k.codRestrict _ (fun i => .inr ⟨i,rfl⟩),
    fun i => lined_pixel _ (e _ i rfl)⟩

end Axis

end
end BSD.P5.Cube

end OAI.NumberTheory.BirchSwinnertonDyer
