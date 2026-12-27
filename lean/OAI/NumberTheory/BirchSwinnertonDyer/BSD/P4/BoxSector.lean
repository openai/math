module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sector boxes

Boxes of intervals on times relative to one distinguished vertex.
Approximation by boxes at a different center.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
variable {ι : Type*} {I J : Finset ι} {s t : Set (ι → ℝ)} {a b c : ι}

structure BoxSector (I : Finset ι) (c : ι) (s : Set (ι → ℝ)) : Prop where
  mem : c ∈ I
  shape : ∃ w : ι → Set ℝ, (∀ i, (w i).OrdConnected) ∧ s = {t | ∀ i ∈ I, t i - t c ∈ w i}

/-- Every interval as two upper conditions. -/
theorem exists_walls {w : Set ℝ} (h : w.OrdConnected) :
    ∃ U V, RectSector.Wall U ∧ RectSector.Wall V ∧
      ∀ x, x ∈ w ↔ x ∈ U ∧ -x ∈ V := by
  rcases w.eq_empty_or_nonempty with e|e
  · refine ⟨_,_,.Iio 0, .Iio 0, ?_⟩
    simp [e]; intros; linarith

  have H (u : Set ℝ) (ne : u.Nonempty) :
      ∃ U, RectSector.Wall U ∧ ∀ x, x ∈ U ↔ ∃ y ∈ u, x ≤ y := by
    by_cases b : BddAbove u
    · by_cases m : sSup u ∈ u
      · exact ⟨_, .Iic _, fun x => ⟨fun l => ⟨_,m,l⟩,fun ⟨_,hy,l⟩ => l.trans (le_csSup b hy)⟩⟩
      · refine ⟨_, .Iio (sSup u), fun x => ⟨fun l => ?_,fun ⟨y,hy,l⟩ => ?_⟩⟩
        · obtain ⟨_,hy,l⟩ := exists_lt_of_lt_csSup ne l
          exact ⟨_,hy,l.le⟩
        · exact l.trans_lt ((le_csSup b hy).lt_of_ne (by rintro rfl; contradiction))
    · refine ⟨_, .univ, fun x => iff_of_true trivial ?_⟩
      obtain ⟨_,hy,l⟩ := not_bddAbove_iff.mp b x
      exact ⟨_,hy,l.le⟩
  obtain ⟨_,hU,p⟩ := H _ e
  obtain ⟨_,hV,q⟩ := H _ (e.image Neg.neg)
  refine ⟨_,_,hU,hV, fun x => ?_⟩
  rw [p,q]
  exact ⟨fun hx => ⟨⟨_,hx,le_rfl⟩, ⟨_,⟨_,hx,rfl⟩,le_rfl⟩⟩,
    fun ⟨⟨_,hy,l⟩, ⟨_,⟨_,hz,eq⟩,r⟩⟩ => h.out hz hy ⟨neg_le_neg_iff.mp (r.trans eq.ge),l⟩⟩

theorem RectSector.interval (ha : a ∈ I) (hb : b ∈ I) {w : Set ℝ} (h : w.OrdConnected) :
    RectSector I {t | t a - t b ∈ w} := by
  obtain ⟨_,_,u,v,p⟩ := exists_walls h
  simp_rw [p, neg_sub]
  exact (wall ha hb u).inter (wall hb ha v)

namespace BoxSector

theorem rect (h : BoxSector I c s) : RectSector I s := by
  obtain ⟨hc,w,hw,rfl⟩ := h
  simp_rw [_root_.Set.ofPred_forall]
  exact .biInter fun i hi => .interval hi hc (hw i)

theorem isSector (h : BoxSector I c s) : IsSector I s := h.rect.isSector

theorem univ (hc : c ∈ I) : BoxSector I c Set.univ :=
  ⟨hc, fun _ => Set.univ, fun _ => by infer_instance, by simp⟩

theorem inter (h : BoxSector I c s) (k : BoxSector I c t) : BoxSector I c (s ∩ t) := by
  obtain ⟨hc,w,hw,rfl⟩ := h
  obtain ⟨-,u,hu,rfl⟩ := k
  exact ⟨hc,_,fun i => (hw i).inter (hu i), by ext; simp [forall_and]⟩

theorem interval (ha : a ∈ I) (hc : c ∈ I) {w : Set ℝ} (h : w.OrdConnected) :
    BoxSector I c {t | t a - t c ∈ w} := by
  classical
  refine ⟨hc,fun i => if i = a then w else Set.univ,
    fun i => by dsimp only; split <;> infer_instance, ?_⟩
  ext; simp; exact ⟨by rintro h _ _ rfl; exact h, fun h => h _ ha rfl⟩

theorem interval_rev (hc : c ∈ I) (ha : a ∈ I) {w : Set ℝ} (h : w.OrdConnected) :
    BoxSector I c {t | t c - t a ∈ w} := by
  simpa using interval ha hc (h.preimage_anti (show Antitone (Neg.neg : ℝ → ℝ) from fun _ _ => neg_le_neg))

theorem le (ha : a ∈ I) (hc : c ∈ I) (x : ℝ) :
    BoxSector I c {t | t a - t c ≤ x} :=
  interval (w := Set.Iic x) ha hc (by infer_instance)

theorem lt (ha : a ∈ I) (hc : c ∈ I) (x : ℝ) :
    BoxSector I c {t | t a - t c < x} :=
  interval (w := Set.Iio x) ha hc (by infer_instance)

theorem ge (ha : a ∈ I) (hc : c ∈ I) (x : ℝ) :
    BoxSector I c {t | t a - t c ≥ x} :=
  interval (w := Set.Ici x) ha hc (by infer_instance)

theorem gt (ha : a ∈ I) (hc : c ∈ I) (x : ℝ) :
    BoxSector I c {t | t a - t c > x} :=
  interval (w := Set.Ioi x) ha hc (by infer_instance)

theorem Icc (ha : a ∈ I) (hc : c ∈ I) (x y : ℝ) :
    BoxSector I c {t | t a - t c ∈ Set.Icc x y} :=
  interval (w := Set.Icc x y) ha hc (by infer_instance)

theorem Ico (ha : a ∈ I) (hc : c ∈ I) (x y : ℝ) :
    BoxSector I c {t | t a - t c ∈ Set.Ico x y} :=
  interval (w := Set.Ico x y) ha hc (by infer_instance)

theorem Ioc (ha : a ∈ I) (hc : c ∈ I) (x y : ℝ) :
    BoxSector I c {t | t a - t c ∈ Set.Ioc x y} :=
  interval (w := Set.Ioc x y) ha hc (by infer_instance)

theorem Ioo (ha : a ∈ I) (hc : c ∈ I) (x y : ℝ) :
    BoxSector I c {t | t a - t c ∈ Set.Ioo x y} :=
  interval (w := Set.Ioo x y) ha hc (by infer_instance)

theorem empty (hc : c ∈ I) : BoxSector I c ∅ := by simpa using lt hc hc 0

theorem biInter {κ : Type*} (hc : c ∈ I) {s : κ → Set (ι → ℝ)} {A : Finset κ}
    (h : ∀ i ∈ A, BoxSector I c (s i)) : BoxSector I c (⋂ i ∈ A, s i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using univ hc
  | insert i A _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h i (by simp)).inter (ih fun j hj => h j (by simp [hj]))

theorem iInter {κ : Type*} [Fintype κ] (hc : c ∈ I) {s : κ → Set (ι → ℝ)}
    (h : ∀ i, BoxSector I c (s i)) : BoxSector I c (⋂ i, s i) := by
  simpa using biInter hc (A:=Finset.univ) (fun i _ => h i)

theorem mono (h : BoxSector I c s) (e : I ⊆ J) : BoxSector J c s := by
  obtain ⟨hc,w,hw,rfl⟩ := h
  simp_rw [_root_.Set.ofPred_forall]
  exact biInter (e hc) fun i hi => interval (e hi) (e hc) (hw i)

private theorem nearWall {w} (hw : RectSector.Wall w) :
    ∃ a : ℝ, ∀ x y, |x-y| < |x-a| → (x ∈ w ↔ y ∈ w) := by
  cases hw with
  | univ => exact ⟨0, fun _ _ _ => Iff.rfl⟩
  | Iic a =>
    refine ⟨a, fun x y h => ?_⟩
    rw [Set.mem_Iic, Set.mem_Iic]
    rcases le_total x a with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l), abs_lt] at h
      exact iff_of_true l (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr l), abs_lt] at h
      exact iff_of_false (by linarith) (by linarith)
  | Iio a =>
    refine ⟨a, fun x y h => ?_⟩
    rw [Set.mem_Iio, Set.mem_Iio]
    rcases le_total x a with l|l
    · rw [abs_of_nonpos (sub_nonpos.mpr l), abs_lt] at h
      exact iff_of_true (by linarith) (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr l), abs_lt] at h
      exact iff_of_false (by linarith) (by linarith)

theorem nearEnds {w : Set ℝ} (hw : w.OrdConnected) :
    ∃ p : Bool → ℝ, ∀ x y, (∀ b, |x-y| < |x-p b|) → (x ∈ w ↔ y ∈ w) := by
  obtain ⟨_,_,u,v,e⟩ := exists_walls hw
  obtain ⟨a,h⟩ := nearWall u
  obtain ⟨b,k⟩ := nearWall v
  refine ⟨fun j => if j then a else -b, fun x y g => ?_⟩
  rw [e,e]
  refine and_congr (h x y (g true)) (k (-x) (-y) ?_)
  rw [show -x - -y=-(x-y) by ring, abs_neg,
    show -x-b=-(x- -b) by ring, abs_neg]
  exact g false

/-- Approximate a box by a short disjoint union of boxes at a different
center, except near two walls per axis. -/
theorem recenter (h : BoxSector I c s) (ha : a ∈ I) {δ L : ℝ} (hd : 0 < δ) :
    ∃ u : Fin (⌈2*L/δ⌉₊+1) → Set (ι → ℝ), (∀ j, BoxSector I a (u j)) ∧
    Pairwise (Function.onFun Disjoint u) ∧
    ∃ p : ι → Bool → ℝ, ∀ t : ι → ℝ, |t c - t a| ≤ L →
      (∀ i ∈ I, i ≠ c → ∀ b, δ < |t i - t c - p i b|) →
      (t ∈ s ↔ t ∈ ⋃ j, u j) := by
  classical
  obtain ⟨hc,w,hw,rfl⟩ := h
  choose p hp using fun i => nearEnds (hw i)
  let x (j : Fin (⌈2*L/δ⌉₊+1)) : ℝ := j.val * δ - L
  let z j i (y : ℝ) := if i = c then (0:ℝ) else y - x j
  refine ⟨fun j =>
    {t | t c - t a ∈ Set.Ico (x j) (x j + δ)} ∩
    {t | ∀ i ∈ I, z j i (t i - t a) ∈ w i}, ?_,?_,p, ?_⟩
  · intro j
    refine (Ico hc ha ..).inter ⟨ha, fun i => z j i ⁻¹' w i,
      fun i => (hw i).preimage_mono ?_, rfl⟩
    intro y y' e
    dsimp [z]; split <;> linarith
  · intro j k ne
    refine Set.disjoint_left.mpr ?_
    rintro t ⟨⟨l,r⟩,_⟩ ⟨⟨l',r'⟩,_⟩
    have H (j k : Fin (⌈2*L/δ⌉₊+1)) (e : j < k) : x j + δ ≤ x k := by
      have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from e)
      dsimp [x]
      linarith [mul_le_mul_of_nonneg_right this hd.le]
    rcases ne.lt_or_gt with e|e
    · exact r.not_ge ((H _ _ e).trans l')
    · exact r'.not_ge ((H _ _ e).trans l)
  · intro t ht hg
    simp only [Set.mem_iUnion,Set.mem_inter_iff, _root_.Set.mem_ofPred]
    have iff (j) (hx : t c - t a ∈ Set.Ico (x j) (x j + δ)) (i) (hi : i ∈ I) :
        t i - t c ∈ w i ↔ z j i (t i - t a) ∈ w i := by
      dsimp [z]; split
      · rename_i h; rw [h, sub_self]
      rename_i h
      refine hp i _ _ fun b => lt_trans ?_ (hg i hi h b)
      rw [abs_lt]
      constructor <;> linarith [hx.1,hx.2]
    refine ⟨fun h => ?_, fun ⟨j,hx,e⟩ i hi => (iff j hx i hi).mpr (e i hi)⟩
    rw [abs_le] at ht
    let n := ⌊(t c - t a + L)/δ⌋₊
    have l : (n : ℝ) ≤ (t c - t a + L)/δ := Nat.floor_le (div_nonneg (by linarith) hd.le)
    have r : (t c - t a + L)/δ < (n : ℝ)+1 := Nat.lt_floor_add_one _
    let j : Fin (⌈2*L/δ⌉₊+1) :=
      ⟨n,Nat.lt_succ_of_le (Nat.cast_le (α:=ℝ) |>.mp (l.trans
        ((div_le_div_of_nonneg_right (by linarith) hd.le).trans (Nat.le_ceil _))))⟩
    rw [le_div_iff₀ hd] at l
    rw [div_lt_iff₀ hd] at r
    have hx : t c - t a ∈ Set.Ico (x j) (x j + δ) := by
      dsimp [x,j]
      constructor <;> linarith
    exact ⟨j,hx,fun i hi => (iff j hx i hi).mp (h i hi)⟩

end BoxSector
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
