module

import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Clear
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Cycler.Signal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Etch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Chime

/-!
# P-side roll: winding
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

section

variable {K : Type} {p : ℕ} [Fact p.Prime]
variable {D : Finset (Place ℚ)}
variable {L J : Type} [Fintype L] [DecidableEq L] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}

variable {q : Nat.Primes} {v : AbsGal ℚ}

private lemma Chime.on_gust (h : Chime R W D) (hq : (Wind.place q).toPlace ∉ D)
    (hv : Gusty (Wind.place q) v) : W.PAt R q v := by
  obtain ⟨g, rfl⟩ := hv; exact h q hq g

private lemma Chime.trace (h : Chime R W D) (hq : (Wind.place q).toPlace ∉ D)
    (hv : Gusty (Wind.place q) v) (γ : AbsGal ℚ) (j : ℕ) (i k : J) :
    ∑ l, R.P (γ⁻¹ * (v^j * γ)) (l,i) (l,k) = W.trace q j i k := by
  have hs : Gusty (Wind.place q) (γ⁻¹ * v * γ⁻¹⁻¹) := by
    obtain ⟨g, rfl⟩ := hv
    exact ⟨γ⁻¹ * g, by rw [mul_inv_rev]; simp only [mul_assoc]⟩
  have ht := (h.on_gust hq hs).trace j
  rw [conj_pow, inv_inv, mul_assoc] at ht
  exact Matrix.ext_iff.mpr ht i k

private lemma Chime.recur [Fintype J] (h : Chime R W D) (hr : Sound R.P D)
    (hq : (Wind.place q).toPlace ∉ D)
    (hv : Gusty (Wind.place q) v) (γ : AbsGal ℚ) (i k : L × J) :
    (((q.val : ℤ)^W.k : ℤ) : ℤ_[p]) * R.P γ i k =
      ∑ l : Fin W.n, (W.coef q l : ℤ_[p]) * R.P (v^(l.val+1) * γ) i k := by
  have ht := congrArg (· * R.P γ) (h.on_gust hq hv).recurs
  simp only [Finset.sum_mul, smul_mul_assoc, one_mul] at ht
  simp_rw [hr.mul]
  have ht' := Matrix.ext_iff.mpr ht i k
  simp only [Matrix.sum_apply, Matrix.smul_apply] at ht'
  simpa [nsmul_eq_mul,zsmul_eq_mul] using ht'

end

open Scale Filter CX Fabric Point.Transfer

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {S : Stage K} {p : ℕ} [Fact p.Prime]
    (T : Zoom S.E) {D : Finset (Place ℚ)}
variable {x y : ℕ} {E : HS I K} {e : RowSeq I (Seam K)}
    {r : HD I K} {r' : RowSeq I (Paint K)}
variable {c : Set (HD I K)} {c' : RowSeq I (Set (Paint K))}
    {q : RowSeq I Nat.Primes} {j : RowSeq I ℕ} {F : HS I K}

/-- Spin by moving scalar acts rowwise (even at cochain level). -/
def Slides (s : (Hull T I p).Spin) : Prop :=
  ∀ (z : RowSeq I ℤ) (h : Batch.QEntries z),
    Etch T Cart.empty draw_zero (s.single z h) (fun n i => z n i • Op.id _ _)

variable {T} {s : (Hull T I p).Spin}

abbrev scalar (s : (Hull T I p).Spin) (c : Set (HD I K)) (z : RowSeq I ℤ)
    (h : Batch.QEntries z) : Big T p c 0 :=
  (s.single z h).cut (Set.empty_subset _)

lemma Slides.scalar_etch (hs : Slides T s) (hc : Cart c c') (z : RowSeq I ℤ)
    (h : Batch.QEntries z) :
    Etch T hc draw_zero (scalar s c z h) (fun n i => z n i • Op.id _ _) := by
  refine InksOp.restrict (hs z h) hc _ (.of_forall fun n i => ?_)
  refine ⟨covers_subset _ (Set.empty_subset _), ?_⟩
  rw [zres, Op.restrict_id]

variable (S p) in
lemma nailed_ae (hc : Cart c c') {d : HB I} (h : mark x (HP.tagPrime q d) ∈ c) :
    ∀ᶠ n in uf.f, ∀ i, Nailed (pairCell S p n) (c' n i) x (Wind.place (q n i)) := by
  let a (n) (i) : Pin := reps d n i • Pin.base (Wind.place (q n i)).toPlace
  have hd : Draw (mark x (HP.tagPrime q d) : HD I K) (fun n i => tack K x (a n i)) :=
    ((draw d).tagPrime q).mark x
  filter_upwards [hc.mem hd h, (draw_zero.le hd).mp (hc.nonneg _ h)] with n hm hn i
  refine ⟨a n i, ?_, guard_mem _ (hm i) (hn i)⟩
  intro w hw
  by_contra hz
  exact hw (by simp [a, hz])

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
lemma offset_ae (h : Follows E F q j) :
    ∀ᶠ n in uf.f, ∀ i, Offset (reps E n i) (reps F n i)
      (j n i * logPrime (Wind.place (q n i)).p) := by
  filter_upwards [h.support] with n hn i z w hz hw
  rw [Wind.place, FinPlace.p_ratEquiv_symm]
  exact (hn i z hz w hw).trans (by norm_num)

variable (S p) in
lemma edge_ae (hc : Cart c c') (he : Draw E e) (h : seam x y E ∈ c) :
    ∀ᶠ n in uf.f, ∀ i, (pairCell S p n).Covers {seam x y (e n i)} (c' n i) :=
  (hc.mem (he.seam x y) h).mono fun _ hn i => covers_subset _ (by simpa using hn i)

variable {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    {R : Rotor K p (L × J)} {W : Wind J}

/-- At a moving prime (mark x) with seams E, F, the displacement
(block trace, j units of winding) is a prescribed Spin. -/
lemma Gird.trace (hw : Gird S R.P D) (hr : Chime R W D) (hs : Slides T s)
    (hc : Cart c c') (hq : Tick D q) {d : HB I} (h : mark x (HP.tagPrime q d) ∈ c)
    {v} (hf : Envoy D x y E r) (hg : Envoy D y x (turn F) v) (ht : Follows E F q j)
    (ef : seam x y E ∈ c) (eg : seam y x (turn F) ∈ c)
    (a b : J) (nn : 0 ≤ r+v) (cf cg hQP) :
    ∑ l, ∑ t, ((fly T R.P).moveAt y x (turn F) v cg (l,a) t).comp
        ((fly T R.P).moveAt x y E r cf t (l,b))
      = (scalar s c (fun n i => W.trace (q n i) (j n i) a b) hQP).pay nn := by
  have ef' := edge_ae S p hc (draw E) ef
  have eg' := edge_ae S p hc (draw F).turn eg
  have A l t := (edge T R.P x y hf.nonneg (draw E) (draw r) t (l,b)).cut hc cf ef'
  have B l t := (edge T R.P y x hg.nonneg (draw F).turn (draw v) (l,a) t).cut hc cg eg'
  refine (Etch.sum fun l => Etch.sum fun t => (B l t).comp (A l t)).eq_pay
    (hs.scalar_etch hc _ hQP) nn ?_
  filter_upwards [hw.envoy hf (draw E) (draw r), hw.envoy hg (draw F).turn (draw v),
    ef', eg', nailed_ae S p hc h, offset_ae ht, hq.outside]
    with n f g e e' hn ho hq i nn
  simp_rw [crop_at (e i), crop_at (e' i), zpay]
  have he := (g i).1
  change Neat (reps F n i).flip at he
  exact (hw.fort.cycler _).trace hw.sound (hw.sound.clean hw.safe (hq i) _)
    (clips_digits S p _ Bool) (hn i) hf.ne (f i).1 (by simpa using he.flip)
    (f i).2 (g i).2 (e i) (e' i) _ (ho i) nn
    (fun l => (l,a)) (fun l => (l,b)) (fun _ hv γ => hr.trace (hq i) hv γ _ a b)

omit [GalCompact K] [MeasurableSpace K] [BorelSpace K] in
lemma cue_zero {d : HT I} (h : Notch E d q (fun _ _ => 0)) : Cue E d := by
  obtain ⟨e,he,g⟩ := h
  filter_upwards [he, g] with n he g i
  simpa [g i] using he i

/-- Likewise, recurrence with Spin coefficients. -/
lemma Gird.recur (hw : Gird S R.P D) (hr : Chime R W D) (hs : Slides T s)
    (hc : Cart c c') (hq : Tick D q) {d : HB I} (h : mark x (HP.tagPrime q d) ∈ c)
    {E : Fin (W.n+1) → HS I K} (hf : ∀ l, Envoy D x y (E l) r)
    (ef : ∀ l, seam x y (E l) ∈ c)
    {u : HT I} (ht : ∀ l, Notch (E l) u q (fun _ _ => l.val))
    (a b : L × J) (cf : ∀ l, (Hull T I p).Covers {seam x y (E l)} c)
    (ha) (hb : ∀ l, Batch.QEntries (fun n i => W.coef (q n i) l)) :
    ((fly T R.P).moveAt x y (E 0) r (cf 0) a b).comp
        (scalar s c (fun n i => ((q n i).val : ℤ)^W.k) ha)
      = ∑ l : Fin W.n, ((fly T R.P).moveAt x y (E l.succ) r (cf _) a b).comp
          (scalar s c (fun n i => W.coef (q n i) l) (hb l)) := by
  have rel (l : Fin W.n) : Follows (E l.succ) (E 0) q (fun _ _ => l.val+1) :=
    ⟨u, cue_zero (ht 0), ht _⟩
  have ef' l := edge_ae S p hc (draw (E l)) (ef l)
  have A l := (edge T R.P x y (hf l).nonneg (draw (E l)) (draw r) a b).cut hc (cf l) (ef' l)
  refine ((A 0).comp (hs.scalar_etch hc _ ha)).eq
    (Etch.sum fun l : Fin W.n => (A l.succ).comp (hs.scalar_etch hc _ (hb l))) ?_
  filter_upwards [nailed_ae S p hc h, hq.outside, eventually_all.mpr ef',
    eventually_all.mpr (fun l => offset_ae (rel l)),
    eventually_all.mpr (fun l => hw.envoy (hf l) (draw (E l)) (draw r))]
    with n hn hq e ho f i
  simp_rw [crop_at (e _ i), comp_z, Op.comp_id, ← zpay, ← Op.pay_sum]
  congr 1
  exact (hw.fort.cycler _).recur hw.sound (hw.sound.clean hw.safe (hq i) _)
    (clips_digits S p _ Bool) (hn i) (hf 0).ne (f 0 i).1 (fun l : Fin W.n => (f l.succ i).1)
    (f 0 i).2 (fun l => (f l.succ i).2) (e 0 i) (fun l => e l.succ i)
    (fun l => l.val+1) (fun l => ho l i) _ _ a b
    (fun _ hv γ => hr.recur hw.sound (hq i) hv γ a b)
