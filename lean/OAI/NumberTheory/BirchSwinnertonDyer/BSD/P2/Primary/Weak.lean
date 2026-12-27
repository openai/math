module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cascade.Cascade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Call

/-!
# Weak reaching suffices

For the comparison criterion, a lower bound for integrated calls on the
emitting side (across the whole family indexed by z) suffices.
A multiplicative loss of the order
of the band length is removed by subdividing; the argument uses
the superadditivity of positive call traces. Equality of laws
then follows from the other call inequality built into transport and
strict propagation for any deficit, using monotonicity in z.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter
open scoped Classical

namespace BSD.P2.Primary

open SharedCat

variable {ι : Type}

open Real Score
open scoped Topology

variable [Fintype ι]

section

variable {I : Ink ι} {X : Type*} [CompleteLattice X] [MetricSpace X]
    [LengthLattice X] [CompleteSpace X]

omit [Fintype ι] in
lemma add_of_support {f g h : Score X} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (d : Disjoint (f.strict 0) (g.strict 0)) (le : f ≤ h) (le' : g ≤ h)
    (eq : ∀ t : ℝ, 0 ≤ t →
      size (h.strict t) = size (f.strict t) + size (g.strict t)) :
    f + g = h := by
  apply le_antisymm
  · apply add_le_iff'.mpr; intro a b
    obtain ia|ia := le_or_gt a 0
    · exact inf_le_right.trans ((le' _).trans (h.antitone (by linarith)))
    obtain ib|ib := le_or_gt b 0
    · exact inf_le_left.trans ((le _).trans (h.antitone (by linarith)))
    · exact (d (inf_le_left.trans (f.level_le_strict ia))
          (inf_le_right.trans (g.level_le_strict ib))).trans bot_le
  · suffices h ≤ f ⊔ g by
      exact this.trans (sup_le (by simpa using add_mono (le_refl f) hg)
        (by simpa using add_mono hf (le_refl g)))
    rw [le_iff_strict]
    intro t
    obtain ht|ht := lt_or_ge t 0
    · exact le_trans (by simp [ht]) (strict_mono (hf.trans le_sup_left) t)
    · refine (eq_of_le_of_size_eq (strict_mono (sup_le le le') t) ?_).ge
      rw [eq t ht, strict_sup]
      exact Layout.Good.size_sup_disjoint (d.mono (f.antitone_strict ht) (g.antitone_strict ht))

variable {g : Layout I X} {W : ℝ} {a : Blob I}

omit [CompleteSpace X] in
lemma Layout.Good.simplex_strict_zero_le (hg : g.Good W) (ha : a.OK W) :
    (g.simplex a).strict 0 ≤ g.pad a.tint a.B :=
  ((Chart.plain hg ha.usable a.tint a.paint).R_here_strict ha.nn rfl rfl rfl le_rfl).le_pad

omit [Fintype ι] in
lemma Blob.OK.replace (ha : a.OK W) {C : FreqBox} (h : C ≤ a.B) :
    Blob.OK W {a with B := C} :=
  ⟨(FreqBox.μ_mono h).trans ha.usable, ha.nn⟩

lemma Layout.Good.simplex_subdivision (hg : g.Good W) (ha : a.OK W)
    {C D : FreqBox} (hC : C ≤ a.B) (hD : D ≤ a.B)
    (hd : Disjoint C.band D.band) (hs : a.B.μ = C.μ + D.μ) :
    g.simplex {a with B := C} + g.simplex {a with B := D} = g.simplex a := by
  have hc := ha.replace hC
  have hd' := ha.replace hD
  refine add_of_support (g.simplex_nonneg _) (g.simplex_nonneg _) ?_ ?_ ?_ ?_
  · apply Disjoint.mono (hg.simplex_strict_zero_le hc) (hg.simplex_strict_zero_le hd')
    apply hg.pad_disjoint hc.usable hd'.usable hd
    dsimp only
    rw [← add_mul, ← hs]
    exact (mul_le_of_le_one_right a.B.μ_pos.le (I.frac_le_one _)).trans ha.usable
  · exact hg.simplex_mono hc ha (by rfl) hC le_rfl (fun _ _ _ _ ↦ rfl)
  · exact hg.simplex_mono hd' ha (by rfl) hD le_rfl (fun _ _ _ _ ↦ rfl)
  · intro t ht
    rw [hg.simplex_strict_size ha ht, hg.simplex_strict_size hc ht,
        hg.simplex_strict_size hd' ht, hg.pad_size _ ha.usable, hg.pad_size _ hc.usable,
        hg.pad_size _ hd'.usable, hs]
    dsimp only; ring

end

variable {u : Ultrafilter ℕ}
    {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
    [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
    {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]
    {I : ℕ → Ink ι}

variable {Z : ℝ → Type} [∀ z, CompleteLattice (Z z)] [∀ z, MetricSpace (Z z)]
  [∀ z, LengthLattice (Z z)] [∀ z, CompleteSpace (Z z)]

open Cascade

/-- Exponential discount factor on a band of length b. -/
def bandRate (b : ℝ) := (1 - exp (-b)) / b

lemma le_bandRate {b} (hb : 0 < b) : exp (-b) ≤ bandRate b := by
  rw [bandRate, le_div_iff₀ hb]
  have e : exp (-b) * exp b = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have := exp_pos (-b)
  linear_combination e + exp (-b) * add_one_le_exp b

lemma bandRate_pos {b} (hb : 0 < b) : 0 < bandRate b :=
  (exp_pos _).trans_le (le_bandRate hb)

lemma bandRate_le {b} (hb : 0 < b) : bandRate b ≤ 1 := by
  rw [bandRate, div_le_iff₀ hb]
  linear_combination add_one_le_exp (-b)

/-- Weak reaching hypothesis at a band-rate discount. The quantity
on input before weighting by discount and decay is exactly the call
on the barred test, independent of z (see `parent`). -/
def WeakReaches (T : ∀ z, Transport u X (Z z))
    (g : ∀ n, Layout (I n) (X n)ᵒᵈ) (s : ∀ n, Showcase (I n))
    (W : ℝ) :=
  ∀ (a : ∀ n, Blob (I n)) (B : FreqBox) (k : ι → ℝ), (∀ i, 0 < k i) →
    ∀ (m : ℝ), 0 < m →
      (∀ᶠ n in atTop, (s n).Test (a n) ∧ (a n).OK W ∧ (a n).B = B ∧
        (a n).k = k ∧ (I n).frac (a n).tint = m) →
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        let c := fun z => decay z * ((T z).send (fun n => ((g n).simplex (a n)).op)).op.call t
        Fade c ∧ ∀ z,
          bandRate B.len * B.μ * (m * (∫ u in t..1, simplexVol k u)) * decay z ≤
            iter (dimAxes ι) c z

namespace WeakReaches

variable (tr : Transport u X Y)
    (g : ∀ n, Layout (I n) (X n)ᵒᵈ) {s : ∀ n, Showcase (I n)} {W : ℝ}
    (a : ∀ n, Blob (I n))

def test (C : FreqBox) : ∀ n, Score (X n) :=
  fun n ↦ ((g n).simplex {a n with B := C}).op

omit [∀ n, MetricSpace (X n)] [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)] in
private lemma bnd (C : FreqBox) (n : ℕ) :
    const (-1) ≤ test g a C n ∧ test g a C n ≤ 0 := by
  constructor
  · exact (show const (-1) = ((const 1 : Score (X n)ᵒᵈ).op) from (op_const ..).symm).le.trans
      ((op_le_op ..).mpr ((g n).simplex_le_one _))
  · exact ((op_le_op ..).mpr ((g n).simplex_nonneg _)).trans (by rw [op_zero])

omit [∀ n, MetricSpace (X n)] [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)] in
private lemma uni (u : Ultrafilter ℕ) (C : FreqBox) : Uniform u (test g a C) :=
  ⟨-1,0, .of_forall (bnd g a C)⟩

private lemma op_range {L : Type} [CompleteLattice L] {f : Score L}
    (lo : const (-1) ≤ f) (hi : f ≤ 0) :
    0 ≤ f.op ∧ f.op ≤ const 1 := by
  constructor
  · exact le_trans (by simp) ((op_le_op ..).mpr hi)
  · exact ((op_le_op ..).mpr lo).trans (by simp)

private lemma send_range (C : FreqBox) :
    0 ≤ (tr.send (test g a C)).op ∧ (tr.send (test g a C)).op ≤ const 1 :=
  let ⟨l,r⟩ := tr.send_bounds (.of_forall (bnd g a C)); op_range l r

private lemma bar_range (C : FreqBox) :
    0 ≤ (tr.bar (test g a C)).op ∧ (tr.bar (test g a C)).op ≤ const 1 := by
  apply op_range
  · simpa using tr.bar_mono (.const (-1)) (uni g a u C)
      (.of_forall fun n ↦ (bnd g a C n).1)
  · simpa using tr.bar_mono (uni g a u C) .zero
      (.of_forall fun n ↦ (bnd g a C n).2)

open FreqBox

private lemma halves (B : FreqBox) :
    ∃ C D : FreqBox, C ≤ B ∧ D ≤ B ∧ Disjoint C.band D.band ∧
      B.μ = C.μ + D.μ ∧ C.len = B.len / 2 ∧ D.len = B.len / 2 := by
  obtain ⟨x,y,h,hxy,l,p⟩ := B
  refine ⟨⟨x,(x+y)/2,h, by linarith, by linarith, p⟩,
    ⟨(x+y)/2,y,h, by linarith, by linarith, p⟩, ?_⟩
  simp only [FreqBox.le_iff, band_subset, band_disjoint, FreqBox.μ, len]
  refine ⟨?_,?_,.inl le_rfl, by ring, by ring, by ring⟩ <;> constructor
  · constructor <;> linarith
  · exact le_rfl
  · constructor <;> linarith
  · exact le_rfl

variable {tr g a}

private lemma bisect (E : FreqBox)
    (hg : ∀ᶠ n in u, (g n).Good W ∧ Blob.OK W {a n with B := E})
    (C D : FreqBox) (hC : C ≤ E) (hD : D ≤ E) (hd : Disjoint C.band D.band)
    (hs : E.μ = C.μ + D.μ) {t : ℝ} (ht : 0 ≤ t) :
    (tr.send (test g a C)).op.call t + (tr.send (test g a D)).op.call t ≤
      (tr.send (test g a E)).op.call t := by
  have b (B : FreqBox) := (tr.send_bounded (uni g a u B)).l1.op
  apply (call_superadd (b C) (b D) (send_range ..).1 (send_range ..).1 ht).trans
  apply call_mono ((b C).add (b D)) (b E)
  rw [← op_add, op_le_op]
  refine le_trans ?_ (tr.send_add_le (uni g a u C) (uni g a u D))
  apply le_of_eq; apply tr.send_congr
  filter_upwards [hg] with n hn
  exact (congrArg Score.op (hn.1.simplex_subdivision hn.2 hC hD hd hs).symm).trans (op_add ..)

private lemma parent (B : FreqBox) (k : ι → ℝ) (m : ℝ)
    (hm : ∀ n, size (⊤ : X n) = W)
    (hg : ∀ᶠ n in u, (g n).Good W ∧ Blob.OK W {a n with B := B} ∧
      (a n).k = k ∧ (I n).frac (a n).tint = m)
    {t} (ht : 0 ≤ t) (ht' : t < 1) :
    (tr.bar (test g a B)).op.call t = B.μ * (m * (∫ u in t..1, simplexVol k u)) := by
  have b := uni g a u B
  rw [call_interval (tr.bar_bounded b).l1.op (bar_range ..).2, ← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  let f := (tr.bar (test g a B)).op
  have ok : ∀ᵐ r : ℝ, ContinuousAt (fun v => size (f.level v)) r :=
    (size_mono.comp_antitone f.antitone).countable_not_continuousAt.measure_zero _
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ok] with r hr
  rw [uIoc_of_le ht'.le]
  intro ir
  have same : size (f.level r) = size (f.strict r) :=
    tendsto_nhds_unique (hr.tendsto.mono_left nhdsWithin_le_nhds)
      ((continuous_size.tendsto _).comp (f.tendsto_level_right _))
  let x n := (test g a B n).op.strict r
  have sandwich : size (f.level r) =
      size (OrderDual.toDual (tr.cut (fun n => OrderDual.ofDual (x n)))) := by
    have h := (tr.tracks b).op
    apply le_antisymm (same.le.trans (size_mono (h.strict_le r)))
    apply size_mono (le_trans _ (h.le_level r))
    exact OrderHomClass.mono tr.cutHom (fun n => (test g a B n).op.strict_le_level _)
  rw [sandwich,size_toDual]
  have hl := (tr.tendsto fun _ => ⊤)
  rw [tr.cut_top] at hl
  apply tendsto_nhds_unique (hl.sub (tr.tendsto fun n => OrderDual.ofDual (x n)))
  apply tendsto_const_nhds.congr'
  filter_upwards [hg] with n hn
  change _ = size (x n)
  have e : (test g a B n).op = (g n).simplex {a n with B := B} := op_op _
  have top : size (⊤ : (X n)ᵒᵈ) = W := by rw [size_dual]; simp [hm]
  rw [show x n = _ from congrArg (fun f ↦ Score.strict f r) e,
    hn.1.simplex_strict_size hn.2.1 (ht.trans ir.1.le),
    hn.1.pad_size _ hn.2.1.usable, top, div_self hn.1.pos.ne', mul_one]
  dsimp only
  rw [hn.2.2.1, hn.2.2.2]

private lemma sharpen (D : ℕ) (B : FreqBox) (K : ℝ)
    (c : FreqBox → ℝ → ℝ)
    (base : ∀ E ≤ B, Fade (c E) ∧ ∀ z,
      bandRate E.len * E.μ * K * decay z ≤ iter D (c E) z)
    (super : ∀ E ≤ B, ∀ C A, C ≤ E → A ≤ E → Disjoint C.band A.band →
      E.μ = C.μ + A.μ → ∀ z, c C z + c A z ≤ c E z)
    (upper : ∀ z, c B z ≤ B.μ * K * decay z) :
    c B = fun z => B.μ * K * decay z := by
  have sub (z) (n : ℕ) (E) (hE : E ≤ B) :
      bandRate (E.len/2^n) * E.μ * K * decay z ≤ iter D (c E) z := by
    induction n generalizing E with
    | zero => simpa using (base E hE).2 z
    | succ n ih =>
      obtain ⟨C,A,hC,hA,hd,hs,ec,ea⟩ := halves E
      have fC := (base _ (hC.trans hE)).1
      have fA := (base _ (hA.trans hE)).1
      apply le_trans _ (iter_le D (fC.add fA) (base E hE).1
        (super _ hE _ _ hC hA hd hs) z)
      rw [iter_add D fC fA]
      refine le_trans ?_ (add_le_add (ih _ (hC.trans hE)) (ih _ (hA.trans hE)))
      rw [hs, mul_add, add_mul,add_mul, ec,ea,div_div,pow_succ']
  have fb := (base B le_rfl).1
  have nn : 0 ≤ B.μ * K :=
    nonneg_of_mul_nonneg_left ((fb.nn _).trans (upper 0)) (decay_pos _)
  apply of_iter_eq_decay (n := D) fb nn
  have mono := iter_le D fb (fade_decay.mul nn) upper
  rw [iter_mul,iter_decay] at mono
  refine le_antisymm mono fun z => ?_
  have pos (n : ℕ) : 0 < B.len/2^n := div_pos B.len_pos (by positivity)
  have lim : Tendsto (fun n : ℕ => bandRate (B.len/2^n)) atTop (𝓝 1) := by
    have d := (tendsto_const_nhds (x := B.len) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).neg.rexp
    rw [neg_zero,exp_zero] at d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le d tendsto_const_nhds
      (fun n => le_bandRate (pos n)) (fun n => bandRate_le (pos n))
  simpa using le_of_tendsto (((lim.mul_const B.μ).mul_const K).mul_const (decay z))
    (.of_forall fun n => sub z n B le_rfl)

private lemma recover (B : FreqBox)
    (hg : ∀ᶠ n in u, (g n).Good W ∧ Blob.OK W {a n with B := B})
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (tr.send (test g a B)).op.call t = (tr.bar (test g a B)).op.call t) :
    tr.Rec (test g a B) := by
  have q := uni g a u B
  refine ⟨q, ?_, fun hb => tr.send_mono hb q ?_⟩
  · apply law_op_eq_iff.mp
    apply law_eq_of_nonneg_call (tr.send_bounded q).l1.op (tr.bar_bounded q).l1.op
      _ (send_range ..).1 (bar_range ..).1
    · intro t ht
      rcases lt_or_ge t 1 with ht'|ht'
      · exact h t ht ht'
      rw [call_high ((send_range ..).2.trans (const_mono ht')),
        call_high ((bar_range ..).2.trans (const_mono ht'))]
    · rw [size_dual,size_dual]; simp [tr.mass]
  · filter_upwards [hg] with n hn
    intro t
    obtain ⟨z,hz⟩ := hn.1.simplex_strict_comp hn.2 (-t)
    exact ⟨_,hz.dual⟩

theorem reaches {T : ∀ z, Transport u X (Z z)} (h : WeakReaches T g s W)
    (hu : (u : Filter ℕ) ≤ atTop)
    (hm : ∀ n, size (⊤ : X n) = W)
    (hg : ∀ᶠ n in atTop, (g n).Good W)
    (z : ℝ) : Reaches (T z) g s W := by
  intro a B k hk m hp ha
  suffices (T z).Rec (test g a B) by
    apply this.congr
    apply hu
    filter_upwards [ha] with n hn
    rw [test, ← hn.2.2.1]
  have H : ∀ᶠ n in u, (g n).Good W ∧ Blob.OK W {a n with B := B} := by
    apply hu
    filter_upwards [ha, hg] with n hn hg'
    rw [← hn.2.2.1]; exact ⟨hg',hn.2.1⟩
  apply recover B H
  intro t ht ht'
  let c E x := decay x * ((T x).send (test g a E)).op.call t
  let K := m * ∫ u in t..1, simplexVol k u
  have eq (x) : ((T x).bar (test g a B)).op.call t = B.μ * K :=
    parent B k m hm ((H.and (hu ha)).mono fun _ hn =>
      ⟨hn.1.1,hn.1.2,hn.2.2.2.2⟩) ht ht'
  rw [eq]
  apply mul_left_cancel₀ (decay_pos z).ne'
  rw [mul_comm _ (B.μ * K)]
  refine congrFun (sharpen (dimAxes ι) B K c ?_ ?_ ?_) z
  · intro E hE
    apply h (fun n => {a n with B := E}) E k hk m hp _ t ht ht'
    filter_upwards [ha] with n hn
    exact ⟨⟨hn.1.tint,hn.1.labels⟩,hn.2.1.replace (hn.2.2.1.symm ▸ hE),rfl,hn.2.2.2⟩
  · intro E hE C A hC hA hd hs x
    unfold c; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (bisect E (H.mono fun _ hn => ⟨hn.1,hn.2.replace hE⟩)
        C A hC hA hd hs ht) (decay_nn x)
  · intro x
    rw [mul_comm, ← eq x]
    apply mul_le_mul_of_nonneg_left _ (decay_nn x)
    rw [call_op,call_op,(T x).mass]
    exact sub_le_sub_right (neg_le_neg ((T x).le_trace_send_inf (uni ..) _)) _

end WeakReaches
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
