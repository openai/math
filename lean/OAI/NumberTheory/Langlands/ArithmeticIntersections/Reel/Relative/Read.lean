module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Light
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.WeakCharge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Offer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Clip
import OAI.NumberTheory.Langlands.BLine.HarmMax
import OAI.NumberTheory.Langlands.BLine.PSH
import OAI.Combinatorics.Langlands.GapSup

/-!
# Reading crop data

Assume width-H snapshots on terminal readouts: for positive H,
classical LC of that clip per perturbation on the readout,
and return of the clip as perturbation vanishes. No crop
hypothesis at H=0 vertices.

Realize these data as exposures, using the unperturbed harmonic
height minus 1/(n+1) as working width. This gives an interior test
while not needing *more* width near terminals; it forces collapse
near height-zero vertices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open Combinatorics.Langlands

open BLine Set Filter Topology MeasureTheory Theater

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
  {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}


structure Height (s : Stage K S) (f : ℕ → K → ℝ) : Prop where
  harm (n) : HarmOn (s.T n).U (f n)
  center (n) : f n s.x = s.H none
  bd (n) (v : s.Vertex) : Tendsto (f n) v.val.cn (𝓝 (s.H (some v)))

def spot (P R : ℕ × K → S A) (w : ℝ) (i : ℕ × K) :=
  topPart w (R i) (P i ⊓ R i)


/-- A pattern on height clips. -/
structure Pattern (R : ℕ × K → S A) (W : ℝ → ℕ × K → S A) : Prop where
  zero : W 0 = R
  clip (i) {w t : ℝ} : w ≤ t → W w i = W t i ⊔ shift (R i) (-w)

/-- Exposure pattern with pricing for harmonic height clips. -/
structure Mounted (s : Stage K S) (R : ℕ × K → S A)
    (W : ℝ → ℕ × K → S A) (m : ℕ × K → ℝ) : Prop extends Pattern R W where
  charge (n) {j : K → ℝ} : HarmOn (s.T n).U j →
    (s.T n).Money (fun z => W (j z) (n, z)) (fun z => m (n, z))

/-- Physical-side terminal conditions. -/
structure Read (s : Stage K S) (r a : s.Site → S A) (W : ℝ → ℕ × K → S A) : Prop where
  center : Close atTop (fun _ => topPart (s.H none) (r none) (a none))
    (fun n => W (s.H none) (n, s.x))
  vertices (v) : 0 < s.H (some v) → Close (s.readout v)
    (W (s.H (some v)))
    (fun _ => topPart (s.H (some v)) (r (some v)) (a (some v)))
  lc (v) : 0 < s.H (some v) → ∀ᶠ i in s.readout v, i.2 ∈ LC (W (s.H (some v))) i.1

variable {s : Stage K S} {f : ℕ → K → ℝ}

/-- Slightly reduced width for reading at perturbed families. -/
def width (f : ℕ → K → ℝ) (n : ℕ) (z : K) := f n z - 1 / (n + 1 : ℝ)

namespace Height

omit [IsAlgClosed K] in
lemma reduced (w : Height s f) (n) : HarmOn (s.T n).U (width f n) :=
  (w.harm n).sub (harmOn_const _)

omit [IsAlgClosed K] in
lemma central (w : Height s f) (n) : width f n s.x ≤ s.H none := by
  rw [width, w.center]
  exact sub_le_self _ (by positivity)

omit [IsAlgClosed K] in
lemma near (w : Height s f) (v : s.Vertex) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in s.readout v, width f i.1 i.2 ∈ Icc (s.H (some v) - ε) (s.H (some v)) := by
  apply s.eventually_readout.mpr
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn
  have h := w.bd n v
  have z : 0 < 1 / (n + 1 : ℝ) := by positivity
  exact ((h.sub_const (1 / (n + 1 : ℝ))).eventually
    (Icc_mem_nhds (by linarith) (by linarith))).mono fun _ h _ => h

end Height


def capture (f : ℕ → K → ℝ) (W : ℝ → ℕ × K → S A) (i : ℕ × K) :=
  W (width f i.1 i.2) i

variable {R : ℕ × K → S A} {W : ℝ → ℕ × K → S A}

section
omit [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

variable (p : Pattern R W)
include p

lemma Pattern.of_le {i : ℕ × K} {t} (h : width f i.1 i.2 ≤ t) :
    capture f W i = W t i ⊔ shift (R i) (-width f i.1 i.2) := p.clip i h

end

omit [IsAlgClosed K] in
lemma Height.close (p : Pattern R W) (w : Height s f) (v : s.Vertex) :
    Close (s.readout v) (capture f W) (W (s.H (some v))) := by
  intro ε hε
  filter_upwards [w.near v hε] with i hi
  rw [p.of_le hi.2]
  nth_rw 2 [p.clip i (le_refl (s.H (some v)))]
  refine (gap_sup₂ ..).trans ?_
  rw [gap_self, zero_add, zero_add, gap_shift_right, shift_shift,
    gap_shift_self, S.mass, one_mul]
  exact max_le (by linarith [hi.1]) hε.le

namespace Read

variable (g : s.Good) (w : Height s f) (l : Light s R)
  {r a : s.Site → S A}
include g w l

lemma reaches (p : Pattern R W) (x : Read s r a W) : s.Reaches (LC (capture f W)) := by
  intro v
  have spot_lc : ∀ᶠ i in s.readout v, i.2 ∈ LC (W (s.H (some v))) i.1 := by
    rcases (g.height (some v)).eq_or_lt with z|h
    · rw [← z, p.zero]
      exact (g.on v).mono fun _ => l.lc _ _
    · exact x.lc v h
  filter_upwards [g.on v, w.near v zero_lt_one, spot_lc]
  rintro ⟨n, z⟩ hz hi k
  have lc := l.lc n z hz
  simp only [LC, mem_ofPred] at lc k ⊢
  filter_upwards [lc, k, (w.reduced n _ hz).constant_pt] with y ry sy wy
  have wz : width f (n, z).1 (n, z).2 ≤ s.H (some v) := hi.2
  have w' : width f (n, y).1 (n, y).2 ≤ s.H (some v) := wy.trans_le wz
  rw [p.of_le w', p.of_le wz, ry, sy]
  simp only [wy]


theorem expose {m} (p : Mounted s R W m) (x : Read s r a W) :
    Exposure s r a R (capture f W) m := by
  have fee n := p.charge n (w.reduced n)
  refine ⟨?_, fee, x.reaches g w l p.toPattern, ?_, ?_, ?_⟩
  · intro n
    refine (fee n).tender.lit (fun y hy => ?_)
    obtain ⟨c, h⟩ := (l.lit n).bounds y hy
    obtain ⟨d, k⟩ := ((l.lit n).slide (w.reduced n).neg.regOn).bounds y hy
    refine ⟨max c d, ?_⟩
    filter_upwards [h, k] with z hz kz
    have lo := (kz.weaken (le_max_right c d))
    refine ⟨lo.1.trans (le_of_le_of_eq le_sup_right (p.clip _ le_rfl).symm), ?_⟩
    have hi := (hz.weaken (le_max_left c d)).2
    rcases le_total (width f n z) 0 with j|j
    · rw [p.clip _ j, p.zero]
      exact sup_le hi lo.2
    · refine le_trans ?_ hi
      conv_rhs => rw [← p.zero, p.clip _ j]
      exact le_sup_left
  · refine x.center.mono (fun n => gap_anti_right ?_ _)
    dsimp
    rw [p.of_le (i := (n, s.x)) (w.central n)]
    exact le_sup_left
  · intro v h
    have t := (Height.close p.toPattern w v).add (x.vertices v h)
    rw [zero_add] at t
    exact t.mono (fun _ => gap_triangle ..)
  · intro v hv
    have t := Height.close p.toPattern w v
    rwa [hv, p.zero] at t

end Read

theorem mounted (g : s.Good) (l : Light s R) {P : ℕ × K → S A}
    (pos : ∀ n, Jensen.WeakOn S (s.T n).U ((s.T n).gens (s.T n).U) .pos (fun z => P (n, z))) :
    Mounted s R (spot P R) (fun i => gap (P i) (R i)) where
  zero := funext fun _ => by simp [spot, topPart]
  clip _ _ _ h := by
    unfold spot topPart
    rw [sup_assoc, sup_of_le_right (shift_mono_right _ (neg_le_neg h))]
  charge n j harm :=
    (charge_of_weak (g.valid n) (pos n) (((l.mark n).signed .neg).weak)
      (((l.mark n).signed .pos).weak.shift harm.neg) (fun _ _ => ⟨rfl, rfl⟩)).money

theorem Exposure.bill_wpsh (g : s.Good) {r a R u m}
    (x : Exposure (A := A) s r a R u m) (n) :
    WPSHOn (s.T n).U (fun z => m (n, z)) := by
  have crop : (s.T n).Take ∅ (fun z => u (n, z)) (fun z => m (n, z)) :=
    ⟨by simp, x.charge n⟩
  simpa only [one_mul] using (g.film n (r := 0) (x := s.x) (μ := Measure.dirac 0)
    (x.lit n) crop (e := 0) (shift_zero _).ge (c := 1) measureReal_le_one).bill

/-- Billing criterion by the vertex extensions if open contains the vertices. -/
theorem Exposure.billing [CompleteSpace K] (g : s.Good) {d b c : ℝ} {r a R u m}
    (on : ∀ n (v : s.Vertex), v.val ∈ (s.T n).U)
    (x : Exposure (A := A) s r a R u m) (hd : 0 ≤ d)
    (pay : High atTop (fun n => -(d * m (n, s.x))) (-((b-c)*s.H none)))
    (bd : ∀ v : s.Vertex, High atTop
      (fun n => extend (fun z => d * m (n, z)) v)
      ((b+c) * s.H (some v))) :
    Billing s d b c m where
  pay := pay
  bill v := by
    intro ε hε
    apply s.eventually_readout.mpr
    filter_upwards [bd v _ (half_pos hε)] with n hn
    have bill := x.bill_wpsh g n
    exact (((bill.const_mul hd) _ (on n v)).boundedAt.eventually_lt
      (lt_of_le_of_lt hn (add_lt_add_right (half_lt_self hε) _))).mono fun _ h _ => h.le

/-- Bill upper bound at a vertex on a static unperturbed readout, from pointwise return
of perturbed bills. The reader direction must be inside the old box. -/
theorem High.by_pointwise (v : s.Vertex)
    (inside : ∀ᶠ i in s.readout v, pt i.2 ∈ s.b.set)
    {h : K → ℝ} (hg : HarmOn s.b.set h)
    {pert : ℕ → K → ℝ}
    (p : ∀ n, WPSHOn s.b.set (pert n))
    (bd : ∀ y ∈ s.b.bd, High atTop (fun n => extend (pert n) y) (extend h y))
    {bill : K → ℝ} (ret : ∀ᶠ i in s.readout v,
      Tendsto (fun n => pert n i.2) atTop (𝓝 (bill i.2))) :
    High (s.readout v) (fun i => bill i.2) (extend h v) := by
  intro ε hε
  let f z := h z + ε/2
  have fh : HarmOn s.b.set f := hg.add (harmOn_const _)
  have ev := (eventually_all_finset _).mpr (fun _ hy => bd _ hy _ (half_pos hε))
  have tx : Tendsto (fun i => h i.2) (s.readout v) (𝓝 (extend h v)) := by
    intro w hw
    exact s.eventually_readout.mpr (.of_forall fun n =>
      mem_of_superset ((hg _ (s.b.bd_subset v.property)).tendsto hw) (fun _ k _ => k))
  filter_upwards [inside, ret, tx.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))]
    with i hi ti wi
  refine le_of_tendsto ti (ev.mono fun n k => ?_)
  show pert n i.2 ≤ _
  have step : ∀ y ∈ s.b.bd, extend (pert n) y ≤ extend f y := by
    intro y hy
    unfold f
    rw [(hg _ (s.b.bd_subset hy)).extend_add (harmAt_const _), extend_const]
    exact k y hy
  have cmp := (p n).box_le fh step _ hi
  rw [(p n _ hi).extend_pt, (fh _ hi).extend_pt] at cmp
  change h i.2 ≤ _ at wi
  unfold f at cmp
  linarith only [cmp, wi]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
