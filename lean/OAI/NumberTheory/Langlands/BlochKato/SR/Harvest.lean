module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum

/-!
# Local thermal pitch packets

Common vocabulary for small slots and endpoint/tightness experiments.
Packets are open ribbons in small phase space on one color.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open MeasureTheory.Langlands

open Filter
open scoped Topology

open _root_.MeasureTheory
open scoped ENNReal

open Set TimeGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

structure Ribbon where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  hue : R.G

def Spectrum.inkMass (g : R.G) : ℝ :=
  (haarProb R.G).real {x | R.paint x = R.paint g}

lemma Spectrum.inkMass_pos (g : R.G) : 0 < R.inkMass g :=
  ENNReal.toReal_pos ((R.color g).measure_pos (haarProb R.G) ⟨g,rfl⟩).ne' (measure_ne_top _ _)

namespace Ribbon

variable {R} (r : Ribbon R)

def band : Set R.Time :=
  {x | x.toAdd ∈ Ioo r.lo r.hi} ×ˢ {y | R.paint y = R.paint r.hue}

def width : ℝ := r.hi - r.lo

lemma width_pos : 0 < r.width := sub_pos.mpr r.lt

def area : ℝ := r.width * R.inkMass r.hue

lemma area_pos : 0 < r.area := mul_pos r.width_pos (R.inkMass_pos _)

lemma isOpen_band : IsOpen r.band :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : Multiplicative ℝ => x.toAdd))).prod
    (R.color _)

lemma meas : MeasurableSet r.band := r.isOpen_band.measurableSet

lemma measure_band : kappa R.G r.band = ENNReal.ofReal r.area := by
  rw [band,kappa,Measure.prod_prod]
  rw [show volume {x : Multiplicative ℝ | x.toAdd ∈ Ioo r.lo r.hi} = _ from preserving_toAdd.measure_preimage measurableSet_Ioo.nullMeasurableSet]
  rw [area, ENNReal.ofReal_mul r.width_pos.le]
  simp [width,Spectrum.inkMass,Measure.real]

lemma real_band : (kappa R.G).real r.band = r.area := by
  rw [Measure.real,measure_band, ENNReal.toReal_ofReal r.area_pos.le]

def mirror : Ribbon R := ⟨-r.hi,-r.lo,neg_lt_neg r.lt,r.hue⁻¹⟩

lemma mem_mirror (z : R.Time) : z⁻¹ ∈ r.mirror.band ↔ z ∈ r.band := by
  simp [band, mirror,and_comm]

lemma width_mirror : r.mirror.width = r.width := by simp [mirror,width]; ring

end Ribbon

variable {R}

/-- Buffer between plateau and coat. -/
def Ribbon.Nests (s r : Ribbon R) : Prop :=
  r.lo < s.lo ∧ s.hi < r.hi ∧ s.hue = r.hue

lemma Ribbon.Nests.sub {s r : Ribbon R} (h : s.Nests r) : s.band ⊆ r.band :=
  fun _ hz => ⟨⟨h.1.trans hz.1.1,hz.1.2.trans h.2.1⟩,hz.2.trans (congrArg R.paint h.2.2)⟩

def air {G : Type} (v : Bool) (z : TimeGroup G) : ℝ :=
  if v then Age.u z else 1

lemma air_pos {G : Type} (v : Bool) (z : TimeGroup G) : 0 < air v z :=
  by cases v; exact zero_lt_one; exact Age.u_pos _

lemma air_mul {G : Type} [Group G] (v : Bool) (z w : TimeGroup G) :
    air v (z*w) = air v z * air v w := by cases v <;> simp [air]

/-- A slot packet: continuous nonnegative pure-color test with a plateau. -/
structure Pod (R : Spectrum ι) (v : Bool) (t : ℝ) where
  coat : Ribbon R
  core : Ribbon R
  nest : core.Nests coat
  thin : coat.width ≤ 1/50
  f : Age R.G
  tile : R.Tile f
  color : R.PureColor f
  supp (z) : f z ≠ 0 → z ∈ coat.band
  cover (z) : air v z * f z ≤ t
  plateau (z) : z ∈ core.band → air v z * f z = t

/-- Every nested pair supports a slot packet. -/
def Spectrum.PodRich (R : Spectrum ι) : Prop :=
  ∀ (v : Bool) (t : ℝ), 0 < t → ∀ (r s : Ribbon R), r.width ≤ 1/50 → s.Nests r →
    ∃ p : Pod R v t, p.coat = r ∧ p.core = s

variable {v : Bool} {t : ℝ}

lemma Pod.narrow (p : Pod R v t) : R.Narrow p.f := by
  refine ⟨p.coat.lo,p.coat.hue,fun z h => ?_⟩
  obtain ⟨⟨l,u⟩,c⟩ := p.supp z h
  have := p.thin
  unfold Ribbon.width at this
  exact ⟨abs_le.mpr (by constructor <;> linarith), c⟩

lemma Ribbon.bound (r : Ribbon R) {g : R.Time → ℝ} (i : Integrable g (kappa R.G))
    (s : ∀ z, g z ≠ 0 → z ∈ r.band) {C} (h : ∀ z ∈ r.band, g z ≤ C) :
    ∫ z, g z ∂kappa R.G ≤ r.area * C := by
  let f := fun _ : R.Time => C
  have : IsFiniteMeasure ((kappa R.G).restrict r.band) :=
    ⟨by simp [r.measure_band]⟩
  have k := integral_mono i (show Integrable (r.band.indicator f) (kappa R.G) from
    (integrable_indicator_iff r.meas).mpr (integrable_const _)) (by
      intro z
      by_cases hz : z ∈ r.band
      · rw [indicator_of_mem hz]; exact h z hz
      · rw [indicator_of_notMem hz,not_ne_iff.mp (mt (s z) hz)])
  rwa [integral_indicator r.meas, setIntegral_const, r.real_band] at k

lemma Pod.load (p : Pod R v t) :
    (if v then Age.V p.f else Age.H p.f) ≤ p.coat.area * t := by
  cases v
  · exact p.coat.bound p.f.integrable p.supp (fun z _ => by simpa [air] using p.cover z)
  · exact p.coat.bound p.f.integrable_u
      (fun _ h => p.supp _ (right_ne_zero_of_mul h)) (fun z _ => p.cover z)

lemma Pod.HV (p : Pod R v t) {b : Ribbon R} (h : p.coat.band ⊆ b.band) (ht : 0 < t) :
    Age.H p.f + Age.V p.f ≤ p.coat.area *
      ((1 + Real.exp b.hi + Real.exp (-b.lo))*t) := by
  rw [Age.H_def,Age.V_def,← integral_add p.f.integrable p.f.integrable_u]
  refine p.coat.bound (p.f.integrable.add p.f.integrable_u) (fun z hz => p.supp z ?_) ?_
  · exact fun e => hz (by simp [e])
  intro z hz
  simp only [Pi.add_apply]
  obtain ⟨⟨l,u⟩,-⟩ := h hz
  have k := p.cover z
  cases v
  · simp [air] at k
    unfold Age.u
    linarith [mul_le_mul_of_nonneg_left k (Real.exp_pos z.1.toAdd).le,
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr u.le) ht.le, mul_pos (Real.exp_pos (-b.lo)) ht]
  · have l' := Real.exp_le_exp.mpr (neg_le_neg l.le)
    rw [Real.exp_neg] at l'
    have e := mul_le_mul_of_nonneg_left k (inv_pos.mpr (Age.u_pos z)).le
    change _ * (Age.u z * _) ≤ _ at e
    rw [← mul_assoc, inv_mul_cancel₀ (Age.u_pos z).ne',one_mul] at e
    have q := e.trans (mul_le_mul_of_nonneg_right l' ht.le)
    change Age.u z * p.f z ≤ t at k
    linarith [mul_pos (Real.exp_pos b.hi) ht]

lemma Spectrum.PodRich.around (h : R.PodRich) (z : R.Time)
    (v : Bool) (ht : 0 < t) :
    ∃ p : Pod R v t, z ∈ p.core.band := by
  let r : Ribbon R := ⟨z.1.toAdd-1/100,z.1.toAdd+1/100,by linarith,z.2⟩
  let s : Ribbon R := ⟨z.1.toAdd-1/200,z.1.toAdd+1/200,by linarith,z.2⟩
  obtain ⟨p,-,e⟩ := h v t ht r s (by unfold Ribbon.width; dsimp [r]; linarith)
    ⟨by dsimp [r,s]; linarith,by dsimp [r,s]; linarith,rfl⟩
  refine ⟨p,?_⟩
  rw [e]
  refine ⟨⟨?_,?_⟩,rfl⟩ <;> dsimp [s] <;> linarith

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Packing thermal ribbons

Harvest packet families out of pitch bands, with plateaux area arbitrarily
close to full and sum of squared packet loads arbitrarily small.
-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory
open scoped ENNReal

open Set TimeGroup

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

structure Harvest (R : Spectrum ι) (v : Bool) (t : ℝ) where
  belt : Ribbon R
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  pod : I → Pod R v t
  pos : 0 < t
  side : if v then belt.hi ≤ 0 else 0 ≤ belt.lo
  sub (i) : (pod i).coat.band ⊆ belt.band
  apart : Pairwise (Function.onFun Disjoint (fun i => (pod i).coat.band))

attribute [instance] Harvest.finite Harvest.dec

variable {v : Bool} {t : ℝ}

def Harvest.area (h : Harvest R v t) := ∑ i, (h.pod i).coat.area

def Harvest.yield (h : Harvest R v t) := ∑ i, (h.pod i).core.area

def Harvest.grit (h : Harvest R v t) :=
  ∑ i, (Age.H (h.pod i).f + Age.V (h.pod i).f)^2

lemma Harvest.hit (h : Harvest R v t) (i : h.I) {z} (hz : z ∈ (h.pod i).core.band) :
    min 1 (Age.u z) * (h.pod i).f z = t := by
  have b := h.sub i ((h.pod i).nest.sub hz)
  obtain ⟨⟨l,u⟩,-⟩ := b
  rw [show min 1 (Age.u z) = air v z from ?_]
  · exact (h.pod i).plateau z hz
  have b := h.side
  cases v
  · exact min_eq_left (Real.one_le_exp_iff.mpr (le_trans (by simpa using b) l.le))
  · exact min_eq_right (Real.exp_le_one_iff.mpr (u.le.trans (by simpa using b)))

lemma Ribbon.belt (R : Spectrum ι) (v : Bool) (cut : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ r : Ribbon R, r.area = L ∧ (if v then r.hi ≤ -cut else cut ≤ r.lo) := by
  let w := L / R.inkMass 1
  have p : 0 < w := div_pos hL (R.inkMass_pos 1)
  let x := if v then -cut-w else cut
  refine ⟨⟨x,x+w,by linarith,1⟩,?_,?_⟩
  · simp [Ribbon.area,Ribbon.width,w,(R.inkMass_pos 1).ne']
  · cases v <;> simp [x]

private lemma shrink (s : Ribbon R) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    ∃ r, Ribbon.Nests r s ∧ r.area = c * s.area := by
  let d := (1-c)*s.width/2
  have p := s.width_pos
  have : 0 < d := by
    have := sub_pos.mpr hc'
    unfold d; positivity
  have l : s.lo+d < s.hi-d := by
    have := mul_pos hc p
    unfold d; unfold Ribbon.width at *; linarith
  refine ⟨⟨_,_,l,s.hue⟩,⟨lt_add_of_pos_right _ this,sub_lt_self _ this,rfl⟩,?_⟩
  dsimp [Ribbon.area,Ribbon.width,d]
  ring

private lemma slice (b : Ribbon R) {n : ℕ} (hn : 0 < (n:ℝ)) :
    ∃ r : Fin n → Ribbon R,
      (∀ i, (r i).width = b.width/n ∧ (r i).area = b.area/n ∧ (r i).band ⊆ b.band) ∧
      Pairwise (Function.onFun Disjoint (fun i => (r i).band)) := by
  let w := b.width/n
  have p : 0 < w := div_pos b.width_pos hn
  let x (i : ℕ) := b.lo+i*w
  have m : StrictMono x := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_right (by exact_mod_cast h) p) _
  have X : x n = b.hi := by
    unfold x w Ribbon.width
    rw [mul_div_cancel₀ _ hn.ne']; ring
  let r (i : Fin n) : Ribbon R := ⟨x i,x (i+1),m i.val.lt_succ_self,b.hue⟩
  refine ⟨r,fun i => ?_,?_⟩
  · have h : (r i).width = w := by simp [Ribbon.width,r,x]; ring
    refine ⟨h,by rw [Ribbon.area,h]; exact div_mul_eq_mul_div ..,fun _ hz => ?_⟩
    refine ⟨⟨lt_of_le_of_lt ?_ hz.1.1, hz.1.2.trans_le
      ((m.monotone i.isLt).trans X.le)⟩,hz.2⟩
    have h0 : b.lo = x 0 := by simp [x]
    exact h0.trans_le (m.monotone (Nat.zero_le _))
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro _ hi hj
    rcases lt_or_gt_of_ne ne with ij|ij
    · exact hi.1.2.not_ge ((m.monotone ij).trans hj.1.1.le)
    · exact hj.1.2.not_ge ((m.monotone ij).trans hi.1.1.le)

lemma Spectrum.PodRich.harvest (rich : R.PodRich) (v : Bool) (ht : 0 < t)
    (cut : ℝ) (hcut : 0 ≤ cut)
    {L c δ : ℝ} (hL : 0 < L) (hc : 0 < c) (hc' : c < 1) (hδ : 0 < δ) :
    ∃ h : Harvest R v t, h.area = L ∧ h.yield = c*L ∧ h.grit ≤ δ ∧
      (if v then h.belt.hi ≤ -cut else cut ≤ h.belt.lo) := by
  obtain ⟨b,area,side⟩ := Ribbon.belt R v cut hL
  let K := (1 + Real.exp b.hi + Real.exp (-b.lo))*t
  obtain ⟨n,hn⟩ := exists_nat_gt (max (b.width*50) ((L*K)^2/δ))
  obtain ⟨hn,hn'⟩ := max_lt_iff.mp hn
  have pn : 0 < (n:ℝ) := by linarith [b.width_pos]
  obtain ⟨r,hr,a⟩ := slice b pn
  have pack (i : Fin n) : ∃ p : Pod R v t, p.coat = r i ∧ p.core.area = c*(r i).area := by
    obtain ⟨s,ns,eq⟩ := shrink (r i) hc hc'
    obtain ⟨p,c,u⟩ := rich v t ht (r i) s
      (by rw [(hr i).1, div_le_iff₀ pn]; linarith) ns
    exact ⟨p,c,u ▸ eq⟩
  choose p coat core using pack
  let h : Harvest R v t :=
    { belt := b, I := Fin n, pod := p, pos := ht,
      side := by split <;> rename_i e <;> simp [e] at side <;> linarith
      sub := fun i => by rw [coat]; exact (hr i).2.2
      apart := fun {i j} ne => by change Disjoint _ _; simp only [coat]; exact a ne }
  have vr (i) := (hr i).2.1
  refine ⟨h,?_,?_,?_,side⟩
  · simp [Harvest.area,h,coat,vr,area]
    field_simp
  · simp [Harvest.yield,h,core,vr,area]
    field_simp
  · have k (i) :=
      (p i).HV (h.sub i) ht
    apply le_trans (Finset.sum_le_sum (g := fun _ => (L/n*K)^2) ?_) ?_
    · intro i _
      refine pow_le_pow_left₀ (add_nonneg (Age.H_nonneg (p i).tile.nonneg)
        (Age.V_nonneg (p i).tile.nonneg)) ?_ _
      simpa only [coat,vr,area] using k i
    · simp [h]
      field_simp
      linarith [(div_lt_iff₀ hδ).mp hn']

end OAI.NumberTheory.Langlands.BlochKato.SR
