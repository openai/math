module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Meter
public import OAI.NumberTheory.Langlands.BlochKato.SR.Pool.PoolLaws
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination

/-!
# Stamping tickets locally

A band of pools with limits of distances recovering a deck. Require
an edit to have bounded discrepancies against deck points. We prove
the local propagation inequalities for such edits as read through
a meter; η is read in root mean square.

Deck representatives need not be unique and there is no requirement
that their norms be bounded.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

structure Band {α : Type} (l : Filter α) (D : Deck) where
  X : α → Type
  [metric : ∀ i, MetricSpace (X i)]
  [zero : ∀ i, Zero (X i)]
  P : ∀ i, Pool (X i)
  law (i) : (P i).Law
  Here : (∀ i, X i) → D.X → Prop
  all (x) : ∃ u, Here u x
  sep {u x v y} : Here u x → Here v y →
    Tendsto (fun i => dist (u i) (v i)) l (𝓝 (dist x y))

attribute [instance] Band.metric Band.zero

namespace Band

variable {α : Type} {l : Filter α} {D : Deck}
variable (B : Band l D)

abbrev Lift := ∀ i, B.X i
abbrev Edit := ∀ i, B.P i

def mid (m n : B.Edit) : B.Edit := fun i => interp (m i) (n i) (1/2)

variable (g : α → ℝ)

def sun (x : B.Lift) : B.Edit := fun i => (B.P i).S (g i) (x i)

def Γ (m : B.Edit) (x : B.Lift) (i) := (B.P i).Γ (g i) (m i) (x i)

def η (m : B.Edit) (x : B.Lift) (i) := (B.P i).η (g i) (m i) (x i)

def defect (m n : B.Edit) (i) := (B.P i).defect (g i) (m i) (n i)

def size (m : B.Edit) (i) := dist (m i) 0 ^ 2 / g i ^ 2

def gain (m : B.Edit) (x y : B.Lift) (i) :=
  ((B.P i).J (m i) (y i) - (B.P i).J (m i) (x i)) / g i

/-- Bounded discrepancies. -/
structure Inks (m : B.Edit) : Prop where
  pos : ∀ᶠ i in l, 0 < g i
  gamma {x : D.X} {u} : B.Here u x → Guarded l (B.Γ g m u)

/-- Through a meter on this band, an edit yields a specified stamp. -/
structure Stamped (m : B.Edit) (p : BillMeter l) (s : Stamp D) : Prop where
  gamma {x : D.X} {u} : B.Here u x → p.Read (B.Γ g m u) (s.γ x)
  rms {x : D.X} {u} : B.Here u x → p.rms (B.η g m u) = s.η x

variable {B g} {x y z : D.X} {u v w : B.Lift} {m n : B.Edit} {p : BillMeter l}

theorem Here.half (hx : B.Here u x) (hy : B.Here v y) :
    Tendsto (fun i => halfDist (u i) (v i)) l (𝓝 (halfDist x y)) :=
  ((B.sep hx hy).pow 2).div_const _

theorem Inks.eta (hm : B.Inks g m) (hx : B.Here u x) :
    Guarded l (B.η g m u) := by
  apply Guarded.of_sq
  refine ((hm.gamma hx).const_mul 2).mono' ?_
  filter_upwards [hm.pos] with i hi
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mp ((B.law i).lower hi _ _)

theorem sun_inks (hg : ∀ᶠ i in l, 0 < g i) (hx : B.Here u x) :
    B.Inks g (B.sun g u) := by
  refine ⟨hg, fun {y v} hy => (Guarded.of_tendsto (hx.half hy)).mono' ?_⟩
  filter_upwards [hg] with i hi
  exact (abs_of_nonneg ((B.law i).Γ_nonneg hi _ _)).trans_le ((B.law i).upper hi _ _)

theorem Inks.mid (hm : B.Inks g m) (hn : B.Inks g n) :
    B.Inks g (B.mid m n) := by
  refine ⟨hm.pos, fun hx => (((hm.gamma hx).add (hn.gamma hx)).div_const 2).mono' ?_⟩
  filter_upwards [hm.pos] with i hi
  exact (abs_of_nonneg ((B.law i).Γ_nonneg hi _ _)).trans_le
    ((le_add_of_nonneg_right ((B.P i).defect_nonneg ..)).trans ((B.law i).mid_Γ' hi ..))

theorem Inks.defect (hm : B.Inks g m) (hn : B.Inks g n) :
    Guarded l (B.defect g m n) := by
  obtain ⟨x,-⟩ := D.d.nonempty
  obtain ⟨u,hx⟩ := B.all x
  refine (((hm.gamma hx).add (hn.gamma hx)).div_const 2).mono' ?_
  filter_upwards [hm.pos] with i hi
  exact (abs_of_nonneg ((B.P i).defect_nonneg ..)).trans_le
    ((le_add_of_nonneg_left ((B.law i).Γ_nonneg hi ..)).trans ((B.law i).mid_Γ' hi ..))

/-- Pulsing halves the age, midpoints with a thermal edit `n`. -/
theorem Inks.pulse (hm : B.Inks g m) (hn : Guarded l (B.size g n)) :
    B.Inks (fun i => g i / 2) (B.mid m n) ∧ Guarded l (B.defect g m n) := by
  have H {x u} (hx : B.Here u x) :
      Guarded l (B.Γ (fun i => g i / 2) (B.mid m n) u) ∧ Guarded l (B.defect g m n) := by
    have t := ((hm.gamma hx).add (hm.gamma hx)).add hn
    constructor <;> apply t.mono' <;>
      filter_upwards [hm.pos] with i hi
    all_goals
      simp only [Γ, size, Band.mid, Band.defect]
      have h := (B.law i).pulse_Γ hi (m i) (n i) (u i) (u i)
      rw [sub_self, zero_div, sub_zero] at h
      have d := (B.P i).defect_nonneg (g i) (m i) (n i)
      have k := (B.law i).Γ_nonneg (half_pos hi) (interp (m i) (n i) (1/2)) (u i)
      exact abs_le.mpr ⟨by linarith only [h,d,k], by linarith only [h,d,k]⟩
  obtain ⟨x,-⟩ := D.d.nonempty
  obtain ⟨u,hx⟩ := B.all x
  exact ⟨⟨hm.pos.mono fun _ => half_pos, fun hy => (H hy).1⟩, (H hx).2⟩

theorem Inks.stamp (hm : B.Inks g m) (hp : p.Normal) : ∃ s, B.Stamped g m p s := by
  have R {x u} (hx : B.Here u x) := p.read (hm.gamma hx)
  have C {x y z u v w} (hx : B.Here u x) (hy : B.Here v y) (hz : B.Here w z) :
      p.e (B.Γ g m v) - p.e (B.Γ g m w) ≤
        halfDist y x + p.rms (B.η g m u) * dist y z := by
    refine LE.le.trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (hp.le_rms (hm.eta hx)) dist_nonneg))
    refine ((R hy).sub (R hz)).le ((hp.tendsto (hy.half hx)).read.add
      ((p.read (hm.eta hx)).mul (hp.tendsto (B.sep hy hz)))) ?_
    exact hm.pos.mono fun i hi => (B.law i).change hi _ _ _ _
  have L {x y u v} (hx : B.Here u x) (hy : B.Here v y) :
      p.rms (B.η g m v) ≤ p.rms (B.η g m u) + dist x y := by
    have d := hp.tendsto (B.sep hx hy)
    rw [← d.rms dist_nonneg]
    refine p.rms_le_add (hm.eta hx) d.read.guard ?_
    exact hm.pos.mono fun i hi => (abs_of_nonneg ((B.P i).η_nonneg hi.le _ _)).trans_le
      ((B.law i).η_lip hi _ _ _)
  choose f hf using B.all
  let s : Stamp D := {
    γ := fun x => p.e (B.Γ g m (f x))
    η := fun x => p.rms (B.η g m (f x))
    nonneg := fun _ => p.rms_nonneg _
    discrepancy := fun x =>
      ((p.read_sq (hm.eta (hf x))).div_const _).le (R (hf x))
        (hm.pos.mono fun i hi => (B.law i).lower hi _ _)
    lip := fun x y => L (hf x) (hf y)
    change := fun x y z => C (hf x) (hf y) (hf z) }
  refine ⟨s, fun {x u} hx => ⟨hm.gamma hx, ?_⟩, fun {x u} hx => ?_⟩
  · exact le_antisymm
      (sub_nonpos.mp (by simpa using C hx hx (hf x)))
      (sub_nonpos.mp (by simpa using C hx (hf x) hx))
  · exact le_antisymm (by simpa using L (hf x) hx) (by simpa using L hx (hf x))

variable {s t r : Stamp D}

theorem Stamped.eta_sq (hs : B.Stamped g m p s) (hm : B.Inks g m)
    (hx : B.Here u x) : p.Read (fun i => B.η g m u i ^ 2) (s.η x ^ 2) := by
  rw [← hs.rms hx]
  exact p.read_sq (hm.eta hx)

theorem Stamped.sun (hg : ∀ᶠ i in l, 0 < g i) (hs : B.Stamped g (B.sun g u) p s)
    (hx : B.Here u x) : s.γ x = 0 :=
  ((hs.gamma hx).congr (hg.mono fun i hi => (B.law i).Γ_self hi _)).unique p.zero

theorem splice_eta
    (hm : B.Inks g m) (hn : B.Inks g n) (hp : p.Normal)
    (hx : B.Here u x) (hy : B.Here v y) (hz : B.Here w (interp x y (1/2)))
    (iso : p.Read (fun i => (B.P i).δ (g i) (u i) (v i) ^ 2) (dist x y ^ 2)) :
    p.rms (B.η g (B.mid m n) w) ≤ (p.rms (B.η g m u) + p.rms (B.η g n v))/2 := by
  have hs := ((sun_inks hm.pos hx).mid (sun_inks hm.pos hy)).eta hz
  have h0 : p.rms (B.η g (B.mid (B.sun g u) (B.sun g v)) w) = 0 := by
    have d := (hp.tendsto (B.sep hz hx)).sq.read
    have e := (hp.tendsto (B.sep hz hy)).sq.read
    have h := (p.read_sq hs).le (((d.add e).div_const 2).sub (iso.div_const 4))
      (hm.pos.mono fun i hi => (B.law i).solar_mid hi _ _ _)
    have ha : (0:ℝ) ≤ 1/2 := by norm_num
    have hb : (1:ℝ)/2 ≤ 1 := by norm_num
    rw [dist_interp_left _ _ ha hb, dist_interp_right _ _ ha hb] at h
    rw [← sq_nonpos_iff]
    linear_combination h
  have M := hm.eta hx
  have N := hn.eta hy
  have h := p.rms_le_add ((M.add N).div_const 2) hs (Z := B.η g (B.mid m n) w)
    (hm.pos.mono fun i hi => (abs_of_nonneg ((B.P i).η_nonneg hi.le _ _)).trans_le
      ((B.P i).η_compare hi.le ..))
  rw [h0, add_zero, p.rms_div (M.add N) (by norm_num)] at h
  exact h.trans (by gcongr; exact p.rms_add M N)

theorem splice
    (hm : B.Inks g m) (hn : B.Inks g n) (hp : p.Normal)
    (hs : B.Stamped g m p s) (ht : B.Stamped g n p t)
    (hr : B.Stamped g (B.mid m n) p r)
    (hx : B.Here u x) (hy : B.Here v y)
    (iso : p.Read (fun i => (B.P i).δ (g i) (u i) (v i) ^ 2) (dist x y ^ 2)) :
    r.η (interp x y (1/2)) ≤ (s.η x + t.η y)/2 ∧
    r.γ (interp x y (1/2)) + p.e (B.defect g m n) ≤
      (s.γ x + t.γ y)/2 + (s.η x + t.η y) * dist x y := by
  obtain ⟨w, hz⟩ := B.all (interp x y (1/2))
  constructor
  · rw [← hr.rms hz, ← hs.rms hx, ← ht.rms hy]
    exact splice_eta hm hn hp hx hy hz iso
  have a := p.read (hm.eta hx)
  have b := p.read (hn.eta hy)
  have c := ((hs.gamma hx).add (ht.gamma hy)).div_const 2
  have d := (hp.tendsto (hz.half hx)).read.add (hp.tendsto (hz.half hy)).read
  have e := (a.mul (hp.tendsto (B.sep hz hx))).add (b.mul (hp.tendsto (B.sep hz hy)))
  have f := ((a.add b).mul (hp.tendsto (B.sep hx hy))).div_const 4
  have h := ((hr.gamma hz).add (p.read (hm.defect hn))).le
    (((c.add ((d.div_const 2).sub (iso.div_const 8))).add (e.div_const 2)).add f)
    (hm.pos.mono fun i hi => (B.law i).splice_Γ hi ..)
  have ha : (0:ℝ) ≤ 1/2 := by norm_num
  have hb : (1:ℝ)/2 ≤ 1 := by norm_num
  unfold halfDist at h
  rw [dist_interp_left _ _ ha hb, dist_interp_right _ _ ha hb] at h
  have k := add_le_add (hp.le_rms (hm.eta hx)) (hp.le_rms (hn.eta hy))
  rw [hs.rms hx, ht.rms hy] at k
  have hxy := @dist_nonneg _ _ x y
  linear_combination h + dist x y * k / 2 + dist x y * add_nonneg (s.nonneg x) (t.nonneg y) / 2

theorem pulse
    (hm : B.Inks g m) (hp : p.Normal)
    (hs : B.Stamped g m p s) (hr : B.Stamped (fun i => g i / 2) (B.mid m n) p r)
    (hx : B.Here u x) (hy : B.Here v y)
    {N b a : ℝ} (hn : p.Read (B.size g n) N) (hb : p.Read (B.gain g n u v) b)
    (ha : a ≤ b) :
    r.γ y + 4 * p.e (B.defect g m n) ≤ s.γ y + s.γ x + N - a ∧
    ∀ z, r.η y ≤ s.η z + Real.sqrt (2 * (halfDist y z + halfDist x z + N - a)) := by
  constructor
  · refine LE.le.trans ?_ (sub_le_sub_left ha _)
    exact ((hr.gamma hy).add ((p.read (hm.pulse hn.guard).2).const_mul 4)).le
      ((((hs.gamma hy).add (hs.gamma hx)).add hn).sub hb)
      (hm.pos.mono fun i hi => (B.law i).pulse_Γ hi ..)
  intro z
  obtain ⟨w, hz⟩ := B.all z
  rw [← hr.rms hy, ← hs.rms hz]
  have t := ((sun_inks hm.pos hz).pulse hn.guard).1.eta hy
  refine (p.rms_le_add (hm.eta hz) t ?_).trans ?_
  · exact hm.pos.mono fun i hi =>
      (abs_of_nonneg ((B.P i).η_nonneg (half_pos hi).le _ _)).trans_le
        ((B.P i).pulse_η hi.le _ _ _ _)
  refine add_le_add le_rfl (Real.le_sqrt_of_sq_le ?_)
  rw [halfDist_comm y, halfDist_comm x]
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left ha _) (by norm_num))
  have k := (hp.tendsto (hz.half hy)).read.add (hp.tendsto (hz.half hx)).read
  refine (p.read_sq t).le (((k.add hn).sub hb).const_mul _) ?_
  filter_upwards [hm.pos] with i hi
  simp only [η, sun, gain, size, mid]
  linear_combination 2 * (B.law i).lower (half_pos hi)
      (interp ((B.P i).S (g i) (w i)) (n i) (1/2)) (v i) +
    2 * (B.law i).pulse_Γ hi ((B.P i).S (g i) (w i)) (n i) (u i) (v i) +
    8 * (B.P i).defect_nonneg (g i) ((B.P i).S (g i) (w i)) (n i) +
    2 * (B.law i).upper hi (w i) (u i) +
    2 * (B.law i).upper hi (w i) (v i)

end Band
end OAI.NumberTheory.Langlands.BlochKato.SR
