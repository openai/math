module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.Profile.Thin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Geometry of focal box and endpoint trim
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork

open ArithmeticIntersections TimeGroup Filter Topology

variable {L M : ℝ} {i j j' : Box L} {c : ℝ}

def margin (i j : Box L) := (i.age - j.age) * i.band.lower

structure Gap (i j : Box L) (c : ℝ) : Prop where
  band : i.band = j.band
  pos : 0 < c
  large : c < margin i j

theorem Gap.age (g : Gap i j c) : j.age < i.age :=
  sub_pos.mp (pos_of_mul_pos_left (g.pos.trans g.large) i.band.lower_pos.le)

theorem Gap.mass (g : Gap i j c) : j.mass < i.mass := by
  unfold Box.mass
  rw [g.band]
  exact mul_lt_mul_of_pos_right g.age j.band.len_pos

structure Trim (j' j : Box L) : Prop where
  age : j'.age = j.age
  lo : j'.band.lo = j.band.lo
  hi : j'.band.hi < j.band.hi

theorem Trim.le (t : Trim j' j) : j' ≤ j :=
  ⟨⟨t.lo.ge, t.hi.le⟩, t.age.le⟩

theorem Trim.mass (t : Trim j' j) : j'.mass < j.mass := by
  rw [Box.mass, Box.mass, t.age, FBand.len, FBand.len, t.lo]
  exact mul_lt_mul_of_pos_left (by simpa using t.hi) j.pos

theorem trim (j : Box L) {ε : ℝ} (he : 0 < ε) :
    ∃ j', Trim j' j ∧ j.mass - j'.mass < ε := by
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min j.band.len_pos (div_pos he j.pos))
  rw [lt_min_iff, FBand.len, lt_div_iff₀ j.pos] at hd'
  let a : FBand L := ⟨j.band.lo, j.band.hi - d, by linarith, by linarith [j.band.short]⟩
  refine ⟨j.withBand a, ⟨rfl,rfl,sub_lt_self _ hd⟩, ?_⟩
  simp only [Box.mass, Box.withBand_age, Box.withBand_band, FBand.len, a]
  linarith only [hd'.2]

/-- Focal slot short enough for the sharp inclusion. -/
structure Heart (i j j' : Box L) (f : Box M) : Prop where
  lo : 0 ≤ f.band.lo
  hi : f.band.hi < j.band.hi - j'.band.hi
  age : Real.exp f.band.hi * f.age < margin i j

theorem focus (g : Gap i j c) (tr : Trim j' j) (hm : 0 < M)
    {U : Set (TimeGroup Unit)} (hu : U ∈ 𝓝 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ f t : Box M, Gap f t c ∧ Heart i j j' f ∧ t.profile.Thin U δ 1 := by
  obtain ⟨a,ha,h⟩ := exists_between g.large
  have pa := g.pos.trans ha
  have event : ∀ᶠ x : ℝ in 𝓝 0, (Multiplicative.ofAdd x, ()) ∈ U ∧
      Real.exp x * a < margin i j := by
    apply Eventually.and
    · exact (show Continuous (fun x : ℝ => (Multiplicative.ofAdd x, ())) by fun_prop).tendsto 0 hu
    · exact (show Continuous (fun x => Real.exp x * a) by fun_prop).tendsto 0
        (gt_mem_nhds (by simpa using h))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp event
  obtain ⟨d,pd,de⟩ := exists_between (lt_min hm (lt_min hr (sub_pos.mpr tr.hi)))
  rw [lt_min_iff, lt_min_iff] at de
  let w : FBand M := ⟨0,d,pd,by simpa using de.1.le⟩
  obtain ⟨b,pb,bh⟩ := exists_between (lt_min hd (sub_pos.mpr ha))
  rw [lt_min_iff] at bh
  refine ⟨⟨w,a,pa⟩, ⟨w,b,pb⟩, ⟨rfl,g.pos,?_⟩, ⟨le_rfl,de.2.2,?_⟩, Profile.thin_one.mpr ⟨?_,?_⟩⟩
  · change c < (a - b) * Real.exp 0
    rw [Real.exp_zero,mul_one]
    linarith only [bh.2]
  · exact (hr' (y := d) (by simpa [abs_of_pos pd] using de.2.1)).2
  · intro z hz
    rw [Function.mem_support, Box.profile_apply] at hz
    split at hz
    · rename_i h
      have hy : 0 < z.1.toAdd := h.1
      exact (hr' (y := z.1.toAdd) (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hy] using h.2.trans_lt de.2.1)).1
    · contradiction
  · intro z
    rw [Box.profile_apply]
    split
    · exact bh.1.le
    · exact hd.le

private theorem cross (g : Gap i j c) (p : Nat.Primes) (n : ℝ)
    {b : ℝ} (hb : 0 < b) (he : b < Real.exp (logPrime p - n) * margin i j) :
    Cross p 1 (i.shift (-n)) (j.shift (logPrime p - n)) 0 (b * deltaPrime p) := by
  have hp : 0 < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  have hl := logPrime_pos p
  have hd : 0 < deltaPrime p := div_pos hl hp
  refine ⟨?_, g.age, (mul_pos hb hd).le, ?_⟩
  · rw [Box.shift_band, Box.shift_band, ← FBand.shift_add, g.band]
    congr 1
    push_cast
    ring
  · simp only [sub_zero, crossDepth, Box.shift_age, Box.shift_band,
      FBand.lower, FBand.shift_lo]
    rw [min_eq_left (Real.exp_le_exp.mpr (by rw [g.band]; linarith))]
    refine (mul_le_mul_of_nonneg_right he.le hd.le).trans_eq ?_
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, show Real.exp (logPrime p) = _ from Real.exp_log hp]
    rw [margin, FBand.lower, deltaPrime]
    field_simp

theorem strike {f : Box M} (g : Gap i j c) (tr : Trim j' j) (h : Heart i j j' f)
    (u : TimeGroup Unit) (θ : ℝ) {b : ℝ} (hb : 0 < b)
    (he : b < Real.exp (u.1.toAdd + θ) * f.profile u) :
    ∀ᶠ x in 𝓝 θ, j'.shift (u.1.toAdd + θ) ≤ j.shift x ∧ ∀ p n, x = logPrime p - n →
      Cross p 1 (i.shift (-n)) (j.shift x) 0 (b * deltaPrime p) := by
  rw [Box.profile_apply] at he
  split at he
  swap
  · rw [mul_zero] at he; exact False.elim (asymm hb he)
  rename_i hz
  apply Eventually.and
  · have hl : θ < u.1.toAdd + θ := lt_add_of_pos_left _ (h.lo.trans_lt hz.1)
    have hu : j'.band.hi + (u.1.toAdd + θ) - j.band.hi < θ := by
      linarith only [hz.2.trans_lt h.hi]
    filter_upwards [Ioo_mem_nhds hu hl] with x hx
    simp only [Box.le_iff, FBand.le_iff, Box.shift_age, Box.shift_band,
      FBand.shift_lo, FBand.shift_hi, tr.lo]
    exact ⟨⟨by linarith only [hx.2], by linarith only [hx.1]⟩, tr.age.le⟩
  · have he' : b < Real.exp θ * margin i j := by
      rw [add_comm, Real.exp_add, mul_assoc] at he
      exact he.trans (mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr hz.2) f.pos.le).trans_lt h.age) (Real.exp_pos θ))
    have ct : Continuous (fun x => Real.exp x * margin i j) := by fun_prop
    filter_upwards [ct.tendsto θ (lt_mem_nhds he')] with x hx p n eq
    subst x
    exact cross g p n hb hx

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
