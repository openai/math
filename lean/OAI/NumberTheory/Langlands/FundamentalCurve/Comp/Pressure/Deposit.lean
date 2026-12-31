module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pressure
import Mathlib.Tactic.Linarith

/-!
# Pressure bound by depositing growing rectangles

If the synthetic prefix through `c - m*y - z` is full on
each rectangle (y,z), and pressure at each window prefix
is supermodular on pairs of such rectangles, then the pressure
on (Y,Z) is at least `(c - (m*Y+Z)/2)` per unit of mass.

Proof by mixed differences: the new area lies above
the two partial rectangles by rank modularity, so for pressure
one can charge its full prefix.

More precisely, estimate pressure on any subcut of (Y,Z) containing
the shorter rectangle (Y,z), with loss at most (c−z) per unit of
missing mass (when z≤c). Indeed up through z use ordinary deposit;
for the strip (z,Z) run it with window only through c−z. So up to
that point the loss is controlled; the tail has the shorter rectangle's
contribution.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}
open Filter _root_.Topology

namespace Pressure

private lemma midpoint (s : Strip) (f : ℝ → ℝ) (c : ℝ) {m d : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d)
    (h : ∀ t : Strip, t ≤ s →
      (c-m*t.hi)*(t.width*d) ≤ f t.hi - f t.lo) :
    (c-m*s.mid)*(s.width*d) ≤ f s.hi - f s.lo := by
  have aux {ε : ℝ} (he : 0 < ε) :
      (c-m*s.mid-m*ε)*(s.width*d) ≤ f s.hi - f s.lo := by
    refine s.bisect he
      (fun t _ => (c-m*t.mid-m*ε)*(t.width*d) ≤ f t.hi - f t.lo) ?_ ?_
    · intro t k w
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg t.width_nn hd)) (h t k)
      have g : t.hi ≤ t.mid + ε := by unfold Strip.width at w; linarith [t.lo_mid]
      linarith only [mul_le_mul_of_nonneg_left g hm]
    · intro t _ l r
      simp only [Strip.width_left,Strip.width_right] at l r
      have eq : t.left.mid + t.right.mid = 2*t.mid := by
        simp only [Strip.mid,Strip.left_lo,Strip.left_hi,Strip.right_lo,Strip.right_hi]
        ring
      simp only [Strip.left_lo,Strip.left_hi,Strip.right_lo,Strip.right_hi] at l r
      linarith only [l,r,congrArg (· * (m*t.width*d)) eq]
  have t : Tendsto (fun ε => (c-m*s.mid-m*ε)*(s.width*d)) (𝓝[>] 0)
      (𝓝 ((c-m*s.mid-m*0)*(s.width*d))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mul tendsto_const_nhds
  simpa using le_of_tendsto t (eventually_mem_nhdsWithin.mono fun _ h => aux h)

private def mixed (f : ℝ → ℝ → ℝ) (i j : Strip) :=
  f i.hi j.hi - f i.hi j.lo - (f i.lo j.hi - f i.lo j.lo)

private lemma rectangle (Y Z : Strip) (f : ℝ → ℝ → ℝ)
    (c : ℝ) {m d} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (h : ∀ i : Strip, i ≤ Y → ∀ j : Strip, j ≤ Z →
      (c-m*i.hi-j.hi)*(i.width*j.width*d) ≤ mixed f i j) :
    (c-m*Y.mid-Z.mid)*(Y.width*Z.width*d) ≤ mixed f Y Z := by
  rw [sub_right_comm, mul_assoc Y.width]
  apply midpoint Y (fun y => f y Z.hi - f y Z.lo) _ hm (mul_nonneg Z.width_nn hd)
  intro i hi
  have step := midpoint Z (fun z => f i.hi z - f i.lo z) (c-m*i.hi) zero_le_one
      (mul_nonneg i.width_nn hd) (fun j hj => by
        have k := h i hi j hj
        unfold mixed at k
        linarith only [k])
  linarith only [step]

variable [Measured C] [LengthComplete C] {E : ℝ → Sb X} {T : ℝ} (p : Pressure T E)

def Full (u : ℕ → Sb X) (r : ℝ) :=
  r ≤ T ∧ ∀ t, 0 ≤ t → t < r → t * bulk u ≤ p.f u t

lemma steady_bot {t} (a : 0 ≤ t) (c : t ≤ T) : p.f (steady ⊥) t = 0 := by
  obtain ⟨lo,hi⟩ := p.fixed le_rfl a c ⊥
  simpa [p.zero] using (le_antisymm (by simpa using hi) (by simpa using lo) :
    p.f (steady ⊥) t - p.f (steady ⊥) 0 = 0)

lemma diff_ge_full {u v} {r w : ℝ} (gw : 0 ≤ w) (wt : w ≤ T)
    (h : v ≤ u) (k : p.Full u r) (rw : r ≤ w) :
    r * (bulk u - bulk v) ≤ p.f u w - p.f v w := by
  rcases le_or_gt r 0 with hr|hr
  · refine (mul_nonpos_of_nonpos_of_nonneg hr (sub_nonneg.mpr (bulk_mono h))).trans ?_
    have g := p.increment h le_rfl gw wt
    rw [p.zero,p.zero] at g
    linarith
  refine le_of_tendsto
    ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Iio r) tendsto_id).mul_const _) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  have lo := k.2 t ht.1.le ht.2
  have hi := p.lipschitz (U:=steady ⊥) (V:=v) (fun _ => bot_le) ht.1.le (ht.2.le.trans k.1)
  rw [p.steady_bot ht.1.le (ht.2.le.trans k.1), bulk_steady,rk_bot] at hi
  rw [id_eq]
  linarith only [lo,hi,p.increment h ht.1.le (ht.2.le.trans rw) wt]

theorem average {Y Z} (R : ℝ → ℝ → ℕ → Sb X)
    (hT : 0 ≤ T) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (c : ℝ) {m d} (hm : 0 ≤ m) (hd : 0 ≤ d)
    (mass : ∀ y ∈ Set.Icc 0 Y, ∀ z ∈ Set.Icc 0 Z, bulk (R y z) = y*z*d)
    (meet : ∀ {y y' z z' : ℝ}, y ≤ y' → z ≤ z' → R y z' ⊓ R y' z = R y z)
    (add : ∀ t, 0 ≤ t → t ≤ T → ∀ y z y' z',
      p.f (R y z) t + p.f (R y' z') t ≤
      p.f (R y z ⊓ R y' z') t + p.f (R y z ⊔ R y' z') t)
    (full : ∀ y ∈ Set.Icc 0 Y, ∀ z ∈ Set.Icc 0 Z, p.Full (R y z) (c-m*y-z))
    {z} (gz : z ∈ Set.Icc 0 Z) (cz : z ≤ c)
    {U} (lu : R Y z ≤ U) (ur : U ≤ R Y Z) :
    (c-m*(Y/2)-Z/2)*bulk (R Y Z) ≤ p.f U T + (c-z)*(bulk (R Y Z)-bulk U) := by
  let a : Strip := ⟨_,_,hy⟩
  have strip {t l r} (ft : 0 ≤ t) (te : t ≤ T)
      (gl : 0 ≤ l) (lr : l ≤ r) (rZ : r ≤ Z) (cut : c-l ≤ t) :
      (c-m*(Y/2)-(l+r)/2)*(Y*(r-l)*d) ≤ p.f (R Y r) t - p.f (R Y l) t := by
    let b : Strip := ⟨_,_,lr⟩
    suffices (c-m*a.mid-b.mid)*(a.width*b.width*d) ≤ mixed (fun y z => p.f (R y z) t) a b by
      simpa only [a,b,Strip.mid,Strip.width,zero_add,sub_zero] using
        this.trans (sub_le_self _ (by
          have k : R 0 l ≤ R 0 r := inf_eq_right.mp (meet le_rfl lr)
          have f := p.increment k le_rfl ft te
          rw [p.zero,p.zero] at f
          exact sub_nonneg.mpr (by simpa using f)))

    apply rectangle _ _ _ _ hm hd
    intro i hi j hj
    have hj' : j ≤ (⟨_,_,hz⟩:Strip) := ⟨gl.trans hj.1,hj.2.trans rZ⟩
    have il : i.lo ∈ Set.Icc 0 Y := ⟨hi.1,i.ok.trans hi.2⟩
    have ir : i.hi ∈ Set.Icc 0 Y := ⟨hi.1.trans i.ok,hi.2⟩
    have jl : j.lo ∈ Set.Icc 0 Z := ⟨hj'.1,j.ok.trans hj'.2⟩
    have jr : j.hi ∈ Set.Icc 0 Z := ⟨hj'.1.trans j.ok,hj'.2⟩
    have s : R i.lo j.hi ⊔ R i.hi j.lo ≤ R i.hi j.hi :=
      sup_le (inf_eq_left.mp (meet i.ok le_rfl)) (inf_eq_right.mp (meet le_rfl j.ok))
    have area :
        bulk (R i.hi j.hi) - bulk (R i.lo j.hi ⊔ R i.hi j.lo) = i.width*j.width*d := by
      have g := bulk_split (R i.lo j.hi) (R i.hi j.lo)
      rw [meet i.ok j.ok,mass _ il _ jl,mass _ il _ jr,mass _ ir _ jl] at g
      rw [mass _ ir _ jr]
      unfold Strip.width
      linarith only [g]
    rw [← area]
    refine (p.diff_ge_full ft te s (full _ ir _ jr)
      (by
        have w : l ≤ j.hi := hj.1.trans j.ok
        linarith only [cut,w,mul_nonneg hm ir.1])).trans ?_
    have k := add t ft te i.lo j.hi i.hi j.lo
    rw [meet i.ok j.ok] at k
    unfold mixed
    linarith only [k]
  have cT : c-0 ≤ T := by simpa using (full 0 ⟨le_rfl,hy⟩ 0 ⟨le_rfl,hz⟩).1
  have g : 0 ≤ c-z := sub_nonneg.mpr cz
  have e : c-z ≤ T := (sub_le_sub_left gz.1 _).trans cT
  have lo := strip hT le_rfl le_rfl gz.1 gz.2 cT
  have hi := strip g e gz.1 gz.2 le_rfl le_rfl
  have n : 0 ≤ p.f (R Y 0) T := by
    have h := p.increment (show steady ⊥ ≤ R Y 0 from fun _ => bot_le) le_rfl hT le_rfl
    simpa [p.steady_bot hT le_rfl,p.zero] using h
  nth_rw 1 [mass Y ⟨hy,le_rfl⟩ Z ⟨hz,le_rfl⟩]
  linarith only [lo,hi,n,p.increment lu g e le_rfl,p.lipschitz ur g e]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pressure
