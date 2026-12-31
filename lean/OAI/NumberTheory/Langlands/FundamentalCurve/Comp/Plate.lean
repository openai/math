module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pressure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Portrait
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Flights

/-! Limiting a sequence of portraits. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Filter _root_.Topology

lemma rise_high : Tendsto rise atHigh atTop :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left atHigh_top

def Rate (f : ℕ → ℝ) (x : ℝ) := Tendsto (fun n => f n / rise n) atHigh (𝓝 x)
def rate (f : ℕ → ℝ) := limUnder atHigh (fun n => f n / rise n)

namespace Rate
variable {f g : ℕ → ℝ} {x y : ℝ}

lemma const (c : ℝ) : Rate (fun _ => c) 0 :=
  tendsto_const_nhds.div_atTop rise_high

lemma congr (h : Rate f x) (e : ∀ n, f n = g n) : Rate g x :=
  funext e ▸ h

lemma add (h : Rate f x) (k : Rate g y) : Rate (fun n => f n + g n) (x+y) := by
  simp only [Rate,add_div]; exact Tendsto.add h k

lemma sub (h : Rate f x) (k : Rate g y) : Rate (fun n => f n - g n) (x-y) := by
  simp only [Rate,sub_div]; exact Tendsto.sub h k

lemma mul (h : Rate f x) (k : Tendsto g atHigh (𝓝 y)) :
    Rate (fun n => f n * g n) (x*y) :=
  (Tendsto.mul h k).congr (fun _ => (div_mul_eq_mul_div ..))

lemma scaled (h : Tendsto f atHigh (𝓝 x)) : Rate (fun n => rise n * f n) x :=
  h.congr (fun _ => (mul_div_cancel_left₀ _ (rise_pos _).ne').symm)

lemma eq_rate (h : Rate f x) : x = rate f := (Tendsto.limUnder_eq h).symm

lemma le_eventually (h : Rate f x) (k : Rate g y) (l : ∀ᶠ n in atHigh, f n ≤ g n) :
    x ≤ y := le_of_tendsto_of_tendsto h k (l.mono fun _ i =>
  div_le_div_of_nonneg_right i (rise_pos _).le)

lemma le (h : Rate f x) (k : Rate g y) (l : ∀ n, f n ≤ g n) : x ≤ y :=
  h.le_eventually k (.of_forall l)

lemma between (h : Rate f x) (k : Rate g y)
    {m} (l : ∀ n, f n ≤ m n ∧ m n ≤ g n) :
    Rate m (rate m) := by
  apply limitHigh (a:=x-1) (b:=y+1)
  unfold Rate at h k
  filter_upwards [h.eventually (le_mem_nhds (by simp : x-1 < x)),
    k.eventually (ge_mem_nhds (by simp : y < y+1))] with n hn kn
  exact ⟨hn.trans (div_le_div_of_nonneg_right (l n).1 (rise_pos n).le),
    (div_le_div_of_nonneg_right (l n).2 (rise_pos n).le).trans kn⟩

end Rate

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
variable {B : ℕ → Type*} [∀ n, CompleteLattice (B n)] [∀ n, Ranked (B n)]
variable {T : ℝ} {E : ℝ → Sb X}

structure Plate (B : ℕ → Type*) [∀ n, CompleteLattice (B n)] [∀ n, Ranked (B n)]
    (T : ℝ) (E : ℝ → Sb X) where
  nonneg : 0 ≤ T
  anti : Antitone E
  frame (n) : Portrait (Sb X) (B n) T (rise n)

  exact (u v) : Rate (fun n => (frame n).excess u v) 0

namespace Plate
variable (p : Plate B T E) (U : ℕ → Sb X)

def see (t) := rate fun n => (p.frame n).see E (U n) t

lemma speed {t} (a : 0 ≤ t) (b : t ≤ T) :
    Rate (fun n => (p.frame n).see E (U n) t) (p.see U t) :=
  (Rate.const 0).between (Rate.scaled ((bulk_lim U).const_mul t))
    fun _ => ⟨Portrait.see_nn ..,Portrait.see_high _ _ _ a b⟩

def pressure : Pressure T E where
  f := p.see
  zero V := by
    unfold see
    symm
    apply Rate.eq_rate
    refine (Rate.const 0).congr fun n => ?_
    exact le_antisymm (Portrait.see_nn ..)
      (by simpa using (p.frame n).see_high E (V n) le_rfl p.nonneg)
  lipschitz {U V} h {t} a b :=
    ((p.speed V a b).sub (p.speed U a b)).le
      (Rate.scaled (((bulk_lim V).sub (bulk_lim U)).const_mul _))
      (fun _ => Portrait.see_lip _ _ (h _) a b)
  increment {U V} h {_ _} a b c :=
    ((p.speed U (a.trans b) c).sub (p.speed U a (b.trans c))).le
      ((p.speed V (a.trans b) c).sub (p.speed V a (b.trans c)))
      (fun _ => Portrait.see_incr _ _ a b c (h _))
  fixed {x y} a b c u := by
    have s := (p.speed (steady u) (a.trans b) c).sub (p.speed (steady u) a (b.trans c))
    constructor
    · exact (Rate.scaled tendsto_const_nhds).le s fun _ => Portrait.see_lower _ _ a b c _

    · rw [← zero_add ((y-x)*_)]
      exact s.le ((p.exact (E x) u).add (Rate.scaled tendsto_const_nhds))
        (fun _ => Portrait.see_upper _ _ a b c p.anti _)

lemma pace :
    Rate (fun n => (p.frame n).see E (U n) T) (p.pressure.f U T) :=
  p.speed U p.nonneg le_rfl

lemma super (V : ℕ → Sb X) (h : ∀ n, (p.frame n).excess (U n) (V n) = 0) :
    p.pressure.f U T + p.pressure.f V T ≤
      p.pressure.f (U ⊓ V) T + p.pressure.f (U ⊔ V) T := by
  refine ((p.pace _).add (p.pace _)).le ((p.pace _).add (p.pace _)) (fun n => ?_)
  simpa [h n] using (p.frame n).see_super E (U n) (V n) T

lemma paid {t} (a : 0 ≤ t) (b : t ≤ T)
    (h : ∀ᶠ n in atHigh, (p.frame n).pre t ⊓ (p.frame n).sp (U n) ≤ (p.frame n).lit E) :
    p.pressure.f U t = t * bulk U :=
  tendsto_nhds_unique_of_eventuallyEq (p.speed U a b)
    (Rate.scaled ((bulk_lim U).const_mul _))
    (h.mono fun n k => congrArg (· / rise n) ((p.frame n).see_eq E _ a b k))

end Plate

open scoped RankMetric

omit [LengthComplete C] in
lemma exact_of_dense (p : ∀ n, Portrait (Sb X) (B n) T (rise n)) (t : 0 ≤ T)
    {S : Set (Sb X)} (d : Dense S)
    (cost : ∀ x ∈ S, ∀ y ∈ S, ∃ C, ∀ n, (p n).excess x y ≤ C)
    (u v : Sb X) :
    Rate (fun n => (p n).excess u v) 0 := by
  let f n := (p n).excess u v
  have h : Rate f (rate f) := by
    refine (Rate.const 0).between
      (Rate.scaled (tendsto_const_nhds (x:=T * gap u v))) fun n => ⟨(p n).excess_nn ..,?_⟩
    unfold f
    rw [Portrait.excess_gap]
    exact sub_le_self _ (gap_nonneg ..)
  have b : rate f ≤ T * (dist u u + dist v v) := by
    have c : IsClosed {w : Sb X × Sb X | rate f ≤ T * (dist u w.1 + dist v w.2)} :=
      isClosed_le continuous_const (by fun_prop)
    refine closure_minimal ?_ c (d.prod d (u,v))
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change rate f ≤ T * (dist u x + dist v y)
    obtain ⟨c,k⟩ := cost x hx y hy
    rw [← add_zero (T*_)]
    refine h.le ((Rate.scaled tendsto_const_nhds).add (Rate.const c)) (fun n => ?_)
    have g : gap u v ≤ gap u x + gap x y + gap y v := by
      linarith only [gap_triangle u x y,gap_triangle u y v]

    have q := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g t) (rise_pos n).le
    have c' := k n
    have r := (p n).excess_nn x u
    have s := (p n).excess_nn v y
    change (p n).excess u v ≤ rise n * (T * (rdist u x + rdist v y)) + c
    unfold rdist
    rw [Portrait.excess_gap] at c' r s ⊢
    let m := (p n).sp
    linarith only [q,c',r,s,gap_triangle (m x) (m u) (m v),gap_triangle (m x) (m v) (m y)]
  have a := (Rate.const 0).le h fun n => (p n).excess_nn ..
  simp only [dist_self,add_zero,mul_zero] at b
  rwa [le_antisymm a b]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
