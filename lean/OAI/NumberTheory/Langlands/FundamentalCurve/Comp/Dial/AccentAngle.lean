module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Outlay

/-! The drops amplified by price. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Cable
open scoped Ac
variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {σ : Shirt Y G}
  {s : Spin} {P : Program s B G} {p q : Nat.Primes}
  {b : Bobbin σ (Fin s.d)} (t : Dial) (z : b.Pod p q)
  {I : Box L}

namespace Dial
open MDS
variable [ETape.StructureAPI] [ETape.DepthAPI] [B.Regular] [GroupingKit B.R] (f : P.Proper p)
    (v : Scene P)

lemma angled (j : Tax I) (h d : ℝ)
    (thin : j.freq.hi * (s.d * stride s.k t.n) < h)
    (thin' : j.freq.hi * (s.d * stride s.k t.n) ≤ d/2)
    (price : j.freq.hi * (4*(t.ratio*v.c*s.u^11)) ≤ t.price * (d/2)) :
    (t.program z f).Angled v I (z.loom j) h d := by
  let w := z.loom j
  have u : ∀ a, w.width a = 1 := z.width j
  intro i
  refine ⟨t.depth i,?_,fun y l tax => ?_⟩
  · have g := w.fluted_le i
    simp only [u,one_mul] at g
    exact g
  have bnd a : y a ≤ w.width a / 2^s.k := by rw [u]; exact (l a).trans (notch_mem _).2
  have enc := w.enclose (n:=t.n) (Rack.holds_top _) (t.key i) bnd
  simp only [inf_top_eq,u,one_mul] at enc
  refine le_trans enc (iSup_mono fun k => iSup_le fun g => le_iSup_of_le ?_ le_rfl)
  change t.key i = t.key k ∧ t.base i < t.base k ∧ _

  have l₁ : ∑ a, (t.depth i - y) a ≤ t.width i - t.width k + s.d*stride s.k t.n := by
    calc
      _ ≤ ∑ a, (t.depth i a - t.depth k a + stride s.k t.n) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h := (g a).2
        simp only [Pi.sub_apply,depth,notch,Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one] at h ⊢
        linarith only [h]
      _ = _ := by simp [width, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have l₂ : (z.loom j).tax (t.depth i - y) ≤
      j.freq.hi*(t.width i - t.width k + s.d*stride s.k t.n) := by
    rw [Loom.tax,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left l₁ j.pos'.le
  refine ⟨funext fun a => (g a).1.symm, mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ _) t.price_pos,
    fun h => ?_⟩
  · apply lt_of_mul_lt_mul_left _ j.pos'.le
    linarith only [tax,thin,l₂]
  · change t.base i + 4*(t.ratio*v.c*s.u^11) ≤ t.base k
    have e : d/2 ≤ j.freq.hi*(t.width i - t.width k) := by linarith only [l₂,h,thin']
    apply le_of_mul_le_mul_left _ j.pos'
    unfold base
    linarith only [price,mul_le_mul_of_nonneg_left e t.price_pos.le]

lemma sweep (j : Tax I) {e h d : ℝ} {n : ℕ}
    (steps : 0 < n)
    (pace : h = j.freq.hi*I.age/n)
    (thin : j.freq.hi * (s.d * stride s.k t.n) < h)
    (price : j.freq.hi * (4*(t.ratio*v.c*s.u^11)) ≤ t.price * (d/2))
    (slack : j.freq.hi*I.age + 2*d < e)
    (step : 2*h ≤ d)
    (fat : s.d * ((s.A:ℝ)/2^s.k) < d) :
    (t.program z f).Sweep v I (z.loom j) f.active P.pct e h d n := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr steps
  have eq {i : ℕ} (l : i ≤ n) :
      z.tape.mass I * (j.clock (i*h) / I.age) = z.tape.mass I*i/n := by
    have k : (i:ℝ)*h = j.freq.hi * (I.age * (i/n)) := by rw [pace]; ring
    rw [k,j.clock_eq (mul_nonneg I.pos.le (by positivity))
      (mul_le_of_le_one_right I.pos.le ((div_le_one np).mpr (Nat.cast_le.mpr l)))]
    field_simp [I.pos.ne']
  exact {
    woven := z.woven f j
    unit := z.width j
    pos := pace.symm ▸ div_pos (mul_pos j.pos' I.pos) np
    steps := steps
    size := fun i l => by
      rw [z.area,eq l,z.tape.law.rank I le_rfl, show z.tape.c = 1 from rfl,one_mul]
    share := f.share ((t.program z f).trio v).live.pos
    prop := P.pct_mem

    intro := fun i l => by rw [←eq l]; exact z.prelude ..
    angled := t.angled z f v j h d thin (by linarith only [thin,step]) price
    slack := by rw [pace,mul_div_cancel₀ _ np.ne']; exact slack
    thin := step
    thick := fun a => f.thick _ a fat
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial
