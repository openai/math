module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Cloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Recover

/-!
# Ray targets and cost bookkeeping
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open DC

variable {E : Point} {D : Deck}

namespace Board

/-- No cohomology in low degrees. -/
def Clear (X : Board E D) := ∀ i, i < (D.n:ℤ)-1 → X.total.Van i

structure Light (X : Board E D) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  dry : X.Dry
  le (i) : X.total.betti i ≤ ENNReal.ofReal a

variable {X Y Z : Board E D} {f : X.Hom Y} {g : Y.Hom Z} {a b : ℝ}

lemma Light.zero (d : X.Dry) (h : ∀ i, X.total.Van i) :
    Light X 0 :=
  ⟨le_rfl,d,fun i => by rw [betti_zero (h i)]; exact bot_le⟩

lemma Light.mono (h : Light X a) (l : a ≤ b) : Light X b :=
  ⟨h.nonneg.trans l,h.dry,fun i => (h.le i).trans (ENNReal.ofReal_le_ofReal l)⟩

lemma light (nn : 0 ≤ a) (h : ∀ i, E.length (X.val i) ≤ ENNReal.ofReal a) :
    Light X (2^D.n * a) :=
  ⟨by positivity,fun i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i),
    fun j => by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_ofNat]
      exact cost _ h j⟩

lemma Exact.light_mid (h : Exact f g) (x : Light X a) (z : Light Z b) : Light Y (a+b) :=
  ⟨add_nonneg x.nonneg z.nonneg,h.mid x.dry z.dry,fun i => by
    rw [ENNReal.ofReal_add x.nonneg z.nonneg]
    exact (h.short.betti_mid i).trans (add_le_add (x.le _) (z.le _))⟩

lemma Exact.light_left (h : Exact f g) (z : Light Z a) (y : Light Y b) : Light X (a+b) :=
  ⟨add_nonneg z.nonneg y.nonneg,h.left y.dry,fun i => by
    rw [ENNReal.ofReal_add z.nonneg y.nonneg]
    exact (h.short.betti_left i).trans (add_le_add (z.le _) (y.le _))⟩

lemma Exact.clear_mid (h : Exact f g) (x : Clear X) (z : Clear Z) : Clear Y :=
  fun i l => h.short.van_mid i (x i l) (z i l)

lemma Exact.clear_left (h : Exact f g) (y : Clear Y) (z : Clear Z) : Clear X :=
  fun i l => h.short.van_left i (z _ (by omega)) (y i l)

lemma Exact.first (h : Exact f g) (z : Clear Z) : Same f :=
  fun i _ =>
    ⟨inj_of_van (h.short.exact_δ_H (i-1) i (by omega)) (z _ (by omega)),
      surj_of_van (h.short.exact_H i) (z i (by omega))⟩

lemma Exact.second (h : Exact f g) (x : Clear X) : Same g :=
  fun i _ =>
    ⟨inj_of_van (h.short.exact_H i) (x i (by omega)),
      surj_of_van (h.short.exact_H_δ i _ rfl) (x _ (by omega))⟩

lemma off_cost {s : Finset ℤ} (sub : s ⊆ Finset.Icc 1 (D.n:ℤ))
    (nn : 0 ≤ a) (h : ∀ i, 1 ≤ i → i ∉ s → X.total.betti i ≤ ENNReal.ofReal a) :
    |X.total.euler - ∑ i ∈ s, (alt i:ℝ) * (X.total.betti i).toReal| ≤ D.n * a := by
  let t := Finset.Icc 1 (D.n:ℤ)
  rw [X.total.euler_sum t (fun i e => far X i (by
    rw [Finset.mem_Icc] at e
    omega)),← Finset.sum_sdiff_eq_sub sub]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i ∈ t \ s, a := by
      refine Finset.sum_le_sum fun i m => ?_
      obtain ⟨m',e⟩ := Finset.mem_sdiff.mp m
      rw [abs_mul,show |(alt i:ℝ)| = 1 from by unfold alt; split <;> norm_num,
        one_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal nn (h i (Finset.mem_Icc.mp m').1 e)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have : t.card = D.n := by simp [t,Int.card_Icc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_card Finset.sdiff_subset).trans this.le)) nn

lemma Light.euler (h : Light X a) : |X.total.euler| ≤ D.n * a := by
  simpa using off_cost (Finset.empty_subset _) h.nonneg (fun i _ _ => h.le i)

end Board

/-- Common length coefficient on the deletion path. -/
def Deck.rate (D : Deck) (t : ℝ) := t * (1+D.threshold t)

lemma Deck.rate_nonneg {t} (nn : 0 ≤ t) : 0 ≤ D.rate t :=
  mul_nonneg nn (add_nonneg zero_le_one (D.threshold_ge nn))

lemma Slow.rate {t} (h : Slow t) : Slow (fun D => D.rate (t D)) :=
  h.mul (.add .one h.threshold)

namespace Run

variable {X : Sys E.R Area} (c : Run X D)

def dust : ℝ := (2^D.n * D.rate c.toll) * (1/50)^D.n

lemma dust_nonneg : 0 ≤ c.dust := by
  have := D.rate_nonneg c.nonneg
  unfold dust
  positivity

structure Twilight : Prop where
  clear (A : Pack D) {a : Seat D c.toll} (h : a.Fixed) (o : Bool) :
    (c.rays A a o).Clear
  light (A : Pack D) {a : Seat D c.toll} (h : a.Counting) (o : Bool) :
    (c.rays A a o).Light c.dust

namespace Twilight

variable {c} (g : c.Twilight) (A : Pack D) {a b : Seat D c.toll}
include g

lemma shell_clear (h : a.Fixed) : (c.shell A a).Clear :=
  let ⟨_,_,e⟩ := c.shell_exact A a
  e.clear_left (g.clear A h _) (g.clear A h _)

lemma shell_light (h : a.Counting) : (c.shell A a).Light (2*c.dust) := by
  rw [two_mul]
  obtain ⟨_,_,e⟩ := c.shell_exact A a
  exact e.light_left (g.light A h _) (g.light A h _)

lemma seam_clear (l : a ≤ b) (h : a.Fixed) (k : b.Fixed) :
    (c.seam A a b).Clear :=
  let ⟨_,_,e⟩ := c.seam_exact A l
  e.clear_left (g.clear A k _) (g.clear A h _)

lemma pool_clear (l : a.Flood b) (h : a.Fixed) (k : b.Fixed) :
    (c.pool A a b).Clear :=
  let ⟨_,_,e⟩ := c.pool_exact A l
  e.clear_left (g.shell_clear A k) (g.shell_clear A h)

lemma pool_light (l : a.Flood b) (h : a.Counting) (k : b.Counting) :
    (c.pool A a b).Light (4*c.dust) := by
  rw [show 4*c.dust = 2*c.dust + 2*c.dust by ring]
  obtain ⟨_,_,e⟩ := c.pool_exact A l
  exact e.light_left (g.shell_light A h) (g.shell_light A k)

end Twilight

end Run

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
