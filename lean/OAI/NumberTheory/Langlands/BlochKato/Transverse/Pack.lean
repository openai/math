module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Wedge
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Polygon
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Film.Triangle

/-! Pack translates within a shifted polygon strip by testing disjointly
positioned rectangles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Filter Topology
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {g : Gap F} {p : Nat.Primes} {x : F} {r : ℝ}
local notation "A" => F.monoCut p
local notation "R" => F.rect p
local notation "H" => F.triangle p
local notation "e+" => ENNReal.ofReal

namespace Film
variable {a b c d : ℝ} {z : F}

lemma shift_rect_le (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A a b (R c d x) ≤ R (a+c) (b+d) x := by
  rw [Section.Fam.rect, (A a b).map_sup, ← F.monoCut_add, ← F.monoCut_add, add_zero, add_zero]
  exact sup_le_sup (F.monoCut_anti p le_rfl hb x) (F.monoCut_anti p ha le_rfl x)

private lemma unshift_one (f : Film g p x r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (one : a = 0 ∨ b = 0)
    (hz : z ≤ x) (h : g (A a b z) (R (a+c) (b+d) x) = 0) :
    g z (R c d x) = 0 := by
  have low : g x (A a b x ⊔ R (a+c) (b+d) x) ≤ e+ (r * (a*d+c*b)) := by
    rcases one with rfl|rfl
    · rw [zero_add]
      refine (g.anti_right (y := R c b x) (sup_le (le_sup_left.trans le_sup_right)
        le_sup_left)).trans ?_
      rw [f.rect hc hb, zero_mul, zero_add, mul_assoc]
    · rw [zero_add]
      refine (g.anti_right (y := R a d x) (sup_le le_sup_left
        (le_sup_right.trans le_sup_right))).trans ?_
      rw [f.rect ha hd,mul_zero,add_zero,mul_assoc]
  have e := shift_rect_le (c := c) (d := d) (x := x) (p := p) ha hb
  have := f.nonneg
  have mid : g (A a b x) (R (a+c) (b+d) x) + g z (R c d x) ≤ e+ (r*c*d) := by
    rw [← f.rect hc hd,g.split' hz,← f.cut a b x,(A a b).map_sup]
    exact add_le_add (g.anti_right_zero (g.sup_zero.mpr ⟨h,g.zero e⟩)) le_rfl
  refine le_zero_iff.mp ((ENNReal.add_le_add_iff_left
    (a := e+ (r*(a+c)*(b+d))) ENNReal.ofReal_ne_top).mp ?_)
  nth_rw 1 [← f.rect (add_nonneg ha hc) (add_nonneg hb hd), g.split' (F.monoCut_le p ha hb x)]
  rw [add_assoc]
  refine (add_le_add low mid).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_zero]
  rcases one with rfl|rfl <;> exact le_of_eq (congrArg _ (by ring))

lemma unshift (f : Film g p x r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hz : z ≤ x) (h : g (A a b z) (R (a+c) (b+d) x) = 0) :
    g z (R c d x) = 0 := by
  apply f.unshift_one ha le_rfl hc hd (.inr rfl) hz
  apply f.unshift_one le_rfl hb (by positivity) (by positivity) (.inl rfl)
    ((F.monoCut_le p ha le_rfl z).trans hz)
  simpa only [← F.monoCut_add, zero_add, add_zero]

variable {m : Mesh} {P : Curve m} {i : m.Index} {t D w T : ℝ}
local notation "B" "[" t "]" => polygon p (t • P) x
local notation "s" => i.val
local notation "W" "[" b "]" => A (T-s*b) b

private lemma poly_rect (h : ¬ InWedge P t c d) : B[t] ≤ R c d x := by
  rcases le_or_gt c 0 with l|l
  · exact (polygon_le ..).trans ((by simpa using F.monoCut_anti p l (le_refl 0) x :
      x ≤ A c 0 x).trans le_sup_left)
  rcases le_or_gt d 0 with l'|l'
  · exact (polygon_le ..).trans ((by simpa using F.monoCut_anti p (le_refl 0) l' x :
      x ≤ A 0 d x).trans le_sup_right)
  have := not_forall.mp (mt (fun hh => And.intro l (And.intro l' hh)) h)
  obtain ⟨j,hj⟩ := this
  exact (polygon_le_triangle p _ x j).trans (F.triangle_le_rect p _ j.pos.le
    ((Curve.eval_smul ..).symm ▸ le_of_not_gt hj) x)

def Spread (P : Curve m) (i : m.Index) (t D w : ℝ) : Prop :=
  ∀ ⦃c d δ⦄, InWedge P t c d → c+i.val*d < D →
    InWedge P t (c-i.val*δ) (d+δ) → δ < w

private lemma independent (f : Film g p x r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : z ≤ B[t]) {n : F}
    (read : ∀ ⦃c d⦄, InWedge P t c d → c+s*d < D →
      n ≤ R (a+c) (b+d) x) :
    g z (H s D x) ≤ g (A a b z) n := by
  let y := (A a b).symm n
  have e : A a b y = n := (A a b).apply_symm_apply n
  rw [← e, f.cut, ← g.inf z y]
  have sub : z ⊓ y ≤ x := inf_le_left.trans (hz.trans (polygon_le ..))
  refine g.anti_right_zero (f.of_rect i.pos sub fun {c d} hc hd lt => ?_)
  by_cases h : InWedge P t c d
  · exact f.unshift ha hb hc hd sub (g.zero (((A a b).monotone
      inf_le_right).trans (e.le.trans (read h lt))))
  · exact g.zero (inf_le_left.trans (hz.trans (poly_rect h)))

theorem pack (f : Film g p x r) (spread : Spread P i t D w)
    (hz : z ≤ B[t]) (hw : 0 ≤ w) (N : ℕ) (len : s * (N*w) ≤ T)
    (out : F) (copy : ∀ a b, 0 ≤ a → 0 ≤ b → a + s*b = T → g (A a b z) out = 0) :
    N * g z (H s D x) ≤ g out (H s (T+D) x) := by
  let bs (n : ℕ) := (n:ℝ) * w
  let as' (n : ℕ) := T-s * bs n
  have hb n : 0 ≤ bs n := by unfold bs; positivity
  have ha n (hn : n ≤ N) : 0 ≤ as' n := sub_nonneg.mpr (le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hw) i.pos.le) len)
  let u (n : ℕ) := (Finset.range n).sup fun k => A (as' k) (bs k) z
  have recu n : u (n+1) = A (as' n) (bs n) z ⊔ u n := by simp [u, Finset.range_add_one]
  have aux n (hn : n ≤ N) : g (u n) out = 0 ∧
      (n:ℝ≥0∞) * g z (H s D x) ≤ g (u n) (H s (T+D) x) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
    have h : n ≤ N := n.le_succ.trans hn
    rw [recu,g.sup_zero]
    refine ⟨⟨copy _ _ (ha n h) (hb n) (sub_add_cancel ..), (ih h).1⟩,?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, add_comm,
      g.split' le_sup_right, g.trim_sup _ le_sup_left]
    refine add_le_add (f.independent (ha n h) (hb n) hz ?_) (ih h).2
    intro c d wedge lt
    refine sup_le (Finset.sup_le ?_) (F.triangle_le_rect p s i.pos.le (by unfold as'; linarith) x)
    intro k hk
    have kn := Finset.mem_range.mp hk
    have gap : w ≤ bs n-bs k := by
      have v : (k:ℝ)+1 ≤ n := by exact_mod_cast kn
      unfold bs
      linarith only [mul_le_mul_of_nonneg_right v hw]
    refine ((A (as' k) (bs k)).monotone (hz.trans (poly_rect
      (mt (spread wedge lt) gap.not_gt)))).trans ((shift_rect_le (ha k (kn.le.trans h)) (hb k)).trans ?_)
    rw [show as' k+(c-s*(bs n-bs k)) = as' n+c by unfold as'; ring,
      show bs k+(d+(bs n-bs k)) = bs n+d by ring]
  exact (aux N le_rfl).2.trans (g.mono_left_zero (aux N le_rfl).1)
