module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Image
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Clip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tab
import OAI.NumberTheory.Langlands.BLine.AvgBasis
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Soft tickets for the tensor theorem

Allows working with approximations by scalar-bounded crops.
Variation in traps etc. is not needed here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel


namespace Theater

open CategoryTheory.Langlands Combinatorics.Langlands

open BLine Set Filter MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

section

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}
  (T : Theater K S)

/-- Lazy approximate ticket with sample and fee as given by the pair. -/
def Soft (x : K) (μ : Measure ℝ) (r : S A) (u : K → S A) (m : K → ℝ) : Prop :=
  ∀ H, IsCompact H → H ⊆ T.U → ∀ ε : ℝ, 0 < ε → ∃ v n p,
    m x ≤ p ∧ T.Ticket x μ r (u x) p v n ∧
    ∀ z, pt z ∈ H →
      gap (v z) (u z) ≤ ε ∧ gap (u z) (v z) ≤ ε ∧ 0 ≤ n z - m z ∧ n z - m z ≤ ε

variable {T} {u : K → S A} {v : K → S B} {m n : K → ℝ}
  {x : K} {μ : Measure ℝ} {r : S A} {s : S B}

lemma Ticket.soft (h : T.Ticket x μ r (u x) (m x) u m) : T.Soft x μ r u m :=
  fun _ _ _ _ he => ⟨_, _, _, le_rfl, h, fun _ _ => by simp [he.le]⟩

lemma Take.soft (h : T.Take univ u m) (film : T.Rich) (hx : pt x ∈ T.U)
    {d c : ℝ} (hd : u x ≤ shift r d) (hc : μ.real (Ioi (-d)) ≤ c) :
    T.Soft x μ r u (fun z => c * m z) := by
  intro H compact hs ε he
  have hn := measureReal_nonneg.trans hc
  have hp : 0 < c + 1 := by linarith
  have le : ε / (c + 1) ≤ ε := div_le_self he.le (by linarith)
  obtain ⟨v, n, lit, k, j⟩ := h.clip (compact.insert (pt x)) (insert_subset hx hs) (div_pos he hp)
  refine ⟨_, _, _, mul_le_mul_of_nonneg_left ?_ hn, film lit k hd hc, ?_⟩
  · linarith [(j x (mem_insert ..)).1]
  · intro z hz
    obtain ⟨a, b, p⟩ := j z (mem_insert_of_mem _ hz)
    have pos := (gap_nonneg ..).trans a
    rw [← mul_sub]
    exact ⟨b.trans le, (a.trans p).trans le, mul_nonneg hn pos, by
      linarith [(le_div_iff₀ hp).mp p]⟩

omit [IsAlgClosed K] in
lemma gap_product (x y : S A) (z w : S B) :
    gap (S.mul x z) (S.mul y w) ≤ gap x y + gap z w := by
  simpa using gap_triangle (S.mul x z) (S.mul y z) (S.mul y w)

lemma Soft.tensor (pass : T.Pass) (h : T.Soft x (μ.conv (displacement s (v x))) r u m)
    (k : T.Soft x (μ.conv (displacement r (u x))) s v n) :
    T.Soft x μ (S.mul r s) (fun z => S.mul (u z) (v z)) (m + n) := by
  intro H hc hs ε he
  obtain ⟨_, _, _, i, t, f⟩ := h H hc hs _ (half_pos he)
  obtain ⟨_, _, _, j, t', f'⟩ := k H hc hs _ (half_pos he)
  refine ⟨_, _, _, add_le_add i j, pass.tensor t t', fun z hz => ?_⟩
  obtain ⟨a, b, c, d⟩ := f z hz
  obtain ⟨a', b', c', d'⟩ := f' z hz
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, ← add_halves ε]
  exact ⟨(gap_product ..).trans (add_le_add a a'), (gap_product ..).trans (add_le_add b b'),
    add_nonneg c c', add_le_add d d'⟩

lemma Soft.strike {g : ℝ} (h : T.Soft x (Measure.dirac (-g)) r u m) :
    T.Soft x (Measure.dirac (-0)) (shift r g) u m := by
  intro H hc hs ε he
  obtain ⟨_, _, _, i, t, f⟩ := h H hc hs ε he
  refine ⟨_, _, _, i, ⟨t.lit, t.bill, ?_⟩, f⟩
  intro _ b hb s hx δ hd
  simpa only [tab_dirac, S.shift_mul, neg_neg, shift_zero] using
    t.approx (by infer_instance) b hb s hx δ hd

/-- Can try at every classical point with a uniform approximate
observable (the perturbed ticket valuation + bill). -/
private lemma wpsh_of_perturbed (tv : T.Valid) (f : K → ℝ)
    (h : ∀ x, pt x ∈ T.U → ∀ H, IsCompact H → H ⊆ T.U → ∀ ε : ℝ, 0 < ε → ∃ g : K → ℝ,
      (∀ y ∈ T.U, BoundedAt y g) ∧
      UpperSemicontinuousAt g x ∧
      (∀ z, pt z ∈ H → |g z - f z| ≤ ε) ∧
      (∀ b : Box K, T.study.Expandable b → b.set ⊆ T.U → pt x ∈ b.set →
        f x ≤ b.avg (extend g) (pt x))) : WPSHOn T.U f := by
  have ev {H : Box K} y (hy : y ∈ interior H.set) : ∀ᶠ z in y.cn, pt z ∈ H.set :=
    tendsto_pt_cn y (mem_interior_iff_mem_nhds.mp hy)
  have bdd y (hy : y ∈ T.U) : BoundedAt y f := by
    obtain ⟨H,v,j⟩ := exists_box (tv.isOpen.mem_nhds hy)
    obtain ⟨x, hx⟩ := (ev y v).exists
    obtain ⟨g, b, _, a, _⟩ := h x (j hx) _ H.isCompact j _ zero_lt_one
    obtain ⟨r, hr⟩ := b y hy
    refine ⟨1 + r, ?_⟩
    filter_upwards [ev y v, hr] with z hz hr
    rw [abs_le] at hr ⊢
    constructor <;> linarith [abs_le.mp (a z hz)]
  refine wpshOn_of_basis_classical tv.isOpen bdd ?_ ?_
  · intro x hx r hr
    obtain ⟨H,v,j⟩ := exists_box (tv.isOpen.mem_nhds hx)
    obtain ⟨g, _, u, a, _⟩ := h x hx _ H.isCompact j ((r - f x) / 4) (by linarith)
    have e := ev (pt x) v
    rw [cn_pt] at e
    have gx : g x < (f x + r) / 2 := by linarith [abs_le.mp (a x (interior_subset v))]
    filter_upwards [e, u _ gx] with z hz hu
    linarith [abs_le.mp (a z hz)]
  · intro y hy V hV
    obtain ⟨H,v,j⟩ := exists_box (tv.isOpen.mem_nhds hy)
    obtain ⟨b, hb, s, w⟩ := (tv.adm y (tv.sub hy)).expand _
      (inter_mem hV (isOpen_interior.mem_nhds v))
    have sub := (s.trans inter_subset_right).trans (interior_subset.trans j)
    refine ⟨b, mem_interior_iff_mem_nhds.mpr hb, s.trans inter_subset_left, ?_⟩
    intro x hx
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨g, k, _, a, test⟩ := h x (sub hx) _ H.isCompact j _ (half_pos he)
    refine (test b w sub hx).trans ?_
    calc
      _ ≤ b.avg (fun v => extend f v + ε) (pt x) := b.avg_le hx (fun v hv => by
        have vm := sub (b.bd_subset hv)
        apply (k v vm).extend_le
        filter_upwards [ev v (s (b.bd_subset hv)).2,
          (bdd v vm).eventually_lt (lt_add_of_pos_right _ (half_pos he))] with z hz hu
        linarith [abs_le.mp (a z hz)])
      _ = _ := by rw [b.avg_add, b.avg_const hx]

theorem soft_wpsh (tv : T.Valid) (pass : T.Pass)
    {G : K → S A} (hG : T.Pos G)
    (h : ∀ x, pt x ∈ T.U → ∃ (g : ℝ) (r : S A), shift r g ≤ G x ∧
      T.Soft x (Measure.dirac (-g)) r u m) :
    WPSHOn T.U (fun z => rk (u z ⊔ G z) + m z) := by
  apply wpsh_of_perturbed tv
  intro x hx H hc hs ε he
  obtain ⟨g, r, le, k⟩ := h x hx
  obtain ⟨v, n, p, i, t, a⟩ := k H hc hs _ (half_pos he)
  have reg := (t.lit.reg.sup hG.reg).rank
  refine ⟨fun z => rk (v z ⊔ G z) + n z, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨b, hb⟩ := reg.bounded y hy
    obtain ⟨d, hd⟩ := (t.bill y hy).boundedAt
    refine ⟨b + d, ?_⟩
    filter_upwards [hb, hd] with z hb hd
    exact (abs_add_le ..).trans (add_le_add (by simpa using hb) hd)
  · exact (reg.cont x hx).upperSemicontinuousAt.add (t.bill _ hx).upper_pt
  · intro z hz
    obtain ⟨b, c, d, e⟩ := a z hz
    have sub (X Y : S A) : rk (X ⊔ G z) - rk (Y ⊔ G z) ≤ gap X Y :=
      (sub_rk_le_gap ..).trans ((gap_sup₂ ..).trans (by simp))
    rw [abs_le]
    constructor <;> linarith [sub (u z) (v z), sub (v z) (u z)]
  · intro b hb s xmem
    refine (add_le_add le_rfl i).trans ?_
    simpa using pass.snapshot hb s xmem t le hG

end

section

open BF

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {T : Theater K (FB.system C)} {A B : Row (FB C)}
  {u : K → FB.system C A} {v : K → FB.system C B} {m n : K → ℝ}
  {x : K} {μ : Measure ℝ} {r : FB.system C A} {s : FB.system C B}

lemma Soft.image (pass : T.Repertoire) {f : K → Wire A B}
    (hf : T.Plays f) (ok : bring (f x) r s = s)
    (h : T.Soft x μ r u m) (k : T.Soft x μ s v n) :
    T.Soft x μ s (fun z => bring (f z) (u z) (v z)) (fun z => A.dim / B.dim * m z + n z) := by
  intro H hc hs ε he
  let d := A.dim / B.dim
  have dp : 0 < d := div_pos A.dim_pos B.dim_pos
  obtain ⟨_, _, _, i, t, a⟩ := h H hc hs _ (div_pos (half_pos he) dp)
  obtain ⟨_, _, _, j, t', a'⟩ := k H hc hs _ (half_pos he)
  have mk {p q} (hp : p ≤ ε/2/d) (hq : q ≤ ε/2) : d*p + q ≤ ε :=
    (add_le_add ((le_div_iff₀' dp).mp hp) hq).trans_eq (add_halves ε)
  refine ⟨_, _, _, add_le_add (mul_le_mul_of_nonneg_left i dp.le) j,
    pass.image hf ok t t', fun z hz => ?_⟩
  obtain ⟨b, c, l, e⟩ := a z hz
  obtain ⟨b', c', l', e'⟩ := a' z hz
  rw [add_sub_add_comm, ← mul_sub]
  exact ⟨(gap_bring ..).trans (mk b b'), (gap_bring ..).trans (mk c c'),
    add_nonneg (mul_nonneg dp.le l) l', mk e e'⟩

end

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
