module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Moves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ProjImpl


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open WittVector

variable {p : Nat.Primes}

def WDepth {A : Type*} [NormedCommRing A] (k : ℕ) (w b : ℝ) (x : WittVector p A) : Prop :=
  ∀ i < k, Deep (((p:ℝ)^i * w)*b) (x.coeff i)

variable {A : BandAlg (CPlus p)} {x y : WittVector p A} {k : ℕ} {w a b : ℝ}

namespace BandAlg

variable (A)

lemma teich_mul_coeff (r : A) (x : WittVector p A) (i : ℕ) :
    (teichmuller p r * x).coeff i = r ^ ((p:ℕ)^i) * x.coeff i := by
  let y := WittVector.mk (p:ℕ) (fun i => r ^ ((p:ℕ)^i) * x.coeff i)
  suffices h : teichmuller p r * x = y by rw [h]; rfl
  apply A.wext; intro n
  rw [map_mul, ghostComponent_teichmuller, ghostComponent_apply, aeval_wittPolynomial,
    ghostComponent_apply, aeval_wittPolynomial, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [y, coeff_mk, mul_pow, ← pow_mul, ← pow_add,
    Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  ring

def wash (c : ℝ) : WittVector p A →+ WittVector p A :=
  AddMonoidHom.mulLeft (teichmuller p (algebraMap _ _ (Ink.hue p (-c))))

lemma wProj_wash (P : Page) (U : Cell) (c : ℝ) (x : WittVector p A) :
    A.wProj P U (A.wash c x) = A.wash c (A.wProj P U x) := by
  apply A.wext; intro i
  simp [wash, ghost_wProj, ghostComponent_teichmuller,
    ← map_pow, ← Algebra.smul_def, proj_smul]

lemma wash_coeff_le (c : ℝ) (x : WittVector p A) (i : ℕ) :
    ‖(A.wash c x).coeff i‖ ≤ 1 ↔ Deep ((p:ℝ)^i * c) (x.coeff i) := by
  change ‖(teichmuller p _ * x).coeff i‖ ≤ 1 ↔ _
  rw [teich_mul_coeff, ← map_pow, ← Ink.hue_nat_mul,
    ← Algebra.smul_def, norm_smul, Ink.norm_hue, Nat.cast_pow, mul_neg, neg_neg, Deep,
    Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]

end BandAlg

namespace WDepth

lemma iff :
    WDepth k w b x ↔ ∃ y : WittVector p (BallRing A),
      WQuiet k (A.wash (w*b) x - map (ballRing A).subtype y) := by
  simp only [wQuiet_sub, WDepth, map_coeff, mul_assoc, ← A.wash_coeff_le]
  constructor
  · intro h
    refine ⟨mk p (fun i => if hi : i < k then ⟨_,h i hi⟩ else 0), ?_⟩
    intro i hi
    rw [coeff_mk, _root_.dite_eq_left hi]; rfl
  · rintro ⟨y,hy⟩ i hi
    rw [hy i hi]
    exact (y.coeff i).prop
@[simp] lemma zero : WDepth k w b (0 : WittVector p A) := by simp [WDepth]

lemma take (h : WDepth k w b x) {m : ℕ} (le : m ≤ k) : WDepth m w b x :=
  fun i hi => h i (hi.trans_le le)

lemma mono (h : WDepth k w b x) (hw : 0 ≤ w) (le : a ≤ b) : WDepth k w a x :=
  fun i hi => (h i hi).mono (mul_le_mul_of_nonneg_left le (by positivity))

lemma add (h : WDepth k w b x) (g : WDepth k w b y) : WDepth k w b (x+y) := by
  obtain ⟨x',hx⟩ := iff.mp h
  obtain ⟨y',hy⟩ := iff.mp g
  exact iff.mpr ⟨x'+y', by rw [map_add, map_add, add_sub_add_comm]; exact hx.add hy⟩

lemma neg (h : WDepth k w b x) : WDepth k w b (-x) := by
  obtain ⟨x',hx⟩ := iff.mp h
  exact iff.mpr ⟨-x', by rw [map_neg, map_neg, neg_sub_neg, ← neg_sub]; exact hx.neg⟩

lemma sub (h : WDepth k w b x) (g : WDepth k w b y) : WDepth k w b (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → WittVector p A}
    (h : ∀ i ∈ s, WDepth k w b (f i)) :
    WDepth k w b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma proj (h : WDepth k w b x) (P : Page) (U : Cell) :
    WDepth k w b (A.wProj P U x) := by
  obtain ⟨x',hx⟩ := iff.mp h
  refine iff.mpr ⟨A.wbProj P U x', ?_⟩
  rw [← A.wProj_wash, A.map_wbProj, ← map_sub]
  exact hx.proj P U

variable {P : Page} {U V : Cell}

lemma proj_mono (h : WDepth k w b (A.wProj P U x)) (le : V ≤ U) :
    WDepth k w b (A.wProj P V x) := by
  rw [← A.wProj_mono P le]
  exact h.proj P V

lemma step (h : WDepth k w b x) (g : Deep (((p:ℝ)^k * w)*b) (x.coeff k)) :
    WDepth (k+1) w b x := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact h i lt
  · exact g

lemma proj_coeff_sub (h : WDepth k w b x) (P : Page) (U : Cell) :
    Deep (((p:ℝ)^k * w)*b)
      ((A.wProj P U x).coeff k - A.pr.proj P (U.dilate ((p:ℝ)^k)) (x.coeff k)) := by
  let y := mk (p:ℕ) (fun i => if i < k then x.coeff i else 0)
  have e : y.coeff k = 0 := _root_.ite_eq_right (lt_irrefl k)
  have eq (i) (hi : i < k) : y.coeff i = x.coeff i := _root_.ite_eq_left hi
  have hy : WDepth (k+1) w b y :=
    step (fun i hi => (eq i hi).symm ▸ h i hi) (by simp [e])
  have q : WQuiet k (x-y) := wQuiet_sub.mpr fun i hi => (eq i hi).symm
  have qp := q.proj P U
  rw [map_sub] at qp
  have hp := q.coeff_proj P U
  rw [q.coeff_of_sub, e, sub_zero, map_sub, qp.coeff_of_sub] at hp
  rw [← hp, sub_sub_cancel]
  exact hy.proj P U k (by omega)

lemma proj_step (h : WDepth k w b x) :
    WDepth (k+1) w b (A.wProj P U x) ↔ Deep (((p:ℝ)^k * w)*b)
      (A.pr.proj P (U.dilate ((p:ℝ)^k)) (x.coeff k)) := by
  rw [← (h.proj_coeff_sub P U).iff_of_sub]
  exact ⟨fun g => g k (by omega), (h.proj P U).step⟩

end WDepth

namespace BandAlg

open Font

variable (A) (P : Page) (U : Cell)

lemma deep_wProj (x : Font p A) {h : ℕ}
    (hb : ((p:ℝ)^k * wScale p h) * b ≤ Real.log p) :
    Deep (((p:ℝ)^k * wScale p h) * b)
      ((A.wProj P (U.dilate (wScale p h)) (liftW h x)).coeff k) ↔
      Deep b ((A.fontProj P U x).digit k) :=
  A.deep_wProj_aux P U (A.ghost_fontProj P U x) h k hb

lemma wDepth_proj (x : Font p A) {h : ℕ} (hb : wPrecise p h k b) :
    WDepth k (wScale p h) b (A.wProj P (U.dilate (wScale p h)) (liftW h x)) ↔
    Depth k b (A.fontProj P U x) :=
  forall_congr' fun i => forall_congr' fun hi => A.deep_wProj P U x (hb i hi)

lemma wcoeff_formula (x : WittVector p A) (n : ℕ) :
    x.coeff n = ((p : CPlus p)^n)⁻¹ • (ghostComponent n x -
      ∑ i ∈ Finset.range n, (p : CPlus p)^i • (x.coeff i)^((p:ℕ)^(n-i))) := by
  have hp : (p : CPlus p) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  apply smul_right_injective A (pow_ne_zero n hp)
  beta_reduce
  rw [smul_inv_smul₀ (pow_ne_zero n hp), ghostComponent_apply, aeval_wittPolynomial,
    Finset.sum_range_succ]
  simp [Algebra.smul_def]

end BandAlg

namespace Shuttle

variable {B : BandAlg (CPlus p)} (s : Shuttle A B) {z : WittVector p B} {t : ℝ}

lemma rel_wcoeff
    (h : ∀ i < k, s.Rel (((p:ℝ)^i * w)*t) (ghostComponent i x) (ghostComponent i z)) :
    ∀ i < k, s.Rel (((p:ℝ)^i * w)*t) (x.coeff i) (z.coeff i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [A.wcoeff_formula x i, B.wcoeff_formula z i]
    refine s.smul _ (s.sub (h i hi) (s.sum ?_))
    intro j hj
    rw [Finset.mem_range] at hj
    apply s.smul
    simpa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le] using
      s.pow (ih j hj (hj.trans hi)) ((p:ℕ)^(i-j))

lemma wDepth
    (h : ∀ i < k, s.Rel (((p:ℝ)^i * w)*t) (ghostComponent i x) (ghostComponent i z))
    (hx : WDepth k w b x) :
    WDepth k w (b-t) z := by
  intro i hi
  rw [mul_sub]
  exact s.loss (s.rel_wcoeff h i hi) (hx i hi)


open scoped RealInnerProductSpace

lemma rel_wProj {P : Page} {d : Plane} {U : Cell}
    (h : ∀ i < k, ∀ V : Cell, ∀ c : ℝ, (∀ q ∈ V, ⟪d,q⟫ ≤ c) →
      s.Rel c (A.pr.proj P V (ghostComponent i x)) (B.pr.proj P V (ghostComponent i z)))
    (hw : 0 < w) (bound : ∀ q ∈ U, ⟪d,q⟫ ≤ t) :
    ∀ i < k, s.Rel (((p:ℝ)^i * w)*t) ((A.wProj P (U.dilate w) x).coeff i)
      ((B.wProj P (U.dilate w) z).coeff i) := by
  apply s.rel_wcoeff
  intro i hi
  rw [A.ghost_wProj, B.ghost_wProj, ← Cell.dilate_mul]
  apply h i hi
  intro q hq
  have h1 := bound _ (Cell.mem_dilate.mp hq)
  rw [real_inner_smul_right] at h1
  exact (inv_mul_le_iff₀ (mul_pos (pow_pos (Ink.p_pos _) i) hw)).mp h1

lemma wDepth_proj {P : Page} {d : Plane} {U : Cell}
    (h : ∀ i < k, ∀ V : Cell, ∀ c : ℝ, (∀ q ∈ V, ⟪d,q⟫ ≤ c) →
      s.Rel c (A.pr.proj P V (ghostComponent i x)) (B.pr.proj P V (ghostComponent i z)))
    (hw : 0 < w) (bound : ∀ q ∈ U, ⟪d,q⟫ ≤ t) (hx : WDepth k w b x) :
    WDepth k w (b-t) (B.wProj P (U.dilate w) z) := by
  intro i hi
  rw [mul_sub]
  exact s.loss (s.rel_wProj h hw bound i hi) (hx.proj P _ i hi)

end Shuttle

variable {D : Type}

namespace Font

/-- The input signal before listening. -/
def lifts (h : ℕ) (x : D → Ink p) : WittVector p (D → CPlus p) :=
  mk p (fun i d => (liftW h (x d)).coeff i)

end Font

namespace Listener

open Font

lemma liftW_font (l : Listener D A) (h : ℕ) (x : D → Ink p) :
    liftW h (l.font x) = map l.toRingHom (lifts h x) :=
  WittVector.ext fun i => by rw [coeff_liftW]; exact l.sharp_digit_font ..

lemma exists_wProj_word (x : WittVector p (D → CPlus p)) (P : Page) (U : Cell) (i : ℕ) :
    ∃ w : TestWord (CPlus p) D, ∀ {B : BandAlg (CPlus p)} (l : Listener D B),
      (B.wProj P U (map l.toRingHom x)).coeff i = l.hear w := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have : Nonempty (TestWord (CPlus p) D) := ⟨.const 0⟩
    choose! w hw using ih
    refine ⟨.smul ((p : CPlus p)^i)⁻¹ (.sub
      (.proj P (U.dilate ((p:ℝ)^i)) (.atom (ghostComponent i x)))
      (.sum (Finset.range i) (fun j => .smul ((p : CPlus p)^j) (.pow (w j) ((p:ℕ)^(i-j)))))), ?_⟩
    intro B l
    rw [B.wcoeff_formula _ i, B.ghost_wProj, ghost_map, toRingHom_apply, hear_smul, hear_sub,
      hear_proj, hear_atom, hear_sum]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by rw [hear_smul, hear_pow, hw j (Finset.mem_range.mp hj)]

open scoped RealInnerProductSpace

lemma Moves.deep_wProj {B : BandAlg (CPlus p)} {l : Listener D A} {l' : Listener D B}
    {d : Plane} (h : Moves d l l')
    {P : Page} {U : Cell} {i : ℕ} {t : ℝ} {x : WittVector p (D → CPlus p)}
    (hw : 0 < w) (bound : ∀ q ∈ U, ⟪d,q⟫ ≤ t)
    (hx : Deep (((p:ℝ)^i * w)*b)
      ((A.wProj P (U.dilate w) (map l.toRingHom x)).coeff i)) :
    Deep (((p:ℝ)^i * w)*(b-t))
      ((B.wProj P (U.dilate w) (map l'.toRingHom x)).coeff i) := by
  obtain ⟨s,hs⟩ := h
  rw [mul_sub]
  refine s.loss (s.rel_wProj ?_ hw bound i (Nat.lt_succ_self i)) hx
  intro j _ V c hv
  rw [ghost_map, ghost_map]
  exact hs _ P V c hv

end Listener

open Font

theorem DigitProbe.nonempty_impl (x : D → Ink p) (P : Page) (U : Cell) (i : ℕ) (b : ℝ) :
    Nonempty (DigitProbe x P U i b) := by
  obtain ⟨h,hb⟩ := exists_wPrecise p (i+1) b
  obtain ⟨z,hz⟩ := Listener.exists_wProj_word (lifts h x) P (U.dilate (wScale p h)) i
  refine ⟨{
    w := (p:ℝ)^i * wScale p h
    pos := mul_pos (pow_pos (Ink.p_pos _) _) (wScale_pos ..)
    word := z
    support := ?_
    deep := ?_
    refine_cell := ?_
    move := ?_
  }⟩
  · intro B l
    rw [← hz, Cell.dilate_mul, B.wProj_support]
  · intro B l c hc
    rw [← hz, ← l.liftW_font]
    exact B.deep_wProj P U _ (hb.mono le_rfl hc i (Nat.lt_succ_self _))
  · intro B l c V hc le hx hy
    rw [← B.wDepth_proj P U _ (hb.mono i.le_succ hc)] at hx
    rw [← B.wDepth_proj P V _ (hb.mono le_rfl hc)] at hy
    rw [← hz, ← l.liftW_font, Cell.dilate_mul, ← hx.proj_step, B.wProj_mono]
    · exact hy
    · exact Cell.dilate_mono le _
  · intro B C l l' d c t m bound
    rw [← hz, ← hz]
    exact m.deep_wProj (wScale_pos ..) bound

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
