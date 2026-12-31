module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Hidden.Cloud -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymBootstrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Stencil bounds by sampling

The `Plan.prod` kernel moves its two inputs
within a small phase box (time frozen); costs only a subpower.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

/-! ## Nodes and stencil sums -/

section
variable (K : Scale)

theorem cloud_card_pos [Cur] : 0 < (cloud K).card := /-impl-/
  Hidden.card_pos K

instance [Cur] : NeZero (cloud K).card :=
  ⟨(cloud_card_pos K).ne'⟩

theorem bd_card : K.Bd 0 (Nat.cast (R := ℝ) (cloud K).card) := /-impl-/
  Hidden.card K

theorem bd_wt (i : ℋ (Fin (cloud K).card)) : K.Bd 0 ((cloud K).wt i) := /-impl-/
  Hidden.wt K i

theorem bd_s (i : ℋ (Fin (cloud K).card)) : K.Bd 0 ((cloud K).s i) := /-impl-/
  (Hidden.node K i).fst

theorem bd_t (i : ℋ (Fin (cloud K).card)) : K.Bd 0 ((cloud K).t i) := /-impl-/
  (Hidden.node K i).snd

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Expectation doesn't increase cost; enough to bound at subpower nodes. -/
theorem bd_expect {m : ℝ} {f : ℋ (Pair → A)}
    (hf : ∀ w : ℋ Pair, K.Bd 0 w → K.Bd m (f w)) :
    K.Bd m (expect K f) := /-impl-/ by
  unfold expect
  apply Hidden.bd_sum
  · simpa only [Fintype.card_fin] using bd_card K
  · intro i
    exact ((bd_wt K i).smul (hf _ (Hidden.node K i))).mono (zero_add _).le

end

/-! ## The sample box -/

namespace Plan
variable {n : ℕ} [Dim n]
variable {P : Plan} {c : ℝ} {z y w : ℋ (Z n)}

theorem inBox_refl (P : Plan) (c : ℝ) (z : ℋ (Z n)) : P.inBox c z z := /-impl-/ by
  refine ⟨⟨0, .zero, Ev.all ?_⟩, Scale.Bd.zero.congr (Ev.all (sub_self _).symm)⟩
  intro; rw [Dim.lift_zero, add_zero]

theorem inBox.symm (h : P.inBox c z y) : P.inBox c y z := /-impl-/ by
  obtain ⟨⟨a, ha, e⟩, h⟩ := h
  refine ⟨⟨-a, ha.neg, ?_⟩, h.neg.congr (Ev.all (neg_sub ..))⟩
  evt [e]
  rw [e, Dim.lift_neg, add_neg_cancel_right]

theorem inBox.trans (h : P.inBox c z y) (h' : P.inBox c y w) : P.inBox c z w := /-impl-/ by
  obtain ⟨⟨a, ha, e⟩, h⟩ := h
  obtain ⟨⟨b, hb, f⟩, g⟩ := h'
  refine ⟨⟨a + b, ha.add hb, ?_⟩, (g.add h).congr (Ev.all (sub_add_sub_cancel ..))⟩
  evt [e, f]
  rw [f, e, Dim.lift_add, add_assoc]

theorem inBox.mono (h : P.inBox c z y) {c' : ℝ} (hc : c ≤ c') : P.inBox c' z y := /-impl-/
  ⟨h.1, h.2.mono (by gcongr)⟩

theorem inBox.fst (h : P.inBox c z y) : P.K.Bd (-P.d) (y.1 - z.1) := /-impl-/ by
  obtain ⟨a, ha, e⟩ := h.1
  refine (Scale.Bd.of_dom (ha.dom.clm (Dim.liftL (n := n)))).congr ?_
  evt [e]
  rw [e, Dim.liftL_apply, add_sub_cancel_left]

theorem inBox.snd (h : P.inBox c z y) : P.K.Bd (P.d + c) (y.2 - z.2) := h.2

theorem inBox.time {z y : ℋ Z4} (h : P.inBox c z y) : Ev (y.1 0 = z.1 0) := /-impl-/ by
  obtain ⟨a, _, e⟩ := h.1
  evt [e]
  rw [e]; exact add_zero _

theorem inBox_left (P : Plan) (z : ℋ (Z n)) {h : ℋ ℝ} {t : ℋ (X 3)}
    (hh : P.K.Bd c h) (ht : P.K.Bd 0 t) :
    P.inBox c z (P.left h z t) := /-impl-/
  ⟨(P.inBox_refl c z).1,
    ((((P.K.pow_mag P.d).bd.mul hh).smul ht).mono (add_zero _).le).congr
      (Ev.all (add_sub_cancel_left ..).symm)⟩

theorem inBox_right (P : Plan) (c : ℝ) (z : ℋ (Z n)) {s : ℋ (X 3)}
    (hs : P.K.Bd 0 s) : P.inBox c z (P.right z s) := /-impl-/
  ⟨⟨_, ((P.K.pow_mag (-P.d)).bd.smul hs).mono (add_zero _).le, Ev.all rfl⟩, (P.inBox_refl c z).2⟩

/-! ## Symbol costs on a box -/

variable {x k m m' : ℝ}

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {a a' : ℋ (Z n → A)}

theorem S.sym (ha : P.S c a z x k m) :
    P.K.g.Sym ⊤ a z
      (Sum.elim (fun _ => P.K.val ^ x) (fun _ => P.K.val ^ k)) (P.K.val ^ m) :=
  ha z (P.inBox_refl ..)

theorem S.move (ha : P.S c a z x k m) (h : P.inBox c z y) : P.S c a y x k m :=
  fun _ hh => ha _ (h.trans hh)

theorem S.shrink (ha : P.S c a z x k m) {c' : ℝ} (hc : c' ≤ c) : P.S c' a z x k m :=
  fun _ hh => ha _ (hh.mono hc)

theorem S.mono (ha : P.S c a z x k m) {x' k' : ℝ}
    (hx : x ≤ x') (hk : k ≤ k') (hm : m ≤ m') : P.S c a z x' k' m' := /-impl-/ by
  intro y hy
  refine ((ha y hy).mono (((P.K.pow_mag m).bd.mono hm).dom)).cost ?_
  rintro (i | i)
  · exact ((P.K.pow_mag x).bd.mono hx).dom
  · exact ((P.K.pow_mag k).bd.mono hk).dom

theorem S.weaken (ha : P.S c a z x k m) (hm : m ≤ m') : P.S c a z x k m' :=
  ha.mono le_rfl le_rfl hm

theorem S.bd (ha : P.S c a z x k m) : P.K.Bd m (a z) := /-impl-/
  .of_dom ha.sym.val

theorem S.add (ha : P.S c a z x k m) (ha' : P.S c a' z x k m) :
    P.S c (fun u => a u + a' u) z x k m := /-impl-/
  fun y h => (ha y h).add (ha' y h)

theorem S.sub (ha : P.S c a z x k m) (ha' : P.S c a' z x k m) :
    P.S c (fun u => a u - a' u) z x k m := /-impl-/
  fun y h => (ha y h).sub (ha' y h)

theorem S.pd (ha : P.S c a z x k m) (i : Fin n ⊕ Fin 3) :
    P.S c (StableAttractors.pd i a) z x k (m + Sum.elim (fun _ => x) (fun _ => k) i) := /-impl-/ by
  intro y hy
  simp only [fun [Cur] => Real.rpow_add P.K.pos]
  cases i with
  | inl i => exact (ha y hy).pd (.inl i) le_top
  | inr i => exact (ha y hy).pd (.inr i) le_top

theorem S.pdX (ha : P.S c a z x k m) (i : Fin n) :
    P.S c (StableAttractors.pd (.inl i) a) z x k (m + x) := ha.pd _

theorem S.pdK (ha : P.S c a z x k m) (i : Fin 3) :
    P.S c (StableAttractors.pd (.inr i) a) z x k (m + k) := ha.pd _

end

theorem S.csmul {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {a : ℋ (Z n → A)} (ha : P.S c a z x k m) {t : ℋ ℂ} (ht : P.K.Bd m' t) :
    P.S c (fun u => t • a u) z x k (m' + m) := /-impl-/ by
  intro y hy
  simp only [fun [Cur] => Real.rpow_add P.K.pos]
  exact (Gauge.Sym.const ht.dom).smul (ha y hy)

variable {A B C : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup C] [NormedSpace ℂ C]
  [Join A B C] [Join.OK A B C]
variable {a : ℋ (Z n → A)} {b : ℋ (Z n → B)} {h : ℋ ℝ}

theorem S.join (ha : P.S c a z x k m) (hb : P.S c b z x k m') :
    P.S c (fun u => Join.m (a u) (b u)) z x k (m + m') := /-impl-/ by
  intro y hy
  simp only [← Join.mapReal_apply, fun [Cur] => Real.rpow_add P.K.pos]
  exact (ha y hy).bilinear (hb y hy) Join.mapReal

/-- Sup bound by sampling. -/
theorem prod_bd (P : Plan) (hh : P.K.Bd c h)
    (ha : ∀ y : ℋ (Z n), P.inBox c z y → P.K.Bd m (a y))
    (hb : ∀ y : ℋ (Z n), P.inBox c z y → P.K.Bd m' (b y)) :
    P.K.Bd (m + m') (P.prod h a b z) := /-impl-/ by
  simp only [prod_eq]
  apply bd_expect
  intro w hw
  apply Scale.Bd.of_dom
  simp only [← Join.mapReal_apply, fun [Cur] => Real.rpow_add P.K.pos]
  exact (ha _ (P.inBox_left z hh hw.snd)).dom.bilinear
    (hb _ (P.inBox_right c z hw.fst)).dom Join.mapReal

-- begin internal

/-!
## A Leibniz rule upgrade principle

Both for the stencil product and later its expansion remainder, we
upgrade pointwise estimates to symbol estimates via respective Leibniz
formulas (exact on germs).
-/

variable {x' k' : ℝ}

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] {i : ι} {p : E}

/-- `PD` with two summands on the right. -/
private def Rule (i : ι) (p : E) (f u v : E → A) :=
  PD i f p (fun x => u x + v x)

private theorem Rule.sum {κ : Type} {s : Finset κ} {f u v : κ → E → A}
    (h : ∀ j ∈ s, Rule i p (f j) (u j) (v j)) :
    Rule i p (fun x => ∑ j ∈ s, f j x) (fun x => ∑ j ∈ s, u j x) (fun x => ∑ j ∈ s, v j x) := by
  simp only [Rule, ← Finset.sum_add_distrib]
  exact PD.sum h

private theorem Rule.smul {f u v : E → A} (h : Rule i p f u v) (t : ℂ) :
    Rule i p (fun x => t • f x) (fun x => t • u x) (fun x => t • v x) := by
  simp only [Rule, ← smul_add]
  exact PD.const_smul h

private theorem Rule.sub {f g u v u' v' : E → A} (h : Rule i p f u v) (h' : Rule i p g u' v') :
    Rule i p (fun x => f x - g x) (fun x => u x - u' x) (fun x => v x - v' x) := by
  simp only [Rule, sub_add_sub_comm]
  exact PD.sub h h'

private theorem Rule.join {f u : E → A} {g v : E → B} (h : PD i f p u) (h' : PD i g p v) :
    Rule i p (fun x => Join.m (f x) (g x))
      (fun x => Join.m (u x) (g x)) (fun x => Join.m (f x) (v x)) := by
  simp only [Rule, ← Join.mapReal_apply]
  -- Generalize before applying the real bilinear product rule to simplify unification.
  generalize Join.mapReal (A := A) (B := B) = T
  exact (h.clm T).eval h'

end

omit [Join A B C] [Join.OK A B C] in
/-- For a given operation `F` and slopes, to obtain symbol estimates
(output slopes max of input slopes; cost sum plus offset `e`), it suffices
to check `test` on input symbols of all costs: the pointwise estimate at
`z` for `F`, and the Leibniz formula on neighborhoods of `z`.

Indeed, induct on the output order; for order `r` use the estimates at
orders `< r` for each partial derivative, obtained using the Leibniz
formula and the induction hypothesis with a differentiated input. -/
private theorem upgrade
    (F : ℋ ((Z n → A) → (Z n → B) → Z n → C)) (e : ℝ)
    (test : ∀ {a : ℋ (Z n → A)} {b : ℋ (Z n → B)} {m m' : ℝ},
      P.S c a z x k m → P.S c b z x' k' m' →
      P.K.Bd (m + m' + e) (F a b z) ∧
        ∀ i, Ev (Rule i z (F a b) (F (pd i a) b) (F a (pd i b))))
    (ha : P.S c a z x k m) (hb : P.S c b z x' k' m') :
    P.K.g.Sym ⊤ (F a b) z
      (Sum.elim (fun _ => P.K.val ^ max x x') (fun _ => P.K.val ^ max k k'))
      (P.K.val ^ (m + m' + e)) := by
  generalize (⊤ : ℕ∞) = r
  induction r using WellFoundedLT.induction generalizing a b m m' with
  | _ r ih =>
    obtain ⟨h0, h1⟩ := test ha hb
    refine Gauge.Drift.sym (.bootstrap ?_ ?_) h0.dom
    · exact (h1 (.inr 0)).mono fun h =>
        (h.reg.eventually (by simp)).mono fun _ hy => CAt.diff1 hy
    intro d hd _ i
    let fee := Sum.elim (fun _ => max x x') (fun _ => max k k') i
    have ha' := (ha.pd i).weaken (m' := m + fee) (add_le_add le_rfl (by
      cases i <;> exact le_max_left ..))
    have hb' := (hb.pd i).weaken (m' := m' + fee) (add_le_add le_rfl (by
      cases i <;> exact le_max_right ..))
    have ga := ih d hd ha' hb
    have gb := ih d hd ha hb'
    rw [show m + fee + m' + e = m + m' + e + fee by ring] at ga
    rw [show m + (m' + fee) + e = m + m' + e + fee by ring] at gb
    have hg := (ga.add gb).congr ((h1 i).mono PD.ev)
    simp only [fun [Cur] => Real.rpow_add P.K.pos] at hg ⊢
    cases i <;> exact hg

/-! ## The stencil product -/

omit [Dim n] in
private theorem sample_pd {τ : Z n → Z n} {p : Z n} {f : Z n → A}
    (h : CAt 1 f (τ p)) (e : ∀ y, τ y = y + τ 0) (i : Fin n ⊕ Fin 3) :
    PD i (fun y => f (τ y)) p (fun y => pd i f (τ y)) := by
  rw [e] at h
  rw [funext e, ← pd_comp_add_right]
  exact PD.leaf (h.comp p (by fun_prop))

private theorem prod_rule (ha : P.S c a z x k m) (hb : P.S c b z x' k' m')
    (hh : P.K.Bd c h) (i : Fin n ⊕ Fin 3) :
    Ev (Rule i z (P.prod h a b) (P.prod h (pd i a) b) (P.prod h a (pd i b))) := by
  have hc : Ev (∀ j : Fin (cloud P.K).card,
      CAt 1 a (P.left h z ((cloud P.K).t j)) ∧ CAt 1 b (P.right z ((cloud P.K).s j))) :=
    Ev.forall_dep.mpr fun j =>
      ((ha _ (P.inBox_left z hh (bd_t P.K j))).uc 1 le_top).and
        ((hb _ (P.inBox_right c z (bd_s P.K j))).uc 1 le_top)
  evt [hc]
  unfold prod
  refine Rule.sum fun j _ => Rule.smul (Rule.join (sample_pd (hc j).1 ?_ i)
    (sample_pd (hc j).2 ?_ i)) _
    <;> simp [Prod.mk_add_mk]

-- end internal

/-! ## Product estimates and differentiation -/

/-- Jet bounds by sampling (no slope restrictions). -/
theorem S.prod (ha : P.S c a z x k m) (hb : P.S c b z x k m') (hh : P.K.Bd c h) :
    P.S c (P.prod h a b) z x k (m + m') := /-impl-/ by
  intro y hy
  have q := upgrade (z := y) (P.prod h) 0 ?_ (ha.move hy) (hb.move hy)
  · simpa only [max_self, add_zero] using q
  · intro a b m m' ha hb
    rw [add_zero]
    exact ⟨P.prod_bd hh (fun _ e => (ha.move e).bd) (fun _ e => (hb.move e).bd),
      prod_rule ha hb hh⟩

/-- Leibniz in the phase-space arguments, exact on neighborhoods. -/
theorem S.pd_prod_nhds (ha : P.S c a z x k m) {x' k' : ℝ}
    (hb : P.S c b z x' k' m') (hh : P.K.Bd c h) (i : Fin n ⊕ Fin 3) :
    Ev (StableAttractors.pd i (P.prod h a b) =ᶠ[nhds z]
      (fun u => P.prod h (StableAttractors.pd i a) b u + P.prod h a (StableAttractors.pd i b) u)) := /-impl-/
  (prod_rule ha hb hh i).mono PD.ev

theorem S.pd_prod (ha : P.S c a z x k m) {x' k' : ℝ}
    (hb : P.S c b z x' k' m') (hh : P.K.Bd c h) (i : Fin n ⊕ Fin 3) :
    Ev (StableAttractors.pd i (P.prod h a b) z =
      P.prod h (StableAttractors.pd i a) b z + P.prod h a (StableAttractors.pd i b) z) :=
  (ha.pd_prod_nhds hb hh i).mono fun h => h.self_of_nhds

end Plan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS
