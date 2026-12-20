module
public import OAI.NumberTheory.BSD.C08.Gain.API
public import OAI.NumberTheory.BSD.C08.Core.GermAPI
import OAI.NumberTheory.BSD.C08.Core.GermTensor
import OAI.NumberTheory.BSD.C08.Core.UPTensorCheap
import OAI.NumberTheory.BSD.C07.Profile.Approx
import OAI.NumberTheory.BSD.C03.Grid.Basic
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.C09.Rect
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory Topology

namespace OAI.NumberTheory.BSD.Kernel.Gain

open Profile

section Preparation

variable {G : PhaseGroup}

/-- Mass plus surface charge; monotone for pointwise order, additive
on disjoint joins. Not necessarily continuous for L¹. -/
def charge (F P : Profile G) : ℝ :=
  P.mass + F.height * (κ G).real P.patch

lemma charge_nonneg (F P : Profile G) : 0 ≤ charge F P :=
  add_nonneg P.mass_nonneg (mul_nonneg F.height_nonneg measureReal_nonneg)

lemma charge_mono (F : Profile G) : Monotone (charge F) := by
  intro P Q h
  exact add_le_add (mass_mono h) (mul_le_mul_of_nonneg_left
    (measureReal_mono (patch_mono h) (Q.patch.finite _)) F.height_nonneg)

lemma charge_zero (F : Profile G) : charge F 0 = 0 := by simp [charge]

lemma charge_sup (F : Profile G) {P Q : Profile G} (h : Disjoint P Q) :
    charge F (P ⊔ Q) = charge F P + charge F Q := by
  have m := mass_sup_add_mass_inf P Q
  rw [show P ⊓ Q = 0 from h.eq_bot, mass_zero] at m
  unfold charge
  rw [patch_sup, BCell.coe_sup, measureReal_union
    ((BCell.disjoint_coe ..).mpr ((P.disjoint_patch Q).mpr h))
    Q.patch.measurableSet (P.patch.finite _) (Q.patch.finite _)]
  cash only [m]

lemma charge_box (F : Profile G) (V : BCell (Z G)) {t : ℝ} (ht : 0 < t) :
    charge F (box V t) = (F.height + t) * (κ G).real V := by
  rw [charge, V.box_mass ht.le, V.patch_box ht]
  ring

/-- The comass density of F based at u. -/
def weight (F : Profile G) (u : Z G) : Profile G :=
  (F.mulCont Z.freq Z.continuous_freq Z.freq_nonneg).tl u⁻¹

lemma weight_apply (F : Profile G) (u θ : Z G) :
    weight F u θ = (u*θ).freq * F (u*θ) := by rw [weight, tl_apply, inv_inv]; rfl

lemma mass_weight (F : Profile G) (u : Z G) :
    (weight F u).mass = F.comass := by rw [weight, mass_tl]; rfl

lemma continuous_weight {F : Profile G} (hc : Continuous F) (u : Z G) :
    Continuous (weight F u) :=
  (Z.continuous_freq.mul hc).comp (continuous_const.mul continuous_id')

structure Mesh (F : Profile G) (H : ℝ) where
  α : Profile G
  β : Profile G
  d : ℝ
  pos : 0 < d
  contA : Continuous α
  contB : Continuous β
  subA : α ≤ F
  subB : β ≤ α
  /-- Uniform pointwise slack in both directions. -/
  slack (x y : Z G) (t : ℝ) : 0 < β x → dist x y ≤ d → 0 ≤ t → t ≤ H →
    α x ≤ F y ∧
    y.freq * (α x + t) ≤ x.freq * (F x + t) ∧
    x.freq * β x ≤ y.freq * (α x - d)

private lemma cushion {F : Profile G} (hF : F.Lsc) {r : ℝ} (hr : r < F.comass) :
    ∃ A : Profile G, ∃ δ > 0, Continuous A ∧ A ≤ F ∧ r < A.comass ∧
      ∀ x y, 0 < A x → dist x y ≤ δ → A x + δ ≤ F y := by
  obtain ⟨Q, -, hc, hle, hq, -, hi⟩ := hF.exists_exhaustion
  have ht : Tendsto (fun n => (Q n).comass) atTop (𝓝 F.comass) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (Q n).integrable_freq.aestronglyMeasurable)
      F.integrable_freq (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        cash only [x.freq_pos, hle n x, (Q n).nonneg x])
      (Eventually.of_forall fun x => (hq x).const_mul _)
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hr)).exists
  obtain ⟨d, hd, hh⟩ := hi n
  exact ⟨Q n, d, hd, hc n, hle n, hn, hh⟩

lemma exists_mesh {F : Profile G} (hF : F.Lsc) (H : ℝ) {r : ℝ} (hr : r < F.comass) :
    ∃ m : Mesh F H, r < m.β.comass := by
  obtain ⟨A, a, ha, cA, hA, hrA, hiA⟩ := cushion hF hr
  obtain ⟨B, b, hb, cB, hB, hrB, hiB⟩ := cushion cA.lowerSemicontinuous hrA
  let ε := min a (b/2)
  have he : 0 < ε := lt_min ha (half_pos hb)
  obtain ⟨d, hd, hm⟩ := Z.exists_freq_mesh G (F.height + H) he
  refine ⟨⟨A, B, min d ε, lt_min hd he, cA, cB, hA, hB, ?_⟩, hrB⟩
  intro x y t hx hxy ht htH
  have bax := hB x
  have ax := hx.trans_le bax
  have bound := (hA x).trans (F.le_height x)
  have ha' := hiA x x ax (by rw [dist_self]; exact ha.le)
  have hb' := hiB x x hx (by rw [dist_self]; exact hb.le)
  have dxy := (le_min_iff.mp hxy).1
  refine ⟨?_, ?_, ?_⟩
  · cash only [ha, hiA x y ax (by cash only [hxy])]
  · apply le_trans (hm ((dist_comm y x).le.trans dxy) (add_nonneg ax.le ht) (add_le_add bound htH))
    cash only [ha', x.freq_nonneg]
  · apply le_trans (hm dxy hx.le (by cash only [bax, bound, ht, htH]))
    cash only [hb', y.freq_nonneg]

variable {F : Profile G} {H : ℝ}

/-- Choice of the high box and long duration for all steps in a cell. -/
lemma Mesh.long (m : Mesh F H) {V : BCell (Z G)} {t : ℝ} {u θ : Z G}
    (hd : V.diam ≤ m.d) (ht : 0 < t) (htH : t ≤ H)
    (hu : u ∈ V) (hs : 0 < weight m.β u θ) :
    0 < F (u*θ) ∧
    ∃ L : Profile G, ∃ b : ℝ, L ≤ F ∧ weight m.β u θ ≤ b ∧
      b ≤ (u*θ).freq * (F (u*θ) + t) ∧
      b * L.mass ≤ weight m.α u θ * charge F (box V t) ∧
      ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ ≤ t → 0 ≤ t₁ → t₁ ≤ t₀ + m.d →
        ∀ y, 0 < (box V t₁).tr θ y →
          y.freq * (L y + (box V t₀).tr θ y) ≤ b ∧
          weight m.β u θ ≤ y.freq * (L y + (box V t₀).tr θ y - (box V t₁).tr θ y) := by
  rw [weight_apply] at hs
  simp only [weight_apply, charge_box F V ht, tr_apply]
  let x := u*θ
  have hx := pos_of_mul_pos_right hs x.freq_nonneg
  have hxf := (m.subB x).trans (m.subA x)
  have ha := m.α.nonneg x
  have h y (hy : y * θ⁻¹ ∈ V) := m.slack x y t hx
    (by simpa [x] using ((dist_mul_right u (y * θ⁻¹) θ).le.trans
      ((BCell.dist_le_diam hu hy).trans hd))) ht.le htH
  refine ⟨hx.trans_le hxf, (box V (m.α x)).tr θ, _, ?_, ?_, le_rfl, ?_, ?_⟩
  · intro y
    rw [tr_apply]
    by_cases hy : y * θ⁻¹ ∈ V
    · rw [V.box_of_mem ha hy]
      exact (h y hy).1
    · rw [V.box_of_notMem hy]
      exact F.nonneg _
  · cash only [x.freq_nonneg, hxf, ht]
  · rw [mass_tr, V.box_mass ha]
    cash only [F.le_height x, x.freq_nonneg, ha, @measureReal_nonneg _ _ (κ G) V]
  · intro t₀ t₁ h0 h0t h1 h10 y pos
    have hy := box_on _ _ pos.ne'
    rw [tr_apply, V.box_of_mem ha hy, V.box_of_mem h0 hy, V.box_of_mem h1 hy]
    obtain ⟨-, h', h''⟩ := h y hy
    constructor
    · cash only [y.freq_nonneg, h', h0t]
    · cash only [y.freq_nonneg, h'', h10]

/-! ## Data-independent reduction to cells -/

variable {U : Type*} [RankLat U] (D : Degree U)

/-- The inequality attaining coefficient x at cost c, for a given test T,
on all good starting cuts below a ceiling h. -/
def Result (h : U) (T : U) (x c : ℝ) : Prop :=
  ∀ Y, D.reg Y → Y ≤ h → D.reg (Y ⊓ T) ∧
    D.d Y + x * len Y ≤ D.d (Y ⊓ T) + x * len (Y ⊓ T) + c

lemma result_top (h : U) (x : ℝ) : Result D h ⊤ x 0 :=
  fun _ hr _ => by rw [inf_top_eq, add_zero]; exact ⟨hr, le_rfl⟩

variable {D} {h T S : U} {x y a b : ℝ}

lemma Result.inf (h₁ : Result D h T x a) (h₂ : Result D h S x b) :
    Result D h (T ⊓ S) x (a + b) := by
  intro Y hr hy
  obtain ⟨hr₁, he₁⟩ := h₁ Y hr hy
  obtain ⟨hr₂, he₂⟩ := h₂ _ hr₁ (inf_le_left.trans hy)
  rw [← inf_assoc]
  exact ⟨hr₂, by cash only [he₁, he₂]⟩

lemma Result.weaken (h₁ : Result D h T x a) (hy : y ≤ x) (hb : a ≤ b) :
    Result D h T y b := by
  intro Y hr hh
  obtain ⟨hr', e⟩ := h₁ Y hr hh
  exact ⟨hr', by cash only [e, hy, hb, len_mono (inf_le_left (a := Y) (b := T))]⟩

lemma closed_result (hd : D.Closed) {X : Type*} [TopologicalSpace X]
    {t : X → U} {f : X → ℝ} (ht : Continuous t) (hf : Continuous f) (c : ℝ) :
    IsClosed {x | Result D h (t x) (f x) c} := by
  simp only [Result, Set.ofPred_forall]
  refine isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  simp only [← sub_le_iff_le_add]
  exact hd.isClosed.preimage ((continuous_const.inf ht).prodMk
    (((continuous_const.add (hf.mul continuous_const)).sub continuous_const).sub
      (hf.mul (continuous_len.comp (continuous_const.inf ht)))))

/-- Reduction to test profiles that are single cells of controlled diameter.

Fix a mesh. The hypothesis would suffice, without worsening relative
cost, to handle any disjoint union of such boxes under P. Pass to P itself
by closure in L¹ and monotonicity of cost; finally take a limit in the
mesh to get the sharp coefficient. -/
lemma of_cells {t : Profile G → U} (ct : Continuous t) (tzero : t 0 = ⊤)
    (tsup : ∀ P Q, t (P ⊔ Q) = t P ⊓ t Q)
    (hd : D.Closed)
    (hF : F.Lsc) (P : Profile G)
    {r : ℝ} (hr : 0 ≤ r)
    (cell : ∀ (m : Mesh F P.height) (V : BCell (Z G)) (a : ℝ) (u : Z G),
      V.diam ≤ m.d → 0 < a → u ∈ V → a ≤ P u →
      Result D h (t (box V a)) m.β.comass (m.α.comass * r * charge F (box V a))) :
    Result D h (t P) F.comass (F.comass * r * charge F P) := by
  apply (closed_result hd continuous_const continuous_id' _).closure_subset
  apply closure_mono _ (show F.comass ∈ closure (Set.Iio F.comass) from by simp)
  intro x hx
  obtain ⟨m, hm⟩ := exists_mesh hF P.height hx
  let H Q := Result D h (t Q) m.β.comass (m.α.comass * r * charge F Q)
  have hP : P ∈ closure {Q | Q ≤ P ∧ H Q} := by
    unfold H
    refine mem_closure_of_boxes P _ ?_ ?_ m.pos ?_
    · rw [tzero, charge_zero, mul_zero]; exact result_top D h _
    · intro A B _ _ hdis hA hB
      rw [tsup, charge_sup F hdis, mul_add]
      exact hA.inf hB
    · rintro V a _ ⟨u, hu⟩ hd ha hp
      exact cell m V a u hd ha hu (hp u hu).le
  apply (closed_result hd ct continuous_const _).closure_subset
  apply closure_mono _ hP
  rintro Q ⟨hq, he⟩
  exact he.weaken hm.le (mul_le_mul (mul_le_mul_of_nonneg_right (comass_mono m.subA) hr)
    (charge_mono F hq) (charge_nonneg ..) (mul_nonneg F.comass_nonneg hr))

/-! ## Thickness steps and summation -/

open Finset

-- Uniformly fine increments in thickness, constant past n.
private lemma exists_steps {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    ∃ f : ℕ → ℝ, ∃ n, f 0 = 0 ∧ f n = t ∧ (∀ i, 0 ≤ f i) ∧ (∀ i, f i ≤ t) ∧
      Monotone f ∧ ∀ i, f (i+1) ≤ f i + h := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t / h)
  refine ⟨fun i => min (i * h) t, n, by cash, by cash, fun i => by cash,
    fun i => by cash, fun i j hij => by cash, fun i => by cash⟩

/-- To get the result at one cell: reduce to proving the capacity-gain
lower bound on a finite succession of small thickness increments (`gain`).
This step uses negativity of all degrees and zero degree of cheap cuts.
Important to add all gains before estimating. -/
lemma cell_by_sum (m : Mesh F H)
    (hne : ∀ X, D.reg X → D.d X ≤ 0)
    (k : ℝ → U) (ka : Antitone k) (kzero : k 0 = ⊤)
    (kc : ∀ s, D.reg (k s) ∧ D.d (k s) = 0)
    {t : ℝ} (ht : 0 < t) (u : Z G) (r c : ℝ)
    (gain : ∀ (n : ℕ) (X T : ℕ → U),
      (∀ i, D.reg (X i)) → (∀ i, D.reg (T i)) →
      X 0 ≤ h →
      (∀ i, X i ⊓ T i = X (i+1)) →
      (∀ i, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ 0 ≤ b ∧ b ≤ a + m.d ∧ X i ≤ k a ∧ T i = k b) →
      ∀ φ : Z G → ℝ, Continuous φ → HasCompactSupport φ →
      (∀ θ, φ θ = weight m.β u θ * (len (X 0) - len (X n)) - weight m.α u θ * r * c) →
      (∫ θ, φ θ ∂(κ G)) ≤
        ∑ i ∈ range n, (D.d (X i ⊓ T i) + D.d (X i ⊔ T i) - (D.d (X i) + D.d (T i)))) :
    Result D h (k t) m.β.comass (m.α.comass * r * c) := by
  intro Y hr hy
  refine ⟨D.reg_inf hr (kc t).1, ?_⟩
  obtain ⟨f, n, fz, fn, fp, ft, fm, fs⟩ := exists_steps ht.le m.pos
  let X i := Y ⊓ k (f i)
  let T i := k (f (i+1))
  have rX i : D.reg (X i) := D.reg_inf hr (kc _).1
  have rT i : D.reg (T i) := (kc _).1
  have z : X 0 = Y := by simp [X, fz, kzero]
  have e i : X i ⊓ T i = X (i+1) := by
    unfold X T
    rw [inf_assoc, inf_eq_right.mpr (ka (fm le_self_add))]
  have hg := gain n X T rX rT (z.le.trans hy) e
    (fun i => ⟨_, _, fp i, ft i, fp _, fs i, inf_le_right, rfl⟩)
    _
    (((continuous_weight m.contB u).mul continuous_const).sub
      (((continuous_weight m.contA u).mul continuous_const).mul continuous_const))
    ((weight m.β u).compact.mul_right.sub (weight m.α u).compact.mul_right.mul_right)
    (fun _ => rfl)
  simp only [Pi.sub_apply, Pi.mul_apply] at hg
  rw [integral_sub ((weight m.β u).integrable.mul_const _)
    (((weight m.α u).integrable.mul_const _).mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const,
    ← Profile.mass, ← Profile.mass, mass_weight, mass_weight] at hg

  have hh := hg.trans (show _ ≤ D.d (X n) - D.d (X 0) from by
    rw [← sum_range_sub (f := fun i => D.d (X i))]
    apply sum_le_sum
    intro i _
    rw [e i, show D.d (T i) = 0 from (kc _).2]
    cash only [hne _ (D.reg_sup (rX i) (rT i))])
  rw [z, show X n = Y ⊓ k t by rw [← fn]] at hh
  cash only [hh]

end Preparation

section Telescope

open Finset

variable {U L S : Type*} [ValLat U] [ValLat L] [ValLat S]

private lemma telescope_step (p : L → S)
    (hp_sup : ∀ x y, p (x ⊔ y) = p x ⊔ p y)
    (hp_gap : ∀ x y, gap (p x) (p y) ≤ gap x y)
    {X Y W : L} (h : Y ≤ X) {T : S} (hY : p Y ≤ T) (hX : p (X ⊓ W) ≤ T) :
    gap (p X) T ≤ gap X W - gap Y W := by
  apply le_trans (gap_anti_right _ (show p (Y ⊔ X ⊓ W) ≤ T from by rw [hp_sup]; exact sup_le hY hX))
  apply le_trans (hp_gap _ _)
  rw [gap_of_ge (sup_le h inf_le_left), gap_eq, gap_eq]
  have e := len_val Y (X ⊓ W)
  rw [← inf_assoc, inf_eq_left.mpr h] at e
  cash only [e]

/-- Given maps to long and short lattices commuting with projection;
in the source a repeated cutting process; in the long lattice
a witness W doing all the crossings.
Then summed short excesses cover scaled rank loss minus initial leakage.
No lattice preservation by the maps from U needed. -/
private lemma telescope (n : ℕ) (Z T : ℕ → U) (hz : ∀ i, Z i ⊓ T i = Z (i+1))
    (l : U → L) (r : U → S) (hl : Monotone l) (hr : Monotone r) (p : L → S)
    (hp_sup : ∀ x y, p (x ⊔ y) = p x ⊔ p y)
    (hp_gap : ∀ x y, gap (p x) (p y) ≤ gap x y)
    (hpr : ∀ x, p (l x) = r x) (s : ℝ)
    (W : L) (hc : ∀ i, p (l (Z i) ⊓ W) ≤ r (T i)) :
    s * (len (Z 0) - len (Z n)) - gap (l (Z 0)) W ≤
      ∑ i ∈ range n, (s * gap (Z i) (T i) - gap (r (Z i)) (r (T i))) := by
  let f i := s * len (Z i) - gap (l (Z i)) W
  apply le_trans (b := f 0 - f n)
  · cash only [gap_nonneg (l (Z n)) W]
  rw [← sum_range_sub']
  apply sum_le_sum
  intro i _
  have step := telescope_step p hp_sup hp_gap
    (hl (show Z (i+1) ≤ Z i from hz i ▸ inf_le_left))
    (by rw [hpr]; exact hr (hz i ▸ inf_le_right)) (hc i)
  rw [hpr] at step
  rw [gap_eq (Z i), hz i]
  cash only [step]

end Telescope

/-! ## Bands

It suffices to have the projected crossing law, and gap control
to the high cuts directly in the local lattice. We first prove the
estimate abstractly for such data; they will apply also on tensors.
-/

open AC Finset

variable {A : AC} [A.Tensor]
  {pr : Set Nat.Primes} {E : PlaceEnv A pr} {G : PhaseGroup}

structure Bands (R : Rot E G) {C : A.Bundle} (lo hi : Profile G → C.UP) : Prop where
  zero : lo 0 = ⊤
  sup (P Q) : lo (P ⊔ Q) = lo P ⊓ lo Q
  continuous : Continuous lo
  cheap (P) : (lo P).Cheap
  crossing (g : R.Germ) (L P Q : Profile G)
    {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b)
    (fits : ∀ y, 0 < Q.tr g.θ y →
      y.freq * (L y + P.tr g.θ y) ≤ b ∧ c ≤ y.freq * (L y + P.tr g.θ y - Q.tr g.θ y)) :
    g.proj hcb (g.red b (hi L) ⊓ g.red b (lo P)) ≤ g.red c (lo Q)

variable {R : Rot E G} {C : A.Bundle} {lo hi : Profile G → C.UP}
  {ceiling : C.UP} {F P : Profile G} {r : ℝ}

lemma Bands.anti (h : Bands R lo hi) : Antitone lo := by
  intro Q P hle
  rw [← sup_eq_right.mpr hle, h.sup]
  exact inf_le_left

def Leak (R : Rot E G) (ceiling : C.UP) (hi : Profile G → C.UP)
    (F P : Profile G) (r : ℝ) : Prop :=
  ∀ (g : R.Germ) (u : Z G), 0 < P u → 0 < F (u * g.θ) →
    ∀ b > 0, b ≤ (u * g.θ).freq * (F (u * g.θ) + P u) →
    ∀ L ≤ F, gap (g.red b ceiling) (g.red b (hi L)) ≤ b * L.mass * r

/-- The key germwise inequality. Simultaneously over all germs we
use an integrable lower bound that only depends on the limiting label.
By excess monotonicity it suffices to prove it at the length given by β;
where this is positive, we employ a longer witness in the same germ. -/
lemma Bands.local_cost (h : Bands R lo hi)
    (hr : 0 ≤ r) (leak : Leak R ceiling hi F P r)
    (m : Mesh F P.height) (V : BCell (Z G)) (t : ℝ) (u : Z G)
    (hd : V.diam ≤ m.d) (ht : 0 < t) (hu : u ∈ V) (htp : t ≤ P u)
    (n : ℕ) (X T : ℕ → C.UP)
    (hX : X 0 ≤ ceiling) (hnext : ∀ i, X i ⊓ T i = X (i+1))
    (hcell : ∀ i, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ t ∧ 0 ≤ b ∧ b ≤ a + m.d ∧
      X i ≤ lo (box V a) ∧ T i = lo (box V b))
    (g : R.Germ) :
    weight m.β u g.θ * (len (X 0) - len (X n)) - weight m.α u g.θ * r * charge F (box V t) ≤
      ∑ i ∈ range n, g.excess (weight m.β u).height (X i) (T i) := by
  apply le_trans _ (sum_le_sum fun i _ => g.excess_mono ((weight m.β u).le_height g.θ) ..)
  rcases ((weight m.β u).nonneg g.θ).eq_or_lt with hz | hs
  · rw [← hz, zero_mul]
    exact (sub_nonpos.mpr (mul_nonneg (mul_nonneg ((weight ..).nonneg _) hr)
      (charge_nonneg ..))).trans (sum_nonneg fun _ _ => g.excess_nonneg ..)
  obtain ⟨hf, L, b, hL, hsb, hb, cost, score⟩ :=
    m.long hd ht (htp.trans (P.le_height u)) hu hs

  let W := g.red b (hi L)
  have loc i :
      g.proj hsb (g.red b (X i) ⊓ W) ≤ g.red (weight m.β u g.θ) (T i) := by
    obtain ⟨a, c, ha, hat, hc, hca, hx, he⟩ := hcell i
    rw [he, inf_comm]
    exact le_trans (g.proj_mono _ (inf_le_inf le_rfl (g.red_mono b hx)))
      (h.crossing g L _ _ hs.le hsb (score a c ha hat hc hca))
  simp only [Rot.Germ.excess, max_eq_left hs.le]
  apply le_trans _ (telescope n X T hnext _ _
    (g.red_mono _) (g.red_mono _) _
    (g.proj_sup hsb) (g.gap_proj_le _) (fun _ => g.proj_red ..) _ W loc)
  apply sub_le_sub le_rfl
  apply le_trans (gap_mono_left (g.red_mono _ hX) _)
  apply le_trans (leak g u (ht.trans_le htp) hf b (hs.trans_le hsb)
    (hb.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl htp) (Z.freq_nonneg _))) L hL)
  exact (mul_le_mul_of_nonneg_right cost hr).trans_eq (by ring)

lemma Bands.gain [UPRelax] [GermAPI] [R.EqDist] (h : Bands R lo hi) (hC : C.Neutral)
    (hF : F.Lsc) (hr : 0 ≤ r) (leak : Leak R ceiling hi F P r) :
    Result C.upD ceiling (lo P) F.comass (F.comass * r * charge F P) := by
  refine of_cells h.continuous h.zero h.sup C.closed_upD hF P hr ?_
  intro m V a u hd ht hu htp
  apply cell_by_sum m (fun X _ => X.price_nonpos hC)
    (fun b => lo (box V b)) (fun _ _ le => h.anti (V.box_mono le))
    (by rw [V.box_zero, h.zero]) (fun _ => ⟨(h.cheap _).good, (h.cheap _).price_eq⟩) ht u
  intro n X T hx ht' hX hnext hcell f hf hc heff
  exact R.sum_gain _ (fun i _ => hx i) (fun i _ => ht' i) hf hc _ fun g =>
    (heff g.θ).trans_le (h.local_cost hr leak m V a u hd ht hu htp n X T hX hnext hcell g)

end OAI.NumberTheory.BSD.Kernel.Gain

namespace OAI.NumberTheory.BSD.Kernel.Window

/-- Quotient interval slope lower bound + supermodularity gain
control the masked interval call from above. -/
private lemma mask_call {L : Type*} [RankLat L] (D : Degree L)
    {K M : L} (hK : D.reg K) (hM : D.reg M) (a b η : ℝ)
    (cap : ∀ X, D.reg X → K ≤ X → D.d X + a * (total L - len X) ≤ 0)
    (gain : ∀ X, D.reg X → X ≤ M → D.d X + D.d K + b * gap X K ≤
      D.d (X ⊓ K) + D.d (X ⊔ K) + η) :
    D.callBetween (M ⊓ K) M (a - b) ≤ η - D.d K - a * (total L - len K) := by
  apply D.callBetween_le (D.reg_inf hM hK) inf_le_left
  intro X hX h1 h2
  have e : X ⊓ K = M ⊓ K :=
    le_antisymm (inf_le_inf_right _ h2) (le_inf h1 inf_le_right)
  have gg := gain X hX h2
  have add := len_val X K
  rw [gap_eq] at gg
  rw [e] at gg add
  cash only [gg, add, cap _ (D.reg_sup hX hK) le_sup_right]

private lemma eventually_uniform {I X : Type*} {l : Filter I} (P : I → X → Prop)
    (hne : ∀ i, ∃ x, P i x) {Q : I → X → Prop}
    (h : ∀ f : I → X, (∀ i, P i (f i)) → ∀ᶠ i in l, Q i (f i)) :
    ∀ᶠ i in l, ∀ x, P i x → Q i x := by
  have hh i : ∃ x, P i x ∧ (Q i x → ∀ y, P i y → Q i y) := by
    by_cases hf : ∀ y, P i y → Q i y
    · exact (hne i).imp fun _ hx => ⟨hx, fun _ => hf⟩
    · push Not at hf
      exact hf.imp fun _ ⟨hx, hn⟩ => ⟨hx, fun hy => (hn hy).elim⟩
  choose f hp hq using hh
  exact (h f hp).mono hq

open Profile

variable {G : PhaseGroup}

/-- For fixed low profile `M`, a continuous window `φ` in θ yielding
low-to-high crossing into all sufficiently focused profiles. -/
lemma exists_window {M : Profile G} (hM : M.Lsc) {z : Z G} {b : ℝ}
    (hb : b < z.freq * M.mass) :
    ∃ φ : Profile G, Continuous φ ∧ b < φ.mass ∧
      ∃ ε > 0, ∀ F : Profile G, F.Thin z ε →
        ∀ θ, 0 < φ θ → ∀ x, 0 < F x → φ θ ≤ x.freq * (M.tr θ x - F x) := by
  obtain ⟨Q, -, hc, hle, -, ht, hi⟩ := hM.exists_exhaustion
  obtain ⟨n, hn⟩ := (((continuous_mass.tendsto M |>.comp ht).const_mul z.freq).eventually
    (lt_mem_nhds hb)).exists
  obtain ⟨δ, hd, hh⟩ := hi n
  obtain ⟨e, he, hm⟩ := Z.exists_freq_mesh G M.height (half_pos hd)

  let r := (Q n).compHomeo (Homeomorph.divLeft z)
  have m : r.mass = (Q n).mass := integral_div_left_eq_self (Q n) _ z
  refine ⟨z.freq • r, ?_, ?_, min e (δ/2), lt_min he (half_pos hd), ?_⟩
  · exact continuous_const.mul ((hc n).comp (Homeomorph.divLeft z).continuous)
  · rw [mass_smul, max_eq_left z.freq_nonneg, m]
    exact hn
  · intro F hF θ hθ x hx
    rw [smul_apply_of_nonneg _ _ z.freq_nonneg, show r θ = Q n (z / θ) from rfl] at hθ ⊢
    rw [tr_apply, ← div_eq_mul_inv]
    have dz : dist z x ≤ min e (δ/2) := dist_comm x z ▸ hF.dist hx
    have pos := pos_of_mul_pos_right hθ z.freq_nonneg
    apply le_trans (hm (le_min_iff.mp dz).1 pos.le ((hle n _).trans (M.le_height _)))
    have hx := hh _ (x / θ) pos (by rw [dist_div_right]; cash only [dz, hd])
    cash only [hx, hF.le x, x.freq_nonneg]

/-! ## From window gain to capacity and masked calls -/

open AC Bundle

variable {A : AC}

/-- A raw gain estimate against a fixed rational supercut of a focused
kernel `K`, for sequences contained in the UP mask `m`. -/
def RawGain (B : A.Bundle) (m : B.UP) (K : B.Cut) (b : ℝ) : Prop :=
  ∀ (Y : ℝ → B.Cut), (∀ᶠ n in Rot.up, B.Good (Y n)) → B.up Y ≤ m →
    ∀ X, B.Good X → K ≤ X → ∀ ε > 0, ∀ᶠ n in Rot.up,
      B.price (Y n) + B.price X + b * gap (Y n) X ≤
        B.price (Y n ⊓ X) + B.price (Y n ⊔ X) + ε

lemma RawGain.mask {B : A.Bundle} {M : ℝ → B.Cut} {K : B.Cut} {a b : ℝ}
    (h : RawGain B (B.up M) K b) (hK : B.Good K)
    (cap : ∀ X, B.Good X → K ≤ X → B.price X + a * (B.rank - len X) ≤ 0)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in Rot.up, B.Good (M n) →
      B.D.callBetween (M n ⊓ K) (M n) (a - b) ≤
        η - B.price K - a * (B.rank - len K) := by
  have u : ∀ᶠ n in Rot.up, ∀ Y, B.Good Y ∧ Y ≤ M n →
      B.price Y + B.price K + b * gap Y K ≤
        B.price (Y ⊓ K) + B.price (Y ⊔ K) + η :=
    eventually_uniform _ (fun _ => ⟨⊥, B.good_bot, bot_le⟩) fun Y hy =>
      h Y (.of_forall fun n => (hy n).1) (B.up_mono (.of_forall fun n => (hy n).2))
        K hK le_rfl η hη
  filter_upwards [u] with n hn hm
  exact mask_call _ hK hm a b η cap fun Y hg hy => hn Y ⟨hg, hy⟩

lemma RawGain.cap [UPRelax] {B : A.Bundle} {m : B.UP} {K : B.Cut} {a : ℝ}
    (h : RawGain B m K a) (hB : B.Neutral) (hm : m.Cheap)
    (hcover : m ⊔ B.fix K = ⊤) :
    ∀ X, B.Good X → K ≤ X → B.price X + a * (B.rank - len X) ≤ 0 := by
  intro X hX le
  have ex : m ⊔ B.fix X = ⊤ :=
    top_unique (hcover.ge.trans (sup_le_sup_left (B.fix_le.mpr le) _))
  obtain ⟨Y, hY⟩ := hm.good.recover
  have g : Tendsto (fun n => gap (Y n) X) Rot.up (𝓝 (B.rank - len X)) := by
    have gt := B.up_gap Y (fun _ => X)
    rw [hY.up, up_const, gap_eq_sup, ex, len_top_UP, len_fix] at gt
    exact gt
  have p := (hY.tends.add_const (B.price X)).add (g.const_mul a)
  rw [hm.price_eq, zero_add] at p
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto p
  filter_upwards [h Y (.of_forall hY.all_good) hY.up.le X hX le ε he] with n hn
  have np {W} (hw : B.Good W) : B.price W ≤ 0 := by
    simpa using hB.slopesLE.price_le hw
  exact hn.trans (add_le_add (add_nonpos
    (np ((hY.all_good n).inf hX)) (np ((hY.all_good n).sup hX))) le_rfl)

lemma profile_of_mass {T : Kernel A G} (h : T.Base) {x : ℝ} (hx : 0 ≤ x) :
    ∃ P : Profile G, P.Lsc ∧ P.mass = x := by
  obtain ⟨F, hf⟩ := h.focus 1 1 zero_lt_one
  refine ⟨_, hf.lsc.smul (x / F.mass), ?_⟩
  rw [mass_smul, max_eq_left (div_nonneg hx hf.pos.le), div_mul_cancel₀ _ hf.pos.ne']

abbrev early (T : Kernel A G) (w : ℝ) (M : Profile G) (n : ℝ) :=
  T.K w (M.tr (Rot.τ n))

section

/-! ## Window crossing powers RawGain -/

variable [A.Tensor]
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {R : Rot V G}

/-- The mask `m` goes below the focus cut `K` after specialization up
to duration `φ θ`. -/
def Clears (R : Rot V G) (φ : Profile G)
    (B : A.Bundle) (m : B.UP) (K : B.Cut) : Prop :=
  ∀ g : R.Germ, 0 < φ g.θ →
    g.red (φ g.θ) m ≤ g.red (φ g.θ) (B.fix K)

lemma Clears.raw [GermAPI] [R.EqDist]
    {φ : Profile G} {B : A.Bundle} {m : B.UP} {K : B.Cut} {b : ℝ}
    (h : Clears R φ B m K) (hc : Continuous φ) (hb : b < φ.mass) :
    RawGain B m K b := by
  intro Y hY hle X hX hK ε he
  let r := gap (B.up Y) (B.fix X)
  have lo (g : R.Germ) : φ g.θ * r ≤ g.excess φ.height (B.up Y) (B.fix X) := by
    rcases (φ.nonneg g.θ).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact g.excess_nonneg ..
    refine le_trans ?_ (g.excess_mono (φ.le_height g.θ) ..)
    have hred := ((g.red_mono _ hle).trans (h g h0)).trans
      (g.red_mono _ (B.fix_le.mpr hK))
    rw [Rot.Germ.excess, gap_of_le hred, sub_zero, max_eq_left h0.le]
  have est := R.raw_gain hY (Eventually.of_forall fun _ => hX)
    (hc.mul continuous_const) φ.compact.mul_right _ lo (half_pos he)
  have lt : b * r < φ.mass * r + ε / 2 :=
    (mul_le_mul_of_nonneg_right hb.le (gap_nonneg ..)).trans_lt
      (lt_add_of_pos_right _ (half_pos he))
  filter_upwards [est, ((B.up_gap Y (fun _ => X)).const_mul b).eventually (gt_mem_nhds lt)]
    with n h₁ h₂
  simp only [Pi.mul_apply, integral_mul_const] at h₁
  rw [← Profile.mass] at h₁
  change _ < _ at h₂
  cash only [h₁, h₂]

variable [KernelCrossAPI]
  {T : Kernel A G} (h : T.Good R) {z : Z G} {w : ℝ}
include h

lemma clears (w : ℝ) {M : Profile G} (hM : M.Lsc)
    {b : ℝ} (hb : b < z.freq * M.mass) :
    ∀ᶠ F in T.focus z,
      ∃ φ : Profile G, Continuous φ ∧ b < φ.mass ∧
        Clears R φ (T.tape w) (T.low w M) (T.K w F) := by
  obtain ⟨φ,hc,hm,ε,he,ok⟩ := exists_window hM hb
  filter_upwards [T.focus_thin z he] with F hf
  exact ⟨φ,hc,hm,fun g hg => h.cross_low g w hg.le M F (ok F hf g.θ hg)⟩

variable [GermAPI]

lemma windows {M : Profile G} (hM : M.Lsc) (hw : M.mass < w)
    (b : ℝ) (hb : b < z.freq * M.mass) :
    ∀ᶠ F in T.focus z,
      RawGain (T.tape w) ((T.tape w).up (early T w M)) (T.K w F) b ∧
        ∀ᶠ n in Rot.up, early T w M n ⊔ T.K w F = ⊤ := by
  have := h.eqDist
  filter_upwards [clears h w hM hb, T.focus_small z (sub_pos.mpr hw)]
    with F hwin hmF
  obtain ⟨_,hc,hm,clear⟩ := hwin
  refine ⟨clear.raw hc hm, ?_⟩
  filter_upwards [Rot.up_le (h.eventually_sup_eq_top w F M (by cash only [hmF]))]
    with n hn using sup_comm .. |>.trans hn

variable [UPRelax]

lemma focus_cap (hw : 0 < w) {a} (ha : a < w * z.freq) :
    ∀ᶠ F in T.focus z, ∀ X, (T.tape w).Good X → T.K w F ≤ X →
      (T.tape w).price X + a * ((T.tape w).rank - len X) ≤ 0 := by
  obtain ⟨x, hx, hxw⟩ := exists_between (max_lt hw ((div_lt_iff₀ z.freq_pos).mpr ha))
  rw [max_lt_iff] at hx
  obtain ⟨M, hM, hm⟩ := profile_of_mass h.toBase hx.1.le
  have wn := windows h (z := z) hM (hm.trans_lt hxw) a (by
    rw [hm]
    exact (div_lt_iff₀' z.freq_pos).mp hx.2)
  have hcheap := ((T.tape w).cheap_up (h.neutral w)).mpr (h.cheap w M)
  filter_upwards [wn] with F hn
  apply hn.1.cap (h.neutral w) hcheap
  rw [← up_const, ← up_sup]
  exact ((T.tape w).up_congr hn.2).trans (T.tape w).up_top

lemma focus_mask {M : Profile G} (hM : M.Lsc)
    (hw : M.mass < w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ F in T.focus z, ∀ᶠ n in Rot.up,
      let X := early T w M n
      len X - len (X ⊓ T.K w F) = T.rho * F.mass ∧
      ((T.tape w).Good X →
        (T.tape w).D.callBetween (X ⊓ T.K w F) X ((w - M.mass) * z.freq) ≤
          T.rho * ε * F.mass) := by
  have wpos := M.mass_nonneg.trans_lt hw
  have he3 : 0 < ε / 3 := by positivity
  have hc := focus_cap h (z := z) wpos (sub_lt_self _ he3)
  have wn := windows h (z := z) hM hw _ (sub_lt_self _ he3)
  filter_upwards [hc, wn, h.focus_price z wpos he3, h.focus_codim z wpos,
    T.focus_good z wpos, T.focus_pos z] with F hcap hn hp hk hg hm
  have mask := hn.1.mask hg hcap (mul_pos (mul_pos h.rho_pos he3) hm)
  filter_upwards [mask, hn.2] with n ha hcover
  constructor
  · rw [← gap_eq, gap_eq_sup, hcover]
    exact hk
  · intro hgood
    rw [show (w - M.mass) * z.freq = w * z.freq - ε / 3 - (z.freq * M.mass - ε / 3) by ring]
    apply le_trans (ha hgood)
    rw [hk]
    cash only [hp]

lemma focus_call (hw : 0 < w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ F in T.focus z,
      (T.tape w).D.callBetween (T.K w F) ⊤ (w * z.freq) ≤
        T.rho * ε * F.mass := by
  filter_upwards [focus_mask h (z := z) lsc_zero (by simpa using hw) he] with F hn
  obtain ⟨n, -, hm⟩ := hn.exists
  simpa [early, h.K_zero] using hm

end

lemma focus_co [A.Tensor] {T : Kernel A G} (h : T.Base)
    (z : Z G) {w : ℝ} (hw : 0 < w)
    {B : A.Bundle} (hB : B.Neutral) {X : B.Cut} (hX : B.Good X)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ F in T.focus z,
      let Y := (T.K w F).cross X
      (T.tape w ⊗ᵦ B).Good Y ∧
        T.rho * F.comass * (B.price X / z.freq + w * len X - ε) ≤
          (T.tape w ⊗ᵦ B).price Y + F.comass * len Y := by
  have hx : 0 ≤ B.rank - len X := sub_nonneg.mpr (len_le_total X)
  have s : z.freq * (B.price X / z.freq - ε) < B.price X := by
    rw [mul_sub, mul_div_cancel₀ _ z.freq_ne]
    exact sub_lt_self _ (mul_pos z.freq_pos he)
  obtain ⟨δ, hd, hd'⟩ : ∃ δ > 0, z.freq * (B.price X / z.freq - ε) <
      B.price X - δ * (B.rank - len X) := by
    have ht : Tendsto (fun d => B.price X - d * (B.rank - len X)) (𝓝[>] 0) (𝓝 (B.price X)) := by
      have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (h0.mul_const (B.rank - len X)).const_sub (B.price X)
    exact ((eventually_mem_nhdsWithin).and (ht.eventually (lt_mem_nhds s))).exists
  filter_upwards [h.focus_obj z hw hd, T.focus_good z hw, h.focus_codim z hw,
    T.focus_pos z, ((T.focus_ratio z).mul_const _).eventually (gt_mem_nhds hd')]
    with F ho hg hc hm he'
  refine ⟨hg.cross hX, ?_⟩
  change _ * _ < _ at he'
  rw [div_mul_eq_mul_div, div_lt_iff₀ hm] at he'
  have p := (T.tape w).mass_sub_price_cross B hg hX
  rw [mass_tens, hB.1, (h.neutral w).1, hc] at p
  have l : len ((T.K w F).cross X) =
      len (T.K w F) * B.rank + (T.tape w).rank * len X - len (T.K w F) * len X :=
    ((T.tape w).fiber.rect B.fiber).len_cross _ _
  rw [l, h.rank, max_eq_left hw.le]
  cash only [p, mul_nonneg ho hx, mul_le_mul_of_nonneg_left he'.le h.rho_nonneg]

end OAI.NumberTheory.BSD.Kernel.Window

/-! ## Specialize: Kernel -/

namespace OAI.NumberTheory.BSD.Kernel

open Gain Window AC Profile Bundle

section

variable [UPRelax] [KernelCrossAPI]

variable {A : AC} [A.Tensor]
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
  {T : Kernel A G} (h : T.Good R) (w : ℝ)

include h

lemma tape_bands : Bands R (T.low w) (T.high w) where
  zero := h.low_zero w
  sup := h.low_sup w
  continuous := h.continuous_low w
  cheap := h.cheap_low w
  crossing g L P Q _ _ hc hcb fits := by
    have k := h.cross g w hc hcb L P (Q.tr g.θ) fits
    simpa using (le_inf_iff.mp k).2

end

public theorem focusAPI [UPRelax] [GermAPI] [KernelCrossAPI] : FocusAPI where
  focus_call h _ _ _ hw he := Window.focus_call h hw he
  focus_mask h _ _ hM _ _ hw he := Window.focus_mask h hM hw he
  focus_co h := Window.focus_co h.toBase
  call_K {A _ _ pr V G T R} h w {F} hF := by
    have := h.eqDist
    obtain ⟨P, -, hm⟩ := profile_of_mass h.toBase (le_max_right w 0)
    have wbot : T.low w P = ⊥ := by
      symm
      apply eq_of_len_eq bot_le
      rw [len_bot, h.len_low, hm]
      cash only
    have leak : Leak R (T.high w F) (T.high w) F P 0 := by
      intro g u _ _ b _ _ L hL
      rw [gap_of_le (g.red_mono _ (h.high_anti w hL)), mul_zero]
    have est := (tape_bands h w).gain (h.neutral w) hF le_rfl leak
    apply le_antisymm _ (Degree.callOn_nonneg ..)
    apply Degree.callOn_le
    intro X hX hx
    have hi := (est _ ((T.tape w).good_fix X |>.mpr hX) ((T.tape w).fix_le.mpr hx)).2
    simpa [wbot] using hi

/-! ## Specialize: tensor with coefficient -/

section

variable {A : AC} [A.Tensor]
  {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup} {R : Rot V G}
  {B C : A.Bundle}

variable [BarePlace.EvalGap]

lemma Window.Clears.left {φ : Profile G} {m : C.UP} {K : C.Cut}
    (clear : Clears R φ C m K) (B : A.Bundle) :
    Clears R φ (C ⊗ᵦ B) ((C.upRect B).left m) (K ⊗ₛ ⊤) := by
  intro g hg
  rw [fix_tens_top, g.red_left, g.red_left]
  exact g.cyl_mono _ _ (clear g hg)

variable [A.Conv] [UPRelax]

lemma Gain.Bands.cross {lo hi : Profile G → C.UP} (h : Bands R lo hi)
    (hC : C.Neutral) (hB : B.Neutral) {U : B.UP} (hU : U.Cheap) :
    Bands R (fun P => (C.upRect B).cross (lo P) U) (fun P => (C.upRect B).cross (hi P) U) where
  zero := by rw [h.zero, Rect.cross_top_left]
  sup P Q := by rw [h.sup, Rect.cross_inf_left]
  continuous := (C.upRect B).continuous_cross_comp h.continuous continuous_const
  cheap P := (h.cheap P).cross hU hC hB
  crossing g L P Q _ _ hc hcb fits :=
    g.proj_red_cross_inf_le _ _ hcb _ _ _ _ (h.crossing g L P Q hc hcb fits)

end

public theorem gainAPI [UPRelax] [GermAPI] [KernelCrossAPI] [BarePlace.EvalGap] : GainAPI where
  focus_gain {A _ _ pr V G T R} h z {w} hw {M} hM {b} hb := by
    have := h.eqDist
    filter_upwards [clears h w hM hb, T.focus_good z hw] with F hwin hK
    obtain ⟨_, hc, hm, clear⟩ := hwin
    intro B _ C K Y hY hle
    exact (clear.left B).raw hc hm Y hY hle K (hK.tens B.good_top) le_rfl

  gain {A _ _ pr V G T R} h w {F} hF {B} hB {Y} hY {X} hle {U} hU P {D} hD hbound := by
    have := h.eqDist
    let p := (T.tape w).upRect B
    have leak : Leak R (p.cross (T.high w F) X)
        (fun L => p.cross (T.high w L) U) F P (T.rho * D) := by
      intro g u hu hf b hb hbf L hL
      apply le_trans (gap_mono_left
        (g.red_mono b (p.cross_mono (h.high_anti w hL) le_rfl)) _)
      rw [g.red_cross, g.red_cross, g.gap_cross_red_left]
      apply le_trans (mul_le_mul _
        (hbound g u hu hf b hb hbf)
        (gap_nonneg ..) (mul_nonneg h.rho_nonneg L.mass_nonneg))
      · exact le_of_eq (by ring)
      · rw [h.rank, h.len_high]
        cash only [L.mass_nonneg, h.rho_nonneg]

    have join := (tape_bands h w).cross (h.neutral w) hB hU
    obtain ⟨hg, est⟩ := join.gain ((h.neutral w).tens hB) hF
      (mul_nonneg h.rho_nonneg hD) leak Y hY hle
    refine ⟨hg, ?_⟩
    rw [show T.rho * F.comass * D = F.comass * (T.rho * D) by ring]
    exact est

end OAI.NumberTheory.BSD.Kernel
