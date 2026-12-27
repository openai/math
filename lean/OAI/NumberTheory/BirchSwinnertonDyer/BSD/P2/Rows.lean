module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodPack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.RestAPI

/-!
# Independent rows

We assemble the bands over one period. A row contains cells (trial
conditions) coming from different translates. Different rows fit
into independent common boxes (by crossing, then period
independence); within one row we can have many cells, with a
quantifiable saving coming from area. All cells sit within the
conditions assigned by the original profiles.

For a fixed profile, assume deck-freeness: at most one cell
in each row. Thus no loss assembling those cells. We want to estimate:
among the conditions assigned by different original profiles, how
much loss — or, from the perspective of degree, how much to save?

(We include size-zero cells as bookkeeping.)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory OrderDual Set

namespace BSD.P2.Film.Step

variable {F : Level}

variable {m : Mesh} (s t : Step F m) {u : Finset (Index F)}

def pair : Step F m where
  h i := s.h i * t.h i
  nn i := mul_nonneg (s.nn i) (t.nn i)
  finite := s.finite.subset fun _ hi => pos_of_mul_pos_left hi (t.nn _)

@[simp] lemma pair_h (i) : (s.pair t).h i = s.h i * t.h i := rfl

@[simp] lemma pair_prof : (s.pair t).prof = s.prof.pair t.prof := by
  ext z
  simp only [Profile.pair_apply, prof_apply, pair_h]

lemma mu_summation (h : s.supp ⊆ u) : s.prof.mu = ∑ i ∈ u, s.h i * (m.stripe i).κ := by
  rw [s.prof_eq_sum h]
  simp [Stripe.mu_packet]

lemma pair_lower (h : s.supp ⊆ u) :
    (s.pair t).lower = ∑ i ∈ u, s.h i * t.h i * (Real.exp (m.stripe i).x * (m.stripe i).κ) := by
  have h' : (s.pair t).supp ⊆ u := by
    intro i hi; rw [mem_supp, pair_h] at hi
    exact h ((mem_supp ..).mpr (pos_of_mul_pos_left hi (t.nn i)))
  rw [lower, Finset.sum_subset h' (by intro i _ hi; rw [h_zero _ hi, zero_mul])]
  rfl

end BSD.P2.Film.Step

namespace BSD.P2.Tape.Pack

open H SharedCat Film

variable {ι κ : Type}

section
variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

/-- Deficit of joint size, a.k.a. savings. In a dual lattice of
specializations this is given by the colengths of individual
conditions and their meet. -/
def saving [Fintype ι] (y : ι → L) : ℝ :=
  (∑ i, size (y i)) - size (Finset.univ.sup y)

lemma saving_mono [Fintype ι] {c y : ι → L} (h : ∀ i, c i ≤ y i) :
    saving c ≤ saving y := by
  have d := dirDist_finset_sup_le Finset.univ y c
  simp only [dirDist, inf_eq_right.mpr (Finset.sup_mono_fun fun i (_ : i ∈ Finset.univ) => h i),
    inf_eq_right.mpr (h _), Finset.sum_sub_distrib] at d
  unfold saving
  linarith only [d]

private lemma thin_row (s : Finset ι) (c : ι → L)
    (h : ∀ i ∈ s, c i ≠ ⊥ → ∀ j ∈ s, c j ≠ ⊥ → i = j) :
    size (s.sup c) = ∑ i ∈ s, size (c i) := by
  apply size_sup_indep_eq
  intro t ht i hi hn
  by_cases e : c i = ⊥
  · simp [e]
  · suffices t.sup c = ⊥ by rw [this]; simp
    refine bot_unique (Finset.sup_le fun j hj => ?_)
    exact le_of_eq (by_contra fun ne => hn (h i hi e j (ht hj) ne ▸ hj))

variable {ρ : Type} [Fintype κ]
  (s : Finset ρ) {x : ρ → L} {c : ρ → ι × κ → L}

private lemma thin_rows (hx : s.SupIndep x) (hcx : ∀ b ∈ s, ∀ j, c b j ≤ x b)
    (t : Finset ι)
    (thin : ∀ b ∈ s, ∀ j j', j.1 ∈ t → j'.1 ∈ t →
      c b j ≠ ⊥ → c b j' ≠ ⊥ → j = j') :
    size (s.sup fun b => (t ×ˢ Finset.univ).sup (c b)) =
      ∑ b ∈ s, ∑ i ∈ t, ∑ k, size (c b (i,k)) := by
  rw [size_sup_indep_eq (hx.mono (fun b hb => Finset.sup_le fun _ _ => hcx b hb _))]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [thin_row, Finset.sum_product]
  exact fun _ hi ei _ hj ej => thin _ hb _ _ (Finset.mem_product.mp hi).1
    (Finset.mem_product.mp hj).1 ei ej

lemma row_bound [Fintype ι] (hx : s.SupIndep x)
    (hcx : ∀ b ∈ s, ∀ j, c b j ≤ x b)
    {y : ι → L} (hcy : ∀ b ∈ s, ∀ j, c b j ≤ y j.1)
    (free : Finset ι → Prop) (hone : ∀ i, free {i})
    (thin : ∀ t, free t → ∀ b ∈ s, ∀ j j', j.1 ∈ t → j'.1 ∈ t →
      c b j ≠ ⊥ → c b j' ≠ ⊥ → j = j') :
    (∑ b ∈ s, saving (c b)) ≤ saving y ∧
      ∀ t, free t → ∑ i ∈ t, ∑ k, ∑ b ∈ s, size (c b (i,k)) ≤ size (t.sup y) := by
  let V t := s.sup fun b => (t ×ˢ Finset.univ).sup (c b)
  have val t (ht : free t) : size (V t) = ∑ b ∈ s, ∑ i ∈ t, ∑ k, size (c b (i,k)) :=
    thin_rows s hx hcx _ (thin _ ht)
  have hi t : V t ≤ t.sup y :=
    Finset.sup_le fun _ hb => Finset.sup_le fun _ hj =>
      (hcy _ hb _).trans (Finset.le_sup (Finset.mem_product.mp hj).1)
  constructor
  case right =>
    intro t ht
    refine le_trans ?_ (size_mono (hi _))
    rw [val t ht, Finset.sum_comm (s := s)]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  refine le_trans ?_ (saving_mono (c := fun i => V {i}) (fun i => by simpa using hi {i}))
  unfold saving
  rw [Finset.sum_sub_distrib]
  apply sub_le_sub
  · simp_rw [Fintype.sum_prod_type, fun i => val _ (hone i), Finset.sum_singleton]
    exact le_of_eq Finset.sum_comm
  · refine (size_mono ?_).trans (size_finset_sup_le ..)
    exact Finset.sup_le fun _ _ => Finset.sup_le fun _ hb =>
      le_trans (Finset.sup_mono (Finset.subset_univ _)) (Finset.le_sup (f := fun b => Finset.univ.sup (c b)) hb)
end

variable {A : Arith}

lemma saving_dual {X : A.C} [Torsion X] [Fintype ι] (x : ι → Subobject X) :
    saving (fun i => toDual (x i)) =
      (∑ i, colen (x i)) - colen (Finset.univ.inf x) := by
  change (∑ i, size (toDual (x i))) - size (toDual (Finset.univ.inf x)) = _
  simp only [size_toDual, colen_eq]

variable {F : Level}

/-- A joint family with chosen supports, each free modulo the indicated period. -/
structure Spaced (p : ι → Profile) (L : ℝ) (t : ι → Set ℝ) : Prop where
  on (i) : Amplification.On (p i) (t i)
  free (i) : Amplification.DeckFree L (t i)

/-- Supports also disjoint with combined support deck-free (used for mixed savings). -/
def Clear (L : ℝ) (t : ι → Set ℝ) (r : Finset ι) : Prop :=
  (r : Set ι).Pairwise (fun i j => Disjoint (t i) (t j)) ∧
    Amplification.DeckFree L (⋃ i ∈ r, t i)

def lift (v : FPlace F) : TimeAxis := F.liftTime (F.jump v 1)

lemma lift_pow (v : FPlace F) (k : ℤ) : F.resTime (lift v ^ k) = F.jump v k := by
  rw [lift, map_zpow, Level.resTime_liftTime]
  ext <;> simp

lemma lift_t (v : FPlace F) : (lift v).t = logPeriod v.p := by
  simp [lift]

private lemma apart (m : Mesh) (i j : Index F) (ne : i ≠ j) :
    Disjoint (m.stripe i).band (m.stripe j).band ∨
      (m.stripe i).band = (m.stripe j).band ∧ (m.stripe i).g ≠ (m.stripe j).g := by
  by_cases h : i.1 = j.1
  · refine Or.inr ⟨?_, fun e => ne (Prod.ext h e)⟩
    simp [Stripe.band, Mesh.stripe_x, Mesh.stripe_y, h]
  · exact Or.inl <| disjoint_left.mpr fun _ hi hj =>
      h (((m.floor_eq ..).mpr hi).symm.trans ((m.floor_eq ..).mpr hj))

open Real Filter Amplification

variable {p : ι → Profile} {t : ι → Set ℝ} {v : FPlace F}
  (S : Sheets F (lift v) p) {m : Mesh}

private lemma band (q : S.Index → Step F m)
    (le : ∀ j, (q j).prof ≤ S.f j) {b : Index F} {j : S.Index}
    (hb : b ∈ (q j).supp) :
    (m.stripe b).band ⊆ Ico S.x (S.x + logPeriod v.p) := by
  rw [← lift_t]
  intro x hx
  obtain ⟨u,hu⟩ := (m.stripe b).nonempty_set
  let y : TimeAxis := ⟨x,u.g⟩
  have pos : 0 < (q j).prof y := by
    rw [(q j).prof_on (z := y) (i := b) ⟨hx,hu.2⟩]
    exact (Step.mem_supp ..).mp hb
  exact S.window _ y (pos.trans_le (le j y)).ne'

private lemma thin (q : S.Index → Step F m)
    (le : ∀ j, (q j).prof ≤ S.f j) (sp : Spaced p (logPeriod v.p) t)
    {r : Finset ι} (free : Clear (logPeriod v.p) t r) (b : Index F)
    (i j : S.Index) (hi : i.1 ∈ r) (hj : j.1 ∈ r)
    (pi : 0 < (q i).h b) (pj : 0 < (q j).h b) :
    i = j := by
  obtain ⟨u,hu⟩ := (m.stripe b).nonempty_set
  have active a (pa : 0 < (q a).h b) : u.t + S.k a * logPeriod v.p ∈ t a.1 := by
    let z := lift v ^ S.k a
    have pos : 0 < S.f a u :=
      pa.trans_le (((q a).prof_on hu).symm.trans_le (le a u))
    have pos' : 0 < (S.f a).right z (u*z) := by simpa using pos
    have nz := (pos'.trans_le (S.le_right a.1 a.2 (u*z))).ne'
    simpa [z, lift_t] using sp.on _ _ nz
  have ti := active i pi
  have tj := active j pj
  have eq := free.2 _ (mem_iUnion₂.mpr ⟨_,hi,ti⟩) _ (mem_iUnion₂.mpr ⟨_,hj,tj⟩)
    (S.k i - S.k j) (by push_cast; ring)
  have ks : S.k i = S.k j := by
    exact_mod_cast mul_right_cancel₀ (logPeriod_pos _).ne' (add_left_cancel eq)
  rw [eq] at ti
  exact Prod.ext (by_contra fun ne => disjoint_left.mp (free.1 hi hj ne) ti tj)
    (Subtype.ext ks)


variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]

def eta (v : FPlace F) (I : Stripe F) (k : ℤ) :=
  exp I.x * (F.jump v k).R * logPeriod v.p

def cell (v : FPlace F) (I : Stripe F) (w D : ℝ) (k : ℤ) (a : ℝ) :=
  toDual ((A.shiftAt F (.finite v) D).spec (T.K w (I.shift (F.jump v k)) a))

def bounty [Fintype ι] (v : FPlace F) (I : Stripe F) (k : ι → ℤ) (a : ι → ℝ) :=
  F.mass (.finite v) * I.κ *
    ∑ i, ∑ j, if k i < k j then eta v I (k i) * a i * a j else 0

private lemma row_area [Fintype ι] (v : FPlace F) (I : Stripe F)
    (k : ι → ℤ) (a : ι → ℝ)
    (hu : F.Unram v.p) (hk : ∀ i, k i ≤ 0) (ha : ∀ i, 0 ≤ a i)
    {w D : ℝ}
    (hw : (∑ i, a i) * logPeriod v.p ≤ w)
    (hd : ∑ i, eta v I (k i) * a i ≤ D) :
    bounty v I k a ≤ saving (fun i => cell T v I w D (k i) (a i)) := by
  unfold cell
  rw [saving_dual]
  exact T.packet_deficit v hu I Finset.univ k (fun i _ => hk i) a (fun i _ => ha i) w hw D hd

omit [H.Good A] in
private lemma into_box (hu : F.Unram v.p)
    {I : Stripe F} {k : ℤ} (hk : k ≤ 0)
    {w D C a : ℝ} (hw : C * logPeriod v.p ≤ w)
    (ha : 0 ≤ a) (hac : a ≤ C) (hd : D ≤ eta v I k * (C - a)) :
    cell T v I w D k a ≤ toDual ((A.shiftAt F (.finite v) D).spec (T.K w I C)) := by
  have hp := logPeriod_pos v.p
  let J := I.shift (F.jump v k)
  have e : J.shift (F.jump v (-k)) = I := by simp [J]
  have lo : J.x ≤ I.x :=
    add_le_of_nonpos_right (show (F.jump v k).t ≤ 0 from
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) hp.le)
  have he : exp J.x * logPeriod v.p = eta v I k := by
    simp [J, eta, exp_add, TimeType.R]
  change (A.shiftAt F (.finite v) D).spec (T.K w I C) ≤
    (A.shiftAt F (.finite v) D).spec (T.K w J a)
  rw [← e]
  refine T.K_cross J hu _ ha hac hw (Shift.monotone _ ?_)
  rwa [e, min_eq_left (exp_le_exp.mpr lo), he]

variable [Fintype ι]

private lemma headroom :
    ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∀ (I : Stripe F),
      I.band ⊆ Ico S.x (S.x + logPeriod v.p) →
      ∀ (a : S.Index → ℝ), (∀ j, ∃ z, a j ≤ S.f j z) →
        (∑ j, eta v I (S.k j) * a j ≤ D) ∧
        (∑ j, a j ≤ C) ∧
        (∀ j, a j ≤ C ∧ D ≤ eta v I (S.k j) * (C - a j)) := by
  choose h hh using fun j => (S.f j).bounded
  let r j := (F.jump v (S.k j)).R
  have rp j : 0 < r j := exp_pos _
  have hp := logPeriod_pos v.p
  let hi j := exp (S.x + logPeriod v.p) * r j * logPeriod v.p
  let lo j := exp S.x * r j * logPeriod v.p
  have pos j : 0 < lo j := by have := rp j; unfold lo; positivity
  have nn j : 0 ≤ h j := (abs_nonneg _).trans (hh j 1)
  let D := ∑ j, hi j * h j
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by have := rp j; unfold hi; positivity) (nn j)
  let gap j := D / lo j
  have gn j : 0 ≤ gap j := div_nonneg hD (pos j).le
  let C := ∑ j, (h j + gap j)
  have pay j : 0 ≤ h j + gap j := add_nonneg (nn j) (gn j)
  refine ⟨D,C,hD,Finset.sum_nonneg fun _ _ => pay _, ?_⟩
  intro I band a ha
  obtain ⟨l,u⟩ := band (left_mem_Ico.mpr I.xy)
  have al j : a j ≤ h j := by
    obtain ⟨z,hz⟩ := ha j
    exact hz.trans ((le_abs_self _).trans (hh j z))
  have high j : eta v I (S.k j) ≤ hi j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr u.le) (rp j).le) hp.le
  have low j : lo j ≤ eta v I (S.k j) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr l) (rp j).le) hp.le
  refine ⟨Finset.sum_le_sum ?_, Finset.sum_le_sum ?_, ?_⟩
  · exact fun j _ => (mul_le_mul_of_nonneg_left (al j)
      ((pos j).le.trans (low j))).trans (mul_le_mul_of_nonneg_right (high j) (nn j))
  · exact fun j _ => (al j).trans (le_add_of_nonneg_right (gn j))
  · intro j
    have hC : h j + gap j ≤ C := Finset.single_le_sum (fun i _ => pay i) (Finset.mem_univ j)
    have gap_room : gap j ≤ C - a j := by linarith only [hC, al j]
    refine ⟨sub_nonneg.mp ((gn j).trans gap_room),
      ((div_le_iff₀' (pos j)).mp gap_room).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (low j) ((gn j).trans gap_room)

def stepBounty (q : S.Index → Step F m) : ℝ :=
  F.mass (.finite v) * logPeriod v.p * (∑ i, ∑ j,
    if S.k i < S.k j then (lift v ^ S.k i).R * ((q i).pair (q j)).lower else 0)

private lemma stepBounty_eq (q : S.Index → Step F m) {s : Finset (Index F)}
    (h : ∀ j, (q j).supp ⊆ s) :
    stepBounty S q = ∑ b ∈ s, bounty v (m.stripe b) S.k (fun j => (q j).h b) := by
  unfold stepBounty bounty
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases lt : S.k i < S.k j
  · have hz : (lift v ^ S.k i).R = (F.jump v (S.k i)).R := by rw [← lift_pow]; rfl
    simp only [_root_.ite_eq_left lt, (q i).pair_lower _ (h i), Finset.mul_sum, eta, hz]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [lt]

lemma step_bound
    (sp : Spaced p (logPeriod v.p) t) (hu : F.Unram v.p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ w in atTop,
      (∀ i, Rational (T.kernel w (p i))) →
      ∀ {m : Mesh} (q : S.Index → Step F m),
      (∀ j, (q j).prof ≤ S.f j) →
      let d := A.shiftAt F (.finite v) D
      let y i := toDual (d.spec (T.kernel w (p i)))
      stepBounty S q ≤ saving y ∧
      ∀ r, Clear (logPeriod v.p) t r →
        ∑ i ∈ r, ∑ k, (q (i,k)).prof.mu * d.cost ≤ size (r.sup y) := by
  classical
  obtain ⟨D,C,hD,hC,cap⟩ := headroom S
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop (C * logPeriod v.p)] with w hw
  intro rat m q le d y
  have hp := logPeriod_pos v.p
  let s := Finset.univ.biUnion (fun j => (q j).supp)
  have incl j : (q j).supp ⊆ s := fun _ hb =>
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hb⟩
  have fit b (hb : b ∈ s) : (m.stripe b).band ⊆ Ico S.x (S.x + logPeriod v.p) := by
    obtain ⟨_,_,hq⟩ := Finset.mem_biUnion.mp hb
    exact band S q le hq
  let a b j := (q j).h b
  have ha b j : 0 ≤ a b j := (q j).nn _
  have hk j : S.k j ≤ 0 := S.le _
  have point b j : ∃ z, a b j ≤ S.f j z := by
    obtain ⟨u,hu⟩ := (m.stripe b).nonempty_set
    exact ⟨_, ((q j).prof_on hu).symm.trans_le (le j u)⟩
  have room b hb := cap _ (fit b hb) _ (point b)
  let x (b : Index F) := toDual (d.spec (T.K w (m.stripe b) C))
  let c b j := cell T v (m.stripe b) w D (S.k j) (a b j)
  have hx : s.SupIndep x :=
    T.periodPack hu (A.shiftAt_le_shiftP F v _) hC hw s _ _ fit
      (fun _ _ _ _ => apart m _ _)
  have toX b (hb : b ∈ s) j : c b j ≤ x b :=
    into_box T hu (hk j) hw (ha ..)
      (room b hb |>.2.2 j).1 (room b hb |>.2.2 j).2
  have toY b (_ : b ∈ s) j : c b j ≤ y j.1 := by
    refine d.spec_mono (rat _) (T.K_rat _ _ (ha b j)) ?_
    rw [← T.kernel_packet _ _ (ha b j)]
    refine T.kernel_antitone _ (Stripe.packet_nonneg _ (ha b j)) ?_
    rw [← lift_pow, ← Stripe.right_packet]
    refine le_trans ?_ (S.le_right j.1 j.2)
    exact (Profile.right_le_right ..).mpr (((q j).packet_le b).trans (le j))
  have pos b j (hc : c b j ≠ ⊥) : 0 < a b j := by
    refine (ha b j).lt_of_ne fun h => hc ?_
    simp [c, cell, ← h]
  have one i : Clear (logPeriod v.p) t {i} := by
    simpa [Clear] using sp.free i
  obtain ⟨save,sz⟩ := row_bound s hx toX toY _ one
    (fun _ fr b _ i j hi hj ci cj =>
      thin S q le sp fr b i j hi hj (pos _ _ ci) (pos _ _ cj))
  constructor
  · rw [stepBounty_eq _ _ incl]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_) save
    exact row_area T _ _ _ _ hu hk (ha b)
      ((mul_le_mul_of_nonneg_right (room b hb).2.1 hp.le).trans hw)
      (room b hb).1
  · have len b (hb : b ∈ s) j : size (c b j) = (q j).h b * (m.stripe b).κ * d.cost := by
      have act : a b j * logPeriod v.p ≤ w :=
        (mul_le_mul_of_nonneg_right (room b hb |>.2.2 j).1 hp.le).trans hw
      unfold c cell
      rw [size_toDual, ← colen_eq, T.K_spec_colen_of_active _ _ (ha b j) act, Stripe.shift_κ]
    intro r fr
    refine le_trans (le_of_eq ?_) (sz r fr)
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Step.mu_summation _ (incl _), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ hb => (len _ hb _).symm

end BSD.P2.Tape.Pack

end OAI.NumberTheory.BirchSwinnertonDyer
