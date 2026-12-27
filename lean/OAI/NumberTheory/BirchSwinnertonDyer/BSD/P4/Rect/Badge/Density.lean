module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Badge.Zoom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.FlagFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.SightTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Reel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Fly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Plate density

`Slope` and `density`: the `J(B)` density with atomic contribution
per basis element in the horizontal flag (grade zero contributes
nothing since plates are nonempty-face).

`wt_bound`: divide into small cells to bound rank by the measure
of the support. This also gives `ext`: vanishing on fine cells
at almost all points detects vanishing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rect.Badge

open Shore MeasureTheory Filter
open Real (exp)

variable {C : Context} {Y : Primary}
variable {A B : Plate} {s : Finset ℝ}

section
open Depth RankCat
variable {R : P2.Realization} {X X' X'' : Log.Raw R.W.AQ}

/-- Weight: lattice rank on core arrows, seen in the fully faithful cabin. -/
def wt (f : (cabinAQ R).obj X ⟶ (cabinAQ R).obj X') : ℝ :=
  rk ((cabin R).preimage f)

variable (f g : (cabinAQ R).obj X ⟶ (cabinAQ R).obj X')

lemma wt_add : wt (f + g) ≤ wt f + wt g := by
  have e : (cabin R).preimage (f+g) = (cabin R).preimage f + (cabin R).preimage g := by
    apply (cabin R).map_injective
    rw [Functor.map_preimage, Functor.map_add, Functor.map_preimage, Functor.map_preimage]
  rw [wt, e]
  exact rk_add_le ..

lemma wt_comp (h : (cabinAQ R).obj X' ⟶ (cabinAQ R).obj X'') :
    wt (f ≫ h) ≤ wt f := by
  rw [wt, Functor.preimage_comp]
  exact rk_comp_le_left ..

lemma wt_target : wt f ≤ wt (𝟙 ((cabinAQ R).obj X')) := by
  conv_lhs => rw [← comp_id f]
  rw [wt, Functor.preimage_comp]
  exact rk_comp_le_right ..

lemma wt_nonpos : wt f ≤ 0 ↔ f = 0 := by
  rw [wt, (rk_nonneg _).ge_iff_eq, eq_comm, rk_eq_zero,
    ← (cabin R).map_injective.eq_iff, Functor.map_preimage, Functor.map_zero]

lemma wt_id (X : Log.Raw R.A) :
    wt (𝟙 ((cabinAQ R).obj ((Log.Raw.baseChange R.W.aAQ).obj X))) = R.rankA.raw (𝟙 X) := by
  change rk ((cabin R).preimage (𝟙 ((cabin R).obj (R.W.extend.obj X)))) = _
  rw [Functor.preimage_id, ← R.W.extend.map_id, R.rankA_raw]
  rfl

end

/-- The nominal plate in fog. -/
abbrev pane (C : Context) (Y : Primary) (A : Plate) :=
  (cabinAQ C.R).obj ((Backdrop.nominal C).cell Y A)

abbrev act (C : Context) (Y : Primary) (ab : A ≤ B) : pane C Y A ⟶ pane C Y B :=
  (cabinAQ C.R).map ((Backdrop.nominal C).act Y ab)

lemma act_id (C : Context) (Y : Primary) (A : Plate) :
    act C Y (le_refl A) = 𝟙 _ :=
  (congrArg (cabinAQ C.R).map ((Backdrop.nominal C).go_id Y _)).trans
    ((cabinAQ C.R).map_id _)

@[reassoc] lemma act_act {D} (ab : A ≤ B) (bd : B ≤ D) :
    act C Y ab ≫ act C Y bd = act C Y (ab.trans bd) := by
  rw [act, act, ← Functor.map_comp]
  exact congrArg _ ((Backdrop.nominal C).go_go Y _ _)

/-- Density coefficient (as function of dimension). Use `fromBasis`
with any pole-adapted basis. -/
structure Slope (C : Context) (Y : Primary) where
  coeff : ℕ → ℝ
  pos : ∀ d, 0 ≤ coeff d
  sound : ∀ (A : Plate), Here C A.face →
    wt (𝟙 (pane C Y A)) = coeff A.face.card *
      ∏ i ∈ A.face, max (exp (A.slab i).hi - exp (A.slab i).lo) 0

namespace Slope

def fromBasis (C : Context) (Y : Primary) (p : Nat.Primes) {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ_[p] (Y.dR p)) (m : ι → ℕ)
    (hm : ∀ i, m i ≤ Y.height ∧ b i ∈ Y.flag p (m i) ∧
      (0 < m i → Y.Silent p (m i - 1) (b.coord i))) : Slope C Y where
  coeff d := ∑ i, (↑(m i) / C.R.b) ^ d
  pos d := by have := C.R.b_pos; positivity
  sound A h := (wt_id ((Backdrop.nominal C).cellZ Y A)).trans
    (Rect.plate_rank Y A h p b m hm)

lemma exists_slope (C : Context) (Y : Primary) : Nonempty (Slope C Y) := by
  obtain ⟨ι, _, b, h⟩ := Y.flag_basis ⟨2,Nat.prime_two⟩
  choose m hm using h
  exact ⟨fromBasis C Y _ b m hm⟩

variable (r : Slope C Y)

def density (x : s → ℝ) : ℝ :=
  r.coeff s.card * ∏ i, exp (x i)

lemma density_nonneg (x : s → ℝ) : 0 ≤ r.density x :=
  mul_nonneg (r.pos _) (by positivity)

lemma integrable (e : A.face = s) :
    IntegrableOn r.density (locus s A.set) := by
  subst s
  rw [locus_plate, IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  refine Integrable.const_mul (Integrable.fintype_prod (f := fun _ => exp) fun i => ?_) _
  exact Real.continuous_exp.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

lemma wt_id_eq (e : A.face = s) (ha : Here C A.face) :
    wt (𝟙 (pane C Y A)) = ∫ x in locus s A.set, r.density x := by
  subst s
  unfold density
  rw [r.sound A ha, locus_plate, volume_pi, Measure.restrict_pi_pi,
    integral_const_mul, integral_fintype_prod_eq_prod (fun _ => exp)]
  rw [← Finset.prod_attach A.face, Finset.attach_eq_univ]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  obtain h|h := le_total (A.slab i).lo (A.slab i).hi
  · rw [Slab.set, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      integral_exp, max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
  · rw [max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      (Slab.set_eq_empty _).mpr h, setIntegral_empty]

lemma wt_id_le (e : A.face = s) :
    wt (𝟙 (pane C Y A)) ≤ ∫ x in locus s A.set, r.density x := by
  by_cases h : Here C A.face
  · exact (r.wt_id_eq e h).le
  · refine le_trans ((wt_nonpos _).mpr ?_) (integral_nonneg r.density_nonneg)
    exact ((cabinAQ C.R).map_isZero ((Backdrop.nominal C).K_out Y (.cell A) h)).eq_of_tgt _ _

variable {X : Log.Raw C.R.W.AQ}

private lemma wt_cut {i : ℝ} (hi : i ∈ A.face) (c)
    (f : (cabinAQ C.R).obj X ⟶ pane C Y A) :
    wt f ≤ wt (f ≫ act C Y (A.le_left i c)) + wt (f ≫ act C Y (A.le_right i c)) := by
  have k : Bisect (act C Y (A.le_left i c)) (act C Y (A.le_right i c)) :=
    ((Backdrop.nominal C).cell_split Y A i hi c).map _
  obtain ⟨l,h,_,_,_,_,sum⟩ := Bisect.iff.mp k
  conv_lhs => rw [← comp_id f, ← sum, comp_add, ← assoc, ← assoc]
  exact (wt_add ..).trans (add_le_add (wt_comp _ l) (wt_comp _ h))

private lemma witnesses {d : ℝ} (t : Plate.Tiled (·.Small d) A)
    (f : (cabinAQ C.R).obj X ⟶ pane C Y A) (e : A.face = s) :
    ∃ U ⊆ locus s A.set, MeasurableSet U ∧
      wt f ≤ (∫ x in U, r.density x) ∧
      ∀ x ∈ U, ∃ B, ∃ h : A ≤ B, B.face = s ∧ B.Small d ∧
        x ∈ locus s B.set ∧ f ≫ act C Y h ≠ 0 := by
  induction t with
  | @dead A g =>
    have z : f = 0 :=
      ((cabinAQ C.R).map_isZero ((Backdrop.nominal C).cell_empty Y A g)).eq_of_tgt _ _
    exact ⟨∅, Set.empty_subset _, .empty, by rw [setIntegral_empty, wt_nonpos]; exact z,
      fun _ hx => hx.elim⟩
  | @leaf A g =>
    by_cases z : f = 0
    · exact ⟨∅, Set.empty_subset _, .empty, by rw [setIntegral_empty, wt_nonpos]; exact z,
        fun _ hx => hx.elim⟩
    exact ⟨_, .rfl, measurable_locus (measurable_plate _), (wt_target f).trans (r.wt_id_le e),
      fun _ hx => ⟨_,le_rfl,e,g,hx, by rwa [act_id, comp_id]⟩⟩
  | @cut A i hi c _ _ ih jh =>
    have l := A.le_left i c
    have k := A.le_right i c
    obtain ⟨U,su,mu,bu,wu⟩ := ih (f ≫ act C Y l) e
    obtain ⟨V,sv,mv,bv,wv⟩ := jh (f ≫ act C Y k) e
    have au := su.trans (Set.preimage_mono (Plate.set_anti l))
    have av := sv.trans (Set.preimage_mono (Plate.set_anti k))
    refine ⟨U ∪ V, Set.union_subset au av, mu.union mv, ?_, ?_⟩
    · rw [setIntegral_union _ mv ((r.integrable e).mono_set au) ((r.integrable e).mono_set av)]
      · exact (wt_cut hi c f).trans (add_le_add bu bv)
      · rw [A.left_set hi] at su
        rw [A.right_set hi] at sv
        exact Set.disjoint_left.mpr fun x a b =>
          not_lt_of_ge (show c ≤ fill s x i from (sv b).2) (su a).2
    · rintro x (h | h)
      · obtain ⟨B,ab,eb,b,m,n⟩ := wu _ h
        rw [assoc, act_act] at n
        exact ⟨_,l.trans ab,eb,b,m,n⟩
      · obtain ⟨B,ab,eb,b,m,n⟩ := wv _ h
        rw [assoc, act_act] at n
        exact ⟨_,k.trans ab,eb,b,m,n⟩

/-- The plate support bound. It suffices to test on same-face restrictions. -/
lemma wt_bound {V : Set (A.face → ℝ)} (sub : V ⊆ locus A.face A.set)
    (mv : MeasurableSet V) (f : (cabinAQ C.R).obj X ⟶ pane C Y A)
    (h : ∀ᵐ x ∂volume, x ∉ V → ∃ d > 0,
      ∀ B (ab : A ≤ B), B.face = A.face → B.Small d → x ∈ locus A.face B.set →
        f ≫ act C Y ab = 0) :
    wt f ≤ ∫ x in V, r.density x := by
  let d (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have lim : Tendsto d atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose U su mu bu wu using
    (fun n => r.witnesses (.small A (show 0 < d n by unfold d; positivity)) f rfl)
  let W n := U n ∪ V
  have mw n : MeasurableSet (W n) := (mu n).union mv
  have sw n : W n ⊆ _ := Set.union_subset (su n) sub
  have int := r.integrable (A := A) rfl
  have intw n := (int.mono_set (sw n)).integrable_indicator (mw n)
  rw [← integral_indicator mv]
  refine ge_of_tendsto' (tendsto_integral_of_dominated_convergence _
    (fun n => (intw n).aestronglyMeasurable)
    (int.integrable_indicator (measurable_locus (measurable_plate A))) ?_ ?_) ?_
  · exact fun n => .of_forall fun x => by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun t _ => r.density_nonneg t) x)]
      exact Set.indicator_le_indicator_of_subset (sw n) r.density_nonneg x
  · filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    by_cases v : x ∈ V
    · exact .of_forall fun n => by
        dsimp only
        rw [Set.indicator_of_mem v, Set.indicator_of_mem (show x ∈ W n from .inr v)]
    · obtain ⟨c,p,test⟩ := hx v
      filter_upwards [lim.eventually (ge_mem_nhds p)] with n dn
      rw [Set.indicator_of_notMem v, Set.indicator_of_notMem]
      rintro (u | u)
      · obtain ⟨B,ab,e,g,m,ne⟩ := wu n x u
        exact ne (test B ab e (fun _ t => (g _ t).trans dn) m)
      · exact v u
  · intro n
    rw [integral_indicator (mw n)]
    exact (bu n).trans (setIntegral_mono_set (int.mono_set (sw n))
      (.of_forall r.density_nonneg) (.of_forall Set.subset_union_left))

end Slope

/-- Local detection. -/
lemma ext {X : Log.Raw C.R.W.AQ} {f g : (cabinAQ C.R).obj X ⟶ pane C Y A}
    (h : ∀ᶠ z in zoom A, f ≫ act C Y z.le = g ≫ act C Y z.le) : f = g := by
  obtain ⟨r⟩ := Slope.exists_slope C Y
  rw [← sub_eq_zero, ← wt_nonpos]
  refine (r.wt_bound (Set.empty_subset _) .empty _ ?_).trans setIntegral_empty.le
  filter_upwards [h A.face le_rfl] with _ ⟨d,p,u⟩
  exact fun _ => ⟨d,p,fun _ i e l m => by rw [sub_comp]; exact sub_eq_zero.mpr (u _ i e l m)⟩

end BSD.P4.Rect.Badge

end OAI.NumberTheory.BirchSwinnertonDyer
