module

public import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Assemble
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Clear
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.BlochKato.Positive.Growth.Basis
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Trace data from P7

For the Gram estimate we use a prime law for a tensor product
of weight zero (via P8 `ClearPNT`, ultimately P7 smooth cancellation),
in unit-length log-window limits.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Positive.Growth

open GaloisReciprocity
open FRep WeightMonodromy PNT _root_.Filter Real Topology

local notation "G" => AbsGal ℚ
variable {p : ℕ} [Fact p.Prime] {X Y : FRep (QpBar p) G}
local notation "k" => QpBar p

theorem roots_iff {v : FinPlace ℚ} {z : k} :
    z ∈ X.aFrobRoots v ↔
      ∃ T : FRep k G, T.Simple ∧ T.IsSubquotient X ∧ z ∈ T.aFrobRoots v := by
  unfold aFrobRoots
  constructor
  · induction X using ses_induction with
    | zero X h =>
      simp [Multiset.card_eq_zero.mp ((card_roots X v.aFrob).trans h)]
    | step A B C e s ih =>
      rw [e.roots, Multiset.mem_add]
      rintro (h | h)
      · exact ⟨_, s, e.isSubquotient_left, h⟩
      · obtain ⟨T, t, q, h⟩ := ih h
        exact ⟨T, t, q.trans e.isSubquotient_right, h⟩
  · rintro ⟨T, -, q, h⟩
    obtain ⟨_, _, _, e, d⟩ := q.exists_ses
    rw [e.roots, d.roots]
    simp [h]

variable [PeriodRings] [GoodPrimeTheorem]

public theorem match_simple_weights [GeoAPI] [LocalWDData] [AwayTheorem]
    (g : X.Geometric) : WeightsMatch X := by
  refine ⟨fun _ q => g.of_subquotient q, ?_, ?_⟩
  · rintro _ ⟨Y, s, q, rfl⟩
    obtain ⟨n, h⟩ := (GoodPrimeTheorem.simple (g.of_subquotient q) s).weight_int
    exact ⟨n, by rw [h, Rat.cast_intCast]⟩
  intro ι v hv
  have value {Y : FRep k G} (s : Y.Simple) (q : Y.IsSubquotient X) (z) (hz : z ∈ Y.aFrobRoots v) :=
    (((AwayTheorem.away (g.of_subquotient q) s).weight v (hv.of_subquotient q) z hz).map ι).norm
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨Y, s, q, hz⟩ := roots_iff.mp hz
    exact ⟨_, ⟨Y, s, q, rfl⟩, value s q z hz⟩
  · rintro ⟨-, ⟨Y, s, q, rfl⟩, rfl⟩
    have card : 0 < (Y.aFrobRoots v).card := by rw [aFrobRoots, card_roots]; exact s.dim_pos
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp card
    exact ⟨z, roots_iff.mpr ⟨Y, s, q, hz⟩, (value s q z hz).symm⟩

theorem bound (ι : k ≃+* ℂ) (g : X.Geometric) (s : X.Simple) :
    Bound (fun v => ι (X.aFrobTrace v)) ((X.arithWeight : ℝ) / 2) := by
  refine ⟨log X.dim, ?_⟩
  filter_upwards [(GoodPrimeTheorem.simple g s).weight] with v hv
  rw [exp_add, exp_log (by exact_mod_cast s.dim_pos), ← q_pow]
  exact ((bound_aFrobTrace (fun x hx => (hv x hx).le)).map ι).norm_le

theorem pure_weight (ι : k ≃+* ℂ) (g : X.Geometric) (s : X.Simple)
    {w : ℤ} (h : X.arithWeight = w) : X.HasWeight ι (-w) := by
  rw [hasWeight_iff_arithmetic]
  filter_upwards [(GoodPrimeTheorem.simple g s).weight] with v hv x hx
  simpa [h] using ((hv x hx).map ι).norm

/-- Arithmeticity and size in fixed integral coordinates for effective
traces. Allows changing the function on finitely many primes. -/
theorem coordinates (g : X.Geometric) (s : X.Simple) (e : X.Effective)
    (f : FinPlace ℚ → k) (eq : f =ᶠ[cofinite] X.aFrobTrace) :
    Nonempty (Coordinates f ((X.arithWeight : ℝ) / 2)) := by
  have h := GoodPrimeTheorem.simple g s
  let σ : AlgClosure ℚ →+* k := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨E, fin, roots⟩ := h.field σ
  let τ := σ.comp E.val.toRingHom
  have := NumberField.of_module_finite ℚ E
  refine coordinates_of_bound E τ (Nat.cast_nonneg X.dim) ?_
  filter_upwards [eq, roots, h.integral e, h.weight] with v eq roots hi hw
  obtain ⟨x, hx, eq'⟩ := roots.sum_in_field
  let y : E := ⟨x, hx⟩
  have t : X.aFrobTrace v = τ y := (sum_roots X _).symm.trans eq'
  refine ⟨y, eq.trans t, ?_, fun φ => ?_⟩
  · exact (isIntegral_algHom_iff τ.toIntAlgHom τ.injective).mp
      (show IsIntegral ℤ (τ y) from t ▸ integral_aFrobTrace hi)
  · have b := bound_aFrobTrace (fun z hz => (hw z hz).le)
    rw [t, allNormLe_map_iff] at b
    exact (b.map φ).norm_le

theorem arithmetic [GeoAPI] (g : X.Geometric) (s : X.Simple) :
    Arithmetic X.aFrobTrace ((X.arithWeight : ℝ) / 2) := by
  obtain ⟨a, b, r⟩ := X.exists_htRange
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-a))] with n hn
  have eq : ((X.tate n).arithWeight : ℝ) / 2 = n + (X.arithWeight : ℝ) / 2 := by
    rw [g.arithWeight_tate s.dim_pos.ne']
    push_cast
    ring
  rw [← eq]
  refine coordinates (g.tate _) (s.twist _) ?_ _ ?_
  · intro τ i hi
    exact (neg_le_iff_add_nonneg'.mp hn).trans ((r.tate g _) τ i hi).1
  · filter_upwards [g.eventually_good] with v hv
    exact (aFrobTrace_tate X n hv.1).symm

def win (s : ℕ) := (ideals ℚ).window (Set.Ico (s : ℝ) (s + 1))

variable [Fwd.ClearPNT] [WeightFiltrationTheory]

omit [GoodPrimeTheorem] in
theorem law (ι : k ≃+* ℂ) (g : X.Geometric) (w : X.HasWeight ι 0) :
    Tendsto (fun s => ∑ v ∈ win s, (mass v : ℂ) * ι (X.aFrobTrace v))
      atTop (𝓝 (homDim 1 X)) := by
  have c : Fwd.Clear ι 0 X := ⟨g, g.pure_semisimple w, w⟩
  have h := c.pnt rfl
  simp only [Fwd.note, Fwd.pitchWeight_zero, zpow_one, one_mul] at h
  have limit := (h.mass_window 0 1 (fun s => Set.Ico s (s+1))
    (fun _ => by rw [add_zero]; exact Window.Ico (by linarith))).comp tendsto_natCast_atTop_atTop
  simp only [sub_zero, one_smul, Size.mass, Complex.real_smul] at limit
  exact limit

variable [GeoAPI]

def windows (ι : k ≃+* ℂ) : Windows where
  win := win
  mem _ _ h := ((ideals ℚ).mem_window bddAbove_Ico).mp h
  mass_limit := by
    have h := law ι geometric_one hasWeight_one
    simpa [Function.comp_def, aFrobTrace, simple_one.homDim_self, ← Complex.ofReal_sum] using
      (Complex.continuous_re.tendsto _).comp h

/-- Mixed first moment. -/
theorem gram (ι : k ≃+* ℂ)
    (gx : X.Geometric) (gy : Y.Geometric) (sx : X.Simple) (sy : Y.Simple)
    (eq : X.arithWeight = Y.arithWeight) :
    (windows ι).Mean (fun v => ι (X.aFrobTrace v) * ι (Y.dual.aFrobTrace v)) (Y.homDim X) := by
  obtain ⟨w, h⟩ := (GoodPrimeTheorem.simple gy sy).weight_int
  have wt : (Y.dual.tensor X).HasWeight ι 0 := by
    simpa using (pure_weight ι gy sy h).dual.tensor (pure_weight ι gx sx (eq.trans h))
  rw [homDim_eq_invariant, Windows.Mean]
  simpa only [aFrobTrace, char_tensor, Pi.mul_apply, map_mul, mul_comm, windows] using
    law ι (gy.dual.tensor gx) wt

public theorem inputs [LocalWDData] [AwayTheorem] : Inputs p where
  matches_weight _ := match_simple_weights
  descent h c := by
    obtain ⟨K, fin, t⟩ := c.exists_finite_coeff ℚ_[p] (fun () => h.vec) (fun () => h.ev 1)
    exact ⟨K, fin, fun g => h.ev_one_ρ_vec g ▸ t g () ()⟩
  data s geo := by
    obtain ⟨ι⟩ := exists_padic_complex_equiv p
    refine ⟨ι, {
      windows := windows ι
      weight := fun i => i.val.out.arithWeight / 2
      f := fun i => i.val.out.aFrobTrace
      dual := fun i => i.val.out.dual.aFrobTrace
      arithmetic := fun i => arithmetic (geo _ i.2) i.val.simple_out
      bound := fun i => bound ι (geo _ i.2) i.val.simple_out
      dual_bound := fun i => ?_
      gram := fun i j eq => ?_
    }, fun _ => rfl, fun _ => rfl⟩
    · have g := geo _ i.2
      simpa only [g.arithWeight_dual, Rat.cast_neg, neg_div] using
        bound ι g.dual i.val.simple_out.dual
    · have eq' := Rat.cast_injective (div_left_inj' two_ne_zero |>.mp eq)
      have hi := i.val.simple_out
      have hj := j.val.simple_out
      have h := gram ι (geo _ i.2) (geo _ j.2) hi hj eq'
      split
      · rename_i hij
        subst j
        rwa [hi.homDim_self, Nat.cast_one] at h
      · rename_i hij
        have ne : ¬ j.val.out.Iso i.val.out :=
          fun iso => hij (Subtype.ext ((Irr.iso_out ..).mp iso).symm)
        rwa [hj.homDim_zero hi ne, Nat.cast_zero] at h

end OAI.NumberTheory.Langlands.BlochKato.Positive.Growth
