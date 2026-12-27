module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.DewPoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus.TorusArena
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Energy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Api
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full

/-!
# Transversality

Low-energy pairs with one cheap shear direction. Prove a crossing
inequality for two such pairs (cheap directions opposite): a lower
bound on two squared distances controls the other diagonal sum
from below. Finite digit accuracy, with fixed loss in resolution.

As in Ad G we compare distances where holomorphic shear and shifted
antiholomorphic shear agree and where they disagree. Use exact
dyadics; here use a scalar Dirichlet estimate in place of harmonic
averaging (`Strip`).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World.Pad

/-! ## Mass on resolved bands via total energy on a torus -/

open RS Torus Metric MeasureTheory CAT
open scoped ENNReal NNReal

abbrev little (S : World) {α : Type} [Finite α] (b : α → Band) :=
  W.radial (S.beacon (Labels b) 0)

lemma ball_view (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {S : World} {I : Span} {α : Type} [Fintype α] [DecidableEq α] (b : Band)
    {ρ : deck → _} {f : ℂ → S.Pad I α} {K : ℝ≥0},
    Mon ρ f → LipschitzWith K f →
    let B : α → Band := fun _ => b
    ((little S B).mass (view B ∘ f)).real (closedBall 0 r) ≤
      C * ((prim _ _ _).mass f).real arena.fund := by
  obtain ⟨C,p⟩ := arena.compact_le_total (isCompact_closedBall (0:ℂ) r)
  refine ⟨C,Nat.cast_nonneg _,?_⟩
  intro S I α _ _ b ρ f K m lip B
  have n (z) : NiceAt f z := lip.lipAt.niceAt
  have k : IsCompact (closure arena.fund) := by
    have t : arena.tail 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i,_⟩ => Empty.elim i
    simpa [t] using arena.law_fund.compact 0
  have v : Valid arena ρ f :=
    ⟨m,n,(measure_mono subset_closure).trans_lt (dir_mass_lt_top k (fun z _ => n z))⟩

  let g := view B ∘ f
  let μ := (little S B).mass g
  have inv : IsPeriodM (⊤ : Subgroup deck) μ := by
    rw [isPeriodM_iff]
    intro d _
    refine ⟨(arena.emb d).measurable.aemeasurable, ?_⟩
    have h := (m.integral d⁻¹).fits b
    let e := h.map.toEquiv
    have eq : g ∘ (d⁻¹ • ·) = Sky.perm e ∘ g :=
      funext fun z => (congrArg (view B) (m.equivariant d⁻¹ z)).trans (view_act h _)
    have a := (little S B).pre_smul arena g d⁻¹
    rw [inv_inv, eq] at a
    apply a.symm.trans
    have s := (Sky.preserves_perm e).radial_mass (Sky.isometry_perm _) (S.beacon _ 0) g
    rw [perm_beacon] at s
    exact s

  have r : arena.Reg g := v.reg_view b
  have t : arena.total μ < ∞ := r.finite_primitive (little S B)
  have z := p ⊤ inferInstance inferInstance μ inv
  rw [Subgroup.index_top, Nat.cast_one, mul_one] at z
  have z' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) t.ne) z
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at z'
  rw [← m.J_eq]
  refine z'.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (r.J_eq (little S B)).symm.trans_le (v.J_view_le b)

/-! ## The shear planes -/

open Twin Boost
open scoped ComplexConjugate

variable {S : World} {I : Span}

def wind (p : S.Pad I P) (z : ℂ) := p.whirl (U z)

def meet (z : ℂ) : ℂ := 1 - conj z

lemma wind_add (p : S.Pad I P) (z w : ℂ) :
    p.wind (z+w) = (p.wind w).wind z := by
  rw [wind, U_add, whirl_mul _ (U_unit _) (U_unit _)]; rfl

lemma step_gauss (g : deck) : Torus.step g ∈ gauss :=
  ⟨⟨g.re,rfl⟩, ⟨g.im,rfl⟩⟩

lemma mon_wind (p : S.Pad I P) :
    Mon (fun g => lab (U (Torus.step g))) p.wind where
  integral g := iso_U (step_gauss g)
  equivariant g z := by rw [Torus.smul_def, add_comm, wind_add]; rfl

lemma mon_meet (p : S.Pad I P) :
    Mon (fun g => lab (U (-conj (Torus.step g)))) (p.wind ∘ meet) where
  integral g := iso_U (gauss.neg_mem (gauss_conj (step_gauss g)))
  equivariant g z := by
    have h : meet (g • z) = -conj (Torus.step g) + meet z := by
      rw [meet,Torus.smul_def,map_add,meet]; abel
    rw [Function.comp_apply, h, wind_add]; rfl

variable {x y : S.Pad I (Fin 2)}

lemma mass_meet :
    (prim _ _ _).mass ((y.ten x).wind ∘ meet) =
      (prim _ _ _).mass (fun z => (x.ten y).whirl (L (1-conj z))) := by
  let f z := (x.ten y).whirl (L (meet z))
  have h : (y.ten x).wind ∘ meet = act (lab cross) ∘ f := funext fun z => by
    change (y.ten x).whirl _ = ((x.ten y).whirl _).whirl cross
    rw [whirl_cross_L, whirl_cross_ten]
  exact (congrArg _ h).trans (mass_act _ f)

lemma lip_meet {a} (h : x.SPD y a) :
    LipschitzWith ⟨a,h.nonneg⟩ ((x.ten y).wind ∘ meet) := by
  have e : Isometry meet := isometry_iff_dist_eq.mpr fun z w => by
    rw [meet, meet, dist_eq_norm, sub_sub_sub_cancel_left, ← map_sub,
      Complex.norm_conj, ← dist_eq_norm, dist_comm]
  simpa using! h.lip_U.comp e.lipschitzWith

/-- Passing the line with two shears gives an effective swap. -/
lemma cost_exchange (hx : x.Node) (hy : y.Node) (h : y.SPD x 4) :
    dist (((x.ten y).wind 1).whirl (L (-1))) (y.ten x) ≤ 4 := by
  let d : Fin 2 → ℂ := ![-1,1]
  have u : IsUnit (Matrix.diagonal d) :=
    SqMat.diag_unit (by intro i; fin_cases i <;> simp [d])
  let g := cross * Matrix.diagonal d
  have e : (x.ten y).whirl g = y.ten x := by
    rw [whirl_mul _ cross_unit u, hx.whirl_diag hy (by intro i; fin_cases i <;> simp [d]),
      whirl_cross_ten]
  rw [wind, ← whirl_mul _ (L_unit _) (U_unit _), exchange,
    whirl_mul _ (cross_unit.mul u) (L_unit _), ← e, dist_whirl]
  simpa using h.cost_L 1

end BSD.Ad.World.Pad

namespace BSD.Ad.Macro.Transverse

open Twin World World.Pad _root_.Filter Filter
open BirchSwinnertonDyer.BSD.Ad.Strip (Wispy spike digits)
open RS Metric MeasureTheory

variable {ι : Type} {e : Macro ι} {I : Span}
variable {x y Y X : e.Roll I (Fin 2)}

/-! ## Bands and wispy fields -/

abbrev window₂ (e : Macro ι) (n : ℕ) : Strip ι P :=
  fun i _ => e.testBand n i

lemma span_small (e : Macro ι) (n : ℕ) : (e.span (window₂ e n).L).Small := by
  have h : e.span (window₂ e n).L =
      e.span (e.test n).L + e.span (e.test n).L := by
    rw [span_strip, span_strip, Fintype.sum_sum_type]
    rfl
  rw [h, e.span_test]
  exact (Dim.small_ofReal _).add (Dim.small_ofReal _)

lemma window_diam (e : Macro ι) (I : Span) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in e.filter, ∀ p q : (e.s i).Pad I P,
      dist (p.view (window₂ e n i)) (q.view (window₂ e n i)) ≤ C * √(e.s i).r := by
  obtain ⟨B,b,h⟩ := e.scale_small_iff.mp (span_small e n)
  refine ⟨I.width * √B, h.mono fun i hi p q => ?_⟩
  apply ((p.caps_view _).diam (q.caps_view _)).trans
  rw [mul_assoc, ← Real.sqrt_mul b.le]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (abs_le.mp hi).2) I.width_nonneg

def haze (e : Macro ι) (n : ℕ) (i : ι) :=
  little (e.s i) (window₂ e n i)

lemma wisp_of_mass (n : ℕ) (f : ∀ i, ℂ → (e.s i).Pad I P)
    (A : ℝ) (h : x.Quiet y 1)
    (p : ∀ᶠ i in e.filter,
      LipschitzWith ⟨Real.exp (A*(e.s i).k), (Real.exp_pos _).le⟩ (f i) ∧
      (∃ ρ : Torus.deck → _, Mon ρ (f i)) ∧
      ∀ D, ((prim _ _ _).mass (f i)).real D ≤
        (8*H (x.p i, y.p i) + 4*4^2) * volume.real D) :
    Wispy e (haze e n) (fun i => view (window₂ e n i) ∘ f i) where
  mild := by
    refine ⟨A,p.mono fun i hi => ?_⟩
    apply ((lipschitz_view _).comp hi.1).weaken
    rw [one_mul]; exact Real.le_coe_toNNReal _
  tiny r := by
    obtain ⟨C,c,v⟩ := ball_view r
    let V := volume.real Torus.arena.fund
    refine le_antisymm ?_ (e.dense_nonneg (.of_forall fun _ => measureReal_nonneg))
    calc
      _ ≤ e.dense (fun i => (C*V) * (8*H (x.p i, y.p i) + 4*4^2)) := by
        apply e.dense_mono
        filter_upwards [p] with i hi
        obtain ⟨l,⟨ρ,m⟩,g⟩ := hi
        exact (v _ m l).trans ((mul_le_mul_of_nonneg_left (g _) c).trans_eq (by dsimp [V]; ring))
      _ = 0 := by
        rw [dense_smul, dense_add, dense_const, dense_smul, h.energy_one, smul_zero, add_zero,
          smul_zero]

def line (p : e.Roll I P) (n : ℕ) (i : ι) :=
  view (window₂ e n i) ∘ (p.p i).wind

lemma wisp_front (n : ℕ) (h : x.Quiet y 1) (l : ∀ i, (y.p i).SPD (x.p i) 4) :
    Wispy e (haze e n) (line (x.ten y) n) := by
  obtain ⟨A,-,t⟩ := h.tame
  refine wisp_of_mass n (fun i => ((x.p i).ten (y.p i)).wind) A h ?_
  filter_upwards [t] with i hi
  exact ⟨hi.1.lip_U, ⟨_,mon_wind _⟩,
    fun D => (pair_bounds (h.left i) (h.right i) (x.loc _) (y.loc _) hi.1 (l i) D).1⟩

lemma wisp_back (n : ℕ) (h : Y.Quiet X 1) (l : ∀ i, (Y.p i).SPD (X.p i) 4) :
    Wispy e (haze e n) (fun i => line (X.ten Y) n i ∘ meet) := by
  obtain ⟨A,-,t⟩ := h.tame
  refine wisp_of_mass n (fun i => ((X.p i).ten (Y.p i)).wind ∘ meet) A h ?_
  filter_upwards [t] with i hi
  refine ⟨lip_meet hi.2, ⟨_,mon_meet _⟩, fun D => ?_⟩
  rw [mass_meet]
  exact (pair_bounds (h.left i) (h.right i) (Y.loc _) (X.loc _) (l i) hi.2 D).2

/-! ## Resolved distance -/

open Obj

variable (p q : e.Roll I P)

def Δ (A : Strip ι P) (p q : e.Roll I P) :=
  (p.restrict A).d2 (q.restrict A)

abbrev d (n : ℕ) (p q : e.Roll I P) :=
  Δ (window₂ e n) p q

lemma dense_Δ (A : Strip ι P) :
    e.dense (fun i => dist ((p.p i).view (A i)) ((q.p i).view (A i)) ^ 2) = Δ A p q :=
  ((p.rep_restrict A).d2 (q.rep_restrict A)).symm

lemma Δ_mono {A B : Strip ι P} (h : e.Fits A B) :
    Δ A p q ≤ Δ B p q := by
  have k := d2_digits_le h.outer (p.peek B.outer) (q.peek B.outer)
  rw [p.digits_peek h.outer, q.digits_peek h.outer] at k
  exact k

lemma Δ_act (A : Strip ι P) {g}
    (h : ∀ᶠ i in e.filter, FitsBands (g i) (A i) (A i)) :
    Δ A (p.act g) (q.act g) = Δ A p q := by
  rw [← dense_Δ, ← dense_Δ]
  refine e.dense_congr (h.mono fun i hi => ?_)
  rw [Roll.p_act, Roll.p_act, view_act hi, view_act hi, Sky.dist_perm]

lemma small (n : ℕ) : (d n p q).Small :=
  d2_small _ _ (span_small e.full n)

lemma restrict_eq (h : ∀ i, dist (p.p i) (q.p i) ≤ 4) (n : ℕ) :
    p.restrict (window₂ e n) = q.restrict (window₂ e n) := by
  refine eq_of_d2_zero (span_small e.full n)
    (le_antisymm ((p.d2_peek_le q _).trans ?_) (d2_nonneg ..))
  rw [Roll.d2_full, ← e.dense_const (4^2)]
  exact e.dense_mono (.of_forall fun i => pow_le_pow_left₀ dist_nonneg (h i) _)

local notation "read" n:arg x:arg => Obj.digits (Roll.full x) (Strip.outer (test e n))

lemma read_d (n : ℕ) :
    d n (x.ten y) (X.ten Y) = (read n x).d2 (read n X) + (read n y).d2 (read n Y) := by
  rw [← Roll.restrict_eq_digits, ← Roll.restrict_eq_digits, ← Roll.restrict_eq_digits,
    ← Roll.restrict_eq_digits, ← d2_tensor]
  exact ((x.peek_ten y _).d2 (X.peek_ten Y _)).symm

def blow (z : ι → ℂ) (p : e.Roll I P) :=
  p.act fun i => lab (U (z i))

def point (e : Macro ι) (j : ι → ℕ) (x : ℝ) (i : ι) :=
  spike (e.s i).k (j i) x

lemma low_point (e : Macro ι) (j : ι → ℕ) :
    meet ∘ point e j (1/2) = point e j (1/2) := by
  funext i
  apply Complex.ext <;> norm_num [meet, point, spike]

lemma high_point (j : ι → ℕ) :
    blow (meet ∘ point e j 0) p = blow (point e j 0) (blow 1 p) := by
  apply Roll.ext; intro i
  have h : meet (point e j 0 i) = point e j 0 i + 1 := by
    apply Complex.ext <;> simp [meet, point, spike]
  change (p.p i).wind (meet _) = _
  rw [h, wind_add]; rfl

/-- Paying for a dyadic shear with 10 steps of resolution. -/
lemma stagger_point (n : ℕ) (j : ι → ℕ) (x : ℝ) (hx : x = 0 ∨ x = 1/2) :
    d n p q ≤ d (n+10) (blow (point e j x) p) (blow (point e j x) q) ∧
    d n (blow (point e j x) p) (blow (point e j x) q) ≤ d (n+10) p q := by
  let A : Strip ι P := fun i =>
    stagger (n * Nat.log 2 (e.s i).k) (BSD.Ad.Strip.digits (e.s i).k)
  have a : e.Fits (window₂ e n) A := .of_forall fun i t => le_stagger _ _ t
  have b : e.Fits A (window₂ e (n+10)) := by
    apply Eventually.of_forall
    intro i t
    apply (stagger_le _ _ t).trans
    simp only [Band.le_iff, Band.symm_lo, Band.symm_hi, window₂, testBand,
      BSD.Ad.Strip.digits, add_mul]
    constructor <;> omega

  have eq : Δ A (blow (point e j x) p) (blow (point e j x) q) = Δ A p q := by
    apply Δ_act
    filter_upwards [e.large.eventually (eventually_ge_atTop 2)] with i hi
    apply fits_U
    · rcases hx with rfl|rfl
      · exact (dyGrid _).zero_mem
      · apply lattice_half
        have := Nat.log_pos (by decide) hi
        unfold BSD.Ad.Strip.digits; omega
    · exact lattice_j _ _
  exact ⟨(Δ_mono _ _ a).trans (eq.symm.trans_le (Δ_mono _ _ b)),
    (Δ_mono _ _ a).trans (eq.trans_le (Δ_mono _ _ b))⟩

/-- At the high point after undoing common shear,
applying a common integral shear identifies the distance with the crossed one. -/
lemma exchange_point (hX : X.Node) (hY : Y.Node)
    (a : ∀ i, (y.p i).SPD (x.p i) 4)
    (b : ∀ i, (Y.p i).SPD (X.p i) 4)
    (n : ℕ) :
    d n (x.ten y) (blow 1 (X.ten Y)) = d n (x.ten y) (Y.ten X) := by
  let g (_ : ι) := lab (L (-1))
  let A := window₂ e n
  have iso : GridIso (lab (L (-1))) 0 0 :=
    iso_L (Boost.gauss.neg_mem Boost.gauss.one_mem)
  have fits : ∀ᶠ i in e.filter, FitsBands (g i) (A i) (A i) :=
    .of_forall fun _ => iso.fits _
  have xeq : ((x.ten y).act g).restrict A = (x.ten y).restrict A := by
    apply restrict_eq
    intro i
    exact ((a i).cost_L (-1)).trans_eq (by simp)
  have yeq : ((blow 1 (X.ten Y)).act g).restrict A = (Y.ten X).restrict A :=
    restrict_eq _ _ (fun i => cost_exchange (hX i) (hY i) (b i)) n
  exact (Δ_act _ _ A fits).symm.trans (congrArg₂ Obj.d2 xeq yeq)

/-! ## Transversality -/

/-- Low point (1/2): common action.
High point (0): actions differ integrally by `U 1`. -/
def score (p q : e.Roll I P) (n : ℕ) (j : ι → ℕ) (x : ℝ) :=
  d n (blow (point e j x) p) (blow (meet ∘ point e j x) q)

lemma score_equal (n : ℕ)
    (wp : Wispy e (haze e n) (line p n))
    (wq : Wispy e (haze e n) (fun i => line q n i ∘ meet)) :
    ∃ j, score p q n j 0 = score p q n j (1/2) := by
  obtain ⟨C,c⟩ := window_diam e I n
  obtain ⟨j,z⟩ := wp.stripe wq C (fun _ => c.mono fun _ hi _ _ => hi ..)

  let f (x : ℝ) (i : ι) := dist (line p n i (point e j x i))
    (line q n i (meet (point e j x i)))
  have d (x) : e.dense (fun i => f x i ^ 2) = score p q n j x :=
    dense_Δ (blow _ p) (blow _ q) _
  refine ⟨j, ?_⟩
  rw [← d, ← d]
  exact e.dense_sq_congr (by rw [d]; exact small ..) z

public theorem crossings
    (h : x.Quiet y 1) (k : Y.Quiet X 1)
    (a : ∀ i, (y.p i).SPD (x.p i) 4)
    (b : ∀ i, (Y.p i).SPD (X.p i) 4)
    (n : ℕ) :
    (read n x).d2 (read n Y) + (read n y).d2 (read n X) ≤
      (read (n+20) x).d2 (read (n+20) X) + (read (n+20) y).d2 (read (n+20) Y) := by
  obtain ⟨j,eq⟩ := score_equal _ _ (n+10) (wisp_front _ h a) (wisp_back _ k b)
  rw [← read_d, ← read_d, ← exchange_point k.right k.left a b]
  calc
    _ ≤ score (x.ten y) (X.ten Y) (n+10) j 0 := by
      rw [score, high_point]
      exact (stagger_point _ _ _ _ _ (.inl rfl)).1
    _ = score (x.ten y) (X.ten Y) (n+10) j (1/2) := eq
    _ ≤ _ := by
      rw [score, low_point]
      exact (stagger_point _ _ (n+10) _ _ (.inr rfl)).2

end BSD.Ad.Macro.Transverse

end OAI.NumberTheory.BirchSwinnertonDyer
