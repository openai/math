module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbols
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EstimatesAndLaws
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Film geometry, analytic implementation

Paper II A4.4. We use the same chart-symbol calculus for the bank
geometry and the geometry lifted to the independent angle. Here we
do that substitution, also proving that it respects the physical
interpretation and the stronger oscillatory pricing we need in
through integrals.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Drive

open Analysis.AsymptoticField Set Filter Topology
open MovingLoop
open scoped FastPack

variable [Scale]

/-!
## Graph-symbol substitution via Banach algebras

Paper II A4.4. All chart symbols are bounded with all vertical derivatives
on a normalized tube. We actually compute geometry (both on the film and
on each bank) by Taylor expansion in that tube.

Here we develop a little calculus to do so over *any* commutative Banach
algebra of fields of the kind we use. In particular we don't require a
composition lemma for packets. To identify physical equations exactly, we
evaluate after specialization to arbitrary phases (see also Pack.Recover).
-/

section

/-- Vertical derivatives of chart symbols, in the two arguments. -/
def dy := dirDerivWithin univ ((0, 1, 0) : Off) (Y := 𝓡)
def dz' := dirDerivWithin univ ((0, 0, 1) : Off) (Y := 𝓡)

variable [MovingLoop] {f : Off → 𝓡}

section Scalar

variable {p : Off}

/-- First argument of `cds` to act is the *last* in the list. -/
theorem cds_split (hf : Symbol f) (hp : p ∈ offTube)
    (vs : List Off) (v : 𝓡 × 𝓡) :
    cds univ (vs ++ [(0, v)]) f p =
      v.1 * cds univ vs (dy f) p + v.2 * cds univ vs (dz' f) p := by
  have h := (hf.jet hp).reg.cdr
  have e : (0, v) = v.1 • ((0, 1, 0) : Off) + v.2 • ((0, 0, 1) : Off) := by ext <;> simp
  rw [e, h.cds_add_dir, h.cds_smul_dir, h.cds_smul_dir, cds_append, cds_append,
    cds_singleton, cds_singleton, smul_eq_mul, smul_eq_mul]
  rfl

theorem symbol_dy (hf : Symbol f) : Symbol (dy f) := symbol_dirDerivWithin hf (by simp)
theorem symbol_dz (hf : Symbol f) : Symbol (dz' f) := symbol_dirDerivWithin hf (by simp)

theorem norm_cds (hf : Symbol f) (hp : p ∈ offTube)
    (n : ℕ) (v : 𝓡 × 𝓡) :
    ‖cds univ (List.replicate n (0, v)) f p‖ ≤ ‖v‖ ^ n := by
  induction n generalizing f with
  | zero => simpa [cds_nil] using (hf.jet hp).norm
  | succ n ih =>
    rw [List.replicate_succ', cds_split hf hp, pow_succ']
    refine um_add ?_ ?_ <;> rw [norm_mul]
    · exact mul_le_mul (norm_fst_le _) (ih (symbol_dy hf)) (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul (norm_snd_le _) (ih (symbol_dz hf)) (norm_nonneg _) (norm_nonneg _)

theorem taylor (hf : Symbol f) (hp : p ∈ offTube)
    {v : 𝓡 × 𝓡} (hv : ‖v‖ < 1) (n : ℕ) :
    ‖f (p + (0, v)) - ∑ k ∈ Finset.range n,
      (k.factorial : 𝓡)⁻¹ • cds univ (List.replicate k (0, v)) f p‖ ≤ ‖v‖ ^ n := by
  have seg : ∀ t ∈ uIcc (0 : 𝓡) 1, p + t • (0, v) ∈ offTube := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    show ‖p.2 + t • v‖ < 1
    refine um_add_lt hp ?_
    rw [norm_smul]
    have h : ‖t‖ ≤ 1 := by simpa using norm_mono ht.1 ht.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h) hv
  simpa using hf.reg.taylor_le_open offTube_open n seg (fun t ht => norm_cds hf (seg t ht) _ _)

theorem symbol_sub (hf : Symbol f) {p : 𝓡 × 𝓡} {u v : 𝓡 × 𝓡}
    (hu : (p, u) ∈ offTube) (hv : (p, v) ∈ offTube) :
    ‖f (p, u) - f (p, v)‖ ≤ ‖u - v‖ := by
  have h : ‖u - v‖ < 1 := um_sub_lt hu hv
  simpa [cds_nil, Prod.mk_add_mk] using taylor hf hv h 1

omit [MovingLoop] in
theorem zero_off (p : 𝓡 × 𝓡) : (p, 0) ∈ offTube := by
  show ‖(0 : 𝓡 × 𝓡)‖ < 1
  simp

theorem norm_vpHat [Wind] [Params] [Room] {p : 𝓡 × 𝓡} {v : 𝓡 × 𝓡} (h : (p, v) ∈ offTube) :
    ‖vpHat (p, v)‖ ≤ ‖v‖ ^ 2 := by
  simpa [Finset.sum_range_succ, cds_nil, cds_singleton,
    dirDerivWithin_vpHat_zero, vpHat_zero, Prod.mk_add_mk]
    using taylor symbol_vpHat (zero_off p) (show ‖v‖ < 1 from h) 2

end Scalar

variable {E F : Type} [NormedCommRing E] [NormedAlgebra 𝓡 E]

section
variable (B : (Off → 𝓡) → E) (Y Z : E)

/-- Homogeneous term without factorial. `B` evaluates on the zero graph. -/
def layer (f : Off → 𝓡) : ℕ → E
  | 0 => B f
  | n + 1 => Y * layer (dy f) n + Z * layer (dz' f) n

def term (f : Off → 𝓡) (n : ℕ) := (n.factorial : 𝓡)⁻¹ • layer B Y Z f n

/-- Substitution in the vertical variables. -/
def subst (f : Off → 𝓡) := ∑' n, term B Y Z f n

structure Small : Prop where
  base : ∀ f, Symbol f → ‖B f‖ ≤ 1
  y : ‖Y‖ < 1
  z : ‖Z‖ < 1

end

variable [IsUltrametricDist E] [CompleteSpace E]
variable {B : (Off → 𝓡) → E} {Y Z : E}

omit [MovingLoop] in
theorem norm_factor (n : ℕ) : ‖(n.factorial : 𝓡)⁻¹‖ = 1 := by
  rw [norm_inv, norm_natCast_col (Nat.factorial_ne_zero n), inv_one]

theorem Small.hasSum (h : Small B Y Z) (hf : Symbol f) :
    HasSum (term B Y Z f) (subst B Y Z f) := by
  let M := max ‖Y‖ ‖Z‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  have hm : M < 1 := max_lt h.y h.z
  refine Summable.hasSum ((summable_geometric_of_lt_one hM hm).of_norm_bounded fun n => ?_)
  rw [term, norm_smul, norm_factor, one_mul]
  induction n generalizing f with
  | zero => rw [layer, pow_zero]; exact h.base _ hf
  | succ n ih =>
    rw [layer, pow_succ']
    refine um_add ?_ ?_
    · exact (norm_mul_le ..).trans
        (mul_le_mul (le_max_left ..) (ih (symbol_dy hf)) (norm_nonneg _) hM)
    · exact (norm_mul_le ..).trans
        (mul_le_mul (le_max_right ..) (ih (symbol_dz hf)) (norm_nonneg _) hM)

variable [NormedCommRing F] [NormedAlgebra 𝓡 F]
  [IsUltrametricDist F] [CompleteSpace F]
  {B' : (Off → 𝓡) → F} {Y' Z' : F}

/-- Substitution respects closed relations preserved by the unit-ball algebra operations. -/
theorem Small.rel (h : Small B Y Z) (h' : Small B' Y' Z') (hf : Symbol f) {P : E → F → Prop}
    (closed : IsClosed {p : E × F | P p.1 p.2})
    (zero : P 0 0)
    (add : ∀ ⦃u v u' v'⦄, P u u' → P v v' → P (u + v) (u' + v'))
    (mul : ∀ ⦃u v u' v'⦄, P u u' → P v v' → P (u * v) (u' * v'))
    (smul : ∀ ⦃u u'⦄, P u u' → ∀ r : 𝓡, ‖r‖ = 1 → P (r • u) (r • u'))
    (base : ∀ g, Symbol g → P (B g) (B' g))
    (y : P Y Y') (z : P Z Z') :
    P (subst B Y Z f) (subst B' Y' Z' f) := by
  have pt n : P (term B Y Z f n) (term B' Y' Z' f n) := by
    refine smul ?_ _ (norm_factor n)
    induction n generalizing f with
    | zero => rw [layer, layer]; exact base _ hf
    | succ n ih =>
      rw [layer, layer]
      exact add (mul y (ih (symbol_dy hf))) (mul z (ih (symbol_dz hf)))
  have ht := ((h.hasSum hf).tendsto_sum_nat).prodMk_nhds ((h'.hasSum hf).tendsto_sum_nat)
  refine closed.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
  show P (∑ k ∈ Finset.range n, term B Y Z f k) (∑ k ∈ Finset.range n, term B' Y' Z' f k)
  induction n with
  | zero => simpa using zero
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact add ih (pt n)

theorem Small.pred (h : Small B Y Z) (hf : Symbol f) {P : E → Prop}
    (closed : IsClosed {u | P u}) (zero : P 0)
    (add : ∀ ⦃u v⦄, P u → P v → P (u + v))
    (mul : ∀ ⦃u v⦄, P u → P v → P (u * v))
    (smul : ∀ ⦃u⦄, P u → ∀ r : 𝓡, ‖r‖ = 1 → P (r • u))
    (base : ∀ g, Symbol g → P (B g))
    (y : P Y) (z : P Z) :
    P (subst B Y Z f) :=
  h.rel h hf (P := fun u _ => P u) (closed.preimage continuous_fst) zero
    (fun _ _ _ _ hu => add hu) (fun _ _ _ _ hu => mul hu) (fun _ _ hu => smul hu) base y z

theorem subst_disc (B : (Off → 𝓡) → E) {Y Z : 𝓡 → E}
    (dY : Disc Y) (dZ : Disc Z)
    (h : ∀ t, ‖t‖ < 1 → Small B (Y t) (Z t)) (hf : Symbol f) :
    Disc (fun t => subst B (Y t) (Z t) f) := by
  have hd n g : Disc (fun t => layer B (Y t) (Z t) g n) := by
    induction n generalizing g with
    | zero => simp only [layer]; exact .const _
    | succ n ih => simp only [layer]; exact (dY.mul (ih _)).add (dZ.mul (ih _))
  unfold subst
  exact .tsum (fun n => (Disc.const _).smul (hd n f))
    fun t ht => ((h t ht).hasSum hf).summable

theorem small_scalar {p : Off} (hp : p ∈ offTube) :
    Small (fun f => f (p.1, 0)) p.2.1 p.2.2 where
  base _ hg := (hg.jet (zero_off _)).norm
  y := lt_of_le_of_lt (norm_fst_le _) hp
  z := lt_of_le_of_lt (norm_snd_le _) hp

theorem subst_scalar (hf : Symbol f) {p : Off} (hp : p ∈ offTube) :
    subst (fun g => g (p.1, 0)) p.2.1 p.2.2 f = f p := by
  have eq g (hg : Symbol g) n :
      layer (fun g => g (p.1, 0)) p.2.1 p.2.2 g n =
        cds univ (List.replicate n (0, p.2)) g (p.1, 0) := by
    induction n generalizing g with
    | zero => rw [layer]; rfl
    | succ n ih =>
      rw [List.replicate_succ', cds_split hg (zero_off _),
        layer, ih _ (symbol_dy hg), ih _ (symbol_dz hg)]
  apply tendsto_nhds_unique ((small_scalar hp).hasSum hf).tendsto_sum_nat
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg p.2) hp))
  rw [norm_sub_rev]
  simp only [term, eq _ hf]
  simpa only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] using
    taylor hf (zero_off p.1) (show ‖p.2‖ < 1 from hp) n

/-- Compatibility with a continuous multiplicative evaluation,
once it gives scalar chart values on the base graph. -/
theorem Small.eval (h : Small B Y Z) (hf : Symbol f)
    (L : E →L[𝓡] 𝓒) (hm : ∀ a b, L (a * b) = L a * L b)
    {p : Off} (hp : p ∈ offTube)
    (base : ∀ g, Symbol g → L (B g) = cOfReal (g (p.1, 0)))
    (y : L Y = cOfReal p.2.1) (z : L Z = cOfReal p.2.2) :
    L (subst B Y Z f) = cOfReal (f p) := by
  rw [← subst_scalar hf hp]
  refine h.rel (small_scalar hp) hf (P := fun a b => L a = cOfReal b)
    ?_ ?_ ?_ ?_ ?_ base y z
  · exact isClosed_eq (L.continuous.comp continuous_fst)
      ((continuous_algebraMap 𝓡 𝓒).comp continuous_snd)
  · rw [map_zero, map_zero]
  · intro u v u' v' hu hv; rw [map_add, map_add, hu, hv]
  · intro u v u' v' hu hv; rw [hm, map_mul, hu, hv]
  · intro u u' hu r _; rw [map_smul, hu, smul_eq_mul, map_mul, Algebra.smul_def]

end

/-! ## Implementing geometry -/

theorem point_skin (p : SkinPt) : point p = p := rfl

variable [Params] [FarApart]

open Pack

theorem sector_sing (χ : Label →+ 𝓡) (f : Skin) {x} (hx : x ∈ drum.dom) :
    sector χ (sing f) x = f (point x.1) := by
  rcases x with ⟨x, α⟩
  rw [Packet.sector_apply, sing_apply _ hx.1, sector_embed]

theorem norm_sing (f : Skin) : ‖sing f‖ = ‖f‖ := by rw [sing_def, norm_call, norm_castSkin]

theorem point_mem {x} (hx : x ∈ plain.dom) : point x ∈ skin.dom := hx.1.1

/-- Specialize in the lifted angle, carrier phase, and all labels. -/
def specialist (χ : Label →+ 𝓡) (x : EchoPt) : Echo →L[𝓡] 𝓒 :=
  ((TrigonometricField.evL x).comp (sectorL χ)).restrictScalars 𝓡

theorem specialist_apply (χ x) (u : Echo) :
    specialist χ x u = sector χ u x := rfl

variable [MovingLoop]

def base (f : Off → 𝓡) := TrigonometricField.build skin (fun p => f (p, 0))

/-- Rescale by squared radius. -/
def fit (y : Skin) := y * invR ^ 2

def fitE (y : Echo) := y * sing invR ^ 2

def atBank (f : Off → 𝓡) (y z : Skin) :=
  subst base (fit y) (fit z) f

def lifted (f : Off → 𝓡) (y z : Echo) :=
  subst (fun g => sing (base g)) (fitE y) (fitE z) f

variable [Wind] [Room]
variable {s : Bool} {f : Off → 𝓡} {p : SkinPt}

theorem base_ok (hf : Symbol f) (s : Bool) :
    skin.Fits (fun p => f (p, 0)) ∧ Clean s (base f) := by
  refine build_skin ?_ ?_ (A := 1) ?_
  · exact hf.reg.comp (by fun_prop) (fun p _ => zero_off p)
  · intro p _
    simpa using hf.periodic (p, 0)
  · intro p hp
    exact (hf.jet (zero_off p)).comp (f := fun p => (p, 0)) ((PositiveOrderJetBound.id
      (show 0 ∈ cap p by simp [cap]) (horizCap_sub hp)).prod
        (.const _ (show 0 ∈ {v : 𝓡 × 𝓡 | ‖v‖ ≤ 1} by simp)))

theorem base_apply (hf : Symbol f) (hp : p ∈ skin.dom) :
    base f p = cOfReal (f (p, 0)) := TrigonometricField.build_apply (base_ok hf false).1 hp

theorem norm_base (f) (hf : Symbol f) : ‖base f‖ ≤ 1 := by
  refine TrigonometricField.norm_le fun p hp => ?_
  rw [base_apply hf hp, cOfReal_apply, norm_algebraMap']
  exact (hf.jet (zero_off p)).norm

theorem span_lt {v : 𝓒} (h : ‖v‖ ≤ spanCost p) :
    ‖cre v / r p ^ 2‖ < 1 := by
  rw [norm_div, norm_pow]
  have hv := (norm_cre_le v).trans h
  trop [hv, r_cost_lower p]

theorem aim_mem {y z : 𝓒} (hy : ‖y‖ ≤ spanCost p) (hz : ‖z‖ ≤ spanCost p) :
    aim p (cre y) (cre z) ∈ offTube :=
  max_lt (span_lt hy) (span_lt hz)

/-! ### Substitution for banks -/

section Skin

variable {y z : Skin}

omit [Wind] [Room] in
theorem ofReal_skin (h : Clean s y) (p) : cOfReal (cre (y p)) = y p :=
  ofReal_cre (by rw [← TrigonometricField.star_apply, h.real])

theorem fit_apply (h : Clean s y) (hp : p ∈ skin.dom) :
    fit y p = cOfReal (cre (y p) / r p ^ 2) := by
  rw [fit, TrigonometricField.mul_apply, TrigonometricField.pow_apply, invR_apply hp, point_skin,
    div_eq_mul_inv, ← inv_pow, map_mul, map_pow, ofReal_skin h]

theorem small_fit (h : ∀ p ∈ skin.dom, ‖y p‖ ≤ spanCost p) : ‖fit y‖ < 1 := by
  refine lt_of_le_of_lt (TrigonometricField.norm_le (C := scalePowerNorm (-0.1)) ?_) (by trop [])
  intro p hp
  rw [fit, TrigonometricField.mul_apply, TrigonometricField.pow_apply, invR_apply hp, point_skin,
    norm_mul, norm_pow, cOfReal_apply, norm_algebraMap']
  trop [h p hp, r_cost_lower p]

theorem small_site (h : Site s y z) : Small base (fit y) (fit z) :=
  ⟨norm_base, small_fit h.y_le, small_fit h.z_le⟩

theorem clean_atBank (h : Site s y z) (hf : Symbol f) :
    Clean s (atBank f y z) :=
  (small_site h).pred hf (P := Clean s) isClosed_clean Clean.zero
    (fun _ _ => Clean.add) (fun _ _ => Clean.mul) (fun _ hu r _ => hu.smul r)
    (fun _ hg => (base_ok hg s).2)
    (h.y_ok.mul (Clean.invR.pow _)) (h.z_ok.mul (Clean.invR.pow _))

theorem atBank_apply (h : Site s y z) (hf : Symbol f) (hp : p ∈ skin.dom) :
    atBank f y z p = cOfReal (f (aim p (cre (y p)) (cre (z p)))) :=
  (small_site h).eval hf ((TrigonometricField.evL p).restrictScalars 𝓡) (fun _ _ => rfl)
    (aim_mem (h.y_le p hp) (h.z_le p hp)) (fun _ hg => base_apply hg hp)
    (fit_apply h.y_ok hp) (fit_apply h.z_ok hp)

end Skin

/-! ### Lifted substitution; test using all sectors -/

variable {d : Dial} {y z : Echo}

omit [Wind] [Room] in
theorem ofReal_sector (h : Voice s d y) (χ : Label →+ 𝓡) (x) :
    cOfReal (cre (sector χ y x)) = sector χ y x :=
  ofReal_cre (by rw [← TrigonometricField.star_apply, ← sector_star, h.real])

omit [MovingLoop] [Wind] [Room] in
theorem sector_bound {x : EchoPt} {M} (h : Token d x.1 y sticker M) (χ) :
    ‖sector χ y x‖ ≤ M := by
  rw [Packet.sector_apply]
  exact (norm_sector_le ..).trans ((h.at_small sticker_small).ev _)

theorem sector_mem (h : StageSpot s d y z) (χ) {x} (hx : x ∈ drum.dom) :
    aimSector χ y z x ∈ offTube :=
  aim_mem (sector_bound (h.y_le x.1 hx.1) χ) (sector_bound (h.z_le x.1 hx.1) χ)

theorem sector_fit (h : Voice s d y) (χ) {x} (hx : x ∈ drum.dom) :
    sector χ (fitE y) x = cOfReal (cre (sector χ y x) / r (point x.1) ^ 2) := by
  simp only [fitE, div_eq_mul_inv, ← inv_pow, map_mul, map_pow,
    TrigonometricField.mul_apply, TrigonometricField.pow_apply,
    sector_sing _ _ hx, invR_apply (point_mem hx.1), point_skin, ofReal_sector h]

theorem token_fit {x M} (h : Token d x y sticker M) :
    Token d x (fitE y) sticker (M / ‖r (point x)‖ ^ 2) := by
  rw [div_eq_mul_inv, ← inv_pow]
  exact h.mul ((slot_inv_cost h.mem sticker_nonneg).pow sticker_small _) sticker_small

theorem token_fit_span {x} (h : Token d x y sticker (spanCost (point x))) :
    Token d x (fitE y) sticker (scalePowerNorm (-0.1)) :=
  (token_fit h).mono (by trop [r_cost_lower (point x)])

theorem small_fitE (h : ∀ x ∈ plain.dom, Token d x y sticker (spanCost (point x))) :
    ‖fitE y‖ < 1 :=
  (d.norm_le fun x hx => (token_fit_span (h x hx)).at_small sticker_small).trans_lt (by trop [])

theorem small_spot (h : StageSpot s d y z) :
    Small (fun g => sing (base g)) (fitE y) (fitE z) where
  base g hg := (norm_sing _).trans_le (norm_base g hg)
  y := small_fitE h.y_le
  z := small_fitE h.z_le

theorem voice (h : StageSpot s d y z) (hf : Symbol f) : Voice s d (lifted f y z) :=
  (small_spot h).pred hf (P := Voice s d) isClosed_voice Voice.zero
    (fun _ _ => Voice.add) (fun _ _ => Voice.mul) (fun _ hu r _ => hu.smul r)
    (fun _ hg => .sing (base_ok hg s).2)
    (h.y_ok.mul ((Voice.sing Clean.invR).pow _))
    (h.z_ok.mul ((Voice.sing Clean.invR).pow _))

theorem sector_lifted (h : StageSpot s d y z) (hf : Symbol f)
    (χ) {x} (hx : x ∈ drum.dom) :
    sector χ (lifted f y z) x = cOfReal (f (aimSector χ y z x)) := by
  rw [← specialist_apply, lifted]
  refine (small_spot h).eval hf (specialist χ x)
    (by simp only [specialist_apply, map_mul, TrigonometricField.mul_apply, implies_true])
    (sector_mem h χ hx) ?_ ?_ ?_ <;> simp only [specialist_apply, aimSector, aim]
  · intro g hg; rw [sector_sing _ _ hx, base_apply hg (point_mem hx.1)]
  · exact sector_fit h.y_ok χ hx
  · exact sector_fit h.z_ok χ hx

/-! ### Lifted estimates from token algebra -/

/-- Closed relation transporting pricing estimates simultaneously for
two values and their difference. -/
def PairToken (d : Dial) (x : PlainPt) (M : ℝ) (a b : Echo) : Prop :=
  Token d x a sticker 1 ∧ Token d x b sticker 1 ∧ Token d x (a - b) sticker M

variable {x : PlainPt} {M : ℝ}

namespace PairToken
variable {a a' b b' : Echo}

section
omit [MovingLoop] [Wind] [Room]

theorem closed : IsClosed {p : Echo × Echo | PairToken d x M p.1 p.2} :=
  ((d.isClosed_token ..).preimage continuous_fst).inter
    (((d.isClosed_token ..).preimage continuous_snd).inter
      ((d.isClosed_token ..).preimage (continuous_fst.sub continuous_snd)))

theorem same (hM : 0 ≤ M) (ha : Token d x a sticker 1) : PairToken d x M a a :=
  ⟨ha, ha, by rw [sub_self]; exact (Token.zero ha.mem sticker_nonneg).mono hM⟩

theorem add (h : PairToken d x M a a') (h' : PairToken d x M b b') :
    PairToken d x M (a + b) (a' + b') :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, by rw [add_sub_add_comm]; exact h.2.2.add h'.2.2⟩

theorem mul (h : PairToken d x M a a') (h' : PairToken d x M b b') :
    PairToken d x M (a * b) (a' * b') := by
  refine ⟨(h.1.mul h'.1 sticker_small).mono (one_mul _).le,
          (h.2.1.mul h'.2.1 sticker_small).mono (one_mul _).le, ?_⟩
  rw [← sub_add_sub_cancel (a * b) (a' * b) (a' * b'), ← sub_mul, ← mul_sub]
  exact ((h.2.2.mul h'.1 sticker_small).mono (mul_one _).le).add
    ((h.2.1.mul h'.2.2 sticker_small).mono (one_mul _).le)

theorem smul (h : PairToken d x M a a') (t : 𝓡) (ht : ‖t‖ = 1) :
    PairToken d x M (t • a) (t • a') := by
  simp only [PairToken, ← smul_sub]
  simpa only [ht, one_mul] using And.intro (h.1.smul t) (And.intro (h.2.1.smul t) (h.2.2.smul t))

end

theorem fit (ha : Token d x a sticker (spanCost (point x)))
    (ha' : Token d x a' sticker (spanCost (point x)))
    (h : Token d x (a - a') sticker M) :
    PairToken d x (M / ‖r (point x)‖ ^ 2) (fitE a) (fitE a') := by
  have le : scalePowerNorm (-0.1) ≤ 1 := by trop []
  refine ⟨(token_fit_span ha).mono le, (token_fit_span ha').mono le, ?_⟩
  rw [fitE, fitE, ← sub_mul]
  exact token_fit h

end PairToken

theorem paired {y' z' : Echo} (h : StageSpot s d y z) (h' : StageSpot s d y' z')
    (hf : Symbol f) (hy : Token d x (y - y') sticker M) (hz : Token d x (z - z') sticker M) :
    PairToken d x (M / ‖r (point x)‖ ^ 2) (lifted f y z) (lifted f y' z') := by
  have hx := hy.mem
  have nn : 0 ≤ M / ‖r (point x)‖ ^ 2 := div_nonneg hy.nonneg' (sq_nonneg _)
  refine (small_spot h).rel (small_spot h') hf PairToken.closed
    (.same nn ((Token.zero hx sticker_nonneg).mono zero_le_one))
    (fun _ _ _ _ => PairToken.add) (fun _ _ _ _ => PairToken.mul)
    (fun _ _ => PairToken.smul) ?_
    (.fit (h.y_le x hx) (h'.y_le x hx) hy) (.fit (h.z_le x hx) (h'.z_le x hx) hz)
  intro g hg
  exact .same nn (.sing hx sticker_nonneg
    ((TrigonometricField.norm_apply_le ..).trans (norm_base g hg)))

theorem priced (h : StageSpot s d y z) (hf : Symbol f) (hx : x ∈ plain.dom) :
    Token d x (lifted f y z) sticker 1 :=
  (paired (M := 0) h h hf (by rw [sub_self]; exact .zero hx sticker_nonneg)
    (by rw [sub_self]; exact .zero hx sticker_nonneg)).1

omit [Wind] [Room] in
theorem fit_sing (y : Skin) : fitE (sing y) = sing (fit y) := by
  simp only [fitE, fit, sing_mul, sing_pow]

theorem lifted_sing {y z : Skin} (h : Site s y z) (hf : Symbol f) :
    lifted f (sing y) (sing z) = sing (atBank f y z) := by
  have hs := small_site h
  have hs' : Small (fun g => sing (base g)) (sing (fit y)) (sing (fit z)) :=
    ⟨fun g hg => (norm_sing _).trans_le (norm_base g hg),
      (norm_sing _).trans_lt hs.y, (norm_sing _).trans_lt hs.z⟩
  rw [lifted, fit_sing, fit_sing, atBank]
  refine hs'.rel hs hf (P := fun a b => a = sing b)
    (isClosed_eq continuous_fst (sing.continuous.comp continuous_snd))
    (map_zero sing).symm ?_ ?_ ?_ (fun _ _ => rfl) rfl rfl
  · intro u v a b hu hv; rw [map_add, hu, hv]
  · intro u v a b hu hv; rw [sing_mul, hu, hv]
  · intro u a hu t _; rw [sing.map_smul_of_tower, hu]

/-! ### Installing geometry -/

@[implicit_reducible] def geometry : Meter := ⟨lifted, atBank⟩

attribute [local instance] geometry

theorem law : MeterLaw where
  index := clean_atBank
  index_apply h hf _ hp := atBank_apply h hf hp
  index_disc hf dy dz h := subst_disc base (dy.mul (.const _)) (dz.mul (.const _))
    (fun t ht => small_site (h t ht)) hf

  voice := voice
  token h hf _ hx := priced h hf hx
  diff h h' hf _ hy hz := (paired h h' hf hy hz).2.2
  meter_disc hf dy dz h := subst_disc (fun g => sing (base g))
    (dy.mul (.const _)) (dz.mul (.const _)) (fun t ht => small_spot (h t ht)) hf
  meter_sing := lifted_sing

  aimSector_mem h χ _ hx := sector_mem h χ hx
  sector_meter h hf χ _ hx := sector_lifted h hf χ hx

end HarmonicTransfer.LayerCharging.Drive

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField

theorem makeMeter :
    WStep (FarApart MovingLoop.Room)
      (Meter : MeterLaw) := by
  filter_upwards
  intros
  exact ⟨Drive.geometry, Drive.law⟩

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
