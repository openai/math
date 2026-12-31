module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonPrederiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

/-!
# Jet algebra with relative differences

For estimating the nonlinear terms. A box fixes the domain, point, gauge,
costs and mask. `B.J` denotes an all-orders symbol estimate. To also
estimate a difference, we use two inputs, indexed by Bool, requiring the
same size estimate for either and a relative closeness estimate. The same
polynomial estimates work in both cases; we set up `est` rules in this
common format.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

structure Box (Z ι : Type) where
  g : Gauge
  pt : ℋ Z
  cost : ℋ (ι → ℝ)
  mask : Mask ι

open Filter Topology in
lemma fiberCat {P Z E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℋ P} {f : ℋ (P × Z → E)} {x : ℋ Z}
    (h : UCAt ⊤ f (p, x)) (n : ℕ) :
    Ev (∀ᶠ z in 𝓝 (p, x), CAt n (fun t => f (z.1, t)) z.2) := by
  evt [h n le_top] with hn
  filter_upwards [hn.ev_nat] with z hz
  exact hz.chain (f := fun t => (z.1, t)) (by unfold CAt; fun_prop)

namespace Box
open scoped Dominance Est

variable {Z ι : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z ι]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Sym (B : Box Z ι) (f : ℋ (Z → E)) (s : ℋ ℝ) :=
  B.g.Sym ⊤ f B.pt B.cost s B.mask

structure Pair (B : Box Z ι) (d : ℋ ℝ) (f : ℋ (Bool → Z → E)) (s : ℋ ℝ) : Prop where
  left : B.Sym (f false) s
  right : B.Sym (f true) s
  diff : B.Sym (fun z => f false z - f true z) (s * d)

/-- Estimate relation with optional difference size ratio δ. -/
@[estimate f -s]
abbrev R (B : Box Z ι) (δ : Option (ℋ ℝ)) (f : ℋ (Bool → Z → E)) (s : ℋ ℝ) : Prop :=
  match δ with
  | none => B.Sym (f false) s
  | some d => B.Pair d f s

@[est_unfold] abbrev J (B : Box Z ι) (f : ℋ (Z → E)) (s : ℋ ℝ) :=
  B.R none (fun _ => f) s

@[est_unfold] abbrev Duo (B : Box Z ι) (d : ℋ ℝ) (f : ℋ (Bool → Z → E)) (s : ℋ ℝ) :=
  B.R (some d) f s

variable {B : Box Z ι} {δ : Option (ℋ ℝ)} {f g : ℋ (Bool → Z → E)} {s t d : ℋ ℝ}

namespace R

@[est_weaken]
lemma weaken (h : B.R δ f s) (hle : B.g.Dom s t) : B.R δ f t := by
  cases δ with
  | none => exact h.mono hle
  | some d =>
    exact ⟨h.left.mono hle, h.right.mono hle, h.diff.mono (hle.mul (Gauge.Dom.refl (a := d)))⟩

lemma diag {u : ℋ (Z → E)} (h : B.J u s) : B.R δ (fun _ => u) s := by
  cases δ with
  | none => exact h
  | some d =>
    refine ⟨h, h, ?_⟩
    simp only [sub_self]
    exact Gauge.Sym.zero

@[est 9000]
lemma lift {u : ℋ (Z → E)} (h : B.R none (fun _ => u) s) :
    B.R (some d) (fun _ => u) s :=
  diag h

lemma plus (hf : B.R δ f s) (hg : B.R δ g s) :
    B.R δ (fun i z => f i z + g i z) s := by
  cases δ with
  | none => exact hf.add hg
  | some d =>
    refine ⟨hf.left.add hg.left, hf.right.add hg.right, (hf.diff.add hg.diff).congr ?_⟩
    exact .of_forall fun _ => .of_forall fun _ => add_sub_add_comm ..

@[est 5000]
lemma unit (x : E) : B.R δ (fun _ _ => x) 1 := diag (.fixed x)

lemma null : B.R δ (fun _ _ => (0 : E)) s := diag .zero

@[est 6000]
lemma null0 : B.R δ (fun _ _ => (0 : E)) 0 := null

@[est]
lemma plus_size (hf : B.R δ f s) (hg : B.R δ g t) :
    B.R δ (fun i z => f i z + g i z) (|s| + |t|) :=
  (hf.weaken (by dominance only)).plus (hg.weaken (by dominance only))

@[est 3000]
lemma linear (hf : B.R δ f s) (L : E →L[ℝ] F) :
    B.R δ (fun i z => L (f i z)) s := by
  cases δ with
  | none => exact hf.clm _
  | some d =>
    refine ⟨hf.left.clm _, hf.right.clm _, (hf.diff.clm L).congr ?_⟩
    exact .of_forall fun _ => .of_forall fun _ => (map_sub L _ _).symm

@[est]
lemma negation (hf : B.R δ f s) : B.R δ (fun i z => -f i z) s :=
  hf.linear (-.id ..)

@[est]
lemma minus_size (hf : B.R δ f s) (hg : B.R δ g t) :
    B.R δ (fun i z => f i z - g i z) (|s| + |t|) := by
  simp only [sub_eq_add_neg]
  exact hf.plus_size hg.negation

@[est]
lemma total {κ : Type} (S : Finset κ) {f : κ → ℋ (Bool → Z → E)}
    (hf : ∀ j ∈ S, B.R δ (f j) s) :
    B.R δ (fun i z => ∑ j ∈ S, f j i z) s := by
  simpa only [Finset.sum_fn] using
    (Finset.sum_induction f (fun g => B.R δ g s) (fun _ _ ha hb => ha.plus hb) null hf)

@[est]
lemma arr {κ : Type} [Fintype κ] {f : κ → ℋ (Bool → Z → E)}
    (hf : ∀ j, B.R δ (f j) s) :
    B.R δ (fun i z j => f j i z) s := by
  cases δ with
  | none => exact Gauge.Sym.pi hf
  | some d =>
    exact ⟨Gauge.Sym.pi (fun j => (hf j).left), Gauge.Sym.pi (fun j => (hf j).right),
      Gauge.Sym.pi (fun j => (hf j).diff)⟩

@[est 100]
lemma proj {κ : Type} [Fintype κ] {f : ℋ (Bool → Z → κ → E)}
    (hf : B.R δ f s) (j : κ) : B.R δ (fun i z => f i z j) s :=
  hf.linear (.proj j)

lemma bil {g : ℋ (Bool → Z → F)}
    (hf : B.R δ f s) (hg : B.R δ g t) (L : E →L[ℝ] F →L[ℝ] G) :
    B.R δ (fun i z => L (f i z) (g i z)) (s * t) := by
  cases δ with
  | none => exact hf.bilinear hg L
  | some d =>
    refine ⟨hf.left.bilinear hg.left L, hf.right.bilinear hg.right L, ?_⟩
    refine (((hf.diff.bilinear hg.left L).mono ?_).add
      ((hf.right.bilinear hg.diff L).mono ?_)).congr ?_
    · dominance only
    · dominance only
    · exact .of_forall fun _ => .of_forall fun _ => by
        simp only [map_sub, sub_apply]
        abel

@[est]
lemma clm_apply {p : ℋ (Bool → Z → E →L[ℝ] F)} (hp : B.R δ p s) (hf : B.R δ f t) :
    B.R δ (fun i z => p i z (f i z)) (s * t) :=
  hp.bil hf (.id ..)

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

@[est]
lemma scale [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]
    {a : ℋ (Bool → Z → A)} (ha : B.R δ a s) (hf : B.R δ f t) :
    B.R δ (fun i z => a i z • f i z) (s * t) :=
  ha.bil hf (ContinuousLinearMap.lsmul ℝ A)

@[est]
lemma mult {a b : ℋ (Bool → Z → A)} (ha : B.R δ a s) (hb : B.R δ b t) :
    B.R δ (fun i z => a i z * b i z) (s * t) := scale ha hb

end R

/-! ## Einstein polynomials

Radii in the conclusions are deliberately simple degree bounds; keeping
the right homogeneity in derivative inputs is important. Intermediate
rules cut expansion of the polynomials into manageable pieces.
-/

section poly
open ER

@[est]
lemma r_pack {u : ℋ (Bool → Z → Mat 4)} (h : B.R δ u s) :
    B.R δ (fun i x => pack (u i x)) s := by
  apply R.arr
  intro ij
  induction ij using Sym2.ind with
  | _ j k =>
    change B.R δ (fun i x => unpack (pack (u i x)) j k) s
    simp only [unpack_pack]
    est_core
    dominance only

@[est]
lemma r_unpack {u : ℋ (Bool → Z → Ten ℝ)} (h : B.R δ u s) :
    B.R δ (fun i x => unpack (u i x)) s := by
  unfold unpack
  est_core

variable
  {m u h : ℋ (Bool → Z → Ten ℝ)}
  {v w : ℋ (Bool → Z → X 4)}
  {p c : ℋ (Bool → Z → Four (Ten ℝ))}
  {a : ℋ (Bool → Z → Aux ℝ)} {b : ℋ (Bool → Z → Four (Aux ℝ))}
  {j : ℋ (Bool → Z → Mat 4)}
  {q : ℋ (Bool → Z → Four (Four (Ten ℝ)))}
  {M U H V W P C D₁ D₂ I Q : ℋ ℝ}

/-! Rate table.

Each `rate` line registers one lemma; the cost expressions (after
`=>`) compose even when `δ` is present, i.e. we're estimating two
instances of the operation **and** their difference. E.g.
`Raw.mv (u:U) (v:V) => U * V` says that if u and v have sizes U and V
in `B.R δ`, applying Raw.mv pointwise yields size U*V (still in `B.R δ`).
See also the handwritten `r_wave` and `r_low`.

Proof pattern: expand the head definition and zeta-reduce local lets;
`est_core` uses the table up to this point to produce an estimate;
`dominance` checks size against the claimed bound.
-/

local macro "rest" : tactic => `(tactic| est_core <;> dominance (fuel := 2048) only)

local syntax "rate " ident " : " ident (" (" ident ":" ident ")")* " => " term : command
local macro_rules
  | `(rate $name : $op $[($x : $s)]* => $t) => do
    let args ← x.mapM fun e => `(($e i z))
    `(@[est] lemma $name $[(_ : B.R δ $x $s)]* :
      B.R δ (fun i z => $op $args*) ($t) := by
        unfold $op
        dsimp -failIfUnchanged only
        rest)

rate r_mv : Raw.mv (u:U) (v:V) => U * V
rate r_tr : Raw.tr (u:U) (h:H) => U * H
rate r_raiseBoth : Raw.raiseBoth (u:U) (h:H) => U ^ 2 * H
rate r_rev : Raw.rev (m:M) (u:U) (h:H) => (1 + |M * U|) * H
rate r_symMul : Raw.symMul (v:V) (w:W) => V * W
rate r_div : Raw.div (u:U) (c:C) (h:H) (p:P) => U * (|C * H| + |P|)
rate r_lorenz : Raw.lorenz (u:U) (p:P) => U * P
rate r_gamma : Raw.gamma (u:U) (p:P) => U * P
rate r_quadratic : Raw.quadratic (u:U) (p:P) => U ^ 2 * P ^ 2

@[est]
lemma r_wave {κ : Type} [Fintype κ] {q : ℋ (Bool → Z → Four (Four (κ → ℝ)))} (hu : B.R δ u U)
    (hq : B.R δ q Q) :
    B.R δ (fun i x => Raw.wave (u i x) (q i x)) (U * Q) := by
  unfold Raw.wave
  rest

rate r_z : Raw.z (a:D₁) => D₁
rate r_conn : Raw.conn (a:D₁) => D₁
rate r_T : Raw.T (a:D₁) => D₁
rate r_b : Raw.b (a:D₁) => D₁

rate r_dLorenz : Raw.dLorenz (u:U) (p:P) (q:Q) => |U * Q| + U ^ 2 * P ^ 2
rate r_physD : Raw.physD (m:M) (p:P) (v:V) => |P| + |M * V|
rate r_physDDlow : Raw.physDDlow (m:M) (p:P) (v:V) (j:I) => |P * V| + |M| * (V ^ 2 + |I|)
rate r_gSourceUpper : Raw.gSourceUpper (u:U) (a:D₁) => (1 + |U|) * D₁
rate r_gSource : Raw.gSource (m:M) (u:U) (a:D₁) => (1 + |M| * (1 + |U|)) * D₁
rate r_dGSource : Raw.dGSource (m:M) (u:U) (p:P) (a:D₁) (b:D₂) =>
  (1 + |M| + |U|) ^ 3 * (|D₂| + |P * D₁|)
rate r_C : Raw.C (m:M) (u:U) (p:P) (a:D₁) => |U * P| + (1 + |M| + |U|) ^ 2 * |D₁|
rate r_dC : Raw.dC (m:M) (u:U) (p:P) (q:Q) (a:D₁) (b:D₂) =>
  (1 + |M| + |U| + |P| + |Q| + |D₁| + |D₂|) ^ 6

@[est]
lemma r_low (hm : B.R δ m M) (hu : B.R δ u U) (hp : B.R δ p P) (ha : B.R δ a D₁)
    (hb : B.R δ b D₂) :
    B.R δ (fun i x => Raw.low (m i x) (u i x) (p i x) (a i x) (b i x) 0 0)
      ((1 + |M| + |U| + |P| + |D₁| + |D₂|) ^ 7) := by
  unfold Raw.low
  rest

rate r_trConn : Raw.trConn (u:U) (a:D₁) (w:W) => (1 + |U|) * (|D₁| + |W|)
rate r_connAct : Raw.connAct (a:D₁) (w:W) => D₁ * W
rate r_cFirst : Raw.cFirst (m:M) (u:U) (a:D₁) (w:W) (j:I) => (1 + |M| + |U| + |D₁| + |W|) ^ 3 * I
rate r_cPot : Raw.cPot (m:M) (u:U) (p:P) (a:D₁) (b:D₂) (w:W) =>
  (1 + |M| + |U| + |D₁| + |D₂|) ^ 6 * (1 + |P|) * W

rate r_correction : Raw.correction (m:M) (u:U) (a:D₁) (c:C) (h:H) =>
  (1 + |M| + |U|) ^ 3 * (|D₁| + |C|) * H
rate r_boxFirst : Raw.boxFirst (u:U) (v:V) (c:C) (p:P) => U * (|C| + |V|) * P
rate r_eFirst : Raw.eFirst (m:M) (u:U) (p:P) (a:D₁) (c:C) => (1 + |M| + |U| + |P| + |D₁|) ^ 6 * C

/-! ## Ribbon operations -/

variable {n : ℋ (Bool → Z → Mat 4)} {N : ℋ ℝ}

rate r_rbil : Raw.bil (u:U) (v:V) (w:W) => U * V * W
rate r_tp : Mat.tp (j:I) => I
rate r_mm : Mat.mm (j:I) (n:N) => I * N
rate r_mvM : Mat.mv (j:I) (v:V) => I * V
rate r_bil : Mat.bil (j:I) (v:V) (w:W) => I * V * W
rate r_pull : Mat.pull (j:I) (n:N) => I * N ^ 2
rate r_inFrame : inFrame (j:I) (h:H) => I ^ 2 * H

lemma r_columns {κ : Type} [Axes E κ] [Fintype κ] {L : ℋ (Bool → Z → E →L[ℝ] F)}
    (hL : ∀ j, B.R δ (fun i x => L i x (axis E j)) s) : B.R δ L s := by
  have h : B.R δ (fun i x => ∑ j, columnL E F j (L i x (axis E j))) s :=
    R.total _ fun j _ => (hL j).linear _
  simpa only [sum_columnL] using h

lemma r_clm {κ : Type} [Axes E κ] [Fintype κ] {L : ℋ (Bool → Z → E →L[ℝ] F)}
    (hL : ∀ e : E, B.R δ (fun i x => L i x e) s) : B.R δ L s :=
  r_columns fun _ => hL _

/-- Solve an operator estimate by constant-vector testing. -/
lemma j_clm {κ : Type} [Axes E κ] [Fintype κ] {L : ℋ (Z → E →L[ℝ] F)}
    (hL : ∀ e : E, B.J (fun x => L x e) s) : B.J L s :=
  r_clm hL

end poly

/-! Convenience forms, keeping hypotheses under `J` or `Duo` so that
`est` can continue recognizing them. -/

open Filter Topology

namespace J

variable {u v : ℋ (Z → E)}

lemma thin (hu : B.J u s) (hle : B.g.Dom s t) : B.J u t := hu.mono hle

lemma near (hu : B.J u s) (he : Ev (∀ᶠ z in 𝓝 B.pt, v z = u z)) : B.J v s :=
  hu.congr he

lemma rewrite (hu : B.J u s) (he : ∀ [Cur] z, v z = u z) : B.J v s :=
  hu.near (Ev.all (Eventually.of_forall he))

lemma arr {κ : Type} [Fintype κ] {f : ℋ (Z → κ → E)}
    (hf : ∀ j, B.J (fun z => f z j) s) : B.J f s :=
  R.arr hf

lemma total {κ : Type} (S : Finset κ) {f : ℋ (κ → Z → E)}
    (hf : ∀ j ∈ S, B.J (f j) s) :
    B.J (fun z => ∑ j ∈ S, f j z) s :=
  R.total S hf

end J

namespace Duo

lemma single (h : B.Duo d f s) (i : Bool) : B.J (f i) s := by
  cases i
  · exact h.left
  · exact h.right

lemma gap (h : B.Duo d f s) :
    B.J (fun z => f false z - f true z) (s * d) := h.diff

lemma intro (h : ∀ i, B.J (f i) s)
    (hd : B.J (fun z => f false z - f true z) (s * d)) : B.Duo d f s :=
  ⟨h false, h true, hd⟩

lemma cast {e : ℋ ℝ} (h : B.Duo d f s) (hle : B.g.Dom s t)
    (hd : B.g.Dom (s * d) (t * e)) : B.Duo e f t :=
  intro (fun i => (h.single i).thin hle) (h.gap.thin hd)

lemma eqj (h : B.Duo d f s) (he : ∀ i, Ev (∀ᶠ z in 𝓝 B.pt, g i z = f i z)) :
    B.Duo d g s := by
  refine intro (fun i => (h.single i).near (he i)) (h.gap.near ?_)
  exact ((he false).and (he true)).mono fun a => Filter.EventuallyEq.sub a.1 a.2

end Duo

/-! ## Extra factor of uniform cost and full mask

This allows Taylor expansion around zero in the extra variable.
`J.derivative`: at unit cost, a bound on the linear operator obtained
by differentiating. `rad_taylor`: for a small input v, use a segment
parameter with derivative cost d (think size of v) and gain d² on the
Taylor remainder.
-/

variable {κ : Type} [Axes F κ]

abbrev extra (B : Box Z ι) (y : ℋ F) (d : ℋ ℝ := 1) : Box (Z × F) (ι ⊕ κ) :=
  ⟨B.g, (B.pt, y), Sum.elim B.cost (fun _ => d), B.mask.left⟩

variable {y : ℋ F}

lemma J.extra {u : ℋ (Z → E)} (h : B.J u s) (y : ℋ F) (d : ℋ ℝ := 1) :
    (B.extra y d).J (fun z => u z.1) s :=
  h.liftLeft

lemma snd_var (hy : B.g.Dom y s) (hd : B.g.Dom (1 : ℋ ℝ) (s*d)) :
    (B.extra y d).J (fun z => z.2) s := by
  have h : B.g.Sym ⊤ (fun z => z) y (fun _ => d) s := by
    exact (Gauge.Drift.of_linear (ContinuousLinearMap.id ℝ F)
      (fun i => (Gauge.Dom.const _).trans hd)).sym hy
  exact h.liftRight.mask (fun _ _ => trivial)

lemma snd_zero : (B.extra (0 : ℋ F)).J (fun z => z.2) 1 :=
  snd_var Gauge.Dom.zero (by simp only [one_mul]; exact Gauge.Dom.refl)

lemma snd_segment {t : ℋ ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1))
    (hd : B.g.Dom d 1) (hn : Ev (d ≠ 0)) :
    (B.extra t d).J (fun z => z.2) d⁻¹ := by
  have ht' : B.g.Dom t 1 := Gauge.Dom.of_const (C := 1) (by
    evt [ht] with h
    simpa [abs_of_nonneg h.1] using h.2)
  apply snd_var
  · dominance only [ht', hd, hn]
  · dominance only [hn]

lemma J.slice {u : ℋ (Z → F → E)}
    (h : (B.extra y d).J (fun z => u z.1 z.2) s) (v : List κ) :
    B.J (fun z => pds v (u z) y) (s * d ^ v.length) := by
  have h' : B.g.Sym ⊤ (fun z => u z.1 z.2) (B.pt, y)
      (Sum.elim B.cost (fun _ => d)) s (B.mask.pairMask ⊤) := by
    rw [Mask.pairMask_top]; exact h
  simpa only [List.map_const', List.prod_replicate] using
    (Gauge.sym_pairMask_iff.mp h').2 v trivial

lemma J.derivative {u : ℋ (Z → F → E)} [Fintype κ]
    (h : (B.extra (0 : ℋ F)).J (fun z => u z.1 z.2) s) :
    B.J (fun z => asCLM (u z)) s := by
  refine r_columns fun j => ?_
  simpa only [one_pow, mul_one] using! J.slice (u := u) h [j]

/-- The same input also shows that the coefficient really is a derivative. -/
lemma J.diff_near {u : ℋ (Z → F → E)}
    (h : (B.extra (0 : ℋ F)).J (fun z => u z.1 z.2) s) :
    Ev (∀ᶠ z in 𝓝 B.pt, DifferentiableAt ℝ (u z) 0) := by
  evt [fiberCat h.uc 1] with hf
  have ht : Tendsto (fun z => (z, (0 : F))) (𝓝 B.pt) (𝓝 (B.pt, 0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually hf).mono fun _ hz => hz.diff1

variable [Fintype ι]

lemma seg_taylor {u : ℋ (Z → ℝ → E)}
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) →
      (B.extra t d).J (fun z => u z.1 z.2) s) :
    B.J (fun z => u z 1 - (u z 0 + deriv (u z) 0)) (s * d ^ 2) := by
  have hr : B.J (fun z => pathRem 2 (u z)) (s * d ^ 2) := by
    apply Gauge.sym_path (g := fun z => z) (H := fun z => u z.1 z.2)
    · exact UCAt.of_ev (Ev.all contDiffAt_id)
    · intro t ht
      simp only [top_add]
      exact (h t ht).uc
    · intro t ht
      exact J.slice (u := u) (h t ht) [(), ()]
  apply hr.rewrite
  intro _ z
  simp [pathRem, Finset.sum_range_succ, pathCoeff, pds_cons, pds_nil, pd_real]

omit [Axes F κ] in
lemma rad_taylor {u : ℋ (Z → F → E)} {v : ℋ (Z → F)}
    (hu : Ev (∀ᶠ z in 𝓝 B.pt, DifferentiableAt ℝ (u z) 0))
    (h : ∀ t : ℋ ℝ, Ev (t ∈ Set.Icc (0 : ℝ) 1) →
      (B.extra t d).J (fun z => u z.1 (z.2 • v z.1)) s) :
    B.J (fun z => u z (v z) - u z 0 - asCLM (u z) (v z)) (s * d ^ 2) := by
  refine (seg_taylor (u := fun z t => u z (t • v z)) h).near ?_
  evt [hu] with hu
  filter_upwards [hu] with z hz
  have hz' : HasFDerivAt (u z) (asCLM (u z)) ((0 : ℝ) • v z) := by
    rw [zero_smul]
    exact hz.hasFDerivAt
  have hdz : deriv (fun t : ℝ => u z (t • v z)) 0 = asCLM (u z) (v z) := by
    apply HasDerivAt.deriv
    apply hz'.comp_hasDerivAt (f := fun t : ℝ => t • v z)
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (v z)
  rw [hdz, one_smul, zero_smul, sub_add_eq_sub_sub]

end Box

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
