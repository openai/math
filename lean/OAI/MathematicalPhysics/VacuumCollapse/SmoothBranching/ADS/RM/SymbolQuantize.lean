module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SymbolPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolSubstitution

/-!
# Chart transport of principal symbols

We implant a torus pseudodifferential operator into a chart. We identify
its principal symbol, i.e., we can probe it in **any other chart**.
This works by testing right compositions with momenta that are constant
in the implanting chart (`move` below; then the substitution principle).
This leads to quantization and extraction on the cylinder; cf.
ADS XLocal, smooth ingredients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Matcalc Ultra.Auction

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology

-- Keep a uniform set of low-level assumptions for internal lemmas.

set_option linter.unusedSectionVars false

variable {I J K : Type} {b c : Budget} {A B : Hy ℝ} {m n : ℝ}

theorem Patch.implant_eq [Period] (s : Patch) (d e : V 4 → ℝ)
    (S : MatOp (Λ 4 × I) (Λ 4 × J)) :
    s.implant d e S = (s.pull d)† ⊚ S ⊚ s.pull e := rfl

theorem Patch.fromTor_eq [Period] (s : Patch) (d) (a : MSym 4 I J) (q p) :
    s.fromTor d a q p =
      s.weight d q • a (s.focus q, s.cot (s.focus q) *ᵥ p) := by
  simp [fromTor_apply, weight]

theorem torScalarOp_constP (z : ℂ) :
    torScalarOp (n := 4) (I := I) (fun _ => z) = z • 1 := by
  classical
  refine MatOp.ext fun j i => ?_
  rcases j with ⟨j, h⟩; rcases i with ⟨i, k⟩
  simp [MatOp.smul_get, MatOp.one_get, torScalarOp, analyze_const, unit_apply, sub_eq_zero]
  by_cases h = k <;> simp [*]

theorem InCube.of_neP {d : V 4 → ℝ} (hd : InCube d) {x} (hx : d x ≠ 0) :
    ‖x‖ ≤ 25 / 64 := not_lt.mp (fun h => hx (hd x h))

theorem Patch.weight_ptP [LocalGeoAPI] [Period] (s : Patch) (d) {x : V 4}
    (hx : ‖x‖ ≤ 25 / 64) :
    s.weight d (s.pt x) = d x := by
  simp [weight, s.valid_pt, s.focus_pt hx]

theorem Patch.weight_mulP [Period] (s : Patch) (d e : V 4 → ℝ) (q) :
    s.weight (d * e) q = s.weight d q * s.weight e q := by
  by_cases h : s.valid q <;> simp [weight, h]

variable [LocalGeoAPI] {d e η : Hy (V 4 → ℝ)}

theorem Bump.enlargeP (hd : Bump b 1 d) (he : Bump b 1 e) :
    ∃ η : Hy (V 4 → ℝ), Bump b 1 η ∧
      Ev (∀ x, d x ≠ 0 → η x = 1) ∧ Ev (∀ x, e x ≠ 0 → η x = 1) := by
  obtain ⟨r, hr, h⟩ := hd.supp
  obtain ⟨t, ht, g⟩ := he.supp
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hr ht)
  obtain ⟨η, c, l, z⟩ := exists_cube_cap (n := 4) hu
  refine ⟨η, .of_standard b c hu' (fun x hx => z x hx.le), ?_, ?_⟩
  · exact h.mono fun h x hx => l x (le_max_of_le_left (not_lt.mp fun v => hx (h x v)))
  · exact g.mono fun h x hx => l x (le_max_of_le_right (not_lt.mp fun v => hx (h x v)))

theorem Bump.prodP (hd : Bump b 1 d) (he : Bump b 1 e) : Bump b 1 (d * e) := by
  simpa using! hd.product fun x _ => he.jet x

namespace Implant

def basis (i : Fin 4) (_ : V 4) : V 4 := Pi.single i 1

/-- Discrepancy, tested in a target chart r. -/
def D [Period] (s : Patch) (d e : V 4 → ℝ) (r : Patch) :
    MSym 4 I J →ₗ[ℝ] MSym 4 I J :=
  LinearMap.restrictScalars ℝ <|
    r.probeLin meshCap ∘ₗ s.implant d e ∘ₗ torLeft -
    (show FSym I J →ₗ[ℂ] MSym 4 I J from
      ⟨⟨r.inChart, fun _ _ => rfl⟩, fun _ _ => rfl⟩) ∘ₗ s.fromTor (d * e)

theorem D_eq [Period] (s : Patch) (d e) (r) (a : MSym 4 I J) :
    D s d e r a = r.probe meshCap (s.implant d e (torLeft a)) -
      r.inChart (s.fromTor (d * e) a) := rfl

variable [BaseAPI] [RoughAPI] [LocalSobAPI]
  [SymbolAlg] [GlobalAlg] [TorAPI] [BealsAPI]
  [Fintype I] [Fintype J]

theorem basis_mom (i : Fin 4) :
    torMomOp (I := I) (basis i) = -Complex.I • torDiffOp i := by
  unfold torMomOp
  simp only [basis, torScalarOp_constP, MatOp.smul_mul, MatOp.one_mul]
  simp [Pi.single_apply, dag_torDiffOp]
  module

def mult (i : Fin 4) (a : MSym 4 I J) (z : PS 4) : Matrix J I ℂ :=
  z.2 i • a z

theorem tor_mult (i : Fin 4) (a : MSym 4 I J) :
    torLeft (mult i a) = torLeft a ⊚ torMomOp (basis i) := by
  rw [basis_mom, MatOp.mul_smul, torLeft_mul_diff, ← map_smul]
  congr 1
  funext z
  rw [mult, Pi.smul_apply, smul_smul, ← mul_assoc]
  simp

def vec [Period] (s : Patch) (η : V 4 → ℝ) (i : Fin 4) : ESU → V 4 :=
  s.vectorCyl η (basis i)

def coord [Period] (s : Patch) (η : V 4 → ℝ) (r : Patch) (i : Fin 4) : PS 4 → ℝ :=
  r.inChart (fun q p => vec s η i q ⬝ᵥ p)

theorem vec_dot [Period] (s : Patch) (η i q p) :
    vec s η i q ⬝ᵥ p = s.weight η q * ((s.cot (s.focus q)) *ᵥ p) i := by
  simp [vec, Patch.vectorCyl, basis]
  exact .inl rfl

variable [HPeriod] {a : Hy (MSym 4 I J)}
  {s r : Hy Patch} {x p : Hy (V 4)}

theorem basis_coeff (b : Budget) (i : Fin 4) : TorCoeff b 1 (basis i) :=
  ⟨.of_forall (by intro w x k; rfl), fun _ => .const (by aprice [])⟩

theorem vec_coeff (hη : Bump b 1 η) (s : Hy Patch) (i : Fin 4) :
    Coeff b 1 (vec s η i) := by
  simpa only [one_mul] using! Patch.coeff_vectorCyl s hη
    (fun x _ => (basis_coeff b i).jet x)

theorem coord_symbol (s : Hy Patch) (hη : Bump b 1 η)
    (hx : Ev (‖x‖ ≤ 1 / 8)) (hp : Ev (1 < ‖r.freq x *ᵥ p‖)) (i : Fin 4) :
    SymbolAt b 1 1 (coord s η r i) x p := by
  have hv := coeff_iff_patch.mp (vec_coeff hη s i)
  refine Symbol.inChart ?_ r x p (hx.mono fun h => h.trans (by norm_num)) hp
  simpa only [one_mul, zero_add] using! Symbol.sum (s := Finset.univ)
    (fun j _ => ((Symbol.posOnly hv.1 hv.2).apply j).mul (Symbol.coord j))

/-- Moving multiplication by a coordinate to composition with a momentum.
An exact relation up to changing the input cutoff. -/
theorem move_quantum (ha : TorSymbol b A m a) (hd : Bump b 1 d) (he : Bump b 1 e)
    (hη : Bump b 1 η) (heη : Ev (∀ x, e x ≠ 0 → η x = 1))
    (s : Hy Patch) (i : Fin 4) :
    Ev (s.implant d e (torLeft (mult i a)) =
      s.implant d e (torLeft a) ⊚ momOp (vec s η i) -
      Complex.I • s.implant d (bumpDir (basis i) e) (torLeft a)) := by
  have hv := vec_coeff hη s i
  have hw := basis_coeff b i
  have eq : Ev (s.pull e ⊚ momOp (I := I) (vec s η i) =
      torMomOp (basis i) ⊚ s.pull e + Complex.I • s.pull (bumpDir (basis i) e)) := by
    filter_upwards [hv.per, hv.cm 0, hw.per, hw.cd 0, he.inCube, he.cd 1, heη]
      with _ vp vc wp wc ec ed ee
    rw [Nat.cast_one] at ed
    apply Patch.mom_pull s ec ed vp vc.continuous wp wc.continuous
    intro x h
    rw [vec, Patch.vectorCyl_pt _ _ _ (ec.of_neP h), ee x h, one_smul]
  simp only [Patch.implant_eq, tor_mult]
  matcalc [eq] using [ha.pdo.ready, hd.ready_pull (I := J) s, he.ready_pull (I := I) s,
    (Patch.bump_bumpDir he hw).ready_pull (I := I) s, hw.pdo_torMomOp.ready (I := I),
    hv.smooth_momOp.ready (I := I)]

theorem weight_one (s : Hy Patch) (hdη : Ev (∀ x, d x ≠ 0 → η x = 1)) :
    Ev (∀ q, s.weight d q ≠ 0 → s.weight η q = 1) := by
  filter_upwards [hdη] with _ h q
  by_cases hq : s.valid q
  · simpa [Patch.weight, hq] using h (s.focus q)
  · simp [Patch.weight, hq]

theorem move_classical (hdη : Ev (∀ x, d x ≠ 0 → η x = 1))
    (s r : Hy Patch) (e : Hy (V 4 → ℝ)) (a : Hy (MSym 4 I J)) (i : Fin 4) :
    Ev (∀ z, r.inChart (s.fromTor (d * e) (mult i a)) z =
      coord s η r i z • r.inChart (s.fromTor (d * e) a) z) := by
  filter_upwards [weight_one s hdη] with _ h z
  simp only [coord, Patch.inChart, Patch.fromTor_eq, mult, vec_dot, Patch.weight_mulP]
  by_cases hd : s.weight d (r.pt z.1) = 0
  · simp [hd]
  rw [h _ hd, one_mul, smul_comm]

theorem move (ha : TorSymbol b A m a) (hd : Bump b 1 d) (he : Bump b 1 e)
    (hη : Bump b 1 η)
    (hdη : Ev (∀ x, d x ≠ 0 → η x = 1)) (heη : Ev (∀ x, e x ≠ 0 → η x = 1))
    (s : Hy Patch) (hx : Ev (‖x‖ ≤ 1 / 8)) (hp : Ev (1 < ‖r.freq x *ᵥ p‖)) (i : Fin 4) :
    SymbolAt b A (m + 1 - 1)
      (fun z => D s d e r (mult i a) z - coord s η r i z • D s d e r a z) x p := by
  classical
  have h := ha.smooth_implant hd he s
  have k := Principal.principal_momOpP (I := I) (vec_coeff hη s i)
  have g₁ := response_mulP h k.smooth r hx p
  have g₂ := (h.testP r hx p).mul (k.test r x p hx hp)
  simp only [mul_one, add_sub_cancel_right, sub_self, add_zero] at g₁ g₂ ⊢
  have w : Bump b 1 (bumpDir (basis i) e) := by
    simpa using Patch.bump_bumpDir he (basis_coeff b i)
  have g₃ := (ha.smooth_implant hd w s).testP r hx p
  refine ((g₁.add g₂).sub g₃.i_mulP).rewriteP ?_
  filter_upwards [move_quantum ha hd he hη heη s i, move_classical hdη s r e a i] with _ Q C z
  simp only [D_eq, Pi.sub_apply, Q, C, Patch.probe_sub, Patch.probe_smul, Pi.smul_apply,
    smul_sub, Matrix.mul_sub]
  unfold coord Patch.inChart
  simp
  abel

/-- Check the discrepancy on multiplication operators. In fact it
vanishes exactly in a small cube. -/
theorem D_position {f : Hy (V 4 → Matrix J I ℂ)}
    (hf : TorCoeff b A f) (hd : Bump b 1 d) (he : Bump b 1 e) (s r : Hy Patch) :
    Ev (∀ z : PS 4, ‖z.1‖ ≤ 1 / 6 → D s d e r (fun z => f z.1) z = 0) := by
  classical
  obtain ⟨η, hη, _, h⟩ := hd.enlargeP he
  let g : Hy (ESU → Matrix J I ℂ) := fun q => s.fromTor η (fun z => f z.1) q 0
  have hg : Coeff b A g := by
    have w := (TorSymbol.posOnly hf.per hf.jet).fromTor s hη
    refine coeff_iff_patch.mpr ⟨w.per.mono fun hw => hw 0, fun t x hx => ?_⟩
    simpa using (w.jet t x 0 hx).freeze
  have eq : Ev (torLeft (fun z => f z.1) ⊚ s.pull e = s.pull e ⊚ matrixOp g) := by
    filter_upwards [hg.per, hg.memLp (p := ⊤), he.cubeCut, hf.per, hf.cd 0, h]
      with _ gp gm ec fp fc h
    rw [torLeft_position]
    refine (Patch.comm_matrix s ec gp gm fp (memLp_tvol fc.continuous _) ?_).symm
    intro x hx
    have hx' := ec.supp.of_neP hx
    simp only [g, Patch.fromTor_eq, s.weight_ptP _ hx', s.focus_pt hx', h x hx, one_smul]
  have R := hg.smooth_matrixOp.ready
  have assoc : Ev (((s.pull d)† ⊚ s.pull e) ⊚ matrixOp g =
      (s.pull d)† ⊚ s.pull e ⊚ matrixOp g) := by
    matcalc using [R, hd.ready_pull (I := J) s, he.ready_pull (I := J) s]
  have w := ((hd.coeff_weight s).mul (he.coeff_weight s)).ofReal
  have t := response_scalarP (bump_meshCap b) w R r
  have l := response_leftP (bump_meshCap b) hg (Ready.one Full.testDom) r
  filter_upwards [eq, assoc, hd.cubeCut, he.cubeCut, t, l, response_oneP (I := I) r,
    weight_one s h] with _ eq assoc dc ec t l one h z hz
  rw [D_eq, Pi.sub_apply, sub_eq_zero, Patch.implant_eq, eq, ← assoc, Patch.dag_pull _ dc ec, t,
    ← MatOp.mul_one (matrixOp g), l, show r.probe meshCap (1 : COp I I) z = 1 from one _ hz _,
    Matrix.mul_one]
  simp only [g, Patch.inChart, Patch.fromTor_eq, Patch.weight_mulP, Complex.coe_smul]
  by_cases hw : s.weight e (r.pt z.1) = 0
  · simp [hw]
  · rw [h _ hw, one_smul]

theorem D_off (ha : TorSymbol b A m a) (hd : Bump b 1 d) (he : Bump b 1 e)
    (hη : Bump b 1 η) (h : Ev (∀ x, d x ≠ 0 → η x = 1)) (x p : Hy (V 4))
    (s r : Hy Patch) (hoff : Ev (s.weight η (r.pt x) ≠ 1)) :
    Ev (D s d e r a =ᶠ[𝓝 (x, p)] 0) := by
  have w := hη.coeff_weight s
  have eq : Ev (scalarOp (fun q => (s.weight η q : ℂ)) ⊚ (s.pull (I := J) d)† =
      (s.pull d)†) := by
    filter_upwards [hd.cubeCut, w.per, w.cm 0, h] with _ dc wp wc h
    have h' : (fun y => d y * s.weight η (s.pt y)) = d := by
      funext y
      by_cases hy : d y = 0
      · simp [hy]
      rw [s.weight_ptP _ (dc.supp.of_neP hy), h y hy, mul_one]
    have t := congrArg MatOp.dag (Patch.pull_scalar (I := J) s dc wp wc.continuous)
    rw [h', MatOp.dag_mul, dag_scalarOp] at t
    simpa only [Complex.conj_ofReal] using t
  have eq' : Ev (scalarOp (fun q => (s.weight η q : ℂ)) ⊚ s.implant d e (torLeft a) =
      s.implant d e (torLeft a)) := by
    simp only [Patch.implant_eq]
    matcalc [eq] using [hd.ready_pull (I := J) s, he.ready_pull (I := I) s, ha.pdo.ready,
      w.ofReal.smooth_scalarOp.ready (I := J)]
  have t := response_scalarP (bump_meshCap b) w.ofReal (ha.smooth_implant hd he s).ready r
  filter_upwards [eq', t, w.cm 0, hoff, weight_one s h] with _ eq t wc hoff h
  simp only [eq, Complex.coe_smul] at t
  have g : Continuous (fun z : PS 4 => s.weight η (r.pt z.1)) :=
    wc.continuous.comp (r.cd_pt.continuous.comp continuous_fst)
  filter_upwards [g.continuousAt.eventually_ne (x := (x, p)) hoff] with z hz
  have hz' : s.weight d (r.pt z.1) = 0 := not_ne_iff.mp (fun hh => hz (h _ hh))
  simp [D_eq, Patch.inChart, Patch.fromTor_eq, Patch.weight_mulP, hz']
  exact (smul_eq_zero.mp (by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr (t z).symm)).resolve_left
    (sub_ne_zero.mpr hz)

theorem coord_size (hη : Bump b 1 η)
    (hx : Ev (‖x‖ ≤ 1 / 8))
    (hon : Ev (s.weight η (r.pt x) = 1)) (p : Hy (V 4)) :
    ‖(fun i => coord s η r i (x,p))‖ ≐ ‖p‖ := by
  have hy : Ev (‖s.focus (r.pt x)‖ ≤ 25 / 64) := by
    filter_upwards [hon, hη.inCube] with _ hon e
    simp [Patch.weight] at hon
    apply e.of_neP; intro he
    simp [he] at hon
  let v : Hy (V 4) := fun i => coord s η r i (x,p)
  have eq : Ev (‖s.freq (s.focus (r.pt x)) *ᵥ v‖ = ‖r.freq x *ᵥ p‖) := by
    filter_upwards [hon] with _ h
    simp only [v, coord, Patch.inChart, vec_dot, h, one_mul, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, Patch.freq_cot]
  have h := freq_cmpP s hy v
  have g := freq_cmpP r (hx.mono fun t => t.trans (by norm_num)) p
  change ‖v‖ ≐ ‖p‖
  aprice [eq, h, g]

theorem expected (ha : TorSymbol b A m a) (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    GlobalSymbol b A m (s.fromTor (d * e) a) := by
  simpa using ha.fromTor s (hd.prodP he)

/-- Implantation in one chart has the expected global principal symbol. -/
theorem principal [SymbolDivision]
    (ha : TorSymbol b A m a) (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    Principal b A m (s.implant d e (torLeft a)) (s.fromTor (d * e) a) := by
  refine ⟨ha.smooth_implant hd he s, (expected ha hd he s).symbol, ?_⟩
  obtain ⟨η, hη, hdη, heη⟩ := hd.enlargeP he
  intro r x p hx hp
  change SymbolAt b A (m - 1) (D s d e r a) x p
  by_cases hon : Ev (s.weight η (r.pt x) = 1)
  case neg =>
    exact SymbolAt.zero.congr (D_off ha hd he hη hdη x p s r (ev_not.mpr hon))
  let v : Hy (V 4) := fun i => coord s η r i (x, p)
  refine substitution x p (D s d e r) (TorSymbol b) (fun _ => 1) mult (coord s η r)
    (L := brk v) (.of_forall (brk_pos _)) ?_ (coord_symbol s hη hx hp) ?_
    (fun _ _ _ h => move h hd he hη hdη heη s hx hp) ?_ A m a ha
  · intro z
    have size : ‖v‖ ≐ ‖p‖ := coord_size hη hx hon p
    aprice [size, brk_factsP v, brk_factsP p]
  · intro C n f hf
    exact ((hf.smooth_implant hd he s).testP r hx p).sub
      ((expected hf hd he s).symbol.testP hx hp)
  · intro C n f hf
    obtain ⟨g, h, hg, hh, eq⟩ := hf.divide v
    refine ⟨(fun z => f (z.1, v)), g, h, ?_, by simpa using hg, hh, ?_⟩
    · have k : TorCoeff b (C * brk v ^ n) (fun y => f (y, v)) :=
        ⟨hf.per.mono fun hp => hp v, fun y => (hf.jet y v).freeze⟩
      apply SymbolAt.zero.congr
      filter_upwards [D_position k hd he s r, hx] with _ eq hx
      filter_upwards [continuous_fst.norm.continuousAt.eventually
        (ge_mem_nhds (show ‖x‖ < 1 / 6 by linarith))] with z hz
      exact eq z hz
    · filter_upwards [eq] with _ eq
      funext z
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, mult,
        ← sub_smul, ← smul_add]
      exact sub_eq_iff_eq_add'.mp (eq z)

end Implant

/-! ## Pasting implants

The operator estimates for sums of implants are provided by the Beals
interface; our task is to test the symbols. Thanks to the output cutoff
on each term, only boundedly many contribute to any given test. -/

theorem SymbolAt.sum_smallP [Fintype I] [Fintype J]
    {α : Hy Type} [∀ [UIdx], Nonempty α] (N : ℕ)
    {w : [UIdx] → α → MSym 4 I J} {x p : Hy (V 4)} {t : [UIdx] → Finset α}
    (ht : Ev (t.card ≤ N))
    (h : ∀ i : [UIdx] → α, SymbolAt b A m (w i) x p) :
    SymbolAt b A m (∑ i ∈ t, w i) x p := by
  classical
  induction N generalizing t with
  | zero =>
    refine SymbolAt.zero.rewriteP ?_
    filter_upwards [ht] with _ h
    simp at h
    simp [h]
  | succ N ih =>
    by_cases g : Ev (t.card ≤ N)
    · exact ih g
    obtain ⟨i, hi⟩ := ev_exists'.mp (show Ev (∃ i, i ∈ t) from
      (ev_not.mpr g).mono fun hn => Finset.card_pos.mp (by omega))
    have c : Ev ((t.erase i).card ≤ N) := by
      filter_upwards [hi, ht] with _ hi ht
      rw [Finset.card_erase_of_mem hi]
      omega
    refine ((ih c).add (h i)).rewriteP ?_
    filter_upwards [hi] with _ hi z
    rw [← Pi.add_apply, Finset.sum_erase_add _ _ hi]

variable [BaseAPI] [RoughAPI] [LocalSobAPI] [TorAPI] [BealsAPI]
  [SymbolAlg] [GlobalAlg] [SymbolDivision] [PaneAPI]
  [HPeriod] [Fintype I] [Fintype J] [Fintype K]

theorem principal_meshP
    {a : [UIdx] → Pane × Bool → MSym 4 I J}
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    (ha : ∀ i : [UIdx] → Pane × Bool, TorSymbol b A m (a i))
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (e i)) :
    Principal b A m
      (∑ i, (meshChart i).implant (d i) (e i) (torLeft (a i)))
      (∑ i, (meshChart i).fromTor (d i * e i) (a i)) := by
  refine ⟨smooth_mesh_implant ha hd he, ?_, fun r x p hx hp => ?_⟩
  · simpa using (globalSymbol_mesh (d := fun i => d i * e i) ha
      (fun i => (hd i).prodP (he i))).symbol
  · let t : [UIdx] → Finset (Pane × Bool) :=
      ({j | arc (r.pt x).1 (mark j) ≤ 4} : Finset Pane) ×ˢ Finset.univ
    have card : Ev (t.card ≤ 34) := .of_forall (by
      intro w
      have h := mark_count (r.pt x).1 (r := 4) (by norm_num)
      norm_num at h
      simp [t]
      omega)
    let w : [UIdx] → Pane × Bool → MSym 4 I J :=
      fun i => Implant.D (meshChart i) (d i) (e i) r (a i)
    have off : Ev (∀ i, ∀ᶠ z in 𝓝 (x, p), i ∉ t → w i z = 0) := by
      apply ev_forall'.mpr
      intro i
      by_cases hi : Ev (i ∈ t)
      · exact hi.mono fun h => Eventually.of_forall fun _ k => False.elim (k h)
      obtain ⟨η, hη, h, _⟩ := (hd i).enlargeP (he i)
      refine (Implant.D_off (ha i) (hd i) (he i) hη h x p (meshChart i) r ?_).mono
        (fun k => k.mono fun _ eq _ => eq)
      filter_upwards [hη.inCube, ev_not.mpr hi] with _ he hi
      have hz := he _ (not_le.mp (fun H => hi (by
        simp [t]; exact arc_of_focus (meshChart i) H)))
      simp [Patch.weight, hz]
    refine (SymbolAt.sum_smallP 34 (w := w) card (fun i =>
      (Implant.principal (ha i) (hd i) (he i) (meshChart i)).test r x p hx hp)).congr ?_
    filter_upwards [off] with _ k
    filter_upwards [eventually_all.mpr k] with z hz
    rw [Finset.sum_apply, Finset.sum_subset (Finset.subset_univ t) (fun i _ => hz i)]
    simp [w, Implant.D_eq, Patch.probe_sum, Patch.inChart, Finset.sum_sub_distrib]

theorem Patch.toTor_eq (s : Patch) (d) (a : FSym I J) (z) :
    s.toTor d a z = d (intoCube z.1) •
      a (s.pt (intoCube z.1)) (s.freq (intoCube z.1) *ᵥ z.2) := rfl

theorem Patch.reachP [Period] (s : Patch) {d : V 4 → ℝ} (hd : InCube d)
    {q : ESU} (h : s.weight d q ≠ 0) :
    s.valid q ∧ ‖s.focus q‖ ≤ 25 / 64 := by
  simp [weight] at h
  exact ⟨h.1, hd.of_neP h.2⟩

theorem Patch.roundtripP [Period] {a : FSym I J} (ha : ∀ p, Per (fun q => a q p))
    (s : Patch) {d} (hd : InCube d) (e) (q p) :
    s.fromTor d (s.toTor e a) q p = s.weight (d * e) q • a q p := by
  rw [fromTor_eq, weight_mulP, toTor_eq]
  by_cases h : s.weight d q = 0
  · simp [h]
  obtain ⟨hv, hy⟩ := s.reachP hd h
  have eq : a (s.pt (s.focus q)) p = a q p := by
    rw [← (ha p).wrap, ← (ha p).wrap q, cdist_zero_iff.mp (s.pt_focus hv)]
  rw [intoCube_eq (hy.trans_lt (by norm_num)), Matrix.mulVec_mulVec, s.freq_cot,
    Matrix.one_mulVec, eq, smul_smul]
  simp [weight, hv]

theorem cutLow_highP (a : FSym I J) (q p) (hp : 4 < ‖p‖) :
    cutLow a q p = a q p := by
  have h := brk_sq p
  simp only [sq] at h
  rw [cutLow, freqCap, Real.smoothTransition.one_of_one_le, one_smul]
  unfold dotProduct
  nlinarith [norm_le_brk p]

variable {a : Hy (FSym I J)} {T : Hy (COp I J)}

theorem GlobalSymbol.toP (ha : GlobalSymbol b A m a) (s : Hy Patch) (hd : Bump b 1 d) :
    TorSymbol b A m (s.toTor d a) := by
  simpa using ha.toTor s hd

theorem principal_leftAsymP (ha : GlobalSymbol b A m a)
    {d e : [UIdx] → Pane × Bool → V 4 → ℝ}
    (hd : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (d i))
    (he : ∀ i : [UIdx] → Pane × Bool, Bump b 1 (e i))
    (hs : Ev (∀ q, ∑ i, (meshChart i).weight (d i * e i * meshCap) q = 1)) :
    Principal b A m (leftAsym d e a) a := by
  refine (principal_meshP (a := fun i => (meshChart i).toTor meshCap a)
    (fun i => ha.toP _ (bump_meshCap b)) hd he).rewriteP ?_ ?_
  · exact .of_forall (by simp [leftAsym, LinearMap.sum_apply])
  · have c : Ev (∀ i, InCube (d i * e i)) :=
      ev_forall'.mpr fun i => ((hd i).prodP (he i)).inCube
    filter_upwards [ha.per, c, hs] with _ h c hs
    funext q p
    simp only [Finset.sum_apply, Patch.roundtripP h _ (c _), ← Finset.sum_smul, hs, one_smul]

theorem principal_leftRawP (ha : GlobalSymbol b A m a) :
    Principal b A m (leftRaw a) a := by
  simp only [leftRaw_eq]
  refine principal_leftAsymP ha (fun _ => bump_mesh b) (fun _ => bump_mesh b) (.of_forall ?_)
  intro _ q
  rw [← sum_mesh q]
  have eq : mesh * mesh * meshCap = mesh * mesh := by
    funext x
    by_cases h : ‖x‖ ≤ 1 / 6
    · simp [meshCap_eq_one h]
    · simp [mesh_eq_zero (show 1 / 8 ≤ ‖x‖ by linarith)]
  simp [eq, Patch.weight_mulP, sq]

theorem principal_leftOpP (ha : Symbol b A m a) :
    Principal b A m (leftOp a) a := by
  simp only [leftOp_eq]
  exact (principal_leftRawP ha.cutLow).congr_highP ha 4 (.of_forall (cutLow_highP _))

theorem smooth_sub_leftOpP (h : Principal b A m T a) :
    Smooth b A (m - 1) (T - leftOp a) :=
  (h.subP (principal_leftOpP h.symbol)).lowerP (by simp only [sub_self]; exact .zero)

theorem Principal.cutP (h : Principal b A m T a) :
    Principal b A m T (cutLow a) :=
  h.congr_highP h.symbol.cutLow.symbol 4 (.of_forall (by
    intro _ q p hp; exact (cutLow_highP _ _ _ hp).symm))

theorem principal_extractP (h : Smooth b A m T) :
    Principal b A m T (extractSym T) := by
  have p : Principal b A m (meshNear T) (extractSym T) := by
    simp only [meshNear, extractSym, LinearMap.sum_apply, LinearMap.comp_apply]
    exact principal_meshP (fun i => h.pullSym (bump_mesh b) (bump_meshCap b) _)
      (fun _ => bump_mesh b) (fun _ => bump_meshCap b)
  simpa using (Principal.principal_zeroP (h.sub_meshNear _)).addP p

theorem globalSymbol_extractP (h : Smooth b A m T) :
    GlobalSymbol b A m (extractSym T) := by
  simp only [extractSym, LinearMap.sum_apply, LinearMap.comp_apply]
  simpa using globalSymbol_mesh (a := fun i => (meshChart i).pullSym mesh meshCap T)
    (d := fun _ => mesh * meshCap)
    (fun i => h.pullSym (bump_mesh b) (bump_meshCap b) _)
    (fun _ => (bump_mesh b).prodP (bump_meshCap b))

theorem extract_mulP {f : Hy (ESU → Matrix K J ℂ)}
    (h : Smooth b A m T) (hf : Coeff b B f) :
    Ev (extractSym (matrixOp f ⊚ T) = fun q p => f q * extractSym T q p) := by
  have probe : Ev (∀ (s : Patch) z, s.probe meshCap (matrixOp f ⊚ T) z =
      f (s.pt z.1) * s.probe meshCap T z) :=
    ev_forall.mpr (response_leftP (bump_meshCap b) hf h.ready)
  filter_upwards [probe, hf.per, ((bump_mesh b).prodP (bump_meshCap b)).inCube]
    with _ resp hp c
  funext q p
  simp only [extractSym, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_apply,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set s := meshChart i
  rw [Patch.fromTor_eq, Patch.fromTor_eq]
  by_cases he : s.weight (mesh * meshCap) q = 0
  · simp [he]
  obtain ⟨hv, hy⟩ := s.reachP c he
  have w : f (s.pt (s.focus q)) = f q := by
    rw [← hp.wrap, ← hp.wrap q, cdist_zero_iff.mp (s.pt_focus hv)]
  simp [Patch.pullSym_apply, intoCube_eq (hy.trans_lt (by norm_num)), resp, w]

/-! ## Pulling through a patch

To check that a principal symbol predicts the pulled operator to leading
order, implant the latter right back; its symbol can be computed two ways.
-/

theorem principal_returnP (h : Principal b A m T a)
    (ha : GlobalSymbol b A m a)
    (hd : Bump b 1 d) (he : Bump b 1 e) (hη : Bump b 1 η) (s : Hy Patch) :
    Principal b A m (s.implant η η (torLeft (s.pullSym d e T)))
      (s.fromTor (η * η) (s.toTor (d * e) a)) := by
  classical
  have L := Principal.principal_scalarOpP (I := J)
    ((hη.coeff_weight s).mul (hd.coeff_weight s)).ofReal
  have R := Principal.principal_scalarOpP (I := I)
    ((he.coeff_weight s).mul (hη.coeff_weight s)).ofReal
  have g := L.mulP (h.mulP R)
  simp only [one_mul, mul_one, add_zero, zero_add] at g
  refine g.rewriteP ?_ ?_
  · have eq : Ev (s.implant η η (s.pull d ⊚ T ⊚ (s.pull e)†) =
        ((s.pull η)† ⊚ s.pull d) ⊚ T ⊚ ((s.pull e)† ⊚ s.pull η)) := by
      simp only [Patch.implant_eq]
      matcalc using [hd.ready_pull (I := J) s, he.ready_pull (I := I) s,
        hη.ready_pull (I := J) s, hη.ready_pull (I := I) s, h.smooth.ready]
    filter_upwards [eq, hd.cubeCut, he.cubeCut, hη.cubeCut, h.smooth.pull_eq hd he s]
      with _ eq dc ec ηc p
    rw [← p, eq, Patch.dag_pull _ ηc dc, Patch.dag_pull _ ec ηc]
  · filter_upwards [ha.per, (hη.prodP hη).inCube] with _ per c
    funext q p
    rw [Patch.roundtripP per s c]
    simp only [Patch.weight_mulP, Complex.coe_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    ring_nf

theorem GlobalSymbol.lowerP (ha : GlobalSymbol b A m a)
    (hg : Symbol b A n a) : GlobalSymbol b A n a := by
  refine ⟨ha.per, fun s x p hx => ?_⟩
  by_cases hp : Ev (1 < ‖p‖)
  · exact hg.jet s x p hx hp
  exact (ha.jet s x p hx).lowP n (by aprice [ev_not.mpr hp])

theorem Principal.pullP (h : Principal b A m T a)
    (hd : Bump b 1 d) (he : Bump b 1 e) (s : Hy Patch) :
    TorSymbol b A (m - 1)
      (s.pullSym d e T - s.toTor (d * e) (cutLow a)) := by
  obtain ⟨η, hη, hdη, _⟩ := hd.enlargeP he
  have P := h.smooth.pullSym hd he s
  have G := h.symbol.cutLow
  let δ : Hy (MSym 4 I J) := s.pullSym d e T - s.toTor (d * e) (cutLow a)
  have d0 : TorSymbol b A m δ := P.sub (G.toP s (hd.prodP he))
  have d1 : Symbol b A (m - 1) (s.fromTor (η * η) δ) := by
    simp only [δ, map_sub]
    exact (Implant.principal P hη hη s).uniqueP (principal_returnP h.cutP G hd he hη s)
  refine (((Implant.expected d0 hη hη s).lowerP d1).toP s hη).congr ?_
  filter_upwards [d0.per, hη.inCube, hdη] with _ per ηc eq
  change δ = _
  funext z
  have w : δ (intoCube z.1, z.2) = δ z := by
    obtain ⟨k, hk⟩ := intoCube_shift z.1
    rw [hk]
    exact per z.2 z.1 k
  have zero (hz : η (intoCube z.1) ≠ 1) : δ z = 0 := by
    have h : d (intoCube z.1) = 0 := not_ne_iff.mp fun h => hz (eq _ h)
    simp [δ, Patch.pullSym_apply, Patch.toTor_eq, h]
  rw [Patch.toTor_eq, Patch.fromTor_eq]
  by_cases hz : η (intoCube z.1) = 0
  · rw [hz, zero_smul, zero (by simp [hz])]
  have hy := ηc.of_neP hz
  rw [s.focus_pt hy, s.weight_ptP _ hy, Matrix.mulVec_mulVec, s.cot_freq, Matrix.one_mulVec,
    w, Pi.mul_apply]
  by_cases hu : η (intoCube z.1) = 1
  · simp [hu]
  · simp [zero hu]

/-! ## Exact properties of quantization -/

theorem implant_mulP {a : Hy (MSym 4 I J)} {f : Hy (ESU → Matrix K J ℂ)}
    {g : Hy (V 4 → Matrix K J ℂ)}
    (ha : TorSymbol b A m a) (hf : Coeff b B f) (hg : TorCoeff b B g)
    (hd : Bump b 1 d) (he : Bump b 1 e)
    (s : Hy Patch) (h : Ev (∀ x, d x ≠ 0 → f (s.pt x) = g x)) :
    Ev (matrixOp f ⊚ s.implant d e (torLeft a) =
      s.implant d e (torLeft fun z => g z.1 * a z)) := by
  have eq : Ev (matrixOp f ⊚ (s.pull d)† = (s.pull d)† ⊚ torMatrixOp g) := by
    filter_upwards [hf.conjTranspose.per, hf.conjTranspose.memLp (p := ⊤),
      hd.cubeCut, hg.per, hg.cd 0, h] with _ fp fm dc gp gc h
    have t := Patch.comm_matrix s dc fp fm (g := fun x => (g x)ᴴ)
      (fun x k => congrArg Matrix.conjTranspose (gp x k))
      (memLp_tvol gc.continuous.matrix_conjTranspose _)
      (fun x hx => congrArg Matrix.conjTranspose (h x hx))
    have v := congrArg MatOp.dag t
    rw [MatOp.dag_mul, MatOp.dag_mul, dag_matrixOp, dag_torMatrixOp] at v
    simpa using v
  have G := (TorSymbol.posOnly hg.per hg.jet).pdo.ready
  simp only [torLeft_position] at G
  have assoc : Ev (matrixOp f ⊚ s.implant d e (torLeft a) =
      s.implant d e (torMatrixOp g ⊚ torLeft a)) := by
    simp only [Patch.implant_eq]
    matcalc [eq] using [ha.pdo.ready, hf.smooth_matrixOp.ready,
      hd.ready_pull (I := J) s, hd.ready_pull (I := K) s, he.ready_pull (I := I) s, G]
  have cont : Ev (∀ p, Continuous (fun x => a (x, p))) := by
    apply ev_forall.mpr
    intro p
    have z : TorCoeff b (A * brk p ^ m) (fun x => a (x, p)) :=
      ⟨ha.per.mono fun h => h p, fun x => (ha.jet x p).freeze⟩
    exact (z.cd 0).mono fun c => c.continuous
  filter_upwards [ha.per, cont, hg.per, hg.cd 0, assoc] with _ ap c gp gc t
  rw [t, torMatrixOp_mul_torLeft gp (memLp_tvol gc.continuous _) ap
    (fun p => memLp_tvol (c p) _)]

theorem ev_sumP {α : Hy Type} [∀ [UIdx], Fintype α] [∀ [UIdx], Nonempty α]
    {f g : [UIdx] → α → COp I J}
    (h : ∀ i : [UIdx] → α, Ev (f i = g i)) :
    Ev (∑ i, f i = ∑ i, g i) := by
  have h' : Ev (∀ i, f i = g i) := ev_forall'.mpr h
  exact h'.mono fun h => Finset.sum_congr rfl (fun i _ => h i)

theorem leftOp_mulP {f : Hy (ESU → Matrix K J ℂ)}
    (ha : Symbol b A m a) (hf : Coeff b B f) :
    Ev (leftOp (fun q p => f q * a q p) = matrixOp f ⊚ leftOp a) := by
  have d := bump_mesh b
  have c := bump_meshCap (n := 4) b
  obtain ⟨η, hη, hm, hc⟩ := d.enlargeP c
  simp only [leftOp_eq, leftRaw_eq, leftAsym, LinearMap.sum_apply, LinearMap.comp_apply,
    MatOp.mul_sum]
  apply ev_sumP
  intro i
  let s : Hy Patch := meshChart i
  have g := Patch.torCoeff_coeffTor s hη hf
  simp only [one_mul] at g
  have h : Ev (∀ x, mesh x ≠ 0 → f (s.pt x) = s.coeffTor η f x) := by
    filter_upwards [hm, d.inCube] with _ hm dc x hx
    rw [Patch.coeffTor_pt _ _ _ (dc.of_neP hx), hm x hx, one_smul]
  filter_upwards [hc, implant_mulP (ha.cutLow.toP s c) hf g d d s h] with _ hc eq
  rw [eq]
  congr 2
  funext z
  simp only [Patch.coeffTor, Patch.toTor_eq, cutLow]
  by_cases hz : meshCap (intoCube z.1) = 0
  · simp [hz]
  · simp [hc _ hz, s]

theorem coeff_tileP (b : Budget) (i : [UIdx] → Pane) :
    Coeff b 1 (fun q => tileFn i q.1) := by
  have w : Coeff b 1 (fun q => window i q.1) := by
    refine Coeff.of_time (.of_forall (window_periodic _)) fun t k =>
      JetAt.of_iter (.of_forall ((window_smooth _).of_le ?_).contDiffAt) ?_
    · exact_mod_cast le_top (a := (k : ℕ∞))
    · intro j hj
      choose C hC using window_est
      obtain ⟨M, hM⟩ := ((Set.finite_Iic k).image C).bddAbove
      have g : Ev (‖iteratedFDeriv ℝ j (window i) t‖ ≤ M) := by
        filter_upwards [hj] with _ hj
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact (hC _ _ _).trans (hM ⟨_, hj, rfl⟩)
      aprice [g]
  simpa [tileFn, sq] using w.mul w

theorem pull_zeroP [Period] (s : Patch) :
    s.pull (I := I) (fun _ => 0) = 0 := by
  refine MatOp.ext fun j i => ?_
  have eq : s.pullFn (fun _ => 0) (cmode i.1) = 0 := by
    ext; simp [Patch.pullFn]
  simp [Patch.pull, eq, MatOp.zero_get]

theorem tile_farP (s : Hy Patch) (i : [UIdx] → Pane) :
    Ev (4 ≤ arc (mark i) s.t →
      s.pull mesh ⊚ scalarOp (I := I) (fun q => tileFn i q.1) = 0) := by
  have h := coeff_tileP .base i
  filter_upwards [h.per, h.cm 0, (bump_mesh .base).cubeCut] with _ hp hc c h
  rw [Patch.pull_scalar _ c hp hc.continuous, ← pull_zeroP s]
  congr 1
  funext x
  by_cases hx : 1 / 8 ≤ ‖x‖
  · simp [mesh_eq_zero hx]
  have g : 3 / 4 ≤ arc (s.pt x).1 (mark i) := by
    have g := arc_triangle (mark i) (s.pt x).1 s.t
    rw [arc_comm (mark i) (s.pt x).1] at g
    have w := arc_le (s.pt x).1 s.t
    rw [show (s.pt x).1 - s.t = 8 * x 0 by simp [Patch.pt], abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)] at w
    have t : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    linarith only [g, w, t, h, hx]
  simp [tileFn, window_zero g]

private def tileOp [Period] (i : Pane) : COp I I :=
  scalarOp (fun q => tileFn i q.1)

private theorem tile_dagP [Period] (i : Pane) : (tileOp (I := I) i)† = tileOp i := by
  rw [tileOp, dag_scalarOp]
  simp

private theorem implant_rangeP {a : Hy (MSym 4 I J)}
    (ha : TorSymbol b A m a) (s : Hy Patch) (i j : [UIdx] → Pane) :
    Ev (8 ≤ arc (mark i) (mark j) →
      tileOp i ⊚ s.implant mesh mesh (torLeft a) ⊚ tileOp j = 0) := by
  have r : Ready Full Full (tileOp (I := I) j) :=
    (coeff_tileP b j).ofReal.smooth_scalarOp.ready
  have l : Ready Full Full (tileOp (I := J) i) :=
    (coeff_tileP b i).ofReal.smooth_scalarOp.ready
  have h : Ev (tileOp i ⊚ s.implant mesh mesh (torLeft a) ⊚ tileOp j =
      (tileOp i ⊚ (s.pull mesh)†) ⊚ torLeft a ⊚ s.pull mesh ⊚ tileOp j) := by
    simp only [Patch.implant_eq]
    matcalc using [r, l, ha.pdo.ready, (bump_mesh b).ready_pull (I := I) s,
      (bump_mesh b).ready_pull (I := J) s]
  filter_upwards [h, tile_farP (I := I) s j, tile_farP (I := J) s i]
    with _ h hr hl g
  rw [h]
  by_cases w : 4 ≤ arc (mark j) s.t
  · rw [show s.pull mesh ⊚ tileOp (I := I) j = 0 from hr w, MatOp.mul_zero, MatOp.mul_zero]
  · have e : s.pull mesh ⊚ tileOp (I := J) i = 0 := hl (by
      linarith only [arc_triangle (mark i) s.t (mark j), arc_comm s.t (mark j), g, w])
    rw [← tile_dagP i, ← MatOp.dag_mul, e, MatOp.dag_zero, MatOp.zero_mul]

theorem leftOp_rangeP (ha : Symbol b A m a) :
    Ev (∀ i j : Pane, 8 ≤ arc (mark i) (mark j) →
      scalarOp (fun q => (tileFn i q.1 : ℂ)) ⊚ leftOp a ⊚
      scalarOp (fun q => (tileFn j q.1 : ℂ)) = 0) := by
  refine ev_forall'.mpr fun i => ev_forall'.mpr fun j => ?_
  have h : Ev (∀ s : Patch, 8 ≤ arc (mark i) (mark j) →
      tileOp i ⊚ s.implant mesh mesh (torLeft (s.toTor meshCap (cutLow a))) ⊚ tileOp j = 0) :=
    ev_forall.mpr fun s => implant_rangeP (ha.cutLow.toP s (bump_meshCap b)) s i j
  filter_upwards [h] with _ h g
  simp only [leftOp_eq, leftRaw_eq, leftAsym, LinearMap.sum_apply, LinearMap.comp_apply,
    MatOp.sum_mul, MatOp.mul_sum]
  exact Finset.sum_eq_zero fun k _ => h (meshChart k) g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
