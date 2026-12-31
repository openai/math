module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction.Amplitude
public import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction

open Filter Set Symp Choice
open scoped ContDiff Topology RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

/-! ## General joining argument
The analytic implicit function theorem solves for the pair of transverse
coordinates `t` of the arms. Then we read off both station momenta.
-/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Implicit solution (small fixed point). -/
structure Tie (x : X) (f : ℕ → X × Y → Y) (t : ℕ → X → Y) : Prop where
  conv : CConv ω atTop x t (fun _ => 0)
  solves : ∀ᶠ z in atTop ×ˢ 𝓝 x, t z.1 z.2 = f z.1 (z.2, t z.1 z.2)
  unique : ∀ᶠ z in atTop ×ˢ 𝓝 (x, 0),
    z.2.2 = f z.1 z.2 → z.2.2 = t z.1 z.2.1

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {x : X} {f : ℕ → X × Y → Y} {c : ℝ}

private lemma tie (h : CConv ω atTop (x, 0) f (fun _ => 0)) :
    ∃ t, Tie x f t := by
  have hs : CConv ω atTop (x, 0) (fun n z => z.2 - f n z) Prod.snd := by
    simpa only [sub_zero] using (fixed contDiffAt_snd).sub h
  have d : (fderiv ℝ (fun y : Y => y) 0).IsInvertible := by
    rw [fderiv_fun_id]
    exact ⟨.refl ℝ Y, rfl⟩
  have i := hs.implicit_graph (q := fun _ => 0) le_top continuousAt_const
    (.of_forall fun _ => rfl) d
  exact ⟨_, i.conv, i.solves.mono fun _ hz => sub_eq_zero.mp hz,
    i.unique.mono fun _ hu hz => hu (sub_eq_zero.mpr hz)⟩

/-- Join when the transverse output of the dwell (`f`) has a leading term,
`D` applied to the longitudinal input (`σ`). -/
private lemma join {σ μ : X × Y → Y} {D : ℕ → X → Op Y}
    (hc : 0 < c) (hc' : c < 1)
    (hs : ContDiffAt ℝ ω σ (x, 0))
    (hm : ContDiffAt ℝ ω μ (x, 0))
    (hd : Tiny c x D)
    (he : Tiny (c ^ 2) (x, 0) (fun n z => f n z - D n z.1 (σ z))) :
    ∃ t, Tie x f t ∧
      Tiny c x (fun n u => μ (u, t n u) - μ (u, 0)) ∧
      Tiny (c ^ 2) x (fun n u => μ (u, t n u) - μ (u, 0) -
        dv (fun y => μ (u, y)) 0 (D n u (σ (u, 0)))) := by
  have hf : Tiny c (x, 0) f := by
    have lead := (hd.comp (fixed (contDiffAt_fst (p := (x, (0 : Y)))))).app (fixed hs)
    simpa only [sub_add_cancel] using (he.of_sq hc hc').add lead
  obtain ⟨t, ht⟩ := tie (hf.tends hc hc')
  -- Now evaluate the expansion of f *at* the implicit solution.
  -- This immediately shows t is Tiny (rate c); replacing t by its
  -- leading value D σ(…,0) therefore costs the squared rate.
  have sub := cConv_id.prodMk ht.conv
  have ht₀ : Tiny c x t := (hf.comp sub).congr ht.solves
  refine ⟨t, ht, ht₀.increment hc hc' hm, ht₀.expand hc hc' hm ?_⟩
  apply ((he.comp sub).add (hd.app_sq (ht₀.increment hc hc' hs))).congr
  filter_upwards [ht.solves] with z hz
  rw [map_sub, sub_add_sub_cancel, ← hz]

end

/-! Some filter lemmas -/

lemma rest_tendsto (a : ℕ) : Tendsto (rest a) atTop atTop :=
  tendsto_sub_atTop_nat _

lemma Tiny.shift {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]
    {x : X} {f : ℕ → X → Y} {c : ℝ} (hf : Tiny c x f) (a : ℕ) :
    Tiny c x (fun n => f (rest a n)) := by
  have h := (fixed (contDiffAt_const (c := (c ^ (2 * a))⁻¹))).smul
    (hf.conv.reindex (rest_tendsto a))
  refine h.congr ?_ (.of_forall fun _ => (smul_zero _).symm)
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2 * a))] with z hz
  have e : 2 * a + rest a z.1 = z.1 := Nat.add_sub_cancel' hz
  rw [smul_smul, ← mul_inv, ← pow_add, e]

section
variable {X ι : Type} [TopologicalSpace X] {x : X} {l : Filter ι} {P : ι × X → Prop}

lemma slide (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in l ×ˢ 𝓝 y, P z := by
  obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp h
  exact hb.eventually_nhds.mono fun _ hy => eventually_prod_iff.mpr ⟨a, ha, b, hy, h⟩

lemma germ_event (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, P (z.1, y) := by
  obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr ⟨a, ha, _, hb.eventually_nhds,
    fun {_} hi {_} hy => hy.mono fun _ hz => h hi hz⟩

end

/-! ## The leading dwell operator -/

lemma Tiny.linear {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {c : ℝ} {x : X} {f : ℕ → X → Y}
    (hf : Tiny c x f) (g : Y → W)
    (ha : ∀ y z, g (y + z) = g y + g z) (hs : ∀ (r : ℝ) y, g (r • y) = r • g y) :
    Tiny c x (fun n u => g (f n u)) := by
  let L : Y →L[ℝ] W := LinearMap.toContinuousLinearMap
    { toFun := g, map_add' := ha, map_smul' := hs }
  exact (hf.map (fixed (contDiffAt_const (c := L))) : _)

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] {S : Saddle P Z}

private def exchange (D : Op Z) : Op (Z × Z) :=
  ((adj D).comp (.snd ℝ Z Z)).prod (D.comp (.fst ℝ Z Z))

private def transmit (S : Saddle P Z) (a n : ℕ) (x : P × Z × Z) : Op (Z × Z) :=
  exchange (S.d x.1 ^ rest a n)

variable {A : Tip S false} {B : Tip S true} {C : Chart S} {c : ℝ} {a : ℕ}

private lemma tiny_transmit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]
    (C : Chart S) (hc : S.r < c) :
    Tiny c (center A B) (transmit S a) := by
  have h := ((C.tiny_D false hc).shift a).comp (fixed (contDiffAt_fst (p := center A B)))
  refine (h.linear exchange (fun D E => ?_) (fun r D => ?_) : _)
  · unfold exchange
    rw [adj_add]
    rfl
  · unfold exchange
    rw [adj_smul]
    rfl

/-! ## Collecting the arms and the middle dwell -/

/-- Choice of sufficiently long matching arms. Their longitudinal
coordinates at the center (the two seeds) are then small enough to
prescribe the dwell there. -/
structure Assembly (C : Chart S) (A : Tip S false) (B : Tip S true)
    (U : Set (Z × Z)) (c : ℝ) where
  a : ℕ
  L : Arm C A a
  R : Arm C B a
  matchL : MatchArm L
  matchR : MatchArm R
  d : ℕ → P → Z × Z → Z × Z
  V : Set (Z × Z)
  deepL : A.Deep V a
  deepR : B.Deep V a
  dwells : ∀ᶠ z in atTop ×ˢ 𝓝 (S.p0, C.seed A a, C.seed B a),
    Dwell S C.w U z.1 z.2.1 z.2.2 (d z.1 z.2.1 z.2.2)
  unique : ∀ᶠ z in atTop ×ˢ 𝓝 (S.p0, (C.seed A a, C.seed B a), 0),
    Dwell S C.w V z.1 z.2.1 z.2.2.1 z.2.2.2 →
      z.2.2.2 = d z.1 z.2.1 z.2.2.1
  error : Tiny (c ^ 2) (S.p0, C.seed A a, C.seed B a)
    (fun n z => d n z.1 z.2 - linearDwell S n z.1 z.2)

variable {U : Set (Z × Z)}

lemma Chart.assembly [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (C : Chart S)
    (ha : StableAt S A.A A.x) (hb : UnstableAt S B.A B.x)
    (hU : U ∈ 𝓝 (S.o S.p0)) (hc : S.r < c) (hc' : c < 1) :
    Nonempty (Assembly C A B U c) := by
  obtain ⟨d, hd⟩ := C.ok.dwell U hU c hc hc'
  obtain ⟨V, hV, hu⟩ := hd.unique
  have s : Tendsto (fun a => (C.seed A a, C.seed B a)) atTop (𝓝 0) :=
    (C.small A).prodMk_nhds (C.small B)
  have p := (tendsto_const_nhds (x := S.p0)).prodMk_nhds s
  have q := (tendsto_const_nhds (x := S.p0)).prodMk_nhds
    (s.prodMk_nhds (tendsto_const_nhds (x := (0 : Z × Z))))
  suffices h : ∀ᶠ _a : ℕ in atTop, Nonempty (Assembly C A B U c) from
    h.exists.choose_spec
  filter_upwards [C.match_arm A ha, C.match_arm B hb, A.deep hV, B.deep hV,
    p.eventually (slide hd.exists_dwell), q.eventually (slide hu),
    p.eventually (tiny_sq.mpr hd.error).eventually]
    with a hL hR dl dr dw un err
  obtain ⟨L, hl⟩ := hL
  obtain ⟨R, hr⟩ := hR
  exact ⟨⟨a, L, R, hl, hr, d, V, dl, dr, dw, un, err⟩⟩

namespace Assembly

/-- Arguments: parameter and position pair, then transverse pair (or
momentum pair). -/
abbrev Args (P Z : Type) := (P × Z × Z) × (Z × Z)

section
variable {P Z : Type}

def west (z : Args P Z) := (z.1.1, z.1.2.1, z.2.1)
def east (z : Args P Z) := (z.1.1, z.1.2.2, z.2.2)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Args P Z}

lemma smooth_w : ContDiffAt ℝ ω west z :=
  contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd.fst)
lemma smooth_e : ContDiffAt ℝ ω east z :=
  contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.snd.prodMk contDiffAt_snd.snd)
end

variable (H : Assembly C A B U c)

def σ (z : Args P Z) := (H.L.entry (west z), H.R.entry (east z))
def μ (z : Args P Z) := (H.L.mom (west z), H.R.mom (east z))
def f (n : ℕ) (z : Args P Z) := H.d (rest H.a n) z.1.1 (H.σ z)

lemma seed : H.σ (center A B, 0) = (C.seed A H.a, C.seed B H.a) :=
  Prod.ext H.L.entry_root H.R.entry_root

lemma smooth_σ : ContDiffAt ℝ ω H.σ (center A B, 0) :=
  (ccomp H.L.smooth_entry smooth_w).prodMk (ccomp H.R.smooth_entry smooth_e)

lemma smooth_μ : ContDiffAt ℝ ω H.μ (center A B, 0) :=
  (ccomp H.L.smooth smooth_w).prodMk (ccomp H.R.smooth smooth_e)

/-- Close to the reference, solutions tied in chart coordinates
give crossings in U. Conversely crossings staying in V are tied. -/
lemma tests :
    ∀ᶠ z : ℕ × Args P Z in atTop ×ˢ 𝓝 (center A B, 0),
      (z.2.2 = H.f z.1 z.2 →
        Crosses A B U H.a (z.1, z.2.1) (H.μ z.2)) ∧
      (Crosses A B H.V H.a (z.1, z.2.1) (H.μ z.2) →
        z.2.2 = H.f z.1 z.2) := by
  let l : Filter (ℕ × Args P Z) := atTop ×ˢ 𝓝 (center A B, 0)
  have hx : Tendsto Prod.snd l (𝓝 (center A B, 0)) := tendsto_snd
  have hp := hx.fst_nhds.fst_nhds
  have hs := (retarget H.smooth_σ.continuousAt H.seed).comp hx
  have hn : Tendsto (fun z => rest H.a z.1) l atTop :=
    ((rest_tendsto _).comp tendsto_fst : _)
  have u := hn.prodMk (hp.prodMk_nhds (hs.prodMk_nhds hx.snd_nhds))
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2 * H.a)),
    (smooth_w.continuousAt.tendsto.comp hx).eventually H.L.lands,
    (smooth_e.continuousAt.tendsto.comp hx).eventually H.R.lands,
    (hn.prodMk (hp.prodMk_nhds hs)).eventually H.dwells, u.eventually H.unique]
    with z hz hl hr dw un
  have e {W} : Crosses A B W H.a (z.1, z.2.1) (H.μ z.2) ↔
      Dwell S C.w W (rest H.a z.1) z.2.1.1 (H.σ z.2) z.2.2 :=
    crosses_iff hz hl hr
  exact ⟨fun h => e.mpr (h.symm ▸ dw), fun h => un (e.mp h)⟩

def candidate (t : ℕ → P × Z × Z → Z × Z) (i : Idx P Z) :=
  H.μ (i.2, t i.1 i.2)

variable {t : ℕ → P × Z × Z → Z × Z}

lemma crosses (ht : Tie (center A B) H.f t) :
    ∀ᶠ i in germs A B, Crosses A B U H.a i (H.candidate t i) := by
  filter_upwards [(cConv_id.prodMk ht.conv).tendsto_nhds.eventually H.tests,
    ht.solves] with i h hi
  exact h.1 hi

/-- Uniqueness part: transform a tracking solution with the same
positions back to the mixed variables of the arms. By the tie
and dwell uniqueness we get back the candidate. -/
lemma forced (ht : Tie (center A B) H.f t) :
    Forced (germs A B) (joins A B) (H.candidate t) := by
  apply forced_of_crosses H.deepL H.deepR
  intro ι l k w hk hw hc
  have hk' : Tendsto (fun j => (k j).2) l (𝓝 (center A B)) := hk.snd
  let z (j : ι) := ((k j).2, w j)
  have hz : Tendsto z l (𝓝 (center A B, A.pin, B.pin)) := hk'.prodMk_nhds hw
  have hl : Tendsto (fun j => west (z j)) l (𝓝 A.base) :=
    (smooth_w.continuousAt.tendsto.comp hz : _)
  have hr : Tendsto (fun j => east (z j)) l (𝓝 B.base) :=
    (smooth_e.continuousAt.tendsto.comp hz : _)
  let y (j : ι) := (C.last A H.a (west (z j)), C.last B H.a (east (z j)))
  have hy : Tendsto y l (𝓝 0) :=
    ((H.L.tendsto_last.comp hl).prodMk_nhds (H.R.tendsto_last.comp hr) : _)
  have q := hk.fst.prodMk (hk'.prodMk_nhds hy)
  filter_upwards [hc, hl.eventually H.L.back, hr.eventually H.R.back,
    q.eventually H.tests, q.eventually ht.unique] with j cross bl br test un
  have e : H.μ ((k j).2, y j) = w j := Prod.ext bl br
  have u : y j = t (k j).1 (k j).2 := un (test.2 (e.symm ▸ cross))
  rw [u] at e
  exact e.symm

end Assembly

/-! ## Identification of the leading interaction -/

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma dv_two (f g : Z → Z)
    (h : DifferentiableAt ℝ (fun z : Z × Z => (f z.1, g z.2)) 0) (u : Z × Z) :
    dv (fun z : Z × Z => (f z.1, g z.2)) 0 u =
      (dv f 0 u.1, dv g 0 u.2) := by
  have hd : DifferentiableAt ℝ (fun z : Z => (f z, g z)) 0 :=
    (h.comp (f := fun z => (z, z)) 0 (differentiableAt_id.prodMk differentiableAt_id) : _)
  have hf : DifferentiableAt ℝ f 0 := hd.fst
  have hg : DifferentiableAt ℝ g 0 := hd.snd
  have i := Vary.id 0 u
  exact (((i.fst.post hf).prod (i.snd.post hg)).eq : _)

private lemma combine (D : Op Z) {n a : ℕ} (h : 2 * a ≤ n) (x : Z) :
    (D ^ a) ((D ^ rest a n) ((D ^ a) x)) = (D ^ n) x := by
  rw [← op_mul (D ^ rest a n), ← op_mul, ← pow_add, ← pow_add, rest_sum h]

end

/-- Independent endpoint momentum graphs. -/
def ends {P Z : Type} (A B : Station P Z) (x : P × Z × Z) :=
  (A.v x.1 x.2.1, B.v x.1 x.2.2)

namespace Assembly

variable (H : Assembly C A B U c)

/-- The two fixed-length arms have mixed derivatives with opposite
sign conventions; after inserting the dwell and rewriting with
amplitudes, all block powers combine to the full length n. -/
private lemma formulas {n : ℕ} (hn : 2 * H.a ≤ n) (p : P) (x y : Z)
    (hl : MatchJet H.L p x) (hr : MatchJet H.R p y)
    (hd : DifferentiableAt ℝ (fun t => H.μ ((p, x, y), t)) 0) :
    H.μ ((p, x, y), 0) = ends A.A B.A (p, x, y) ∧
    dv (fun t => H.μ ((p, x, y), t)) 0
        (transmit S H.a n (p, x, y) (H.σ ((p, x, y), 0))) =
      interaction S A.A B.A n p (x, y) := by
  refine ⟨Prod.ext hl.mom hr.mom, ?_⟩
  let s := H.L.entry (p, x, 0)
  let u := H.R.entry (p, y, 0)
  refine (dv_two (fun t => H.L.mom (p, x, t)) (fun t => H.R.mom (p, y, t))
    hd (linearDwell S (rest H.a n) p (s, u))).trans ?_
  rw [hl.tangent, hr.tangent]
  unfold linearDwell s u interaction
  rw [hl.entry, hr.entry]
  dsimp only [blockD, signed]
  simp only [adj_pow, adj_adj, combine _ hn]

private lemma leading :
    ∀ᶠ i in germs A B,
      H.μ (i.2, 0) = ends A.A B.A i.2 ∧
      dv (fun t => H.μ (i.2, t)) 0 (transmit S H.a i.1 i.2 (H.σ (i.2, 0))) =
        interaction S A.A B.A i.1 i.p i.2.2 := by
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2 * H.a)),
    ((germ_p A B).prodMk_nhds (germ_left A B)).eventually H.matchL,
    ((germ_p A B).prodMk_nhds (germ_right A B)).eventually H.matchR,
    (tendsto_snd.prodMk_nhds tendsto_const_nhds).eventually (aevent H.smooth_μ)]
    with i hn hl hr hd
  exact H.formulas hn i.p i.left i.right hl hr (adiff (aslice hd))

end Assembly

/-! ## Putting it all together -/

structure Rates (A : Tip S false) (B : Tip S true) (c : ℝ) (v : Idx P Z → Z × Z) : Prop where
  first : Tiny c (center A B) (fun n x => v (n, x) - ends A.A B.A x)
  second : Tiny (c ^ 2) (center A B) (fun n x =>
    v (n, x) - ends A.A B.A x - interaction S A.A B.A n x.1 x.2)

lemma Rates.congr {v w} (h : Rates A B c v) (e : w =ᶠ[germs A B] v) :
    Rates A B c w :=
  ⟨h.first.congr (e.mono fun _ he => congrArg (· - _) he),
    h.second.congr (e.mono fun _ he => congrArg (fun z => z - _ - _) he)⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]

/-- A solution crossing via U, with the desired asymptotic formulas,
which any tracking family is eventually equal to. Taking U arbitrarily
small will show that such a solution also tracks. -/
lemma Assembly.realize (H : Assembly C A B U c) (hc : S.r < c) (hc' : c < 1) :
    ∃ v,
      Tendsto v (germs A B) (𝓝 (A.pin, B.pin)) ∧
      (∀ᶠ i in germs A B, Crosses A B U H.a i (v i)) ∧
      Forced (germs A B) (joins A B) v ∧
      Rates A B c v := by
  have he : Tiny (c ^ 2) (center A B, 0)
      (fun n z => H.f n z - transmit S H.a n z.1 (H.σ z)) :=
    ((H.error.shift H.a).comp (fixed (contDiffAt_fst.fst.prodMk H.smooth_σ))
      (Prod.ext rfl H.seed) : _)
  obtain ⟨t, ht, h₁, h₂⟩ := join (C.valid.pos.trans hc) hc'
    H.smooth_σ H.smooth_μ (tiny_transmit C hc) he
  refine ⟨H.candidate t, ?_, H.crosses ht, H.forced ht,
    h₁.congr ?_, h₂.congr ?_⟩
  · have m := cc (fixed H.smooth_μ) (cConv_id.prodMk ht.conv)
    exact retarget m.tendsto (Prod.ext H.L.pin H.R.pin)
  · filter_upwards [H.leading] with i hi
    rw [hi.1]
    rfl
  · filter_upwards [H.leading] with i hi
    rw [hi.2, hi.1]
    rfl

namespace Chart

variable (C : Chart S)
include C

lemma tracking (ha : StableAt S A.A A.x) (hb : UnstableAt S B.A B.x) :
    Tracking A B := by
  apply tracking_of_crosses C.valid.family
  intro U hU
  obtain ⟨c, hc, hc'⟩ := exists_between C.valid.lt
  obtain ⟨H⟩ := C.assembly ha hb hU hc hc'
  obtain ⟨v, hv, crosses, forced, -⟩ := H.realize hc hc'
  exact ⟨H.a, v, hv, crosses, forced⟩

lemma rates (ha : StableAt S A.A A.x) (hb : UnstableAt S B.A B.x)
    (hc : S.r < c) (hc' : c < 1) :
    Rates A B c (picked A B) := by
  obtain ⟨H⟩ := C.assembly ha hb univ_mem hc hc'
  obtain ⟨v, -, -, forced, h⟩ := H.realize hc hc'
  exact h.congr ((C.tracking ha hb).eq forced)

variable {A B : Station P Z} {x y : Z}

lemma passage_limit (ha : StableAt S A x) (hb : UnstableAt S B y)
    {t : ℕ → ℕ} {v : ℕ → P → Z × Z → Z × Z}
    (sp : ∀ᶠ z : ℕ × P × Z × Z in atTop ×ˢ 𝓝 (S.p0, x, y),
      Spans (passage S A B (t z.1) z.2.1) z.2.2 (v z.1 z.2.1 z.2.2))
    (rate : ∀ c : ℝ, S.r < c → c < 1 → Tiny c (S.p0, x, y)
      (fun n z => v n z.1 z.2 - ends A B z)) :
    PassageLimit S A B x y t v := by
  obtain ⟨c, hc, hc'⟩ := exists_between C.valid.lt
  have h : ContDiffAt ℝ ω (ends A B) (S.p0, x, y) :=
    (ccomp ha.smooth (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk
      (ccomp hb.smooth (contDiffAt_fst.prodMk contDiffAt_snd.snd))
  have conv := ((rate c hc hc').tends (C.valid.pos.trans hc) hc').add (fixed h)
  simp only [sub_add_cancel, zero_add] at conv
  refine ⟨?_, conv, fun h₁ h₂ => rate _ h₁ h₂⟩
  have p := germ_p (ofBranch ha) (ofBranch hb)
  filter_upwards [p.eventually ha.family.chart, p.eventually hb.family.symm.chart,
    p.eventually C.valid.family.chart, conv.eventually_contDiffAt, germ_event sp]
    with z a b f d w
  have i := (a.trans_one (isChart_iter f (t z.1))).trans_one b
  exact ⟨i.differentiable, (canon_of_chart i : _), (aslice d : _),
    (((tendsto_const_nhds (x := z.2.1)).prodMk_nhds tendsto_id).eventually w : _)⟩

lemma link_info (ha : StableAt S A x) (hb : UnstableAt S B y) :
    LinkInfo S A x B y := by
  let a := ofBranch ha
  let b := ofBranch hb
  have rates (c : ℝ) (hc : S.r < c) (hc' : c < 1) : Rates a b c (picked a b) :=
    C.rates ha hb hc hc'
  have t : Tracking a b := C.tracking ha hb
  exact
    { toPassageLimit := C.passage_limit ha hb t.spans fun c hc hc' => (rates c hc hc').first
      expansion := fun hc hc' => tiny_sq.mp (rates _ hc hc').second }

end Chart

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Construction
