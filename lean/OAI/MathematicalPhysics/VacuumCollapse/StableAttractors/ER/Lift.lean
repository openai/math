module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinPolyMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Jet transfer for the Einstein identities

Private to proofs. We only need off-shell identities up to two derivatives.
Rather than embed a C^k field directly in a differential ring we lift at
a point to infinite formal jets, with freedom in the higher orders. The
lift preserves the polynomial operators in a graded sense: for derivative
weight d, the jets are matched to order 2−d; at d = 2 we match only values
(even if discontinuous). Thus the operator identities in DiffAPI can
descend to fields at the regularities needed. A first-order expression such
as C has degree 1, and so does its variation if the variation of
each input has that input's usual weight. If as in the X identity
we vary the metric by J of a vector instead (an expression of degree 1),
we have one extra degree in the varied input, and linC then
yields degree 2.

Lifts of the metric can be inverted exactly. When a scale is prescribed
we lift log scale first and impose that the z input in the jet ring is its
gradient. Exponentiation gives the physical scale also in that ring.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Lift

set_option autoImplicit false

open scoped PolyRel.Tactic

open Filter Topology
open scoped Accelerate FastAdditive

abbrev R := Jet (Fin 4) ℝ
abbrev D := Diff.jet (Fin 4) ℝ
abbrev out : R →ₐ[ℚ] ℝ := Jet.eval₀

/-- Graded matching of jets. Negative weights: only allowing zero keeps
control of multiplication across the truncation thresholds. -/
structure Match (x : X 4) (d : ℤ) (f : ScalF) (a : R) : Prop where
  m2 : d ≤ 0 → a.Matches 2 x f
  m1 : d ≤ 1 → a.Matches 1 x f
  val : d ≤ 2 → f x = out a
  zero : d < 0 → f = 0 ∧ a = 0

variable {x : X 4}

section
variable {f : ScalF} {a : R}

lemma matchZero (d) : Match x d (fun _ => 0) 0 :=
  ⟨fun _ => .zero, fun _ => .zero, fun _ => (map_zero _).symm, fun _ => ⟨rfl, rfl⟩⟩

lemma match0 (h : a.Matches 2 x f) : Match x 0 f a :=
  ⟨fun _ => h, fun _ => h.lower (by simp), fun _ => h.val, by omega⟩

lemma match1 (h : a.Matches 1 x f) : Match x 1 f a :=
  ⟨by omega, fun _ => h, fun _ => h.val, by omega⟩

lemma match2 (h : f x = out a) : Match x 2 f a :=
  ⟨by omega, by omega, fun _ => h, by omega⟩

end

def P (x : X 4) : PolyRel (X 4) ℝ R where
  rel := Match x
  zero := matchZero
  rat q := match0 (.const _)
  add hf hg :=
    ⟨fun h => (hf.m2 h).add (hg.m2 h), fun h => (hf.m1 h).add (hg.m1 h),
      fun h => by rw [map_add, hf.val h, hg.val h],
      fun h => by
        obtain ⟨rfl, rfl⟩ := hf.zero h
        obtain ⟨rfl, rfl⟩ := hg.zero h
        exact ⟨funext fun _ => add_zero _, add_zero _⟩⟩
  mul := by
    intro d e f g a b hf hg
    by_cases hd : d < 0
    · obtain ⟨rfl, rfl⟩ := hf.zero hd
      simpa using (matchZero (x := x) (d+e))
    by_cases he : e < 0
    · obtain ⟨rfl, rfl⟩ := hg.zero he
      simpa using (matchZero (x := x) (d+e))
    exact ⟨fun _ => (hf.m2 (by omega)).mul (hg.m2 (by omega)),
      fun _ => (hf.m1 (by omega)).mul (hg.m1 (by omega)),
      fun _ => by rw [map_mul, hf.val (by omega), hg.val (by omega)], by omega⟩

variable {ι : Type}

lemma transfer_scalar {f g : ScalF} {a b : R} (eq : a = b)
    (hf : (P x).rel 2 f a) (hg : (P x).rel 2 g b) : f x = g x := by
  rw [Match.val hf le_rfl, Match.val hg le_rfl, eq]

/-- Eliminate the lifts using a jet identity. -/
lemma transfer {f g : X 4 → ι → ℝ} {a b : ι → R}
    (eq : a = b)
    (hf : ∀ i, (P x).rel 2 (fun y => f y i) (a i))
    (hg : ∀ i, (P x).rel 2 (fun y => g y i) (b i)) :
    f x = g x :=
  funext fun i => transfer_scalar (congrFun eq i) (hf i) (hg i)

lemma grad_rel (x : X 4) {ι : Type} [Fintype ι] {d : ℤ} {f : X 4 → ι → ℝ} {a : ι → R}
    (hf : ∀ i, (P x).rel d (fun y => f y i) (a i)) :
    ∀ k i, (P x).rel (d+1) (fun y => grad4 f y k i) (d4 D a k i) := by
  intro k i
  change ∀ i, Match _ _ _ _ at hf
  by_cases hn : d < 0
  · have hf0 : f = 0 := funext fun y => funext fun j => congrFun ((hf j).zero hn).1 y
    simp only [hf0, grad4_zero, Pi.zero_apply, d4, ((hf i).zero hn).2]
    exact matchZero _
  constructor
  · omega
  · intro h
    have sm : CAt 2 f x := contDiffAt_pi.mpr fun j => ((hf j).m2 (by omega)).reg
    refine (((hf i).m2 (by omega)).pd k le_rfl).congr ?_
    filter_upwards [sm.ev (by simp)] with y hy
    exact (pd_apply k (hy.diff (by simp)) i).symm
  · intro h
    have sm : CAt 1 f x := contDiffAt_pi.mpr fun j => ((hf j).m1 (by omega)).reg
    exact (pd_apply k (sm.diff le_rfl) i).symm.trans
      (((hf i).m1 (by omega)).pd k (l := 0) le_rfl).val
  · omega

lemma hes_rel (x : X 4) {ι : Type} [Fintype ι] {d : ℤ} {f : X 4 → ι → ℝ} {a : ι → R}
    (hf : ∀ i, (P x).rel d (fun y => f y i) (a i)) :
    ∀ k l i, (P x).rel (d+2) (fun y => hes4 f y k l i) (dd4 D a k l i) := by
  intro k l i
  rw [show d+2 = d+1+1 by omega]
  exact grad_rel x (f := pd l f) (a := d4 D a l) (grad_rel x hf l) k i

lemma lift0 [Fintype ι] {f : X 4 → ι → ℝ} (hf : CAt 2 f x) :
    ∃ a : ι → R, ∀ i, (P x).rel 0 (fun y => f y i) (a i) := by
  exact ⟨_, fun i => match0 (CAt.matchesJet (contDiffAt_pi.mp hf i))⟩

lemma lift1 [Fintype ι] {f : X 4 → ι → ℝ} (hf : CAt 1 f x) :
    ∃ a : ι → R, ∀ i, (P x).rel 1 (fun y => f y i) (a i) := by
  exact ⟨_, fun i => match1 (CAt.matchesJet (contDiffAt_pi.mp hf i))⟩

lemma liftConst (x : X 4) (r : ℝ) :
    (P x).rel 0 (fun _ => r) (Jet.const r) :=
  match0 (.const _)

/-! ## Lifting the metric and settings -/

variable {g h : TenF} {s ds : Frozen} {ell : ScalF} {j : Inp R}

/-- Lifting at weight offset zero. -/
structure Fits (x : X 4) (s : Frozen) (g : TenF) (j : Inp R) : Prop where
  exact : j.Exact D
  slots : ∀ i, (P x).rel (IdI.weight i) (fun y => s.input g y i) (j i)

namespace Fits

lemma metric (hj : Fits x s g j) :
    ∀ i, (P x).rel 0 (fun y => g y i) (j.g i) :=
  fun i => hj.slots (.g i)

lemma aux (hj : Fits x s g j) :
    ∀ i, (P x).rel 1 (fun y => s.a y i) (j.a i) :=
  fun i => hj.slots (.data (.a i))

lemma grad (hj : Fits x s g j) :
    ∀ k i, (P x).rel 1 (fun y => grad4 g y k i) (j.p k i) :=
  fun k i => hj.slots (.p k i)

lemma assemble (hg : CAt 2 g x) {a : Aux R}
    (ha : ∀ i, (P x).rel 1 (fun y => s.a y i) (a i)) :
    ∃ j, Fits x s g j ∧ j.a = a := by
  obtain ⟨G, hG⟩ := lift0 hg
  let data := Data.mk a (d4 D a) (Jet.const (s.lam x)) (fun i => Jet.const (s.f x i))
  refine ⟨Inp.mk G (d4 D G) (dd4 D G) data, ⟨⟨rfl, rfl, rfl⟩, ?_⟩, rfl⟩
  intro i
  cases i with
  | g i => exact hG i
  | p k i => exact grad_rel x hG k i
  | q k l i => exact hes_rel x hG k l i
  | data i =>
    cases i with
    | a i => exact ha i
    | da k i => exact grad_rel x ha k i
    | lam => exact match2 rfl
    | f i => exact match2 rfl

lemma lift (hg : CAt 2 g x) (ha : CAt 1 s.a x) :
    ∃ j, Fits x s g j := by
  obtain ⟨a, ha⟩ := lift1 ha
  obtain ⟨j, hj, _⟩ := assemble hg ha
  exact ⟨j, hj⟩

lemma tensor_match {G : Ten R} (h : ∀ i, (P x).rel 0 (fun y => g y i) (G i)) :
    Diff.J2 2 x (unpack G) (tensor g) :=
  fun i j => Match.m2 (h s(i, j)) le_rfl

lemma inverse (hj : Fits x s g j) (hd : (tensor g x).det ≠ 0) :
    ∃ u, Raw.IsInv j.g u ∧
      ∀ i, (P x).rel 0 (fun y => invTen (g y) i) (u i) := by
  have m := tensor_match hj.metric
  obtain ⟨U, p⟩ := m.exists_pair (unpack_swap _) hd
  have e := unpack_pack_eq p.symm_inv
  refine ⟨pack U, by rw [Raw.IsInv, e]; exact p.mul, ?_⟩
  intro i
  induction i using Sym2.ind with
  | _ k l =>
    change (P x).rel 0 (fun y => unpack (invTen (g y)) k l) (unpack (pack U) k l)
    simp only [invTen_unpack, e]
    exact match0 (m.inv p k l)

/-! ## Scale -/

lemma liftLog (hg : CAt 2 g x) (ha : CAt 1 s.a x) (he : CAt 2 ell x)
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell) :
    ∃ j L, Fits x s g j ∧ (P x).rel 0 ell L ∧ j.z = fun i => D i L := by
  let L := jetAt ell x
  have m : L.Matches 2 x ell := he.matchesJet
  obtain ⟨a, ma⟩ := lift1 ha
  let b := Raw.aux (fun i => D i L) (Raw.conn a) (Raw.T a) (Raw.b a)
  have mb : ∀ i, (P x).rel 1 (fun y => s.a y i) (b i) := by
    rintro (_ | _ | _ | _)
    · exact match1 ((m.pd _ le_rfl).congr (hz.mono fun y h => congrFun h _))
    all_goals exact ma _
  obtain ⟨j, hj, eq⟩ := assemble hg mb
  exact ⟨j, L, hj, match0 m, by rw [Inp.z, eq]; rfl⟩

lemma liftExp {f : ScalF} {a : R} (mf : (P x).rel 0 f a) :
    ∃ σ, (P x).rel 0 (fun y => Real.exp (f y)) σ ∧
      ∀ i, D i σ = D i a * σ := by
  let b := jetAt Real.exp (f x)
  have m : b.Matches ⊤ (f x) Real.exp :=
    CAt.matchesJet Real.contDiff_exp.contDiffAt
  have db : b.diff () = b := by
    have md := m.pd (l := ⊤) () le_top
    rw [show pd () Real.exp = Real.exp by funext t; rw [pd_real]; simp] at md
    ext w
    rw [← md.eq w le_top, m.eq w le_top]
  refine ⟨Jet.subst (fun _ => a) b, ?_, ?_⟩
  · have mm := Match.m2 mf le_rfl
    exact match0 ((m.lower le_top).comp mm.reg (fun _ => mm))
  · intro i
    rw [D, Diff.jet_apply, Jet.diff_subst, Fintype.sum_unique]
    rw [show (default : Unit) = () by rfl, db]
    rfl

lemma scaledLift (hg : CAt 2 g x) (ha : CAt 1 s.a x) (he : CAt 2 ell x)
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell) :
    ∃ j σ τ, Fits x s g j ∧ j.Scaled D σ τ ∧
      (P x).rel 0 (fun y => Real.exp (2 * ell y)) σ := by
  obtain ⟨j, L, hj, ml, mz⟩ := liftLog hg ha he hz
  have m : (P x).rel 0 (fun y => 2 * ell y) (2*L) := by polyrel
  obtain ⟨σ, ms, grad⟩ := liftExp m
  have unit : IsUnit σ := by
    have v := Match.val ms (by decide)
    apply (Jet.isUnit_iff _).mpr
    change IsUnit (out σ)
    rw [← v]
    exact isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)
  obtain ⟨τ, p⟩ := isUnit_iff_exists_inv.mp unit
  refine ⟨j, σ, τ, hj, ⟨p, fun i => ?_⟩, ms⟩
  rw [grad, mz, two_mul, D.add, two_mul]

lemma phys_match {G : Ten R} {σ : R}
    (hg : ∀ i, (P x).rel 0 (fun y => g y i) (G i))
    (hs : (P x).rel 0 (fun y => Real.exp (2 * ell y)) σ) :
    Diff.J2 2 x (unpack (σ • G)) (tensor (physical ell g)) := by
  apply tensor_match
  delta physical
  polyrel

end Fits

lemma metricSlots (x : X 4) {d : ℤ} {g : TenF} {G : Ten R}
    (hg : ∀ i, (P x).rel d (fun y => g y i) (G i)) :
    ∀ i, (P x).rel (d + IdI.weight i) (fun y => (0 : Frozen).input g y i)
      (Inp.metricInput D G i) := by
  intro i
  cases i with
  | g i =>
    simp only [IdI.weight, Nat.cast_zero, add_zero]
    exact hg i
  | p k i => exact grad_rel x hg k i
  | q k l i => exact hes_rel x hg k l i
  | data i =>
    simp only [Frozen.input, Frozen.data_zero]
    exact matchZero _

/-! ## Transfer of identities

After choosing the lifts, the `have`s below provide polyrel hints
(for derivatives, slots, etc.). Each `transfer` invocation reads:
to obtain our identity at the point, since we have a corresponding
identity on the jets, it suffices to relate the LHS separately, likewise
the RHS. Often we need only expose the underlying polynomial operations.
-/

lemma u_input : (s.input g x).u = invTen (g x) := rfl

variable (hg : CAt 2 g x) (hd : (tensor g x).det ≠ 0) (ha : CAt 1 s.a x)
include hg hd ha

lemma gradC :
    grad4 (s.C g) x = (s.input g x).dC (invTen (g x)) := by
  obtain ⟨j, hj⟩ := Fits.lift hg ha
  obtain ⟨u, hu, mu⟩ := hj.inverse hd
  have mj := hj.slots
  change grad4 (fun y => (s.input g y).C (invTen (g y))) x = _
  funext k
  have grad := @grad_rel x
  apply transfer (x := x) (congrFun (hj.exact.dC_eq hu).symm k) <;> polyrel

lemma cF {c : VecF} (hc : CAt 2 c x) (r : ℝ) :
    (s.input g x).cF (invTen (g x)) r (c x) (grad4 c x) (hes4 c x) =
      (-2 * r) • s.div g (s.B g c) x := by
  obtain ⟨j, hj⟩ := Fits.lift hg ha
  obtain ⟨u, hu, mu⟩ := hj.inverse hd
  obtain ⟨b, mb⟩ := lift0 hc
  have mj := hj.slots
  have mr := liftConst x r
  have grad := @grad_rel x
  apply transfer (x := x) (hj.exact.cAux_eq hu (Jet.const r) b)
  · have hes := @hes_rel x
    delta Inp.cAux
    polyrel
  · delta Frozen.B
    simp only [Inp.divergence, Inp.Gamma, Inp.B, Frozen.div, u_input]
    have mg := hj.metric
    have ma := hj.aux
    polyrel

lemma xF {v : VecF} (hv : CAt 2 v x) (he : CAt 2 ell x)
    (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell) (r : ℝ) :
    (s.input g x).xF (invTen (g x)) r (v x) (grad4 v x) (hes4 v x) =
      r • Raw.mv (invTen (g x)) (s.linC g (s.J g v) x) := by
  obtain ⟨j, σ, τ, hj, hs, _⟩ := Fits.scaledLift hg ha he hz
  obtain ⟨u, hu, mu⟩ := hj.inverse hd
  obtain ⟨V, mv⟩ := lift0 hv
  have mj := hj.slots
  have mr := liftConst x r
  have grad := @grad_rel x
  have hes := @hes_rel x
  change _ = _ • Raw.mv _ ((s.input g x).linC (invTen (g x))
    ((0 : Frozen).input (s.J g v) x))
  apply transfer (x := x) (hj.exact.xAux_eq hu hs.closed (Jet.const r) V)
  · delta Inp.xAux
    polyrel
  · have mp := hj.grad
    have mg := hj.metric
    have ma := hj.aux
    have slots := @metricSlots x
    delta Frozen.J Inp.J Inp.z
    polyrel

lemma varStress (hh : CAt 2 h x) (hda : CAt 1 ds.a x) :
    s.varStress g ds h x =
      s.varEin g ds h x + s.lam x • h x + ds.lam x • g x +
      Raw.deltaB (g x) (invTen (g x)) (s.a x) (h x) (ds.a x) (s.C g x) (grad4 (s.C g) x) +
      s.B g (s.varC g ds h) x - ds.f x := by
  obtain ⟨j, hj⟩ := Fits.lift hg ha
  obtain ⟨u, hu, mu⟩ := hj.inverse hd
  obtain ⟨δ, hδ⟩ := Fits.lift hh hda
  have mj := hj.slots
  have md := hδ.slots
  have mg := hj.metric
  have ma := hj.aux
  have mh := hδ.metric
  have mda := hδ.aux
  have mC : ∀ i, (P x).rel 1 (fun y => s.C g y i) (j.C u i) := by
    change ∀ i, (P x).rel 1 (fun y => (s.input g y).C (invTen (g y)) i) _
    polyrel
  apply transfer (x := x) (hj.exact.linStress_eq hu hδ.exact)
  · simp only [Frozen.varStress, u_input]
    polyrel
  · delta Frozen.varC
    simp only [Frozen.varEin, Frozen.B, Inp.B, u_input]
    have grad := @grad_rel x
    polyrel
    · exact mj (.data .lam)
    · exact md (.data .lam)
    · exact md (.data (.f _))

variable (he : CAt 2 ell x) (hz : Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell)
include he hz

lemma curvatures :
    unpack (Raw.ricPhys (s.input g x).g (invTen (g x)) (s.input g x).p (s.input g x).q
      (s.input g x).z (s.input g x).dz) = ric (tensor (physical ell g)) x ∧
    unpack (s.ein g x) = ein (tensor (physical ell g)) x := by
  obtain ⟨j, σ, τ, hj, hs, ms⟩ := Fits.scaledLift hg ha he hz
  obtain ⟨u, hu, mu⟩ := hj.inverse hd
  have mj := hj.slots
  have m := Fits.phys_match hj.metric ms
  have mi := (m.inv (Inp.Exact.physInv hu hs).pair).lower (l := 1) (by simp)
  constructor
  · funext k
    apply transfer (x := x) (congrFun (hj.exact.ric_eq hu hs) k)
    · polyrel
    · exact fun i => match2 (Diff.matches_ric (k := 0) m mi k i).val
  · funext k
    apply transfer (x := x) (congrFun (hj.exact.ein_eq hu hs) k)
    · simp only [Frozen.ein, u_input]
      polyrel
    · exact fun i => match2 (Diff.matches_ein (k := 0) m mi k i).val

lemma variation {l : ScalF}
    (hh : CAt 2 h x)
    (hda : CAt 1 ds.a x) (hl : CAt 2 l x) (hdz : Raw.z ∘ ds.a =ᶠ[𝓝 x] grad4 l) :
    unpack (s.varEin g ds h x) = dEin (tensor (physical ell g))
      (tensor (physical ell (fun y => h y + (2 * l y) • g y))) x := by
  obtain ⟨j, σ, τ, hj, hs, ms⟩ := Fits.scaledLift hg ha he hz
  obtain ⟨u, hu, mu⟩ := hj.inverse hd
  obtain ⟨δ, L, hδ, ml, mz⟩ := Fits.liftLog hh hda hl hdz
  have mj := hj.slots
  have md := hδ.slots
  have mg := hj.metric
  have mh := hδ.metric
  have m := Fits.phys_match hj.metric ms
  have mi := (m.inv (Inp.Exact.physInv hu hs).pair).lower (l := 1) (by simp)
  have n : Diff.J2 2 x (unpack (σ • (δ.g + (2*L) • j.g)))
      (tensor (physical ell (fun y => h y + (2 * l y) • g y))) := by
    refine Fits.phys_match ?_ ms
    polyrel
  funext k
  apply transfer (x := x) (congrFun (hj.exact.linEin_eq hu hs hδ.exact L mz) k)
  · simp only [Frozen.varEin, u_input]
    polyrel
  · exact fun i => match2 (Diff.matches_dEin (k := 0) m mi n k i).val

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Lift
