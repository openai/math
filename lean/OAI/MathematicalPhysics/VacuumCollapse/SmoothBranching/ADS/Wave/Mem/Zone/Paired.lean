module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAF
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PrincipalRows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.CellSolZone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIAFLin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortBowl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.RadiationBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Paired contributions to the flat-action current

Reflecting proof: toward `VolleyTheory` (see Zone). The interaction
to estimate in the membrane cell equations uses both flat and through
kernels, and an ordered contribution includes the through kernel
only along a slice.

We prepare the lattice identities and treat the paired part:
same front lane, matching helicities in each wing, star partner.
Prove sharp tester estimates; account for the entire lead current;
identify amp and beat errors up to a single remainder.

* `dart`, `tally_dart`: ordered contribution, lattice-sum identity.
* `slide_*`: rotation invariance for leading and exact elements.
* `Kit`: analytic and quantitative criterion, especially
  `Kit.compare` using an amplified arc and frequency derivative bounds.
* `bet` and `miss`: matched slots and paired error.
* `Mask`, `Knock`: localized tests on amplitude or beat.
* `pay_twist`: stamp derivative in real pairing.
* `spin_gain`: helicity cancellation via comparing to parity data.
* `account`, `Play.mark_*`: finite sums of sharp paired terms.
* `rest`, `Shot.ip_error`, `Play.beat_error`: the identities.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Zone

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealLinear
open ZoomCalc Pack
open scoped ComplexConjugate

section
variable [Zoom] [Through] [ThroughTheory] [MomentTheory] {y z : Rad}

theorem smooth_mρ (hy : RadNice y) (hz : RadNice z) : SmoothZ (mρ y z) Set.univ := by
  obtain ⟨p, h⟩ := hy
  obtain ⟨q, k⟩ := hz
  exact (dens_laws.regular (p := max 0 (max p q)) (le_max_left ..)
    (h.mono (le_max_of_le_right (le_max_left ..)))
    (k.mono (le_max_of_le_right (le_max_right ..)))).smoothZ

theorem smooth_oval {ρ : KS2 → KC} (h : SmoothZ ρ Set.univ) :
    SmoothZ (Through.oval ρ) Set.univ := by
  obtain ⟨_, h⟩ := h
  exact (Through.oval_reg (le_max_left ..) (h.weaken (le_max_right ..))).smoothZ

end

/-!
## Net ordered interactions

For the membrane action estimates (`VolleyTheory`).
We use ket slots first, bra slots second. In the ordered contraction
the through term is assigned only to a slice where the front pair
(first ket and first bra) shares a label.

Basic algebra: sesquilinearity on this pair is unconditional, for
the other pair we can use symmetry on nice packets. Also invariance
under simultaneous spatial rotation.
-/

section

variable [Zoom]

open Classical in
/-- Ordered interaction, deducting the through term conditionally. -/
def dart (P : Prop) (x y w z : Rad) : KC :=
  afO 0 x y w z - if P then throughBox x y w z else 0

theorem dart_front (P : Prop) (y z : Rad) :
    ∃ L : Rad →ₗ[KC] Rad, ∀ x w, dart P x y w z = kip2 w (L x) := by
  let F : Rad →ₗ[KC] Rad :=
    { toFun := fun x => afOrder 0 x y z
      map_add' := fun _ _ => afOrder_add_fst ..
      map_smul' := fun _ _ => afOrder_smul_fst .. }
  by_cases h : P
  · let G : Rad →ₗ[KC] Rad :=
      { toFun := mADens (Through.oval (mρ y z))
        map_add' := fun _ _ => by funext; simp only [mADens, Pi.add_apply, smul_add]
        map_smul' := fun c _ => by
          funext
          simp only [mADens, Pi.smul_apply, smul_comm _ c, RingHom.id_apply] }
    exact ⟨F - G, fun x w => by rw [dart, ite_eq_left h, LinearMap.sub_apply, kip2_sub_right]; rfl⟩
  · exact ⟨F, fun x w => by rw [dart, ite_eq_right h, sub_zero]; rfl⟩

variable {x y w z : Rad}

/-- Scale the front pair. -/
theorem dart_smul (P : Prop) (x y w z : Rad) (c d : KC) :
    dart P (c • x) y (d • w) z = (c * conj d) * dart P x y w z := by
  obtain ⟨L, h⟩ := dart_front P y z
  rw [h, h, map_smul, kip2_smul_right, kip2_smul_left, mul_assoc]

variable [AFTheory] [ThroughBoxTheory]

theorem dart_swap (P : Prop) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) :
    dart P x y w z = dart P y x z w := by
  rw [dart, dart,
    afO_swap hx.ess.softZ hy.ess.softZ hw.ess.softZ hz.ess.softZ, through_laws.swap hx hy hw hz]

theorem dart_conj (P : Prop) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) :
    conj (dart P x y w z) = dart P w z x y := by
  rw [dart, dart, map_sub, afO_conj hx.ess.softZ hy.ess.softZ hw.ess.softZ hz.ess.softZ]
  split
  · rw [through_laws.herm hx hy hw hz]
  · rw [map_zero]

theorem dart_partner_smul (P : Prop) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) (c d : KC) :
    dart P x (c • y) w (d • z) = (c * conj d) * dart P x y w z := by
  rw [dart_swap P hx (hy.smul c) hw (hz.smul d), dart_smul, dart_swap P hy hx hz hw]

theorem dart_sum (P : Prop) {ι : Type} [Fintype ι] {a b c : ι → Rad}
    (ha : ∀ i, RadNice (a i)) (hb : ∀ i, RadNice (b i))
    (hw : RadNice w) (hc : ∀ i, RadNice (c i)) :
    dart P (∑ i, a i) (∑ i, b i) w (∑ i, c i) =
      ∑ i, ∑ j, ∑ k, dart P (a i) (b j) w (c k) := by
  obtain ⟨L, h⟩ := dart_front P (∑ i, b i) (∑ i, c i)
  rw [h, map_sum, kip2_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h, dart_swap P (ha i) (.sum (fun _ _ => hb _)) hw (.sum (fun _ _ => hc _))]
  obtain ⟨L', h'⟩ := dart_front P (a i) w
  rw [h', map_sum, kip2_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [kip2_sum_left]
  exact Finset.sum_congr rfl (fun k _ => by rw [← h', dart_swap P (hb j) (ha i) (hc k) hw])

theorem dart_support (P : Prop) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z)
    (hne : dart P x y w z ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have eq := dart_swap P hx hy hw hz
  obtain ⟨L, h⟩ := dart_front P y z
  obtain ⟨M, k⟩ := dart_front P x w
  refine ⟨fun e => hne ?_, fun e => hne ?_, fun e => hne ?_⟩
  · rw [h, e, map_zero, kip2_zero_right]
  · rw [eq, k, e, map_zero, kip2_zero_right]
  · rw [eq, k, e, kip2_zero_left]

/-! ### Spatial rotation -/

variable [Through] [ThroughTheory] [MomentTheory] [TubeTheory]

private theorem rotate_back (r : KS3) (n : KS2) :
    KS2.rotate r (KS2.rotate r⁻¹ n) = n := by
  apply Subtype.ext
  change r.rotate.mulVec (r⁻¹.rotate.mulVec _) = _
  have h := Reads.rep r
  apply (h.rotate_mulVec (h.ks3_inv.rotate_mulVec (.rep n.val))).eq (.rep n.val)
  apply Filter.Eventually.of_forall
  intro
  rw [Matrix.mulVec_mulVec, ← S3.rotate_mul, mul_inv_cancel, S3.rotate_one, Matrix.one_mulVec]

private theorem dens_soft (hx : RadNice x) {ρ : KS2 → KC} (h : SmoothZ ρ Set.univ) :
    SoftZ (mADens ρ x) := by
  obtain ⟨p, k⟩ := hx
  obtain ⟨q, h⟩ := h
  exact (dens_laws.act_rad (p := max 0 (max q p)) (le_max_left ..)
    (h.weaken (le_max_of_le_right (le_max_left ..)))
    (k.mono (le_max_of_le_right (le_max_right ..)))).band.softZ

theorem through_rotate (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z)
    (r : KS3) :
    throughBox (rspin r x) (rspin r y) (rspin r w) (rspin r z) = throughBox x y w z := by
  have e : mρ (rspin r y) (rspin r z) = mρ y z ∘ KS2.rotate r⁻¹ := by
    funext n
    rw [Function.comp_apply, ← (m_transport hy hz).ρ_rspin r, rotate_back]
  have g := smooth_mρ hy hz
  have v := smooth_oval g
  rw [throughBox, throughBox, e, Through.oval_rotate g.liftsOn,
    (act_transport hx).dens_rspin v, (rspin_laws r).kip hw.ess.softZ (dens_soft hx v)]

theorem dart_rotate (P : Prop) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) (r : KS3) :
    dart P (rspin r x) (rspin r y) (rspin r w) (rspin r z) = dart P x y w z := by
  rw [dart, dart, afO, afO,
    afOrder_laws.rspin hx.ess.softZ hy.ess.softZ hz.ess.softZ]
  rw [(rspin_laws r).kip hw.ess.softZ (afOrder_laws.ess hx hy hz.ess.softZ _).softZ,
    through_rotate hx hy hw hz]

end

/-!
## Lattice pairing by ordered interactions

We want the element with queried ket first on the slice where the
front pair belongs to one lane; there it refines unordered
interactions, deducting the full through kernel. We symmetrize only to derive the integral formula.
-/

section

variable [Request] [Design] [Block] [Loom]
section
variable [MomentTheory] [Through] [ThroughTheory]

variable [IntegrationTheory] [GenericTheory] [kProb2.Finite] {X : Sheaf}

/-! ### Density through the kernel -/

private theorem bud_complex (lam : K) (hx : X.Plain) (n : KS2) :
    (budρ lam X n : KC) = ∫ᶻ v, lam ^ satDeg v • mρ (X v) (X v) n ∂gridZ := by
  refine (map_integralZ gridZ (fun v => lam ^ satDeg v * _) (Algebra.linearMap K KC)).trans ?_
  congr 1
  funext v
  let z := mρ (X v) (X v) n
  have h := (hx.band v).nice
  have e : conj z = z := congrFun (dens_laws.star_eq h h) n
  have i := KC.conj_im z
  rw [e] at i
  have i : z.im = 0 := by linarith only [i]
  have en : (z.re : KC) = z := KC.ext (KC.ofK_re _) ((KC.ofK_im _).trans i.symm)
  change (↑(_ * z.re) : KC) = _ • z
  rw [KC.ofK_mul, en, Algebra.smul_def]
  rfl

private theorem bud_integrate (lam : K) (hx : X.Plain) {p : KS2 → KC} (hp : Lifts p) :
    let f := fun v => lam ^ satDeg v • ∫ᶻ n, mρ (X v) (X v) n * p n ∂kProb2
    (∫ᶻ n, (budρ lam X n : KC) * p n ∂kProb2) = integralZ gridZ f ∧
    LiftsOn f {v | IntWord v} := by
  intro f
  let s := {v | IntWord v}
  let g := fun v n => lam ^ satDeg v • (mρ (X v) (X v) n * p n)
  have hl : LiftsOn (Function.uncurry g) (Prod.fst ⁻¹' s) := by
    have h : LiftPacket (fun v => mρ (X v) (X v)) s :=
      dens_laws.lifts (fun v _ => hx.band v) (fun v _ => hx.band v) hx.lifts hx.lifts
    exact (liftsOn_pow_satDeg.comp ((LiftsOn.const lam).pair (LiftsOn.id.fst))
      (fun _ hv => hv)).smul (h.mul (hp.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)))
  have hn {v} (hv : X v = 0) : g v = 0 := by
    have hm : mρ (X v) (X v) = 0 := hv.symm ▸ (dens_laws.lin_left
      (hv ▸ (hx.band v).nice : RadNice 0)).zero
    funext n
    simp only [g, hm, Pi.zero_apply, zero_mul, smul_zero]
  have en (n) : (budρ lam X n : KC) * p n = ∫ᶻ v, g v n ∂readZ := by
    rw [← gridZ_eq_readZ (f := fun v => g v n)
      (hl.comp (LiftsOn.id.pair (.const n)) (fun _ hv => hv)) (by
        intro v _ h
        exact hx.short fun e => h (congrFun (hn e) n)), bud_complex lam hx]
    refine (map_integralZ gridZ _ ((LinearMap.mul K KC).flip (p n))).trans ?_
    exact congrArg (integralZ _) (funext fun v => smul_mul_assoc _ _ _)
  have eq : f = fun v => integralZ kProb2 (g v) :=
    funext fun v => (integralZ_smul _ _ _).symm
  rw [eq]
  have h := LiftsOn.integralZ_finite (μ := kProb2) (s := s) (hl.mono (fun _ h => h.1))
  refine ⟨?_, h⟩
  rw [gridZ_eq_readZ h, integralZ_swap_finite (hl.mono (fun _ h => int_readZ h.1))]
  · simp only [en]
  · intro v _ h
    exact hx.short fun e => h (by rw [hn e]; exact integralZ_zero _)

variable {v y : Rad}

/-- Test the through interaction by a packet. Moving the oval kernel
to the test slot lets us evaluate on the density mode by mode. -/
theorem through_grid (lam : K) (hx : X.Plain) {r : ℝ} (he : EvenZ r (budρ lam X))
    (hv : RadNice v) (hy : RadNice y) :
    let f := fun u => lam ^ satDeg u • throughBox v (X u) y (X u)
    kip2 y (mADens (fun n => (Through.val 0 (budρ lam X) n : KC)) v) =
        integralZ gridZ f ∧
    LiftsOn f {u | IntWord u} := by
  intro f
  have hr : SmoothZ (fun n => (budρ lam X n : KC)) Set.univ :=
    ⟨_, he.reg.lifts.ofK, fun x h _ a b => (he.reg.hol x h a b).ofK⟩
  have n (u) := (hx.band u).nice
  have g := smooth_mρ hv hy
  rw [← funext (Through.oval_eq he), dens_laws.dual (smooth_oval hr) hv hy,
    Through.oval_pair hr.liftsOn g.liftsOn]
  have eq : f = fun u => lam ^ satDeg u •
      ∫ᶻ n, mρ (X u) (X u) n * Through.oval (mρ v y) n ∂kProb2 := by
    funext u
    unfold f
    have k := smooth_mρ (n u) (n u)
    rw [throughBox, dens_laws.dual (smooth_oval k) hv hy, Through.oval_pair k.liftsOn g.liftsOn]
  rw [eq]
  exact bud_integrate lam hx (smooth_oval g).liftsOn

end

/-! ### Testing the flat kernel -/

abbrev mesh := {v | IntWord v}

section
variable [IntegrationTheory] [GenericTheory] [AFTheory] [SingleTheory] [KIPTheory]
variable {X : Sheaf} {w : Word} {y : Rad}

open Ultra in
private theorem weight_lifts (lam : K) (hw : IntWord w) :
    LiftsOn (fun p => lam ^ afGap w p.1 p.2) (mesh ×ˢ mesh) := by
  refine ⟨fun p => rep lam ^
    ((satDegRaw p.1 + satDegRaw p.2 + satDegRaw (p.1+p.2-rep w) - satDeg w) / 2),
    fun p hp x hx => ?_⟩
  refine reads_pow_ev (.rep lam) ?_
  have ha : IntWord p.1 := hp.1
  have hb : IntWord p.2 := hp.2
  filter_upwards [satDeg_ev ha hx.fst, satDeg_ev hb hx.snd,
    satDeg_ev ((ha.add hb).sub hw) ((hx.fst.add hx.snd).sub (.rep w))]
    with i h1 h2 h3
  simp only [afGap, h1, h2, h3]

private theorem sheet_lifts (hx : X.Plain) {g : Word × Word → Word}
    (hg : Lifts g) (he : ∀ p ∈ mesh ×ˢ mesh, IntWord (g p)) :
    LiftPacket (X ∘ g) (mesh ×ˢ mesh) :=
  hx.lifts.comp ((hg.comp LiftsOn.id.fst (fun _ _ => Set.mem_univ _)).pair LiftsOn.id.snd)
    (fun _ h => he _ h)

private theorem elem_lifts (hx : X.Plain) (hw : IntWord w) (hy : RadNice y) :
    LiftsOn (fun p => afO 0 (X p.1) (X p.2) y (X (p.1 + p.2 - w))) (mesh ×ˢ mesh) := by
  have hal : LiftPacket
      (fun p => afOrder 0 (X p.1) (X p.2) (X (p.1+p.2-w))) (mesh ×ˢ mesh) := by
    refine afOrder_laws.lifts (p := 10) (fun _ _ => (hx.band _).band)
      (fun _ _ => (hx.band _).band) (fun _ _ => (hx.band _).band) (.const _)
      (sheet_lifts hx LiftsOn.id.fst (fun _ h => h.1))
      (sheet_lifts hx LiftsOn.id.snd (fun _ h => h.2))
      (sheet_lifts hx ((LiftsOn.id.fst.add LiftsOn.id.snd).sub (.const w)) ?_)
    exact fun _ h => IntWord.sub (IntWord.add h.1 h.2) hw
  obtain ⟨q, h⟩ := hy
  exact liftsOn_kip2 (p := -q) (h.band.lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _))
    (hal.mono (fun _ h => h.1)) (fun _ _ a ha _ => h.band.support a ha)

private theorem elem_support (x z b : Rad) (h : afO 0 x z y b ≠ 0) : x ≠ 0 ∧ z ≠ 0 := by
  constructor <;> intro e <;> apply h <;> rw [afO, e]
  · rw [← zero_smul KC x, afOrder_smul_fst, zero_smul, kip2_zero_right]
  · rw [← zero_smul KC z, afOrder_smul_snd, zero_smul, kip2_zero_right]

private theorem mesh_swap {f : Word → Word → KC}
    (hl : LiftsOn (Function.uncurry f) (mesh ×ˢ mesh))
    (hs : ∀ u v, f u v ≠ 0 → Short u ∧ Short v) :
    (∫ᶻ u, integralZ gridZ (f u) ∂gridZ) =
      ∫ᶻ v, ∫ᶻ u, f u v ∂gridZ ∂gridZ := by
  have hp : gridZ.set = mesh := Set.ext fun _ => gridZ_word
  apply integralZ_swap (hp.symm ▸ hl)
  have he : gridZ.set ×ˢ gridZ.set = (gridZ.set : Set (Word × Word)) :=
    Set.ext fun _ => cartInt_prod.symm
  rw [he]
  have hl : LiftsOn (Function.uncurry f) gridZ.set := he ▸ hp.symm ▸ hl
  exact (hl.integrable_gridZ ⟨0, fun p _ h =>
    let k := hs p.1 p.2 h; ⟨k.1.price, k.2.price⟩⟩).support

/-- Ordered interaction identity for the flat kernel. -/
theorem flat_grid (lam : K) (hx : X.Plain) (hw : IntWord w) (hy : RadNice y) :
    let f := fun u v => lam ^ afGap w u v • afO 0 (X u) (X v) y (X (u + v - w))
    kip2 y (afG lam X w) = (∫ᶻ u, integralZ gridZ (f u) ∂gridZ) ∧
    LiftsOn (Function.uncurry f) (mesh ×ˢ mesh) := by
  intro f
  have hl : LiftsOn (Function.uncurry f) (mesh ×ˢ mesh) :=
    (weight_lifts lam hw).smul (elem_lifts hx hw hy)
  refine ⟨?_, hl⟩
  have hs : ∀ u v, f u v ≠ 0 → Short u ∧ Short v := by
    intro u v h
    have e : afO 0 (X u) (X v) y (X (u + v - w)) ≠ 0 := fun e => h (by simp [f, e])
    have k := elem_support _ _ _ e
    exact ⟨hx.short k.1, hx.short k.2⟩
  refine (SingleTheory.mixedAF.test 0 lam hx hx hx hw hy).1.trans ?_
  have eq (u v) :
      lam ^ afGap w u v • kip2 y (af 0 (X u) (X v) (X (u + v - w))) =
        (2⁻¹ : K) • (f u v + f v u) := by
    have g : afGap w v u = afGap w u v := by
      rw [afGap, afGap, add_comm v, add_comm (satDeg v)]
    simp only [f]
    rw [af_eq_order (hx.band u).nice.ess (hx.band v).nice.ess, kip2_smul_right, kip2_add_right,
      g, add_comm v u, ← smul_add]
    rw [smul_comm (2⁻¹ : K), Algebra.smul_def (2⁻¹ : K), map_inv₀, map_ofNat]
    rfl
  simp only [eq, integralZ_smul, integralZ_add, ← mesh_swap hl hs]
  rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]

end

/-! ### Tallying contributions -/

/-- The interaction lifts and integrates to `a`. -/
structure Tally (f : Word → Word → KC) (a : KC) : Prop where
  lifts : LiftsOn (Function.uncurry f) (mesh ×ˢ mesh)
  eq : (∫ᶻ u, integralZ gridZ (f u) ∂gridZ) = a

namespace Tally

theorem sub {f g} {a b} (hf : Tally f a) (hg : Tally g b) :
    Tally (f - g) (a - b) := by
  refine ⟨hf.lifts.sub hg.lifts, ?_⟩
  simp only [Pi.sub_apply, show ∀ u, f u - g u = fun v => f u v - g u v by intro; rfl,
    integralZ_sub, hf.eq, hg.eq]

/-! #### Single slice -/

variable {w : Word}
open Classical

private theorem spike_lifts (hw : IntWord w) :
    LiftsOn (fun u => if u = w then (1 : K) else 0) mesh := by
  have h : LiftsOn (fun u => max (1 - ∑ i, |u i - w i|) 0) mesh :=
    .max (.sub (.const 1) (.sum fun i _ => .abs (.sub (.apply .id i) (.const _)))) (.const 0)
  apply h.congr
  intro u hu
  dsimp only
  split
  · subst u
    simp
  next ne =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext ne)
    refine max_eq_right (sub_nonpos.mpr (le_trans ?_ (Finset.single_le_sum
      (fun j _ => abs_nonneg (u j - w j)) (Finset.mem_univ i))))
    rcases lt_or_gt_of_ne hi with h|h
    · have := (hu i).add_one_le (hw i) h
      exact le_trans (by linarith only [this]) (neg_le_abs _)
    · have := (hw i).add_one_le (hu i) h
      exact le_trans (by linarith only [this]) (le_abs_self _)

variable [IntegrationTheory]

private theorem spike_eval (hw : IntWord w) (a : KC) :
    (∫ᶻ u, (if u = w then a else (0 : KC)) ∂gridZ) = a := by
  rw [gridZ_eq_single (gridZ_word.mpr hw) (fun y _ h => ite_eq_right h), ite_eq_left rfl]

theorem slice (hw : IntWord w) {f : Word → KC} (hl : LiftsOn f mesh) :
    Tally (fun u v => if u = w then f v else 0) (integralZ gridZ f) := by
  have hs : LiftsOn (fun p => if p.1 = w then f p.2 else 0) (mesh ×ˢ mesh) := by
    refine (((spike_lifts hw).comp (.fst .id) (fun _ h => h.1)).smul
      (hl.comp (.snd .id) (fun _ h => h.2))).congr ?_
    intro p _
    dsimp only
    split
    · exact one_smul _ _
    · exact zero_smul _ _
  constructor
  · exact hs
  · have e (u : Word) : (∫ᶻ v, (if u = w then f v else 0) ∂gridZ) =
        if u = w then integralZ gridZ f else 0 := by
      split <;> simp [*, integralZ_zero]
    simp only [e, spike_eval hw]

/-- A slice with just finitely many payments on it. -/
theorem finite_slice (hw : IntWord w) {s : Finset Word} (hs : ∀ v ∈ s, IntWord v)
    (f : Word → KC) :
    Tally (fun u v => if u = w ∧ v ∈ s then f v else 0) (∑ v ∈ s, f v) := by
  let g := fun x => ∑ v ∈ s, if x = v then f v else 0
  have h : LiftsOn g mesh := by
    refine .sum (fun v hv => ((spike_lifts (hs v hv)).smul (.const (f v))).congr ?_)
    intro x _
    dsimp only
    split
    · exact one_smul _ _
    · exact zero_smul _ _
  have e : integralZ gridZ g = ∑ v ∈ s, f v := by
    unfold g
    rw [integralZ_sum]
    exact Finset.sum_congr rfl (fun v hv => spike_eval (hs v hv) _)
  have he : (fun u v => if u = w ∧ v ∈ s then f v else 0) =
      fun u v => if u = w then g v else 0 := by
    funext u v
    rw [ite_and]
    simp [g]
  rw [he, ← e]
  exact slice hw h

end Tally

theorem gap_diag (w v : Word) : afGap w w v = satDeg v := by
  rw [afGap, add_sub_cancel_left]
  omega

variable [Through] [ThroughTheory]
variable [IntegrationTheory] [GenericTheory] [kProb2.Finite]
variable [FitTheory] [SingleTheory] [AFTheory] [TubeTheory] [MomentTheory] [ThroughBoxTheory]

variable [KIPTheory]

theorem tally_dart {X : Sheaf} {y : Rad} {w : Word}
    (lam : K) (hx : X.Cased) (hw : IntWord w) (hy : RadNice y) :
    Tally (fun u v => lam ^ afGap w u v •
      dart (u = w) (X u) (X v) y (X (u + v - w)))
      (kip2 y (afG lam X w - mADens (fun n => (Through.val 0 (budρ lam X) n : KC)) (X w))) := by
  have he : EvenZ 1.1 (budρ lam X) := by
    obtain ⟨_, _, hc, h⟩ := hx
    exact (SingleTheory.moments.tight hc lam h).first
  obtain ⟨e, h⟩ := through_grid lam hx.plain he (hx.plain.band w).nice hy
  rw [kip2_sub_right, e]
  have k := flat_grid lam hx.plain hw hy
  have t := Tally.mk k.2 k.1.symm
  convert t.sub (Tally.slice hw h) using 1
  funext u v
  rw [Pi.sub_apply, Pi.sub_apply, dart, smul_sub]
  split
  · subst u
    rw [gap_diag, add_sub_cancel_left]
  · rw [smul_zero]

end

/-!
## Rolling a pair on the table

Rolling here translates the longitude argument; sliding is doing so
on both frequency and amplitude. The net leading action is
unchanged by sliding the entire configuration (same amount on
each longitude).
-/

section

variable [Zoom]

/-- Slide frequency and amplitude in longitude. -/
def slide (a : K) (x : Leaf) : Leaf :=
  { x with g := fun ψ => x.g (ψ + a), U := fun ψ => x.U (ψ + a) }

def slideWing (a : K) (x : Wing) : Wing :=
  { x with g := fun ψ => x.g (ψ + a), u := fun ψ => x.u (ψ + a), v := fun ψ => x.v (ψ + a) }

def slideFold (a : K) (F : Fold) : Fold :=
  ⟨slideWing a F.a, slideWing a F.b⟩

variable {r m : ℝ} {ℓ : K} {x : Leaf}

private theorem serving (h : x.Mild r m ℓ) : x.bowl.Serving :=
  have hb := h.carrier.valid.radius.ne_zero
  ⟨hb, fun ψ => (h.carrier.freq ψ).pos,
    h.carrier.ribbon.lifts.div (.const _) (fun _ _ => hb),
    h.carrier.ribbon.periodic.post (· / x.L.β)⟩

-- Identify the exact dilation price at a longitude; no requirement
-- to have the same price at all longitudes.

private theorem gauged (h : x.Mild r m ℓ) (ψ : K) :
    ∃ d : ℝ, -m ≤ -2 * d ∧ -2 * d ≤ m ∧
      ExactPrice (-2 * d) (x.bowl.f ψ) ∧ ExactPrice d (x.bowl.width ψ) := by
  have f : Freq m (x.bowl.f ψ) := h.carrier.freq ψ
  have b : ExactPrice 0 x.bowl.β := h.carrier.valid.radius
  obtain ⟨p, hp⟩ := exists_exact f.pos.ne'
  let d := p / (-2)
  have k : ExactPrice (-2 * d) (x.bowl.f ψ) := by
    rwa [show -2 * d = p by unfold d; ring]
  refine ⟨d, f.price.le k.low, k.price.le f.low, k, ?_⟩
  simpa [Bowl.width, Bowl.D] using b.abs.div (qScale_exact b f.pos k)

private theorem laced (h : x.Mild r m ℓ) {q} (hqm : 2 * m ≤ q) :
    Laced q (x.bowl.std x.U) := by
  have g := serving h
  constructor
  · intro ψ k hk
    simp only [Bowl.std, Bowl.D, g.periodic _ hk, h.web.periodic _ hk]
  · exact liftsOn_qStd (.const _) (LiftsOn.id.fst.post g.lifts)
      (fun _ _ => ⟨g.beta, g.pos _⟩) LiftsOn.id.snd
      (LiftsOn.pair LiftsOn.id.fst.fst LiftsOn.id.snd |>.post h.web.lifts)
  · intro ψ
    obtain ⟨d, l, u, k, _⟩ := gauged h ψ
    exact (BowlCalc.bandStd h.carrier.valid.radius (g.pos ψ) k (h.web.band ψ)).mono
      (by linarith) (by linarith)

variable [LeadingTheory]

private def densities (ℓ : K) (F : Fold) (ψ : K) : KC :=
  let a := F.a.bowl
  let b := F.b.bowl
  kip2 (a.std F.a.v ψ) (netRate ℓ a b (b.std F.b.u) (b.std F.b.v) ψ (a.std F.a.u ψ))

private theorem slide_densities (F : Fold) (s ψ : K) :
    densities ℓ (slideFold s F) ψ = densities ℓ F (ψ + s) :=
  congrArg (kip2 (F.a.bowl.std F.a.v (ψ + s))) <|
    ((netRateLaw ℓ).translate F.a.bowl F.b.bowl
    (F.b.bowl.std F.b.u) (F.b.bowl.std F.b.v) s ψ (F.a.bowl.std F.a.u (ψ + s)))

/-- The longitudinal density integrates to the net table element. -/
theorem table_eq_net (F : Fold) :
    F.table .flat ℓ - F.table .through ℓ =
      let a := F.a.bowl
      let b := F.b.bowl
      netEntry ℓ a b (a.std F.a.u) (b.std F.b.u) (a.std F.a.v) (b.std F.b.v) := by
  rw [Fold.table, Fold.table]
  dsimp only
  rw [netEntry_eq]
  unfold thruEntry
  simp only [kip2_smul_right, stdM]
  refine congrArg (fun t => _ - t) ?_
  exact integralZ_congr' (fun _ _ => mul_comm ..)

/-- Slide everything simultaneously. The target state can use a
slightly broader band after `netRate`. Only need liftability and
periodicity to translate this integral. -/
theorem slide_table [KIPTheory] [IntegrationTheory] (hm : 0 ≤ m)
    {F : Fold} (h : F.Easy r m ℓ) (s : K) :
    (slideFold s F).table .flat ℓ - (slideFold s F).table .through ℓ =
    F.table .flat ℓ - F.table .through ℓ := by
  have x := h.left.ketEasy.toMild
  have y := h.right.ketEasy.toMild
  have v := laced h.left.braEasy.toMild le_rfl
  have hn : Laced (3 * m) _ :=
    (netRateLaw ℓ).laced (serving x) (serving y) (by positivity) (by positivity)
      (laced y le_rfl) (laced h.right.braEasy.toMild le_rfl)
      (laced x (show 2 * m ≤ 3 * m by linarith)) (fun ψ φ => by
        obtain ⟨a, la, ua, -, wa⟩ := gauged x ψ
        obtain ⟨b, lb, ub, -, wb⟩ := gauged y φ
        exact (wa.div wb).price.mono (by linarith))
  rw [table_eq_net, table_eq_net]
  change integralZ circleZ (densities ℓ (slideFold s F)) = integralZ circleZ (densities ℓ F)
  rw [funext (slide_densities F s)]
  exact circleZ_translate s
    ((v.periodic.pair hn.periodic).post (fun p => kip2 p.1 p.2))
    (liftsOn_kip2 (v.lifts.restrict _) (hn.lifts.restrict _)
      (fun ψ _ _ hw _ => (v.band ψ).support _ hw))

/-- Scale the amplitudes on a wing. -/
def tintWing (x : Wing) (c d : KC) : Wing :=
  { x with u := c • x.u, v := d • x.v }

private theorem std_scale (b : Bowl) (f : Pattern KC) (c : KC) :
    b.std (c • f) = c • b.std f := by
  funext ψ y
  simp only [Bowl.std, qDil, Pi.smul_apply, smul_comm _ c]

theorem front_scale_table (F : Fold) (c d : KC) :
    let G := { F with a := tintWing F.a c d }
    G.table .flat ℓ - G.table .through ℓ =
      (c * conj d) * (F.table .flat ℓ - F.table .through ℓ) := by
  dsimp only [tintWing]
  rw [table_eq_net, table_eq_net]
  dsimp only
  rw [std_scale, std_scale, (netEntryLaw ℓ).smul_u, (netEntryLaw ℓ).smul_z, mul_assoc]
  rfl

end

/-!
## Sliding packets

Sliding is a spatial rotation up to a phase. Apply also to matched
actions. No sharp tube assumptions are needed.
-/

section

variable [Zoom]

section

/-- Active rotation through `-s`. -/
def back (F : KS3) (s : K) : KS3 := (F * KS3.az s * F⁻¹)⁻¹

/-- Phase picked up on the profile. -/
def chime (ℓ s : K) (g : K → K) := KC.phase (s * (integralZ circleZ g / ℓ ^ 2))

private def expose (ℓ : K) (x : Leaf) : Film :=
  x.L.exposeFilm ℓ x.g (fun ψ y => Pi.single x.hel (x.U ψ y))

variable {r m : ℝ} {ℓ : K} {x : Leaf}

private theorem expose_periodic (h : x.Mild r m ℓ) (t v : K) :
    PeriodicAngle (fun φ => expose ℓ x (t, φ, v)) := by
  intro φ k hk
  dsimp only [expose, Line.exposeFilm, Line.shear]
  rw [add_sub_right_comm, h.web.periodic _ hk, h.periodic_stamp _ hk]
  rfl

private theorem expose_poles (h : x.Mild r m ℓ) (p : Pitch r m ℓ)
    (t φ v : K) (hv : ¬ |v| < 1) :
    expose ℓ x (t, φ, v) = 0 := by
  have u (ψ) : x.U ψ (x.L.transverse ℓ (t, φ, v)) = 0 := by
    by_contra hn
    have w : Price (-m) (v / ℓ) := h.web.support _ _ hn 1
    have k : High 0 v := by
      rw [← mul_div_cancel₀ v p.pos.ne']
      exact (p.price.price.mul w).high (by linarith [p.nonneg, p.small])
    exact hv (by simpa using k.abs_lt ExactPrice.one.low)
  simp only [expose, Line.exposeFilm, u, Pi.single_zero, smul_zero]

private theorem expose_slide [RibbonTheory] (h : x.Mild r m ℓ) (s t φ v : K) :
    expose ℓ x (t, φ + s, v) = chime ℓ s x.g • expose ℓ (slide s x) (t, φ, v) := by
  dsimp only [expose, Line.exposeFilm, Line.shear]
  rw [add_sub_right_comm, h.carrier.ribbon.stamp_translate, mul_smul, smul_comm]
  rfl

variable [Pack.PolarTheory]

private theorem back_polar (F : KS3) (s E φ v θ : K) :
    spin (back F s)⁻¹ (KSpin.phase θ (polarPt F (E, φ, v))) =
      KSpin.phase θ (polarPt F (E, φ + s, v)) := by
  dsimp only [polarPt]
  rw [spin_phase, (kOrth_spin _).linear.map_smul, back, inv_inv, spin_mul, spin_mul,
    spin_inv_spin, spin_az_lonSp]

private theorem deck_phase (θ : K) {k l : K} (hk : IntK k) (hl : IntK l) (j : Fin 2) :
    KC.phase (winding j * (θ - K.pi * k + 2 * K.pi * l)) = KC.phase (winding j * θ) := by
  have h : IntK (winding j / 2) := by
    fin_cases j <;> norm_num
    · exact (IntK.natCast 2).neg
    · exact IntK.natCast 2
  convert PeriodicAngle.phase (winding j * θ) (h.mul ((hl.add hl).sub hk)) using 2
  ring

private theorem back_unpolar (F : KS3) (s : K) (g : Film)
    (hp : ∀ t v, PeriodicAngle (fun φ => g (t, φ, v)))
    (hz : ∀ t φ v, ¬ |v| < 1 → g (t, φ, v) = 0) :
    rspin (back F s) (unpolar F g) =
      unpolar F (fun p => g (p.1, p.2.1 + s, p.2.2)) := by
  funext z
  rw [rspin, unpolar, unpolar]
  have j := (kOrth_spin (back F s)⁻¹).linear
  by_cases h : z = 0
  · rw [h, j.map_zero, ite_eq_left rfl, ite_eq_left rfl]
  have h' : spin (back F s)⁻¹ z ≠ 0 := fun e => h (by
    rw [← spin_spin_inv (back F s) z, e, (kOrth_spin _).linear.map_zero])
  rw [ite_eq_right h', ite_eq_right h]
  have q := polarWitness_spec F h
  have r := polarWitness_spec F h'
  generalize polarWitness F z = p at q ⊢
  generalize polarWitness F _ = p' at r ⊢
  obtain ⟨⟨E, φ, v⟩, θ⟩ := p
  obtain ⟨⟨E', φ', v'⟩, θ'⟩ := p'
  dsimp only at q r ⊢
  rw [q.2.2, back_polar] at r
  by_cases pole : |v| < 1
  · obtain ⟨rfl, rfl, k, l, hk, hl, rfl, rfl⟩ := polar_unique q.1 pole r.2.2
    simp only [hp _ _ _ hk, deck_phase _ hk hl]
  · have pole' : ¬ |v'| < 1 := fun a => pole (by rwa [(polar_unique r.1 a r.2.2.symm).2.1])
    funext
    rw [hz _ _ _ pole', hz _ _ _ pole]
    simp

private theorem back_unrad (F : KS3) (s : K) (g : Film)
    (hp : ∀ t v, PeriodicAngle (fun φ => g (t, φ, v)))
    (hz : ∀ t φ v, ¬ |v| < 1 → g (t, φ, v) = 0) :
    rspin (back F s) (unradiation F g) =
      unradiation F (fun p => g (p.1, p.2.1 + s, p.2.2)) := by
  unfold unradiation
  rw [back_unpolar]
  · intro E v φ k hk
    simp only [hp _ _ _ hk]
  · intro E φ v pole
    simp [hz _ _ _ pole]

variable [RibbonTheory]

private theorem chime_unit (ℓ s : K) (g : K → K) :
    conj (chime ℓ s g) * chime ℓ s g = 1 := by
  rw [chime, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero]

theorem packet_slide (p : Pitch r m ℓ) (h : x.Mild r m ℓ) (s : K) :
    (slide s x).packet ℓ =
      conj (chime ℓ s x.g) • rspin (back x.L.frm s) (x.packet ℓ) := by
  have f : (fun q : Polar => expose ℓ x (q.1, q.2.1 + s, q.2.2)) =
      chime ℓ s x.g • expose ℓ (slide s x) :=
    funext (fun ⟨_, _, _⟩ => expose_slide h s ..)
  change unradiation x.L.frm (expose ℓ (slide s x)) =
    _ • rspin _ (unradiation x.L.frm (expose ℓ x))
  rw [back_unrad _ _ _ (expose_periodic h) (expose_poles h p),
    f, unradiation_smul, smul_smul, chime_unit, one_smul]

end

/-! ### Exact net interaction -/

/-- Net matrix element; compare `bill` for the net leading one. -/
def payment (ℓ : K) (F : Fold) : KC :=
  F.cut .flat ℓ - F.cut .through ℓ

theorem payment_eq (ℓ : K) (F : Fold) :
    payment ℓ F = dart True (F.a.ket.packet ℓ) (F.b.ket.packet ℓ)
      (F.a.bra.packet ℓ) (F.b.bra.packet ℓ) := by
  rw [dart, ite_eq_left trivial]
  rfl

theorem front_scale_payment (ℓ : K) (F : Fold) (c d : KC) :
    payment ℓ { F with a := tintWing F.a c d } =
      (c * conj d) * payment ℓ F := by
  rw [payment_eq, payment_eq, ← dart_smul]
  simp only [tintWing, Wing.ket, Wing.bra, Leaf.packet, Line.packOne_smul]

variable [Through] [ThroughTheory] [MomentTheory] [TubeTheory]
  [Pack.PolarTheory] [RibbonTheory] [AFTheory] [ThroughBoxTheory]

private theorem nice_spin (q : KS3) {x : Rad} (h : RadNice x) : RadNice (rspin q x) := by
  obtain ⟨p, h⟩ := h
  exact ⟨_, (rspin_laws q).rad (le_max_left ..) (h.mono (le_max_right ..))⟩

variable {r m : ℝ} {ℓ : K} {F : Fold}

/-- Rolling both wings preserves the exact net interaction: phases cancel
within each pair, remaining common rotation by covariance. -/
theorem slide_payment (p : Pitch r m ℓ)
    (hn : ∀ x : Leaf, x.Mild r m ℓ → RadNice (x.packet ℓ))
    (h : F.Easy r m ℓ) (s : K) :
    payment ℓ (slideFold s F) = payment ℓ F := by
  have x := h.left.ketEasy.toMild
  have w := h.left.braEasy.toMild
  have y := h.right.ketEasy.toMild
  have z := h.right.braEasy.toMild
  rw [payment_eq, payment_eq]
  change dart True ((slide s F.a.ket).packet ℓ) ((slide s F.b.ket).packet ℓ)
    ((slide s F.a.bra).packet ℓ) ((slide s F.b.bra).packet ℓ) = _
  rw [packet_slide p x, packet_slide p y, packet_slide p w, packet_slide p z, dart_smul,
    dart_partner_smul True (nice_spin _ (hn _ x)) (nice_spin _ (hn _ y))
      (nice_spin _ (hn _ w)) (nice_spin _ (hn _ z))]
  simp only [Wing.ket, Wing.bra, starRingEnd_self_apply, chime_unit, one_mul]
  rw [h.geometry.frame]
  exact dart_rotate True (hn _ x) (hn _ y) (hn _ w) (hn _ z) _

end

/-!
## Moving two ket slots

Preparations for sharp motion estimates in paired interactions.
We need arcs not only for lanes and their rolls, but also auxiliary
motions near easy data. Frequency perturbations small enough through
the disc preserve pose, admissibility and glide speed.
-/

section

variable [Zoom]

abbrev Easy (b : Belt) (x : Leaf) := x.Easy b.r b.m b.ℓ

structure Amp (b : Belt) (u : Pattern KC) : Prop where
  web : b.Web u
  price : Price (-b.m) u

structure Ride (b : Belt) (x : K → Leaf) : Prop where
  easy {t} : t ∈ delta → Easy b (x t)
  glide : Glides (floss b.m) x

def veer (x : Leaf) (f : K → K) := { x with g := x.g + f }
def hue (x : Leaf) (u : Pattern KC) := { x with U := u }

variable {b : Belt} {x y : Leaf} {u : Pattern KC}

theorem easy_amp (hx : Easy b x) : Amp b x.U := ⟨hx.web, hx.amp⟩

theorem easy_hue (hx : Easy b x) (hu : Amp b u) : Easy b (hue x u) :=
  ⟨⟨hx.carrier, hu.web⟩, hu.price⟩

theorem Ride.arc_U {x} (hx : Ride b x) : Arc (fun t => (x t).U) :=
  LeafPath.u hx.glide.arc

theorem Ride.paint {x} (hx : Ride b x) {u : K → Pattern KC}
    (hu : ∀ t ∈ delta, Amp b (u t)) (ha : Arc u) :
    Ride b (fun t => hue (x t) (u t)) := by
  have h : LeafPath x := hx.glide.arc
  exact ⟨fun ht => easy_hue (hx.easy ht) (hu _ ht),
    {hx.glide with arc := ⟨h.line, h.hel, h.g, ha⟩}⟩

section
variable [ArcTheory]

theorem ride_const (hx : Easy b x) : Ride b (fun _ => x) where
  easy _ := hx
  glide := {
    arc := .const x
    frame := fun _ _ => by rw [sub_self]; exact .zero
    time := fun _ _ => by rw [sub_self]; exact .zero
    rad := fun _ _ => by rw [sub_self]; exact .zero
    slope := fun _ _ => by rw [sub_self]; exact .zero
    lip := fun _ _ ψ => by
      rw [sub_self, show difZ (0 : K → K) ψ 1 = 0 from difZ_const ..]; exact .zero
  }

/-! ### Small windings -/

structure Gust (b : Belt) (f : K → K) : Prop where
  ribbon : Ribbon (b.r + b.m) f
  mean : integralZ circleZ f = 0
  price : Price 1.5 f

theorem gust_of_allows {f} (hf : Fold.Allows b.r b.m f) {s : K} (hs : Price 2 s) :
    Gust b (s • f) where
  ribbon := (Ribbon.const s).smul hf.ribbon
  mean := (integralZ_smul _ s f).trans (by rw [hf.mean_zero, smul_zero])
  price := (hs.smul hf.bound).mono (by rlinear [b.ledger])

variable [RibbonTheory]

private theorem gust_easy (hx : Easy b x) {f} (hf : Gust b f) : Easy b (veer x f) := by
  have h := hx.carrier
  refine ⟨⟨⟨h.valid, h.ribbon.add hf.ribbon, ?_, ?_, ?_⟩, hx.web⟩, hx.amp⟩
  · change IntK (integralZ circleZ (fun ψ => x.g ψ + f ψ) / b.ℓ ^ 2)
    rw [integralZ_add, hf.mean, add_zero]
    exact h.wind
  · intro ψ
    change Price _ (difZ (fun θ => x.g θ + f θ) ψ 1)
    rw [(h.ribbon.holAt ψ).difZ_add (hf.ribbon.holAt ψ)]
    exact (h.lip ψ).add (((hf.ribbon.price_deriv hf.price).apply ψ).mono (by rlinear [b.ledger]))
  · intro ψ
    change Freq _ ((x.g ψ + f ψ) / x.L.β)
    rw [add_div]
    have a := h.freq ψ
    have e := ((hf.price.apply ψ).div h.valid.radius.low).high
      (by rlinear [b.ledger] : b.m < _)
    refine ⟨?_, a.price.add (e.price.mono (by rlinear [b.ledger])), a.low.add e⟩
    by_contra! k
    refine a.low.of_abs_le ?_ e
    rw [abs_of_pos a.pos]
    exact le_trans (le_neg_iff_add_nonpos_right.mpr k) (neg_le_abs _)

theorem Ride.wind {x} (hx : Ride b x) {f : K → K → K} (hf : ∀ t ∈ delta, Gust b (f t))
    (ha : Arc f) :
    Ride b (fun t => veer (x t) (f t)) := by
  have h : LeafPath x := hx.glide.arc
  have eq (t) : (veer (x t) (f t)).g - (veer (x 0) (f 0)).g =
      ((x t).g - (x 0).g) + (f t - f 0) := add_sub_add_comm ..
  have p (t) (ht : t ∈ delta) := (hf t ht).price.sub (hf 0 zero_mem_delta).price
  refine ⟨fun ht => gust_easy (hx.easy ht) (hf _ ht),
    {hx.glide with
      arc := ⟨h.line, h.hel, fun ψ => (h.g.apply ψ).add (ha.apply ψ), h.u⟩
      slope := ?_
      lip := ?_}⟩
  · intro t ht
    rw [eq]
    exact (hx.glide.slope t ht).add ((p t ht).mono (by rlinear [b.ledger]))
  · intro t ht ψ
    rw [eq]
    have r := (hx.easy ht).carrier.ribbon.sub (hx.easy zero_mem_delta).carrier.ribbon
    have s := (hf t ht).ribbon.sub (hf 0 zero_mem_delta).ribbon
    change Price _ (difZ (fun θ => ((x t).g θ - (x 0).g θ) + (f t θ - f 0 θ)) ψ 1)
    rw [(r.holAt ψ).difZ_add (s.holAt ψ)]
    exact (hx.glide.lip t ht ψ).add
      (((s.price_deriv (p t ht)).apply ψ).mono (by rlinear [b.ledger]))

end

/-! ### Paired movement -/

structure Duo (b : Belt) (x y : Leaf) : Prop where
  fst : Easy b x
  snd : Easy b y
  geom : x.L.With y.L

/-- A path of easy pairs suitable for paired action estimates.
In the moving pose regime we require a round partner, which will
stay round when we perturb the first frequency or amplitude. -/
structure Route (b : Belt) (x y : K → Leaf) : Prop where
  fst : Ride b x
  snd : Ride b y
  geom {t} : t ∈ delta → (x t).L.With (y t).L
  steer :
    (∀ t ∈ delta, (x t).L = (x 0).L ∧ (y t).L = (y 0).L) ∨
    (∀ t ∈ delta, ∀ ψ, (y t).g ψ = (y t).g 0 ∧ (y t).U ψ = (y t).U 0)

theorem Route.duo {x y} (h : Route b x y) {t} (ht : t ∈ delta) : Duo b (x t) (y t) :=
  ⟨h.fst.easy ht, h.snd.easy ht, h.geom ht⟩

variable [ArcTheory] [RibbonTheory]

theorem Route.wind {x y} (h : Route b x y) {f} (hf : Gust b f) :
    Route b (fun t => veer (x t) f) y :=
  ⟨h.fst.wind (fun _ _ => hf) (.const _), h.snd, h.geom, h.steer⟩

theorem Duo.route (h : Duo b x y) : Route b (fun _ => x) (fun _ => y) :=
  ⟨ride_const h.fst, ride_const h.snd, fun _ => h.geom, .inl fun _ _ => ⟨rfl, rfl⟩⟩

theorem Duo.launch (h : Duo b x y) {f g : K → K → K}
    (hf : ∀ t ∈ delta, Gust b (f t)) (hg : ∀ t ∈ delta, Gust b (g t))
    (af : Arc f) (ag : Arc g) :
    Route b (fun t => veer x (f t)) (fun t => veer y (g t)) :=
  ⟨(ride_const h.fst).wind hf af, (ride_const h.snd).wind hg ag,
    fun _ => h.geom, .inl fun _ _ => ⟨rfl, rfl⟩⟩

theorem Duo.small (h : Duo b x y) {f : Fold.Freqs} (hf : Fold.Allowed b.r b.m f) :
    Route b (fun t => veer x ((mon 2 * t) • f.1)) (fun t => veer y ((mon 2 * t) • f.2)) := by
  have p (t) (ht : t ∈ delta) : Price 2 (mon 2 * t) :=
    ((Price.mon _).mul ht.price).mono (by rw [add_zero])
  have a := (Arc.const (mon 2)).mul Arc.id
  exact h.launch (fun t ht => gust_of_allows hf.1 (p t ht))
    (fun t ht => gust_of_allows hf.2 (p t ht))
    (fun ψ => a.smul (.const (f.1 ψ))) (fun ψ => a.smul (.const (f.2 ψ)))

end

/-!
## Quantitative kit for paired interactions

After localizing in longitude, we seek sharp estimates (for a
paired term or a frequency derivative of one) including a
Lipschitz estimate in the leaf data. We isolate a criterion
using:

* size;
* arc on allowed motions;
* size of a frequency derivative.

In comparing two interactions at nearby data, arc suffices to
get the gain for amplitude perturbations; to also handle frequencies
we use their derivative estimate. Here is the abstract argument.
-/

section

variable [Zoom]

abbrev Test := Leaf → Leaf → KC

/-- Analyticity on a route. -/
def Sails (b : Belt) (J : Test) : Prop :=
  ∀ ⦃x y⦄, Route b x y → Arc (fun t => J (x t) (y t))

/-- Vary only frequencies on a pair. -/
def probe (J : Test) (x y : Leaf) (f : Fold.Freqs) (t : K) :=
  J (veer x (t • f.1)) (veer y (t • f.2))

structure Kit (b : Belt) (q : ℝ) (J : Test) : Prop where
  sails : Sails b J
  price {x y} : Duo b x y → Price q (J x y)
  rate {x y f} : Duo b x y → Fold.Allowed b.r b.m f → Price q (difZ (probe J x y f) 0 1)

variable {b : Belt} {J I : Test} {x y : Leaf} {d q : ℝ}

theorem Sails.sub (h : Sails b J) (g : Sails b I) : Sails b (J - I) :=
  fun _ _ r => (h r).sub (g r)

variable [RibbonTheory] [ArcTheory]

/-- We'll also use this for a beat. -/
theorem Sails.hasDif (h : Sails b J) (hx : Duo b x y) {f : Fold.Freqs}
    (hf : Fold.Allowed b.r b.m f) :
    HasDifZ (probe J x y f) 0 1 (difZ (probe J x y f) 0 1) := by
  have a : Arc (fun t => probe J x y f (0 + t • mon 2)) :=
    (h (hx.small hf)).congr (fun t _ => by rw [zero_add, smul_eq_mul, mul_comm t]; rfl)
  have k := (hasDifZ_of_arc a).dir_smul (mon 2)⁻¹
  rw [smul_eq_mul, inv_mul_cancel₀ (mon_pos _).ne'] at k
  rw [k.difZ]
  exact k

theorem Kit.sub (h : Kit b q J) (g : Kit b q I) : Kit b q (J - I) where
  sails := h.sails.sub g.sails
  price hx := (h.price hx).sub (g.price hx)
  rate {x y f} hx hf := by
    have k : HasDifZ (probe (J - I) x y f) 0 1 _ :=
      (h.sails.hasDif hx hf).sub (g.sails.hasDif hx hf)
    rw [k.difZ]
    exact (h.rate hx hf).sub (g.rate hx hf)

/-! ### Frequency variation on an amplified arc -/

theorem veer_zero (x : Leaf) : veer x 0 = x := by rw [veer, add_zero]

theorem probe_zero (J : Test) (x y : Leaf) (f) : probe J x y f 0 = J x y := by
  rw [probe, zero_smul, zero_smul, veer_zero, veer_zero]

private theorem veer_comp (x : Leaf) (f g) :
    veer (veer x f) g = veer x (f + g) := by
  simp only [veer, add_assoc]

private theorem Kit.probe_price (h : Kit b q J) (t : K)
    {f g} (hf : Fold.Allowed b.r b.m f) {c : K} (pc : Price d c) (e : g = c • f)
    (hx : Duo b (veer x (t • g.1)) (veer y (t • g.2))) :
    Price (d + q) (difZ (probe J x y g) t 1) := by
  let X := veer x (t • g.1)
  let Y := veer y (t • g.2)
  have k : HasDifZ (probe J x y g) t 1 (c • difZ (probe J X Y f) 0 1) := by
    intro p
    obtain ⟨r, hr⟩ := (h.sails.hasDif hx hf).dir_smul c p
    refine ⟨r, fun u pu nu => ?_⟩
    have eq : probe J X Y f (0 + u • c • 1) = probe J x y g (t + u • 1) := by
      simp only [probe, X, Y, veer_comp, zero_add, smul_eq_mul, mul_one, add_smul, e,
        Prod.smul_fst, Prod.smul_snd, mul_smul]
    rw [← eq, show probe J x y g t = probe J X Y f 0 from (probe_zero ..).symm]
    exact hr u pu nu
  rw [k.difZ]
  exact pc.smul (h.rate hx hf)

private structure Nudge (b : Belt) (d : ℝ) (f : K → K) : Prop where
  ribbon : Ribbon (b.r + b.m) f
  mean : integralZ circleZ f = 0
  small : Price 1.8 f
  price : Price (d - b.m) f

private theorem Nudge.normalize {f} (h : Nudge b d f) :
    Fold.Allows b.r b.m (mon (-d) • f) where
  ribbon := (Ribbon.const (mon (-d))).smul h.ribbon
  mean_zero := (integralZ_smul _ _ _).trans (by rw [h.mean, smul_zero])
  bound := ((Price.mon _).smul h.price).mono (by rlinear)

private theorem Nudge.gust {f} (h : Nudge b d f) {t} (ht : t ∈ delta) :
    Gust b (t • mon (-0.3) • f) := by
  rw [smul_smul]
  exact {
    ribbon := (Ribbon.const (t * mon (-0.3))).smul h.ribbon
    mean := (integralZ_smul _ _ _).trans (by rw [h.mean, smul_zero])
    price := ((ht.price.mul (Price.mon _)).smul h.small).mono (by rlinear)
  }

/-- Normalize the change to an allowed direction. Even if we cannot
follow the resulting full arc, amplification by 0.3 orders is safe.
On this arc we have the derivative estimate. -/
private theorem Kit.nudge (h : Kit b q J) (hx : Duo b x y) {f g}
    (hf : Nudge b d f) (hg : Nudge b d g) :
    Price (q + d) (J (veer x f) (veer y g) - J x y) := by
  let F : Fold.Freqs := mon (-0.3) • (f, g)
  have a (k : K → K) : Arc (fun t => t • k) := fun ψ => .smul .id (.const _)
  have route := hx.launch (fun _ => hf.gust) (fun _ => hg.gust) (a F.1) (a F.2)
  have arc : Arc (probe J x y F) := h.sails route
  have p (t) (ht : t ∈ delta) : Price ((d - 0.3) + q) (difZ (probe J x y F) t 1) := by
    have e : F = mon (d - 0.3) • mon (-d) • (f, g) := by
      rw [smul_smul, ← mon_add, show d - 0.3 + -d = -0.3 by ring]
    exact h.probe_price t ⟨hf.normalize, hg.normalize⟩ (.mon _) e (route.duo ht)
  have k := arc.price_sub_of_difZ p ((Price.mon 0.3).high (by rlinear)) (.mon _)
  rw [probe_zero, probe] at k
  have eq (f : K → K) : mon 0.3 • mon (-0.3) • f = f := by
    rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul]
  rw [show mon 0.3 • F.1 = f from eq _, show mon 0.3 • F.2 = g from eq _] at k
  exact k.mono (by rlinear)

/-! ### Comparison -/

/-- Agreement for gaining d orders. The absolute frequency
closeness condition permits staying in class during a modest
amplification in the frequency direction. -/
structure Close (b : Belt) (d : ℝ) (x' x : Leaf) : Prop where
  line : x'.L = x.L
  hel : x'.hel = x.hel
  amp : Price (d - b.m) (x'.U - x.U)
  mean : integralZ circleZ (x'.g - x.g) = 0
  freq : Price (d - b.m) (x'.g - x.g)
  small : Price 1.8 (x'.g - x.g)

private theorem amp_path {x'} (hx : Easy b x) (hx' : Easy b x') (hc : Close b d x' x) :
    ∃ u : K → Pattern KC, Ride b (fun t => hue x (u t)) ∧
      u 0 = x.U ∧ u (mon d) = x'.U := by
  refine ⟨fun t => x.U + (t * mon (-d)) • (x'.U - x.U),
    (ride_const hx).paint ?_ ?_, ?_, ?_⟩
  · intro t ht
    exact {
      web := hx.web.add ((Ribbon.const (t * mon (-d))).smul_web (hx'.web.sub hx.web))
      price := hx.amp.add (((ht.price.mul (.mon _)).smul hc.amp).mono (by rlinear))
    }
  · exact fun ψ y => (Arc.const (x.U ψ y)).add
      ((Arc.id.mul (.const (mon (-d)))).smul (.const ((x'.U - x.U) ψ y)))
  · dsimp only
    rw [zero_mul, zero_smul, add_zero]
  · dsimp only
    rw [← mon_add, add_neg_cancel, mon_zero, one_smul, add_sub_cancel]

private theorem Close.restore {x'} {u} (hc : Close b d x' x) (hu : u = x'.U) :
    veer (hue x u) (x'.g - x.g) = x' := by
  simp only [veer, hue, add_sub_cancel, hu, ← hc.line, ← hc.hel]

/-- Comparison at two nearby inputs. -/
theorem Kit.compare (h : Kit b q J) (hd : 0 < d) {x' y'}
    (h' : Duo b x' y') (hxy : Duo b x y)
    (cx : Close b d x' x) (cy : Close b d y' y) :
    Price (q + d) (J x' y' - J x y) := by
  obtain ⟨u, hu, u0, u1⟩ := amp_path hxy.fst h'.fst cx
  obtain ⟨v, hv, v0, v1⟩ := amp_path hxy.snd h'.snd cy
  have r : Route b _ _ := ⟨hu, hv, fun _ => hxy.geom, .inl fun _ _ => ⟨rfl, rfl⟩⟩
  have hm : mon d ∈ delta := (Price.mon _).high hd
  have p := (h.sails r).price_sub (fun _ ht => h.price (r.duo ht)) hm zero_mem_delta
    (show Price d (mon d - 0) by rw [sub_zero]; exact .mon d)
  rw [u0, v0] at p
  have p' := h.nudge (r.duo hm) (f := x'.g - x.g) (g := y'.g - y.g)
    ⟨h'.fst.carrier.ribbon.sub hxy.fst.carrier.ribbon, cx.mean, cx.small, cx.freq⟩
    ⟨h'.snd.carrier.ribbon.sub hxy.snd.carrier.ribbon, cy.mean, cy.small, cy.freq⟩
  rw [cx.restore u1, cy.restore v1] at p'
  have k := p'.add p
  rw [sub_add_sub_cancel] at k
  exact k

end

/-!
## Paired terms for physical probes

Bet on a matrix element with specified bra envelope in the target
pair against a partner dyad. The quantity can be the actual ordered
net or its leading model; the difference has the gain we need.

Two kinds of localized tests:

* use a bra envelope depending (at most) on the first ket amplitude;
* vary the first frequency with a localized mean-zero test.

We get kits with sharp gains for both. In particular moving the
configuration applies to both flat and through errors; for rolling,
we'll only need invariance of the net.
-/

section

variable [Zoom]

def bet (x y : Leaf) (v : Pattern KC) : Fold :=
  ⟨⟨x.L, x.g, x.hel, x.hel, x.U, v⟩,
   ⟨y.L, y.g, y.hel, y.hel, y.U, y.U⟩⟩

def strand (ℓ : K) (k : Fabric) (z : Fold) :=
  z.cut k ℓ - z.table k ℓ

/-- Error of the bill. -/
def miss (ℓ : K) (z : Fold) :=
  strand ℓ .flat z - strand ℓ .through z

theorem miss_eq (ℓ : K) (z : Fold) :
    miss ℓ z = payment ℓ z - bill ℓ z :=
  sub_sub_sub_comm ..

variable {b : Belt} {x y : Leaf}

theorem Duo.bet_easy (h : Duo b x y) {v} (hv : Amp b v) : (bet x y v).Easy b.r b.m b.ℓ :=
  ⟨h.geom, ⟨h.fst, easy_hue h.fst hv⟩, h.snd, h.snd⟩

theorem Route.motion {x y} (h : Route b x y) {v} (hv : ∀ t ∈ delta, Amp b (v t))
    (ha : Arc v) :
    Fold.Motion (fun t => bet (x t) (y t) (v t)) (floss b.m) := by
  refine ⟨h.fst.glide, (h.fst.paint hv ha).glide, h.snd.glide, h.snd.glide, .inr ?_⟩
  rcases h.steer with h|h
  · left
    intro t ht
    simp only [bet, (h t ht).1, (h t ht).2, and_self]
  · exact .inr (.inr fun t ht ψ =>
      let e := h t ht ψ; ⟨e.1, e.2, e.2⟩)

private structure Thread (b : Belt) (p : ℝ) (f : Fold → KC) : Prop where
  rates {z : Fold} : z.Easy b.r b.m b.ℓ → z.Match → z.Rates b.r b.m p f
  arc {z : K → Fold} : (∀ t ∈ delta, (z t).Easy b.r b.m b.ℓ) →
    Fold.Motion z (floss b.m) → Arc (fun t => f (z t))

section
variable [WeaveTheory]

theorem Belt.woven (b : Belt) (k) : Woven b.r b.m b.ℓ k := WeaveTheory.woven b.margin k

private theorem table_thread (b : Belt) (k) :
    Thread b 0 (fun z => z.table k b.ℓ) where
  rates e m := ((b.woven k).prices e m).1
  arc e h := ((b.woven k).arc e h).2

private theorem miss_thread (b : Belt) (k) : Thread b b.r (strand b.ℓ k) where
  rates e m := ((b.woven k).prices e m).2
  arc e h :=
    let a := (b.woven k).arc e h; a.1.sub a.2

/-- Moving bra amplitude, actual payment. -/
theorem Route.pay_arc {x y} (h : Route b x y) {v} (hv : ∀ t ∈ delta, Amp b (v t))
    (ha : Arc v) :
    Arc (fun t => payment b.ℓ (bet (x t) (y t) (v t))) :=
  let p k := ((b.woven k).arc (fun t ht => (h.duo ht).bet_easy (hv t ht)) (h.motion hv ha)).1
  (p .flat).sub (p .through)

end

/-! ### Mask test -/

def pick (f : Fold → KC) (V : Pattern KC → Pattern KC) : Test :=
  fun x y => f (bet x y (V x.U))

structure Mask (b : Belt) (V : Pattern KC → Pattern KC) : Prop where
  amp {u} : Amp b u → Amp b (V u)
  pinch {u} : Amp b u → Pinched b.r b.m (V u)
  arc {u} : Arc u → Arc (fun t => V (u t))

variable {V : Pattern KC → Pattern KC} {f : Fold → KC} {p : ℝ}

private theorem Thread.kit (hf : Thread b p f) (hv : Mask b V) :
    Kit b (p + b.r - floss b.m) (pick f V) where
  sails := by
    intro x y h
    have a (t) (ht : t ∈ delta) := hv.amp (easy_amp (h.fst.easy ht))
    exact hf.arc (fun t ht => (h.duo ht).bet_easy (a t ht)) (h.motion a (hv.arc h.fst.arc_U))
  price h :=
    have u := easy_amp h.fst
    (hf.rates (h.bet_easy (hv.amp u)) ⟨rfl, rfl⟩).value.2 (.inl (.inr (hv.pinch u)))
  rate h g :=
    have u := easy_amp h.fst
    ((hf.rates (h.bet_easy (hv.amp u)) ⟨rfl, rfl⟩).first g).2 (.inl (.inl (.inr (hv.pinch u))))

abbrev Belt.gold (b : Belt) := b.r - floss b.m
abbrev Belt.gain (b : Belt) := b.r + b.r - floss b.m

variable [ArcTheory] [RibbonTheory]

theorem Mask.lead [WeaveTheory] (hv : Mask b V) : Kit b b.gold (pick (bill b.ℓ) V) := by
  have k := ((table_thread b .flat).kit hv).sub ((table_thread b .through).kit hv)
  rw [zero_add] at k
  exact k

theorem Mask.error [WeaveTheory] (hv : Mask b V) :
    Kit b b.gain (pick (miss b.ℓ) V) :=
  ((miss_thread b .flat).kit hv).sub ((miss_thread b .through).kit hv)

/-! ### Beat test -/

structure Knock (b : Belt) (h : K → K) : Prop extends Fold.Allows b.r b.m h where
  pinch : Pinched b.r b.m h

variable {h : K → K}

theorem Knock.allowed (hh : Knock b h) : Fold.Allowed b.r b.m (h, 0) :=
  ⟨hh.toAllows, .zero, .zero, integralZ_zero _⟩

theorem Knock.pinching (hh : Knock b h) : Fold.pinching b.r b.m (h, 0) :=
  ⟨hh.pinch, 0, fun _ => .inr .zero⟩

def strike (f : Fold → KC) (h : K → K) : Test :=
  pick (Fold.beat f (h, 0)) id

private theorem Thread.dyad (hf : Thread b p f) :
    Sails b (pick f id) := by
  intro x y r
  have a (t) (ht : t ∈ delta) := easy_amp (r.fst.easy ht)
  exact hf.arc (fun t ht => (r.duo ht).bet_easy (a t ht)) (r.motion a r.fst.arc_U)

private theorem Thread.dif (hf : Thread b p f) (hh : Knock b h) (hx : Duo b x y) :
    HasDifZ (fun c : K => f (bet (veer x (c • h)) y x.U)) 0 1 (strike f h x y) := by
  have a : HasDifZ (probe (pick f id) x y (h, 0)) 0 1 (strike f h x y) :=
    hf.dyad.hasDif hx hh.allowed
  unfold probe at a
  simp only [smul_zero, veer_zero] at a
  exact a

private theorem Thread.beat (hf : Thread b p f) (hh : Knock b h) :
    Kit b (p + b.r - floss b.m) (strike f h) where
  sails := by
    intro x y r
    refine arc_of_hasDifZ (fun t ht => hf.dif hh (r.duo ht)) ?_
    refine mem_nhdsZ.mpr ⟨2, fun s hs => ?_⟩
    have hs : Price 2 (0 + s • (1 : K)) := by
      simpa using (show High 2 (s - 0) from hs).price
    exact hf.dyad (r.wind (gust_of_allows hh.toAllows hs))
  price hx :=
    (((hf.rates (hx.bet_easy (easy_amp hx.fst)) ⟨rfl, rfl⟩).first hh.allowed)).2 (.inr hh.pinching)
  rate hx hg :=
    ((hf.rates (hx.bet_easy (easy_amp hx.fst)) ⟨rfl, rfl⟩).mixed hh.allowed hg).2
      (.inr (.inl hh.pinching))

/-- Net beat error, at interaction level. -/
def blow (ℓ : K) (h : K → K) :=
  strike (strand ℓ .flat) h - strike (strand ℓ .through) h

variable [WeaveTheory]

theorem Knock.kit (hh : Knock b h) : Kit b b.gain (blow b.ℓ h) :=
  ((miss_thread b .flat).beat hh).sub ((miss_thread b .through).beat hh)

theorem Knock.dif (hh : Knock b h) (hx : Duo b x y) :
    HasDifZ (fun c : K => miss b.ℓ (bet (veer x (c • h)) y x.U)) 0 1 (blow b.ℓ h x y) :=
  ((miss_thread b .flat).dif hh hx).sub ((miss_thread b .through).dif hh hx)

end

/-!
## Moving the test

Use rotation and comparison to get the gain for moving
a test in longitude. For the beat, we work directly with the
derivative characterizing the error.
-/

section

variable [Zoom]

/-- Access to niceness across a pitch. -/
def Polish (b : Belt) := ∀ x : Leaf, x.Mild b.r b.m b.ℓ → RadNice (x.packet b.ℓ)

/-- The pair is also strolling at the relevant price. -/
structure Skates (b : Belt) (x y : Leaf) : Prop extends Duo b x y where
  strollF : Stroll (-b.m) x.U
  strollS : Stroll (-b.m) y.U

variable [ArcTheory] [RibbonTheory] [IntegrationTheory]
variable {b : Belt} {x y : Leaf} {d q : ℝ} {a : K}

private theorem freq_stroll (h : Easy b x) : Stroll (-b.m) x.g :=
  h.carrier.ribbon.stroll_difZ (by rlinear [b.ledger]) h.carrier.lip

private theorem easy_slide (h : Easy b x) (a : K) : Easy b (slide a x) := by
  have k := h.carrier.ribbon
  refine ⟨⟨⟨h.carrier.valid, k.translate a, ?_, ?_, fun ψ => h.carrier.freq _⟩, h.web.translate a⟩,
    fun ψ => h.amp (ψ + a)⟩
  · change Wind _ (fun ψ => x.g (ψ + a))
    rw [Wind, circleZ_translate a k.periodic k.lifts]
    exact h.carrier.wind
  · exact ((k.translate a).speed_of_stroll (fun ψ θ _ hd hx =>
      freq_stroll h hd (by rw [add_sub_add_right_eq_sub]; exact hx))).price

private theorem Duo.sliding (h : Duo b x y) (a : K) :
    Duo b (slide a x) (slide a y) :=
  ⟨easy_slide h.fst a, easy_slide h.snd a, h.geom⟩

private theorem close_slide (h : Easy b x) (hu : Stroll (-b.m) x.U)
    (hd : 100 ≤ d) (ha : Price d a) : Close b d x (slide a x) := by
  have p (ψ) : Price d (ψ - (ψ + a)) := by simpa using ha.neg
  have g : Price (d - b.m) (x.g - (slide a x).g) :=
    fun ψ => (freq_stroll h hd (p ψ)).mono (by rlinear)
  refine ⟨rfl, rfl, fun ψ => (hu hd (p ψ)).mono (by rlinear), ?_, g,
    g.mono (by rlinear [b.ledger, hd])⟩
  have k := h.carrier.ribbon
  change integralZ circleZ (fun ψ => x.g ψ - x.g (ψ + a)) = _
  rw [integralZ_sub, circleZ_translate a k.periodic k.lifts, sub_self]

private theorem Skates.step (hx : Skates b x y) {J} (h : Kit b q J)
    (hd : 100 ≤ d) (ha : Price d a) :
    Price (q + d) (J x y - J (slide a x) (slide a y)) :=
  h.compare (by rlinear [hd]) hx.toDuo (hx.sliding _) (close_slide hx.fst hx.strollF hd ha)
    (close_slide hx.snd hx.strollS hd ha)

variable [Through] [ThroughTheory] [MomentTheory] [TubeTheory] [Pack.PolarTheory]
  [AFTheory] [ThroughBoxTheory] [KIPTheory] [LeadingTheory]
variable (n : Polish b)
include n

private theorem slide_miss (a : K) (hx : Duo b x y) {v} (hv : Amp b v) :
    miss b.ℓ (bet (slide a x) (slide a y) (roll a v)) = miss b.ℓ (bet x y v) := by
  rw [miss_eq, miss_eq]
  have h := hx.bet_easy hv
  exact congrArg₂ (· - ·) (slide_payment b.margin.toPitch n h a)
    (slide_table b.margin.nonneg h a)

variable [WeaveTheory]

theorem Skates.move (hx : Skates b x y) (hd : 100 ≤ d) (ha : Price d a)
    {v} (hv : Amp b v) (hv' : Mask b (fun _ => roll a v)) :
    Price (b.gain + d)
      (miss b.ℓ (bet x y (roll a v)) - miss b.ℓ (bet x y v)) := by
  rw [← slide_miss n a hx.toDuo hv]
  exact hx.step hv'.error hd ha

theorem Skates.move_blow (hx : Skates b x y) (hd : 100 ≤ d) (ha : Price d a)
    {h} (hh : Knock b h) (hh' : Knock b (roll a h)) :
    Price (b.gain + d)
      (blow b.ℓ (roll a h) x y - blow b.ℓ h x y) := by
  -- Roll identity on a germ in beat direction.
  have e : blow b.ℓ (roll a h) (slide a x) (slide a y) = blow b.ℓ h x y := by
    rw [← (hh.dif hx.toDuo).difZ]
    refine ((hh'.dif (hx.sliding a)).congr ?_).difZ.symm
    refine mem_nhdsZ.mpr ⟨2, fun t ht => ?_⟩
    have ht : Price 2 t := by simpa using (show High 2 (t - 0) from ht).price
    have d : Duo b (veer x (t • h)) y :=
      (hx.route.wind (gust_of_allows hh.toAllows ht)).duo zero_mem_delta
    exact slide_miss n a d (easy_amp hx.fst)
  rw [← e]
  exact hx.step hh'.kit hd ha

end

/-!
## Beats as stamp variations

For the exact cut pairing, identify frequency variation with
literal stamp variation. Use polarization for the real diagonal,
with a slope in the bra slot. Small arcs suffice.
-/

section

variable [Zoom]

/-- The net interaction, linear in tests over K. -/
def pay (ℓ : K) (x y : Leaf) : Pattern KC →ₗ[K] KC where
  toFun v := payment ℓ (bet x y v)
  map_add' := by
    intro u v
    obtain ⟨L, h⟩ := dart_front True (y.packet ℓ) (y.packet ℓ)
    have e w : payment ℓ (bet x y w) =
        kip2 (x.L.packOne ℓ x.hel x.g w) (L (x.packet ℓ)) :=
      (payment_eq ..).trans (h ..)
    rw [e, e, e, Line.packOne_add, kip2_add_left]
  map_smul' := by
    intro t v
    have h := front_scale_payment ℓ (bet x y v) 1 t
    simp only [bet, tintWing, one_smul, KC.conj_ofK, one_mul] at h
    rw [RingHom.id_apply, Algebra.smul_def t (payment ..), ← algebraMap_smul KC t v]
    exact h

private def coin (ℓ : K) (x y : Leaf) := KC.reₗ.comp (pay ℓ x y)

theorem pay_apply (ℓ : K) (x y : Leaf) (v) :
    pay ℓ x y v = payment ℓ (bet x y v) := rfl

variable {b : Belt} {x y : Leaf} {v : Pattern KC}

private theorem coin_herm [AFTheory] [ThroughBoxTheory]
    (n : Polish b) (hx : Duo b x y) (hv : Amp b v) :
    coin b.ℓ (hue x v) y x.U = coin b.ℓ x y v := by
  have ny := n _ hx.snd.toMild
  have e : conj (pay b.ℓ x y v) = pay b.ℓ (hue x v) y x.U := by
    rw [pay_apply, pay_apply, payment_eq, payment_eq]
    exact dart_conj True (n _ hx.fst.toMild) ny (n _ (easy_hue hx.fst hv).toMild) ny
  exact (congrArg KC.re e.symm).trans (KC.conj_re _)

/-! ### Test for varying the stamp -/

variable [RibbonTheory]

theorem web_twist (ℓ : K) {p q s} {h : K → K} (hh : Ribbon p h) {u}
    (hu : Web p q s u) :
    Web p q s (twist ℓ h u) := by
  unfold twist
  simp only [div_eq_mul_inv]
  exact (hh.saw_ribbon.mul (Ribbon.const (ℓ ^ 2)⁻¹)).smul_web ((Ribbon.const KC.I).smul_web hu)

variable [ArcTheory]

private theorem chord {f : K → Pattern KC}
    (hf : ∀ t ∈ delta, Amp b (f t)) (ha : Arc f)
    {v} (hv : b.Web v)
    (hd : ∀ ψ z, HasDifZ (fun t => f t ψ z) 0 1 (v ψ z)) :
    ∃ g : K → Pattern KC, (∀ t ∈ delta, Amp b (g t)) ∧ Arc g ∧
      g 0 = v ∧ ∀ t, t • g t = f t - f 0 := by
  let g (t : K) : Pattern KC := fun ψ z => shiftZ (fun a => f a ψ z) t
  have g0 : g 0 = v := funext fun ψ => funext fun z => (slopeZ_zero ..).trans (hd ψ z).difZ
  have k (t) : t • g t = f t - f 0 := funext fun _ => funext fun _ => smul_shiftZ ..
  refine ⟨g, ?_, fun ψ z => ((ha.apply ψ).apply z).shift, g0, k⟩
  intro t ht
  refine ⟨?_, fun ψ z =>
    ((ha.apply ψ).apply z).price_shift (fun s hs => (hf s hs).price ψ z) t ht⟩
  by_cases e : t = 0
  · rw [e, g0]
    exact hv
  · rw [← inv_smul_smul₀ e (g t), k]
    exact (Ribbon.const t⁻¹).smul_web ((hf t ht).web.sub (hf 0 zero_mem_delta).web)

private def pluck (b : Belt) (h : K → K) (u : Pattern KC) (t : K) : Pattern KC :=
  fun ψ => stamp b.ℓ ((t * mon 4) • h) ψ • u ψ

variable {h : K → K} {u : Pattern KC}

private theorem pluck_zero : pluck b h u 0 = u := by
  funext ψ
  simp [pluck]

private theorem pluck_amp (hh : Knock b h) (hu : Amp b u)
    (t) (ht : t ∈ delta) : Amp b (pluck b h u t) := by
  have p : Price 4 (t * mon 4) := (ht.price.mul (.mon _)).mono (by rw [zero_add])
  have g := gust_of_allows hh.toAllows (p.mono (by rlinear))
  have w : Ribbon _ (stamp b.ℓ ((t * mon 4) • h)) := g.ribbon.stamp_ribbon
    (by rw [Wind, g.mean, zero_div]; exact .zero)
    (fun ψ => ((g.price.apply ψ).div (b.margin.price.pow 2).low).mono (by
      norm_num; rlinear [b.ledger]))
  exact ⟨w.smul_web hu.web,
    fun ψ => ((Price.phase _).smul (hu.price ψ)).mono (by rw [zero_add])⟩

variable [ElemTheory]

private theorem pluck_path (hh : Knock b h) (u : Pattern KC) :
    Arc (pluck b h u) ∧
    ∀ ψ z, HasDifZ (fun t => pluck b h u t ψ z) 0 1
      ((mon 4 • twist b.ℓ h u) ψ z) := by
  let w ψ := mon 4 * (saw h ψ / b.ℓ ^ 2)
  have e : pluck b h u = fun t ψ z => KC.phase (t * w ψ) * u ψ z := by
    funext t ψ z
    rw [pluck, stamp, primitive_smul, Pi.smul_apply, Pi.smul_apply, primitive,
      hh.mean_zero, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, mul_div_assoc, mul_assoc]
  rw [e]
  constructor
  · intro ψ z
    have p : Price 0 (w ψ) := ((Price.mon _).mul
      (((hh.ribbon.price_saw hh.bound).apply ψ).div (b.margin.price.pow 2).low)).mono (by
        norm_num; rlinear [b.ledger])
    refine ((Arc.id.mul (.const _)).phase ?_).mul (.const _)
    intro t ht
    rw [zero_mul, sub_zero]
    exact (ht.price.mul p).mono (by rw [zero_add])
  · intro ψ z
    have k := ((HasDifZ.id (x := 0) (v := 1)).mul (.const (w ψ))).phase.mul (.const (u ψ z))
    simp only [mul_zero, add_zero, one_mul, zero_mul, KC.phase_zero] at k
    simp only [twist, Pi.smul_apply]
    rw [smul_smul, Algebra.smul_def, smul_eq_mul, ← mul_assoc, mul_comm _ KC.I]
    exact k

/-! ### Varying the diagonal -/

private theorem dif_of_chord {f g : K → K}
    (a : Arc g) (e : ∀ t ∈ delta, t • g t = f t - f 0) :
    HasDifZ f 0 1 (g 0) := by
  have h := (HasDifZ.id.smul (a.hasDifZ zero_mem_delta 1)).add (.const (f 0))
  simp only [one_smul, zero_smul, add_zero] at h
  refine h.congr (mem_nhdsZ.mpr ⟨0, fun t ht => ?_⟩)
  have ht : High 0 t := by simpa using (show High 0 (t - 0) from ht)
  change t • g t + f 0 = f t
  rw [e t ht, sub_add_cancel]

variable [WeaveTheory] [AFTheory] [ThroughBoxTheory]
variable (n : Polish b)
include n

private theorem quadratic (hx : Duo b x y) {f : K → Pattern KC} (f0 : f 0 = x.U)
    (hf : ∀ t ∈ delta, Amp b (f t)) (ha : Arc f)
    (hv : b.Web v) (hd : ∀ ψ z, HasDifZ (fun t => f t ψ z) 0 1 (v ψ z)) :
    HasDifZ (fun t => coin b.ℓ (hue x (f t)) y (f t)) 0 1
      (2 * coin b.ℓ x y v) := by
  obtain ⟨g, hg, ga, g0, ge⟩ := chord hf ha hv hd
  have r : Route b (fun t => hue x (f t)) (fun _ => y) :=
    ⟨hx.route.fst.paint hf ha, hx.route.snd, fun _ => hx.geom, hx.route.steer⟩
  have a : Arc (fun t => coin b.ℓ (hue x (f t)) y (g t) + coin b.ℓ x y (g t)) :=
    (r.pay_arc hg ga).re.add (hx.route.pay_arc hg ga).re
  have e (t) (ht : t ∈ delta) :
      t • (coin b.ℓ (hue x (f t)) y (g t) + coin b.ℓ x y (g t)) =
        coin b.ℓ (hue x (f t)) y (f t) - coin b.ℓ (hue x (f 0)) y (f 0) := by
    rw [smul_add, ← map_smul, ← map_smul, ge, map_sub, map_sub, f0,
      coin_herm n hx (hf t ht), sub_add_sub_cancel]
    rfl
  have k := dif_of_chord (f := fun t => coin b.ℓ (hue x (f t)) y (f t)) a e
  rw [two_mul, ← g0]
  rw [f0] at k
  exact k

omit n in
private theorem unscale {f : K → K} {s z : K} (hs : s ≠ 0)
    (h : HasDifZ (fun t => f (t * s)) 0 1 (s • z)) :
    HasDifZ f 0 1 z := by
  have k : HasDifZ f 0 s (s • z) := by
    simpa only [HasDifZ, zero_add, smul_eq_mul, mul_one, zero_mul] using h
  simpa only [inv_mul_cancel_left₀ hs, smul_eq_mul, inv_mul_cancel₀ hs] using k.dir_smul s⁻¹

/-- Frequency derivative, in real pairing. -/
theorem pay_twist (hx : Duo b x y) (hh : Knock b h) :
    HasDifZ (fun t : K => (payment b.ℓ (bet (veer x (t • h)) y x.U)).re) 0 1
      (2 * (payment b.ℓ (bet x y (twist b.ℓ h x.U))).re) := by
  have p := pluck_path hh x.U
  have k := quadratic n hx pluck_zero (pluck_amp hh (easy_amp hx.fst)) p.1
    ((Ribbon.const (mon 4)).smul_web (web_twist b.ℓ hh.ribbon hx.fst.web)) p.2
  apply unscale (mon_pos 4).ne'
  have e (t : K) : payment b.ℓ (bet (veer x ((t * mon 4) • h)) y x.U) =
        payment b.ℓ (bet (hue x (pluck b h x.U t)) y (pluck b h x.U t)) := by
    rw [payment_eq, payment_eq]
    simp only [bet, Wing.ket, Wing.bra, Leaf.packet, veer, hue,
      Line.packOne_stamp_add]
    rfl
  rw [← mul_smul_comm]
  simp only [e]
  change HasDifZ _ _ _ (2 * (mon 4 • coin b.ℓ x y (twist b.ℓ h x.U)))
  rw [← map_smul]
  exact k

end

/-!
## Applying kits at paired lanes

Momentum here is estimated at the interaction level. In particular:
the weight gains come from normalizing one ket, while the spin gain
comes from comparing kit values to parity data.
-/

section

variable [Zoom]

theorem Belt.weight_bounds (b : Belt) (P : Prop) :
    0 ≤ b.weight P ∧ b.weight P ≤ 2 * b.r := by
  rw [Belt.weight]
  split <;> constructor <;> rlinear [b.ledger]

variable {b : Belt} {S : Scene} {P : Prop} {x : Lane} {t : K}

theorem Orbit.web_wide (hx : Orbit b S P x) {u} (hu : x.Web u) : b.Web u :=
  hu.mono (by rlinear [hx.widths]) (by rlinear [hx.widths]) (by rlinear [hx.widths])

theorem Orbit.zero_price (hx : Orbit b S P x) (ht : t ∈ delta) (j) :
    Price 0 (x.U j t) :=
  (hx.price ht j).mono (b.weight_bounds _).1

theorem Orbit.amp (hx : Orbit b S P x) (ht : t ∈ delta) (j) :
    Amp b (x.U j t) :=
  ⟨hx.web_wide (hx.web ht j), (hx.zero_price ht j).mono (by rlinear [b.ledger])⟩

theorem Gliding.ride {L g} (hg : Gliding b L g) (j : Fin 2) {u}
    (hu : ∀ t ∈ delta, Amp b (u t)) (ha : Arc u) :
    Ride b (fun t => ⟨L t, j, g t, u t⟩) where
  easy ht := ⟨⟨hg.track ht, (hu _ ht).web⟩, (hu _ ht).price⟩
  glide :=
    have a : LeafPath _ := hg.glides.arc
    { hg.glides with arc := ⟨a.line, fun _ _ => rfl, a.g, ha⟩ }

theorem Orbit.ride (hx : Orbit b S P x) (j) : Ride b (x.leaf j) :=
  (hx.g j).ride j (fun _ ht => hx.amp ht j) (hx.arc_U j)

theorem Orbit.amp_scaled (hx : Orbit b S P x) (ht : t ∈ delta) (j) :
    Amp b (mon (-b.weight P) • x.U j t) :=
  ⟨(Ribbon.const (mon (-b.weight P))).smul_web (hx.amp ht j).web,
    ((Price.mon _).smul (hx.price ht j)).mono (by rlinear [b.ledger])⟩

/-! ### Scaling laws -/

/-- Homogeneity in the front pair. -/
def Scales (f : Fold → KC) : Prop :=
  ∀ (X Y : Leaf) v (c d : KC), f (bet (hue X (c • X.U)) Y (d • v)) =
    c * conj d * f (bet X Y v)

theorem bill_scales [LeadingTheory] (ℓ : K) : Scales (bill ℓ) :=
  fun X Y v => front_scale_table (bet X Y v)

theorem miss_scales [LeadingTheory] (ℓ : K) : Scales (miss ℓ) := by
  intro X Y v c d
  rw [miss_eq, miss_eq, bill_scales, mul_sub]
  exact congrArg (· - _) (front_scale_payment ℓ (bet X Y v) c d)

theorem Kit.weight {f v q} (h : Kit b q (pick f (fun _ => v))) (hs : Scales f)
    (hx : Orbit b S P x) (ht : t ∈ delta) {j Y} (hp : Duo b (x.leaf j t) Y) :
    Price (b.weight P + q) (f (bet (x.leaf j t) Y v)) := by
  let X := x.leaf j t
  let a := b.weight P
  have p : Duo b (hue X (mon (-a) • X.U)) Y :=
    ⟨easy_hue hp.fst (hx.amp_scaled ht j), hp.snd, hp.geom⟩
  have e := hs X Y v (algebraMap K KC (mon (-a))) 1
  rw [algebraMap_smul, one_smul, map_one, mul_one, ← Algebra.smul_def] at e
  have k : Price q (mon (-a) • f (bet X Y v)) := e ▸ h.price p
  have g := (Price.mon a).smul k
  rw [smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul] at g
  exact g

/-! ### Masks -/

/-- An easy and pinched amplitude. -/
structure Dab (b : Belt) (v : Pattern KC) : Prop extends Amp b v where
  pinch : Pinched b.r b.m v

theorem Dab.mask {v} (h : Dab b v) : Mask b (fun _ => v) :=
  ⟨fun _ => h.toAmp, fun _ => h.pinch, fun _ => .const v⟩

theorem Mask.dab {V} (h : Mask b V) {v} (hv : Amp b v) : Dab b (V v) :=
  ⟨h.amp hv, h.pinch hv⟩

def flash (τ : K → K) (u : Pattern KC) : Pattern KC :=
  fun ψ => τ ψ • u ψ

theorem arc_flash {u} (hu : Arc u) (τ : K → K) : Arc (fun t => flash τ (u t)) :=
  fun ψ z => (Arc.const (τ ψ)).smul ((hu.apply ψ).apply z)

theorem Orbit.flash_mask (hx : Orbit b S P x) {τ} (h : Click x.p τ) :
    Mask b (flash τ) where
  amp k :=
    ⟨(h.ribbon.mono hx.widths.2.1).smul_web k.web,
      fun ψ => ((h.price ψ).smul (k.price ψ)).mono (by rw [zero_add])⟩
  pinch {v} _ := by
    obtain ⟨α, ha⟩ := h.support
    refine ⟨α, fun ψ => ?_⟩
    by_cases e : τ ψ = 0
    · right
      rw [flash, e, zero_smul]
      exact .zero
    · exact .inl ((ha ψ e).mono (by rlinear [hx.widths, b.ledger]))
  arc k := arc_flash k τ

/-! ### Spin comparison -/

/-- Extra gain from multi-helicity alignment. -/
abbrev Belt.bridge (b : Belt) := b.D - 1.5 * b.H

/-- Error paired against the amplitude itself, with test weight. -/
def spinProbe (b : Belt) (τ : K → K) :=
  pick (miss b.ℓ) (flash τ)

private def Par (X : Leaf) :=
  ∃ s : KC, (s = 1 ∨ s = -1) ∧ ∀ ψ y, X.U ψ (-y) = s * X.U ψ y

private def tune (X : Leaf) (j : Fin 2) := { X with hel := j }

private def signedLeaf (c : KC) (X : Leaf) := hue X (c • X.U)

private theorem signed_par {X} (hx : Par X) (c) (j) : Par (signedLeaf c (tune X j)) := by
  obtain ⟨s, hs, h⟩ := hx
  refine ⟨s, hs, fun ψ y => ?_⟩
  change c * X.U ψ (-y) = s * (c * X.U ψ y)
  rw [h, mul_left_comm]

private theorem tuned {X} (hx : Easy b X) (j) : Easy b (tune X j) :=
  ⟨⟨hx.carrier, hx.web⟩, hx.amp⟩

private theorem signed_easy {X} (hx : Easy b X) {c : KC} (hc : c = 1 ∨ c = -1) :
    Easy b (signedLeaf c X) := by
  refine easy_hue hx ⟨(Ribbon.const c).smul_web hx.web, ?_⟩
  rcases hc with rfl|rfl
  · rw [one_smul]
    exact hx.amp
  · rw [neg_one_smul]
    exact hx.amp.neg

private theorem orbit_par (hx : Orbit b S P x) (hp : P) (ht : t ∈ delta) :
    ∃ X : Leaf, X.L = x.L t ∧ Easy b X ∧ Par X ∧
      ∀ j, ∃ c : KC, (c = 1 ∨ c = -1) ∧
        Close b b.bridge (x.leaf j t) (signedLeaf c (tune X j)) := by
  obtain ⟨v, w, p, m, a⟩ := hx.mirror hp ht
  refine ⟨⟨_, 0, x.common t, v⟩, rfl, ⟨⟨hx.common.track ht, w⟩, p.mono (by rlinear [b.ledger])⟩,
    m, fun j => ?_⟩
  obtain ⟨c, hc, k⟩ := a j
  obtain ⟨d, g⟩ := hx.delta_g ht j
  exact ⟨c, hc, rfl, rfl, k.mono (by unfold Belt.bridge; rlinear [b.ledger]), g,
    d.mono (by unfold Belt.bridge; rlinear [b.ledger]), d⟩

variable {τ : K → K}

private theorem signed_spin [LeadingTheory] (b : Belt) (τ) (X Y : Leaf)
    {c : KC} (hc : c = 1 ∨ c = -1) :
    spinProbe b τ (signedLeaf c X) Y = spinProbe b τ X Y := by
  have e : flash τ (c • X.U) = c • flash τ X.U := by
    funext ψ
    exact smul_comm (τ ψ) c (X.U ψ)
  change miss b.ℓ (bet (hue X (c • X.U)) Y (flash τ (c • X.U))) =
    miss b.ℓ (bet X Y (flash τ X.U))
  rw [e, miss_scales]
  rcases hc with rfl|rfl <;> simp

variable [WeaveTheory]

/-- At definite parity, changing helicity costs an extra order. -/
private theorem par_tune {X Y} (h : Duo b X Y) (hx : Par X) (hy : Par Y)
    (hm : Mask b (flash τ)) (j) :
    Price (b.gain + b.bridge) (spinProbe b τ X Y - spinProbe b τ (tune X j) Y) := by
  obtain ⟨c, hc, px⟩ := hx
  obtain ⟨d, hd, py⟩ := hy
  have v := hm.dab (easy_amp h.fst)
  let z := bet X Y (flash τ X.U)
  have m : z.a.Mirror := by
    refine ⟨c, hc, px, fun ψ y => ?_⟩
    change τ ψ • (X.U ψ (-y)) = c • τ ψ • X.U ψ y
    rw [px, ← smul_eq_mul, smul_comm]
  let z' := z.aligned j Y.hel
  have p (k) : Price (b.gain + b.bridge) (z.cut k b.ℓ - z'.cut k b.ℓ) :=
    (((b.woven k).mirror (h.bet_easy v.toAmp) ⟨rfl, rfl⟩ m ⟨d, hd, py, py⟩ j Y.hel).2
      (.inl (.inr v.pinch))).mono (by unfold Belt.gain Belt.bridge; rlinear [b.ledger])
  change Price _ (miss _ z - miss _ z')
  rw [miss_eq, miss_eq, show bill b.ℓ z = bill b.ℓ z' from rfl, sub_sub_sub_cancel_right,
    payment, payment, sub_sub_sub_comm]
  exact (p .flat).sub (p .through)

variable [LeadingTheory] [RibbonTheory] [ArcTheory]

/-- Flipping the query helicity has a gain. Compare each query to
the same unsigned parity datum, and the partner to the same signed
one. Signs on the query do not matter. -/
theorem spin_gain {Q y} (hx : Orbit b S P x) (hy : Orbit b S Q y)
    (hp : P) (hq : Q) (ht : t ∈ delta) (hxy : (x.L t).With (y.L t)) (k)
    (hm : Mask b (flash τ)) :
    Price (b.gain + b.bridge) (spinProbe b τ (x.leaf 1 t) (y.leaf k t) -
      spinProbe b τ (x.leaf 0 t) (y.leaf k t)) := by
  obtain ⟨X, LX, eX, pX, aX⟩ := orbit_par hx hp ht
  obtain ⟨Y, LY, eY, pY, aY⟩ := orbit_par hy hq ht
  obtain ⟨d, hd, hY⟩ := aY k
  let Z := signedLeaf d (tune Y k)
  have g : X.L.With Y.L := by rwa [LX, LY]
  have h : Duo b X Z := ⟨eX, signed_easy (tuned eY k) hd, g⟩
  have kit : Kit b b.gain (spinProbe b τ) := hm.error
  have p (j) : Price (b.gain + b.bridge)
      (spinProbe b τ (x.leaf j t) (y.leaf k t) - spinProbe b τ X Z) := by
    obtain ⟨c, hc, hX⟩ := aX j
    have j1 := kit.compare (by unfold Belt.bridge; rlinear [b.ledger])
      ⟨(hx.ride j).easy ht, (hy.ride k).easy ht, hxy⟩
      ⟨signed_easy (tuned eX j) hc, h.snd, g⟩ hX hY
    rw [signed_spin _ _ _ _ hc] at j1
    have j2 := j1.sub (par_tune h pX (signed_par pY d k) hm j)
    rwa [sub_sub_sub_cancel_right] at j2
  have z := (p 1).sub (p 0)
  rwa [sub_sub_sub_cancel_right] at z

end

/-!
## The main finite sum

The paired terms with star partners. Estimates for the leading
pairing, amplitude and beat errors, spin difference; also the gains
for moving the tests.
-/

section

variable [Request] [Design] [Block] [Loom]

abbrev runner (z : Zone) (w) := (z.lane w).leaf
abbrev weight (z : Zone) (w) := z.b.weight (z.star w)

/-- Collect contributions from star lanes at a sample. -/
def collect (z : Zone) (t : K) : (Leaf → KC) →ₗ[K] KC where
  toFun f := ∑ v ∈ z.stars, z.lam t ^ satDeg v • ∑ k, f (z.runner v k t)
  map_add' f g := by simp only [Pi.add_apply, Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, ← Finset.smul_sum, smul_comm _ c, RingHom.id_apply]

/-- Collect with a given interaction and query. -/
def account (z : Zone) (w : Word) (j : Fin 2) (J : Test) (t : K) : KC :=
  z.collect t (J (z.runner w j t))

/-- Amp test interaction. -/
def dropIn (f : Fold → KC) (v : Pattern KC) := pick f (fun _ => v)

variable {z : Zone} {w v : Word}

theorem Map.route (m : z.Map) (hw : w ∈ z.cast) (hv : v ∈ z.cast) (j k) :
    Route z.b (z.runner w j) (z.runner v k) where
  fst := (m.orbit hw).ride j
  snd := (m.orbit hv).ride k
  geom := m.pair hw hv _
  steer := by
    rcases m.steer with h|h
    · exact .inl fun _ ht => ⟨h _ hw _ ht, h _ hv _ ht⟩
    · exact .inr fun _ ht => (h _ hv _ ht k).2

theorem Map.skates (m : z.Map) (hw : z.star w) (hv : z.star v) (j k)
    {t} (ht : t ∈ delta) :
    Skates z.b (z.runner w j t) (z.runner v k t) :=
  ⟨(m.route (m.stars hw) (m.stars hv) j k).duo ht,
    (m.orbit (m.stars hw)).stroll hw ht j, (m.orbit (m.stars hv)).stroll hv ht k⟩

variable [Through] [ArcTheory]

namespace Play

variable (p : z.Play) {q : ℝ}
include p

theorem mark_lam (e : ℕ) : z.S.Mark 0 (fun t => z.lam t ^ e) :=
  .of_boundArc ⟨p.lam.arc.pow e, fun t ht => ((p.lam.price t ht).pow e).mono (by rw [mul_zero])⟩

private theorem mark_collect {f : K → Leaf → KC}
    (h : ∀ v, z.star v → ∀ k, BoundArc q (fun t => f t (z.runner v k t))) :
    z.S.Mark q (fun t => z.collect t (f t)) :=
  .sum fun _ hv => ((p.mark_lam _).smul
    (Scene.Mark.sum fun k _ => .of_boundArc (h _ hv k))).mono (by rw [zero_add])

private theorem weighted (hw : w ∈ z.cast) (j) {F u}
    (h : Kit z.b q (dropIn F u)) (hs : Scales F) :
    z.S.Mark (z.weight w + q) (z.account w j (dropIn F u)) := by
  apply p.mark_collect
  intro v hv k
  have r := p.route hw (p.stars hv) j k
  exact ⟨h.sails r, fun _ ht => h.weight hs (p.orbit hw) ht (r.duo ht)⟩

private theorem mark_change (hw : w ∈ z.cast) (j j') {J J'}
    (h : Sails z.b J) (h' : Sails z.b J')
    (hp : ∀ v, z.star v → ∀ k t, t ∈ delta → Price q
      (J (z.runner w j t) (z.runner v k t) - J' (z.runner w j' t) (z.runner v k t))) :
    z.S.Mark q (fun t => z.account w j J t - z.account w j' J' t) := by
  simp only [account, ← map_sub]
  apply p.mark_collect
  intro v hv k
  exact ⟨(h (p.route hw (p.stars hv) j k)).sub (h' (p.route hw (p.stars hv) j' k)), hp v hv k⟩

variable [WeaveTheory] [RibbonTheory] [LeadingTheory]
variable {u : Pattern KC} {τ h : K → K}

theorem mark_lead (hw : w ∈ z.cast) (j) (hu : Dab z.b u) :
    z.S.Mark (z.weight w + z.b.gold) (z.account w j (dropIn (bill z.b.ℓ) u)) :=
  p.weighted hw j hu.mask.lead (bill_scales _)

theorem mark_error (hw : w ∈ z.cast) (j) (hu : Dab z.b u) :
    z.S.Mark (z.weight w + z.b.gain) (z.account w j (dropIn (miss z.b.ℓ) u)) :=
  p.weighted hw j hu.mask.error (miss_scales _)

theorem mark_blow (hw : w ∈ z.cast) (j) (hh : Knock z.b h) :
    z.S.Mark z.b.gain (z.account w j (blow z.b.ℓ h)) :=
  p.mark_collect fun _ hv k =>
    have r := p.route hw (p.stars hv) j k
    ⟨hh.kit.sails r, fun _ ht => hh.kit.price (r.duo ht)⟩

theorem mark_spin (hw : z.star w) (hm : Mask z.b (flash τ)) :
    z.S.Mark (z.b.gain + z.b.bridge)
      (fun t => z.account w 1 (spinProbe z.b τ) t - z.account w 0 (spinProbe z.b τ) t) :=
  p.mark_change (p.stars hw) _ _ hm.error.sails hm.error.sails fun _ hv k _ ht =>
    spin_gain (p.orbit (p.stars hw)) (p.orbit (p.stars hv))
      hw hv ht (p.pair (p.stars hw) (p.stars hv) _ ht) k hm

variable [ThroughTheory] [MomentTheory] [TubeTheory] [Pack.PolarTheory]
  [AFTheory] [ThroughBoxTheory] [KIPTheory] [IntegrationTheory]
variable (n : Polish z.b) {a : K} {d : ℝ}
include n

theorem moving_error (hw : z.star w) (j) (hd : 100 ≤ d) (ha : Price d a)
    (hu : Dab z.b u) (hu' : Dab z.b (roll a u)) :
    z.S.Mark (z.b.gain + d)
      (fun t => z.account w j (dropIn (miss z.b.ℓ) (roll a u)) t -
        z.account w j (dropIn (miss z.b.ℓ) u) t) :=
  p.mark_change (p.stars hw) _ _ hu'.mask.error.sails hu.mask.error.sails fun _ hv k _ ht =>
    (p.skates hw hv j k ht).move n hd ha hu.toAmp hu'.mask

theorem moving_blow (hw : z.star w) (j) (hd : 100 ≤ d) (ha : Price d a)
    (hh : Knock z.b h) (hh' : Knock z.b (roll a h)) :
    z.S.Mark (z.b.gain + d)
      (fun t => z.account w j (blow z.b.ℓ (roll a h)) t -
        z.account w j (blow z.b.ℓ h) t) :=
  p.mark_change (p.stars hw) _ _ hh'.kit.sails hh.kit.sails fun _ hv k _ ht =>
    (p.skates hw hv j k ht).move_blow n hd ha hh hh'

end Play

end

/-!
## Pairing identities with one remainder

At samples, the real errors seen by the amplitude and beat
testers have a common form:

* sum of interaction errors (or beat errors)
* plus the remainder, linear in a related test.

We derive these formulas from shot calibration. The finite sums
already have sharp estimates; we'll estimate the remainder
separately.
-/

section

section
variable [Zoom]

private theorem kip_left (a : K) (f g : Y → KC) : kip2 (a • f) g = a • kip2 f g := by
  rw [Algebra.smul_def a (kip2 f g), ← algebraMap_smul KC a f, kip2_smul_left,
    show conj (algebraMap K KC a) = _ from KC.conj_ofK a]
  rfl

theorem ip_add (f g h : Pattern KC) :
    circleIP (f + g) h = circleIP f h + circleIP g h := by
  simp only [circleIP, Pi.add_apply, kip2_add_left, integralZ_add]

theorem ip_smul (a : K) (f g : Pattern KC) :
    circleIP (a • f) g = a • circleIP f g := by
  simp only [circleIP, Pi.smul_apply, kip_left, integralZ_smul]

private theorem ip_sub (f g h : Pattern KC) :
    circleIP f (g - h) = circleIP f g - circleIP f h := by
  simp only [circleIP, Pi.sub_apply, kip2_sub_right, integralZ_sub]

theorem tap_flash (τ : K → K) (u v : Pattern KC) :
    tap τ (fun ψ => (kip2 (u ψ) (v ψ)).re) = (circleIP (flash τ u) v).re := by
  change _ = KC.reₗ (integralZ circleZ _)
  rw [map_integralZ, tap_apply]
  exact congrArg (integralZ _) (funext fun ψ => by rw [flash, kip_left, map_smul]; rfl)

end

variable [Request] [Design] [Block] [Loom]

/-- Collected exact payments. -/
def paid (z : Zone) (w : Word) (j : Fin 2) (t : K) : Pattern KC →ₗ[K] KC :=
  (z.collect t).comp (LinearMap.pi fun y => pay z.b.ℓ (z.runner w j t) y)

/-- Uncollected remainder, as a function of the bra amplitude. -/
def rest (z : Zone) (w : Word) (j : Fin 2) (t : K) : Pattern KC →ₗ[K] KC :=
  let L : Pattern KC →ₗ[K] KC :=
    { toFun := fun v => circleIP v ((z.lane w).Z j t)
      map_add' := fun _ _ => ip_add ..
      map_smul' := fun _ _ => ip_smul .. }
  L - z.paid w j t

theorem rest_eq (z : Zone) (w : Word) (j : Fin 2) (t : K) (v) :
    z.rest w j t v = circleIP v ((z.lane w).Z j t) - z.paid w j t v := rfl

variable {z : Zone} {w : Word} {t : K}

private theorem collect_dif {f : K → Leaf → KC} {d : Leaf → KC}
    (h : ∀ v, z.star v → ∀ k, let y := z.runner v k t
      HasDifZ (fun c => (f c y).re) 0 1 (d y).re) :
    HasDifZ (fun c => (z.collect t (f c)).re) 0 1 (z.collect t d).re := by
  have e (d : Leaf → KC) : (z.collect t d).re =
      ∑ v ∈ z.stars, z.lam t ^ satDeg v • ∑ k, (d (z.runner v k t)).re := by
    change KC.reₗ (∑ v ∈ z.stars, z.lam t ^ satDeg v • ∑ k, d (z.runner v k t)) = _
    simp only [map_sum, map_smul]
    rfl
  simp only [e]
  exact .sum fun _ hv => .const_smul (.sum fun k _ => h _ hv k) _

variable [Through]

theorem Shot.ip_lead (s : z.Shot t) (hw : w ∈ z.cast) (j) {v} (hv : (z.lane w).Web v) :
    circleIP v ((z.lane w).Z₀ j t) = z.account w j (dropIn (bill z.b.ℓ) v) t :=
  ((s.amp hw j).test hv).2

theorem Shot.ip_error (s : z.Shot t) (hw : w ∈ z.cast) (j) {v} (hv : (z.lane w).Web v) :
    circleIP v ((z.lane w).E j t) =
      z.account w j (dropIn (miss z.b.ℓ) v) t + z.rest w j t v := by
  rw [Lane.E, ip_sub, s.ip_lead hw j hv, rest_eq]
  have e : z.account w j (dropIn (miss z.b.ℓ) v) t =
      z.paid w j t v - z.account w j (dropIn (bill z.b.ℓ) v) t := by
    let x := z.runner w j t
    change _ = z.collect t (dropIn (payment z.b.ℓ) v x) - z.collect t _
    rw [← map_sub]
    exact congrArg (z.collect t) (funext fun y => miss_eq _ (bet x y v))
  rw [e, add_comm (_ - z.account ..), sub_add_sub_cancel]

variable [RibbonTheory] [ArcTheory] [ElemTheory] [WeaveTheory] [AFTheory] [ThroughBoxTheory]

/-- Weak beat identity at samples. -/
theorem Play.beat_error (p : z.Play) (n : Polish z.b) (ht : t ∈ z.S.samples)
    (hw : z.star w) (j) {h} (hh : Knock z.b h) (rh : Ribbon (z.lane w).p h) :
    tap h ((z.lane w).bError j t) =
      (z.account w j (blow z.b.ℓ h) t).re +
      2 * (z.rest w j t (twist z.b.ℓ h ((z.lane w).U j t))).re := by
  let x := z.runner w j t
  let v := twist z.b.ℓ h x.U
  let f (c : K) (y) := bill z.b.ℓ (bet (veer x (c • h)) y x.U)
  let d := (2 : K) • dropIn (payment z.b.ℓ) v x - blow z.b.ℓ h x
  have dc : HasDifZ (fun c => (z.collect t (f c)).re) 0 1 (z.collect t d).re := by
    apply collect_dif
    intro u hu k y
    have pair : Duo z.b x y :=
      (p.route (p.stars hw) (p.stars hu) j k).duo (z.S.samples_subset ht)
    rw [show (d y).re = 2 * (payment z.b.ℓ (bet x y v)).re - (blow z.b.ℓ h x y).re by
      simp only [d, Pi.sub_apply, Pi.smul_apply, KC.sub_re, KC.smul_re]; rfl]
    refine ((pay_twist n pair hh).sub ((hh.dif pair).linear KC.reₗ)).congr
      (Filter.Eventually.of_forall fun c => Eq.symm ?_)
    let z' := bet (veer x (c • h)) y x.U
    change (bill z.b.ℓ z').re = (payment z.b.ℓ z').re - (miss z.b.ℓ z').re
    rw [miss_eq, KC.sub_re, sub_sub_cancel]

  obtain ⟨eb, hb⟩ := ((p.shot ht).beat hw j).test rh hh.mean_zero
  have e : tap h ((z.lane w).B₀ j t) =
      2 * (z.paid w j t v).re - (z.account w j (blow z.b.ℓ h) t).re := by
    refine hb.difZ.symm.trans (dc.difZ.trans ?_)
    simp only [d, map_sub, map_smul, KC.sub_re, KC.smul_re]
    rfl
  rw [Lane.bError, map_sub, eb, e, rest_eq, KC.sub_re, mul_sub]
  rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Zone
