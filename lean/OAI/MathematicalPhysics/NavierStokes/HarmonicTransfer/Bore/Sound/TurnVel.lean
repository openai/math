module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Platform
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.Offset


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore.Sound
open Analysis.AsymptoticField Set Filter PhysicalExtension
open scoped Topology FastPack FastCol

variable [Scale]

/-! ## Combination, reading, and harmonicity of bore velocities -/

section

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A sum that can be differentiated through. -/
structure Chorus (F : X → CV) (f : Label → X → CV) (x : X) : Prop where
  reg : RegularAt F x
  each (i) : RegularAt (f i) x
  sumD (vs) : HasSum (fun i => cds univ vs (f i) x) (cds univ vs F x)

namespace Chorus

variable {F G : X → CV} {f g : Label → X → CV} {x : X}

theorem sum (h : Chorus F f x) : HasSum (fun i => f i x) (F x) := h.sumD []

theorem jet (h : Chorus F f x) {P : Set X} {C : ℝ}
    (hf : ∀ i, JetBound P (f i) x C) : JetBound P F x C :=
  ⟨h.reg, fun vs hvs => by
    rw [← (h.sumD vs).tsum_eq]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le fun i => (hf i).2 vs hvs⟩

theorem sub (h : Chorus F f x) (k : Chorus G g x) :
    Chorus (fun y => F y - G y) (fun i y => f i y - g i y) x :=
  ⟨h.reg.sub k.reg, fun i => (h.each i).sub (k.each i), fun vs => by
    rw [h.reg.cdr.cds_sub k.reg.cdr]
    exact ((h.sumD vs).sub (k.sumD vs)).congr_fun
      fun i => (h.each i).cdr.cds_sub (k.each i).cdr vs⟩

theorem linear [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    (L : X →L[𝓡] X) (h : Chorus F f (L x)) :
    Chorus (fun y => F (L y)) (fun i y => f i (L y)) x := by
  have hl : RegularAt L x := RegularAt.id.clm L
  refine ⟨h.reg.comp hl, fun i => (h.each i).comp hl, fun vs => ?_⟩
  rw [h.reg.cdr.cds_comp_clm]
  exact (h.sumD _).congr_fun fun i => (h.each i).cdr.cds_comp_clm _ _

theorem slice {F : 𝓡 × X → CV} {f : Label → 𝓡 × X → CV} {t} (h : Chorus F f (t, x)) :
    Chorus (fun y => F (t, y)) (fun i y => f i (t, y)) x := by
  have hl : RegularAt (fun y => (t, y)) x := (RegularAt.const _).prod .id
  refine ⟨h.reg.comp hl, fun i => (h.each i).comp hl, fun vs => ?_⟩
  rw [h.reg.cds_right]
  exact (h.sumD _).congr_fun fun i => (h.each i).cds_right vs

end Chorus

end

section

variable [ExRad] {τ : Tile 𝓡}

theorem reg_strand (v : VecPkt τ) (i) : RegularOn (strand v i) (board τ).dom :=
  RegularOn.pi fun j => (v j i).reg

theorem reg_combine (v : VecPkt τ) : RegularOn (combine v) (board τ).dom :=
  RegularOn.pi fun j => (v j).total.reg

theorem chorus (v : VecPkt τ) {p} (hp : p ∈ (board τ).dom) :
    Chorus (combine v) (strand v) p := by
  have n := (board τ).isOpen.mem_nhds hp
  have tot := (reg_combine v).regAt n
  have each i := (reg_strand v i).regAt n
  refine ⟨tot, each, fun vs => Pi.hasSum.mpr fun j => ?_⟩
  rw [← tot.cdr.cds_apply]
  have sum : HasSum (v j) (v j).total := (v j).summable.hasSum
  exact (TrigonometricField.hasSum_cds sum hp vs).congr_fun fun i => ((each i).cdr.cds_apply _ _).symm

variable [Operator]

/-- Matching equation between interfaces. It follows from PlatformLaw,
but we also use it on its own to build PlatformLaw. -/
class Aligned [Platform] : Prop where
  vel_eq {τ : Tile 𝓡} (g : Packet (τ.prod zTile)) (j i) :
    Vel g j i = bulkSpeed (Label.m i) j ((Packet.relax g) i)

export Aligned (vel_eq)

theorem aligned [Platform] [Meters] [PlatformLaw] : Aligned :=
  ⟨fun g j i => TrigonometricField.ext fun p _ => congrFun (PlatformLaw.strand_vel g i p) j⟩

theorem strand_eq [Platform] [Aligned] (g : Packet (τ.prod zTile)) (i : Label) :
    strand (Vel g) i = fun p j => bulkSpeed (Label.m i) j ((Packet.relax g) i) p := by
  funext p j
  unfold strand
  rw [vel_eq]

variable [Meters] [Vacuum] [PhysicalExtension.Laws]

abbrev platform : Platform where
  Vel := ContinuousLinearMap.pi fun j =>
    (Pack.diag (fun i => bulkSpeed (Label.m i) j) (Real.exp_pos 1).le
      (fun i => norm_speed_le (Label.m i) j)).comp Packet.relax

theorem platform_ok : letI := platform; Aligned :=
  letI := platform; ⟨fun _ _ _ => rfl⟩

variable [Platform] [Aligned]

theorem vel_star (g : Packet (τ.prod zTile)) : Vel (star g) = star (Vel g) := by
  refine funext fun j => Pack.ext fun i => ?_
  rw [Pi.star_apply, Pack.star_apply, vel_eq, vel_eq, Packet.relax_star, Pack.star_apply,
    speed_star, map_neg Label.m]

theorem read_combine [MetersLaw] {w : Width} {g : Skt} (hg : Packet.Macro w g)
    {t : 𝓡} (ht : t ∈ timeTile.dom) {d} (l : ObsKey d) :
    observe d (fun x => combine (Vel g) (t, x)) 0 l = readProbe l g t := by
  have hp : (t, 0) ∈ (board timeTile).dom := ⟨ht, cart_zero_mem⟩
  have hsum : HasSum (fun i => observe d (fun x => strand (Vel g) i (t, x)) 0 l)
      (observe d (fun x => combine (Vel g) (t, x)) 0 l) :=
    Pi.hasSum.mp ((chorus (Vel g) hp).slice.sumD (l.word.map asymptoticUnitVec)) l.i
  rw [← hsum.tsum_eq, readProbe_apply]
  apply tsum_congr
  intro i
  rw [strand_eq, speed_observe _ _ ht, Packet.relax_apply]
  by_cases hi : Label.low i
  · rw [hi.cr_eq, inv_one, one_smul]
  · rw [ContinuousLinearMap.map_smul, probe_high _ _ hi (hg.z i), smul_zero]

theorem strand_harm (g : Packet (τ.prod zTile)) {t x} (hp : (t, x) ∈ (board τ).dom) (i) :
    clap univ (fun y => strand (Vel g) i (t, y)) x = 0 := by
  have hr := (chorus (Vel g) hp).each i
  rw [clap_eq_sum_cds]
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  let f := (Packet.relax g) i
  let m := Label.m i
  calc
    _ = TrigonometricField.evL (t, x) (∑ k,
        TrigonometricField.pd (0, asymptoticUnitVec j)
          (TrigonometricField.pd (0, asymptoticUnitVec k) (bulkSpeed m k f))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hr.cds_right, ← hr.cdr.cds_apply, strand_eq, TrigonometricField.pd_comm, speed_symm]
      exact (TrigonometricField.pds_apply
        [(0, asymptoticUnitVec k), (0, asymptoticUnitVec k)] (bulkSpeed m j f) hp).symm
    _ = _ := by rw [← map_sum, speed_div, ContinuousLinearMap.map_zero,
      ContinuousLinearMap.map_zero]

theorem combine_harm (g : Packet (τ.prod zTile)) {t x} (hp : (t, x) ∈ (board τ).dom) :
    clap univ (fun y => combine (Vel g) (t, y)) x = 0 := by
  have h : HasSum (fun i => clap univ (fun y => strand (Vel g) i (t, y)) x)
      (clap univ (fun y => combine (Vel g) (t, y)) x) := by
    simp only [clap_eq_sum_cds]
    exact hasSum_sum fun _ _ => (chorus (Vel g) hp).slice.sumD _
  exact h.unique (hasSum_zero.congr_fun (strand_harm g hp))

theorem raw_harm {g : Skt} {s x} (hp : (s, x) ∈ region) :
    clap univ (fun y => raw g (s, y)) x = 0 := by
  have h : (emissionTimescale * s, x) ∈ (board timeTile).dom := hp
  let L := emissionTimescale • re
  let f := fun y => combine (Vel g) (emissionTimescale * s, y)
  have hr : RegularAt f x := (chorus (Vel g) h).slice.reg
  change clap univ (fun y => L (f y) + (emissionTimescale * U) • asymptoticUnitVec 2) x = 0
  rw [(hr.clm L).clap_add (RegularAt.const _), clap_const, add_zero, hr.clap_clm]
  rw [show clap univ f x = 0 from combine_harm g h, map_zero]

end

/-! ## Slow time -/

variable {p : BX}

def dial : BX →L[𝓡] BX :=
  (emissionTimescale • ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3).prod
    (ContinuousLinearMap.snd 𝓡 𝓡 AsymptoticVector3)

variable [ExRad] [Platform]

def stem (g : Skt) (i : Label) (p : BX) := strand (Vel g) i (dial p)

def mix (g : Skt) (p : BX) := combine (Vel g) (dial p)

theorem reg_stem (g : Skt) (i) : RegularOn (stem g i) region :=
  (reg_strand (Vel g) i).comp (RegularOn.id.clm dial) fun _ h => h

theorem reg_mix (g : Skt) : RegularOn (mix g) region :=
  (reg_combine (Vel g)).comp (RegularOn.id.clm dial) fun _ h => h

theorem mix_chorus (g : Skt) (hp : p ∈ region) : Chorus (mix g) (stem g) p :=
  (chorus (Vel g) (p := dial p) hp).linear dial

theorem stem_scale (c : 𝓡) (g : Skt) (i p) : stem (c • g) i p = c • stem g i p := by
  unfold stem strand
  rw [Vel.map_smul_of_tower]
  rfl

theorem mix_scale (c : 𝓡) (g : Skt) (p) : mix (c • g) p = c • mix g p := by
  funext j
  unfold mix combine
  rw [Vel.map_smul_of_tower, Pi.smul_apply, Pack.total_smul]
  rfl

theorem mix_sub (g h : Skt) (p) : mix (g - h) p = mix g p - mix h p := by
  funext j
  unfold mix combine
  rw [ContinuousLinearMap.map_sub, Pi.sub_apply, Pack.total_sub]
  rfl

theorem raw_eq (g : Skt) :
    raw g = fun p => re (mix (emissionTimescale • g) p) +
      (emissionTimescale * U) • asymptoticUnitVec 2 := by
  funext p
  rw [mix_scale, ContinuousLinearMap.map_smul]
  rfl

theorem reg_raw (g : Skt) : RegularOn (raw g) region := by
  rw [raw_eq]
  exact ((reg_mix _).clm re).add (.const _)

def depthBox : Set BX := {p | p.1 = 0 ∧ ‖p.2‖ ≤ depth}

variable [Operator] [Meters] [Vacuum] [PhysicalExtension.Laws] [Aligned]

theorem stem_coarse (g : Skt) (i) (hp : p ∈ region) :
    JetBound depthBox (stem g i) p (Real.exp 1 * ‖g‖) := by
  refine JetBound.pi (by positivity) fun j => ?_
  have h := (Vel g j i).jet (x := dial p) hp
  refine (h.comp_linear dial ?_).mono ?_
  · intro q hq
    exact ⟨show emissionTimescale * q.1 ∈ timeTile.cap by
      rw [hq.1, mul_zero]; exact mem_of_mem_nhds timeTile.cap_mem, hq.2⟩
  · rw [vel_eq]
    exact (norm_speed_le _ _ _).trans (by
      gcongr
      exact ((Packet.relax g).norm_apply_le i).trans (Packet.relax_bound g))

theorem mix_coarse (g : Skt) (hp : p ∈ region) :
    JetBound depthBox (mix g) p (Real.exp 1 * ‖g‖) :=
  (mix_chorus g hp).jet fun i => stem_coarse g i hp

theorem raw_coarse {g : Skt} (hg : ‖g‖ ≤ ‖emissionTimescale‖) (hp : p ∈ region) :
    JetBound depthBox (raw g) p (‖emissionTimescale‖ ^ 3) := by
  rw [raw_eq]
  have h := Asymptotic.CJet.b_re (mix_coarse (emissionTimescale • g) hp)
  refine ((h.add (JetBound.const ((emissionTimescale * U) • asymptoticUnitVec 2))).mono ?_ : _)
  rw [norm_smul, norm_smul, norm_asymptoticUnitVec]
  trop [hg]

theorem raw_jet {g : Skt} (hg : ‖g‖ ≤ ‖emissionTimescale‖) {s x} (hp : (s, x) ∈ region) :
    JetBound {h | ‖h‖ ≤ depth} (fun y => raw g (s, y)) x (Real.exp 4) := by
  have h := (raw_coarse hg hp).mono (show ‖emissionTimescale‖ ^ 3 ≤ Real.exp 4 by trop)
  exact h.right fun _ hy => ⟨rfl, hy⟩

end

/-! ## Turning jets

Velocity after factoring out a carrier. A grid of scales in
`(time, axial, area)` pulls back to the natural scales in Cartesian
coordinates. To avoid any loss on angular differentiation, carry
one extra turn-derivative along throughout; it interacts favorably
with differentiation to velocity via a constant-coefficient
commutator. Main estimate: `shaped_clear`.
-/

section

variable {p : BX} {P : Set BX} {A B : ℝ}

/-- Infinitesimal rotation. -/
def rot (p : BX) : BX := (0, ![-p.2 1, p.2 0, 0])

def ang (f : BX → 𝓒) (p : BX) := dirDerivWithin univ (rot p) f p

structure SpinJet (P : Set BX) (f : BX → 𝓒) (p : BX) (A : ℝ) : Prop where
  jet : JetBound P f p A
  angular : JetBound P (ang f) p A

theorem cd_rot (p v) : HasRegularDerivAlongAt p v rot (rot v) := by
  unfold rot
  jets
  rfl

/-- Spend an increment contained in the jet set. -/
theorem jet_spend {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {P : Set X} {x} {f : X → 𝓒} {r : ℝ} (hr : 0 < r) (h : JetBound P f x (A * r))
    {v} (hv : ∀ c : 𝓡, ‖c‖ ≤ r → c • v ∈ P) : JetBound P (dirDerivWithin univ v f) x A := by
  simpa [hr.ne'] using h.dirDerivWithin_of_width v hr (fun c hc => hv c hc.le)

namespace SpinJet

variable {f g : BX → 𝓒}

theorem mono (h : SpinJet P f p A) (ha : A ≤ B) : SpinJet P f p B :=
  ⟨h.jet.mono ha, h.angular.mono ha⟩

theorem congr (h : SpinJet P f p A) (he : g =ᶠ[𝓝 p] f) : SpinJet P g p A :=
  ⟨h.jet.congr he, h.angular.congr (he.eventuallyEq_nhds.mono fun q hq =>
    cds_congr_nhds hq [rot q])⟩

theorem const (c) : SpinJet P (fun _ => c) p ‖c‖ :=
  ⟨.const _, ((JetBound.const 0).mono
    (by simp)).congr (Eventually.of_forall fun _ => dirDerivWithin_const ..)⟩

theorem add (h : SpinJet P f p A) (k : SpinJet P g p A) :
    SpinJet P (fun q => f q + g q) p A :=
  ⟨(h.jet.add k.jet).mono (max_self _).le, by
    refine ((h.angular.add k.angular).mono (max_self _).le).congr ?_
    filter_upwards [h.jet.1.eventually, k.jet.1.eventually] with q hq kq
    exact hq.cdr.dirDerivWithin_add kq.cdr _⟩

theorem mul (h : SpinJet P f p A) (k : SpinJet P g p B) :
    SpinJet P (fun q => f q * g q) p (A * B) :=
  ⟨h.jet.mul k.jet, by
    have a := (h.angular.mul k.jet).add (h.jet.mul k.angular)
    refine (a.mono (max_self _).le).congr ?_
    filter_upwards [h.jet.1.eventually, k.jet.1.eventually] with q hq kq
    exact hq.cdr.dirDerivWithin_mul kq.cdr _⟩

theorem pow (h : SpinJet P f p 1) (n : ℕ) : SpinJet P (fun q => f q ^ n) p 1 := by
  induction n with
  | zero => simpa only [pow_zero, norm_one] using (const (P := P) (p := p) 1)
  | succ n ih => simpa only [pow_succ, one_mul] using ih.mul h

theorem spend {r : ℝ} (hr : 0 < r) (h : SpinJet P f p (A * r)) {v : BX}
    (hv : ∀ c : 𝓡, ‖c‖ ≤ r → c • v ∈ P)
    (hw : ∀ c : 𝓡, ‖c‖ ≤ r → c • rot v ∈ P) :
    SpinJet P (dirDerivWithin univ v f) p A := by
  refine ⟨jet_spend hr h.jet hv, ?_⟩
  have a := (jet_spend hr h.angular hv).sub (jet_spend hr h.jet hw)
  refine (a.mono (max_self _).le).congr ?_
  filter_upwards [h.jet.1.eventually] with q hq
  unfold ang
  rw [hq.dirDerivWithin_field (cd_rot q v).reg, (cd_rot q v).eqn,
    add_sub_cancel_right, hq.dirDerivWithin_comm]

end SpinJet

/-! ### Grid pullback -/

abbrev Param := 𝓡 × 𝓡 × 𝓡

def polar (p : BX) : Param := (p.1, p.2 2, area p.2)

abbrev disk (r : ℝ) := {x : 𝓡 | ‖x‖ ≤ r}
abbrev scale (t r d : ℝ) := disk t ×ˢ disk d ×ˢ disk r

structure Grid (p : BX) (t r d : ℝ) : Prop where
  time : 0 ≤ t
  pos : 0 < r
  fits : r ≤ d
  small : r ≤ 1
  x : ‖p.2 0‖ ≤ 1
  y : ‖p.2 1‖ ≤ 1

variable {t r d : ℝ}

theorem mkGrid [ExRad] (hp : p.2 ∈ (cartTile .inner).dom)
    (ht : 0 ≤ t) (hr : 0 < r) (hd : r ≤ d) (hs : r ≤ 1) : Grid p t r d := by
  have h := max_le le_rfl (norm_mem_inner hp)
  exact ⟨ht, hr, hd, hs, (coord_le_area _ (by decide)).trans h,
    (coord_le_area _ (by decide)).trans h⟩

def spatial (j : Fin 3) : BX →L[𝓡] 𝓡 :=
  (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd 𝓡 𝓡 AsymptoticVector3)

theorem polar_rot (p) : HasRegularDerivAlongAt p (rot p) polar 0 := by
  unfold polar area
  jets
  simp [rot]
  ring

namespace Grid

variable (h : Grid p t r d)
include h

theorem xOffset : CJetOffset (axes t r d) (fun q => q.2 0) p r :=
  CJetOffset.of_clm (spatial 0) h.pos.le fun _ v => v.2.1

theorem yOffset : CJetOffset (axes t r d) (fun q => q.2 1) p r :=
  CJetOffset.of_clm (spatial 1) h.pos.le fun _ v => v.2.2.1

theorem xJet : JetBound (axes t r d) (fun q => q.2 0) p 1 :=
  (h.xOffset.mono h.small).cjet h.x

theorem yJet : JetBound (axes t r d) (fun q => q.2 1) p 1 :=
  (h.yOffset.mono h.small).cjet h.y

theorem spinX : SpinJet (axes t r d) (fun q => q.2 0) p 1 :=
  ⟨h.xJet.ofReal, h.yJet.neg.ofReal.congr (Eventually.of_forall fun _ =>
    (HasRegularDerivAlongAt.id.snd.apply 0).ofReal.eqn)⟩

theorem spinY : SpinJet (axes t r d) (fun q => q.2 1) p 1 :=
  ⟨h.yJet.ofReal, h.xJet.ofReal.congr (Eventually.of_forall fun _ =>
    (HasRegularDerivAlongAt.id.snd.apply 1).ofReal.eqn)⟩

theorem areaOffset : CJetOffset (axes t r d) (fun q => area q.2) p r :=
  (((h.xOffset.pow 2).add (h.yOffset.pow 2)).div_const 2).mono
    (by simp only [Nat.reduceSub]; trop [h.pos, h.x, h.y, h.small])

theorem map : PositiveOrderJetBound (axes t r d) polar p (scale t r d) :=
  ((CJetOffset.of_clm (ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3) h.time
    (fun _ v => v.1)).toMap.prod
    ((CJetOffset.of_clm (spatial 2) (h.pos.le.trans h.fits) (fun _ v => v.2.2.2)).toMap.prod
      h.areaOffset.toMap) : _)

theorem spin_area : SpinJet (axes t r d) (fun q => area q.2) p 1 := by
  have ha := (h.areaOffset.mono h.small).cjet (by unfold area; trop [h.x, h.y])
  refine ⟨ha.ofReal, ((JetBound.const (0 : 𝓡)).ofReal.mono (by simp)).congr ?_⟩
  exact Eventually.of_forall fun q => (polar_rot q).snd.snd.ofReal.eqn

theorem pull {f : Param → 𝓒} (hf : JetBound (scale t r d) f (polar p) A) :
    SpinJet (axes t r d) (fun q => f (polar q)) p A := by
  refine ⟨hf.comp h.map, ((JetBound.const 0).mono (by simpa using hf.nonneg)).congr ?_⟩
  filter_upwards [h.map.reg.diff.continuousAt.eventually hf.reg.eventually] with q hq
  exact ((hq.cdat _).comp (polar_rot q)).eqn.trans (dirDerivWithin_zero_dir ..)

theorem spin_mode (m) : SpinJet (axes t r d) (fun q => spin m q.2) p 1 := by
  let c := if 0 ≤ m then cI else -cI
  have hc : ‖c‖ = 1 := by unfold c; split <;> simp
  exact (h.spinX.add (((SpinJet.const c).mul h.spinY).mono (by rw [hc, one_mul]))).pow _

theorem mem_axes {v : BX} (hz : v.1 = 0) (hv : ∀ j, ‖v.2 j‖ ≤ 1)
    (c : 𝓡) (hc : ‖c‖ ≤ r) : c • v ∈ axes t r d := by
  have h' j : ‖(c • v).2 j‖ ≤ r := by
    change ‖c • v.2 j‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg c) (hv j)).trans hc
  exact ⟨by simpa only [Prod.smul_fst, hz, smul_zero, norm_zero] using h.time,
    h' _, h' _, (h' _).trans h.fits⟩

theorem dx_spin {f : BX → 𝓒} (hf : SpinJet (axes t r d) f p (A * r)) (j) :
    SpinJet (axes t r d) (dx j f) p A := by
  have hj k := (norm_le_pi_norm (asymptoticUnitVec j) k).trans (norm_asymptoticUnitVec _).le
  refine hf.spend h.pos (h.mem_axes rfl hj) (h.mem_axes rfl ?_)
  intro k
  fin_cases k <;> simp [rot, hj]

end Grid

/-! ### After a carrier -/

def Clear (P : Set BX) (ω k : 𝓡) (v : Mode) (p : BX) (A : ℝ) : Prop :=
  ∀ j, SpinJet P (fun q => demod ω k v q j) p A

namespace Clear

variable {v w : Mode} {ω k : 𝓡}

theorem mono (h : Clear P ω k v p A) (ha : A ≤ B) : Clear P ω k v p B :=
  fun j => (h j).mono ha

theorem jet (h : Clear P ω k v p A) : JetBound P (demod ω k v) p A :=
  JetBound.pi (h 0).jet.nonneg fun j => (h j).jet

theorem congr (h : Clear P ω k v p A) (he : w =ᶠ[𝓝 p] v) : Clear P ω k w p A :=
  fun j => (h j).congr (he.mono fun _ he' => by dsimp only [demod]; rw [he'])

theorem turn_eq : turn v p = dirDerivWithin univ (rot p) v p := by
  have h : rot p = p.2 0 • (0, asymptoticUnitVec 1) + -(p.2 1 • (0, asymptoticUnitVec 0)) := by
    ext j
    · simp [rot]
    · fin_cases j <;> simp [rot, asymptoticUnitVec]
  rw [h, dirDerivWithin_add_dir, dirDerivWithin_neg_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_smul_dir, ← sub_eq_add_neg]
  rfl

theorem angle (h : Clear P ω k v p A) (hv : RegularAt v p) :
    JetBound P (demod ω k (turn v)) p A := by
  refine JetBound.pi h.jet.nonneg fun j => (h j).angular.congr ?_
  filter_upwards [hv.eventually] with q hq
  have hd : HasRegularDerivAlongAt q (rot q) (fun x => wave (ω * x.1 - k * x.2 2)) 0 := by
    jets
    simp [rot]
  change wave _ * (turn v q j) = _
  rw [turn_eq]
  exact (hd.mul ((hq.cdat _).apply j) |>.of_eq (by rw [zero_mul, zero_add])).eqn.symm

end Clear

theorem smul_jet {f : BX → 𝓒} {v : Mode} (hf : JetBound P f p A) (hv : JetBound P v p B) :
    JetBound P (fun q => f q • v q) p (A * B) :=
  JetBound.pi (mul_nonneg hf.nonneg hv.nonneg) fun j => hf.mul (hv.apply j)

theorem shift_jet {v : Mode} {ω k κ : 𝓡}
    (h : JetBound P (demod ω k v) p A)
    (hs : ∀ q ∈ P, ‖(k - κ) * q.2 2‖ ≤ 1) : JetBound P (demod ω κ v) p A := by
  have gj : CJetOffset P (fun x => (k - κ) * x.2 2) p 1 :=
    CJetOffset.of_clm ((k - κ) • spatial 2) zero_le_one hs
  refine ((smul_jet (gj.wave le_rfl) h).mono (one_mul _).le).congr ?_
  filter_upwards with q
  unfold demod
  rw [smul_smul, ← wave_add]
  rw [show (k - κ) * q.2 2 + (ω * q.1 - k * q.2 2) = ω * q.1 - κ * q.2 2 by ring]

@[simp] theorem demod_zero (v : Mode) : demod 0 0 v = v := by
  funext p
  simp [demod]

/-! ### Applying the shape formulas -/

theorem carrier_slice {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {p : 𝓡 × X} {G : 𝓡 × X → 𝓒} (hg : RegularAt G p)
    {φ : 𝓡 × X → 𝓡} {v l} (h : HasRegularDerivAlongAt p (0, v) φ l) :
    wave (-φ p) * dirDerivWithin univ v (fun y => wave (φ (p.1, y)) * G (p.1, y)) p.2 =
      cI * l * G p + dirDerivWithin univ (0, v) G p := by
  have hp := h.wave.mul (hg.cdat _)
  rw [hp.reg.dirDerivWithin_right, hp.eqn]
  have hw : wave (-φ p) * wave (φ p) = 1 := by rw [← wave_add]; simp
  rw [show cI * (l : 𝓒) * wave (φ p) = wave (φ p) * (cI * l) from mul_comm ..,
    mul_assoc, ← mul_add, ← mul_assoc, hw, one_mul]

def shaped (m : ℤ) (H : Param → 𝓒) : Mode :=
  fun p => shapeVel m (fun y => H (p.1, y)) p.2

def phased (ω k : 𝓡) (G : Param → 𝓒) (p : Param) :=
  wave (k * p.2.1 - ω * p.1) * G p

def stripPhase (ω k : 𝓡) (H : Param → 𝓒) (p : Param) :=
  wave (ω * p.1 - k * p.2.1) * H p

theorem strip_phased (ω k) (G) : stripPhase ω k (phased ω k G) = G := by
  funext p
  simp [stripPhase, phased, ← mul_assoc, ← wave_add]

variable {ω k : 𝓡} {G : Param → 𝓒}

theorem shape_nonzero (h : Grid p t r d) (hk : ‖k‖ * r ≤ 1) {m} (hm : m ≠ 0)
    (hg : JetBound (scale t r d) G (polar p) (A * r)) :
    Clear (axes t r d) ω k (shaped m (phased ω k G)) p A := by
  intro j
  let F (q : BX) := spin m q.2 * G (polar q)
  have hf : SpinJet (axes t r d) F p (A * r) :=
    ((h.spin_mode m).mul (h.pull hg)).mono (one_mul _).le
  let l := k * asymptoticUnitVec j 2
  have hl : ‖l‖ ≤ ‖k‖ := by
    unfold l
    trop [norm_le_pi_norm (asymptoticUnitVec j) 2, norm_asymptoticUnitVec j]
  have hd := (SpinJet.const (cI * l)).mul hf
  have hA := nonneg_of_mul_nonneg_left hg.nonneg h.pos
  have hd' := hd.mono (show _ ≤ A by trop [hA, h.pos, hl, hk])
  refine (hd'.add (h.dx_spin hf j)).congr ?_
  filter_upwards [hf.jet.reg.eventually] with q hq
  have hc : HasRegularDerivAlongAt q (0, asymptoticUnitVec j) (fun y => k * y.2 2 - ω * y.1) l := by
    jets
    simp [l]
  change wave _ * shapeVel _ _ _ j = _
  rw [shapeVel, ite_eq_right hm]
  have hdq := carrier_slice hq hc
  rw [neg_sub] at hdq
  refine Eq.trans ?_ hdq
  have hv :
      (fun v : AsymptoticVector3 => spin m v * phased ω k G (q.1, v 2, area v)) =
      (fun v => wave (k * v 2 - ω * q.1) * F (q.1, v)) :=
    funext fun _ => mul_left_comm ..
  rw [hv]
  rfl

theorem demod_partial (h : Grid p t r d) (hk : ‖k‖ * r ≤ 1)
    (hg : JetBound (scale t r d) G (polar p) (A * r)) {v : 𝓡 × 𝓡}
    (hv : ‖v.1‖ ≤ 1) (hv' : ‖v.2‖ ≤ 1) :
    JetBound (scale t r d) (stripPhase ω k fun q =>
      dirDerivWithin univ v (fun y => phased ω k G (q.1, y)) q.2) (polar p) A := by
  have hd := (JetBound.const (cI * ((k * v.1 : 𝓡) : 𝓒))).mul hg
  have hs := jet_spend h.pos hg (v := (0, v)) fun c hc => by
    exact ⟨show ‖c • (0 : 𝓡)‖ ≤ t by simpa using h.time,
      show ‖c * v.1‖ ≤ d by trop [hc, hv, h.fits],
      show ‖c * v.2‖ ≤ r by trop [hc, hv']⟩
  have hA := nonneg_of_mul_nonneg_left hg.nonneg h.pos
  refine ((hd.add hs).mono (max_le (by trop [hA, h.pos, hv, hk]) le_rfl)).congr ?_
  filter_upwards [hg.reg.eventually] with q hq
  have hφ : HasRegularDerivAlongAt q (0, v) (fun x => k * x.2.1 - ω * x.1) (k * v.1) := by
    jets
    simp
  have eq := carrier_slice hq hφ
  rw [neg_sub] at eq
  exact eq

theorem shape_zero (h : Grid p t r d) (hk : ‖k‖ * r ≤ 1)
    (hg : JetBound (scale t r d) G (polar p) (A * r)) :
    Clear (axes t r d) ω k (shaped 0 (phased ω k G)) p A := by
  let H := phased ω k G
  have hz := h.pull (demod_partial (ω := ω) h hk hg (v := (1, 0)) (by simp) (by simp))
  have ha := h.pull (demod_partial (ω := ω) h hk hg (v := (0, 1)) (by simp) (by simp))
  have hz' := (((SpinJet.const (-1 / 2)).mul hz).mono (show _ ≤ A by simp))
  have hH : JetBound (scale t r d) (stripPhase ω k H) (polar p) A := by
    rw [strip_phased]
    have hA := nonneg_of_mul_nonneg_left hg.nonneg h.pos
    exact hg.mono (by trop [hA, h.pos, h.small])
  have hzEq (w x y : 𝓒) : w * (-x / 2 * y) = -1 / 2 * (w * x) * y := by ring
  have haEq (w x y a : 𝓒) : w * (x + a * y) = w * x + a * (w * y) := by ring
  intro j
  fin_cases j
  · exact ((hz'.mul h.spinX).mono (mul_one _).le).congr
      (Eventually.of_forall fun _ => hzEq ..)
  · exact ((hz'.mul h.spinY).mono (mul_one _).le).congr
      (Eventually.of_forall fun _ => hzEq ..)
  · exact ((h.pull hH).add ((h.spin_area.mul ha).mono (one_mul _).le)).congr
      (Eventually.of_forall fun _ => haEq ..)

theorem shaped_clear (h : Grid p t r d) (hk : ‖k‖ * r ≤ 1) (m)
    {H} (hg : JetBound (scale t r d) (stripPhase ω k H) (polar p) (A * r)) :
    Clear (axes t r d) ω k (shaped m H) p A := by
  rw [show H = phased ω k (stripPhase ω k H) by
    funext q; simp [phased, stripPhase, ← mul_assoc, ← wave_add]]
  by_cases hm : m = 0
  · subst m; exact shape_zero h hk hg
  exact shape_nonzero h hk hm hg

end

end HarmonicTransfer.Bore.Sound

end

end OAI.MathematicalPhysics.NavierStokes
