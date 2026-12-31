module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Beam.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFHuntBoxes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackAPITubeAlgebra

/-!
# Multiplier kernels

Proofs for `ThroughBoxTheory`. In particular we check that the kernel
written as a spinor multiplier with an angular regularization gives, in the
limit, the paired interaction written using `Through.oval`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Pack ZoomCalc
open scoped ComplexConjugate

variable [Zoom] {a : Duo → K} {x y w z : Rad} {p : ℝ}

/-! ## Forms given by a multiplier -/

lemma duoBox_eq (a : Duo → K) (x y w z : Rad) :
    duoBox a x y w z =
      ∫ᶻ p, a p • (kip (w p.1) (x p.1) * kip (z p.2) (y p.2)) := by
  unfold duoBox kip2
  apply integralZ_congr
  intro p _; dsimp only
  rw [kip_real_right]
  congr 1
  simp only [kip_pi, pair, kip_kc, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm]

namespace DuoBox

def data (a : Duo → K) (x y w z : Rad) (p : Duo) : KC :=
  a p • (kip (w p.1) (x p.1) * kip (z p.2) (y p.2))

lemma support (hx : RadBand p x) (hy : RadBand p y) (q : Duo)
    (ne : data a x y w z q ≠ 0) :
    Price (-p) q := by
  have ex : x q.1 ≠ 0 := by rintro e; exact ne (by simp [data, e])
  have ey : y q.2 ≠ 0 := by rintro e; exact ne (by simp [data, e])
  exact ⟨hx.band.support _ ex, hy.band.support _ ey⟩

lemma lifts_data (ha : Lifts a) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) :
    Lifts (data a x y w z) :=
  ha.smul
    (((LiftsOn.id.fst.post hw.ess.1.lifts).kip (.post (.fst .id) hx.ess.1.lifts)).mul
    ((LiftsOn.id.snd.post hz.ess.1.lifts).kip (.post (.snd .id) hy.ess.1.lifts)))

lemma both (hx : RadNice x) (hy : RadNice y) :
    ∃ p, 0 ≤ p ∧ RadBand p x ∧ RadBand p y := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨max (max p q) 0, le_max_right .., hp.mono ((le_max_left ..).trans (le_max_left ..)),
    hq.mono ((le_max_right ..).trans (le_max_left ..))⟩

variable [IntegrationTheory]

lemma integ (ha : Lifts a) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) :
    IntegrableZ (data a x y w z) volumeZ := by
  obtain ⟨p,_,bx,by'⟩ := both hx hy
  exact integrableZ_volumeZ.mpr ⟨lifts_data ha hx hy hw hz,_,support bx by'⟩

lemma dup (ha : Lifts a) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) :
    duoBox a x y w z = ∫ᶻ q, ∫ᶻ v, data a x y w z (q,v) :=
  (duoBox_eq ..).trans (volumeZ_prod (integ ha hx hy hw hz))

lemma swap [GenericAPI.FubiniTheory] (ha : Lifts a) (hs : ∀ p : Duo, a p.swap = a p)
    (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z) :
    duoBox a x y w z = duoBox a y x z w := by
  rw [dup ha hx hy hw hz, dup ha hy hx hz hw, integralZ_swap]
  · exact integralZ_congr' fun v _ => integralZ_congr' fun q _ => by
      dsimp only [data]; rw [← hs (v,q), Prod.swap_prod_mk, mul_comm]
  · exact (lifts_data ha hx hy hw hz).mono (Set.subset_univ _)
  · rw [volumeZ_set, Set.univ_prod_univ]
    exact (integ ha hx hy hw hz).boundSupport.hasCompactSupport

omit [IntegrationTheory] in
lemma herm (a : Duo → K) (x y w z : Rad) :
    conj (duoBox a x y w z) = duoBox a w z x y := by
  rw [duoBox_eq, duoBox_eq, conj_integralZ]
  exact integralZ_congr' fun p _ => by
    simp only [KC.smul_def, map_mul, KC.conj_ofK, kip_conj_symm]

lemma support_family {A R X B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R] [Zero B]
    {f : X → A → B} {s : Set X}
    (h : ∀ t ∈ s, ∀ v, f t v ≠ 0 → Price p v) :
    SupportFamilyZ f s Set.univ := by
  classical
  let g (v : A) : K := if Price p v then 1 else 0
  have sg : BoundSupportZ g := ⟨p,fun v ne => by
    by_contra np
    exact ne (ite_eq_right np)⟩
  obtain ⟨u,c,su,in_u⟩ := sg.hasCompactSupport
  exact ⟨u,c,su,fun t ht v hv ne => in_u v hv (by
    rw [show g v = 1 from ite_eq_left (h t ht v ne)]; exact one_ne_zero)⟩

variable [GenericAPI.FubiniTheory]

lemma dual (ha : Lifts a) (hx : RadNice x) (hy : RadNice y) (hz : RadNice z) :
    ∃ b : Rad, Lifts b ∧ ∀ w, RadNice w → duoBox a x y w z = kip2 w b := by
  let g (u : Sp) := ∫ᶻ v, a (u,v) • kip (z v) (y v)
  have lg : Lifts g := by
    refine LiftsOn.integralZ ((ha.smul
      ((LiftsOn.id.snd.post hz.ess.1.lifts).kip (.post (.snd .id) hy.ess.1.lifts))).mono
      (Set.subset_univ _)) ?_
    rw [volumeZ_set]
    obtain ⟨p,hp⟩ := hy
    refine support_family fun u _ v ne => hp.band.support v fun e => ne (by simp [e])
  refine ⟨_,lg.smul hx.ess.1.lifts,fun w hw => ?_⟩
  rw [dup ha hx hy hw hz]
  refine integralZ_congr' fun u _ => ?_
  dsimp only [data, g]
  rw [kip_smul_right, ← integralZ_mul_const_c]

  exact integralZ_congr' fun v _ => by rw [smul_mul_assoc, mul_comm]

lemma core (ha : Lifts a) (hs : ∀ p : Duo, a p.swap = a p) :
    BoxCore (duoBox a) := by
  apply BoxCore.build (swap ha hs) (fun _ _ _ _ => herm ..) (dual ha)
  · intro X R _ U x y w z p hx hy hw hz lx ly lw lz
    simp only [duoBox_eq]
    apply LiftsOn.integralZ
    · exact (LiftsOn.id.snd.post ha).smul
        (((lw.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ h => h.1)).kip
          (lx.comp (.pair (.fst .id) (.fst (.snd .id))) (fun _ h => h.1))).mul
        ((lz.comp (.pair (.fst .id) (.snd (.snd .id))) (fun _ h => h.1)).kip
          (ly.comp (.pair (.fst .id) (.snd (.snd .id))) (fun _ h => h.1))))
    · rw [volumeZ_set]
      exact support_family fun t ht => support (hx t ht) (hy t ht)
  · intro x y w z p hx hy hw hz ax ay aw az
    simp only [duoBox_eq]
    apply arc_integralZ
    · exact fun q _ => (Arc.const _).smul
        (((aw.apply _).bilinear (ax.apply _) kipLinear).mul
          ((az.apply _).bilinear (ay.apply _) kipLinear))

    · exact fun t ht =>
        integ ha (hx t ht).nice (hy t ht).nice (hw t ht).nice (hz t ht).nice

lemma laws (ha : Lifts a) (hs : ∀ p : Duo, a p.swap = a p) :
    BoxLaws (duoBox a) where
  core := core ha hs
  overlap {x y w z} _ _ _ _ ne := by
    by_contra! h
    have zero (q : Duo) : kip (w q.1) (x q.1) = 0 := by
      rw [kip_pi]
      exact Finset.sum_eq_zero fun i _ => by
        by_cases e : x q.1 i = 0
        · simp [e]
        · simp [h q.1 i e]
    apply ne
    rw [duoBox_eq]
    simp [zero]

lemma diag_laws' [AFTheory] : BoxLaws diagBox :=
  laws ((LiftsOn.pair (.const 0) .id).post lifts_afWeight)
    (fun q => by rw [afWeight, detSq_swap]; rfl)

end DuoBox

/-! ## The regularized through form -/

namespace ThroughBox

def sky (ε : K) (p : KS2 × KS2) : K := Through.kernel ε (p.1.1 ⬝ᵥ p.2.1)

variable {ε : K}

lemma lifts_sky (he : 0 < ε) : Lifts (sky ε) :=
  Beam.lifts_zonal (Beam.lifts_kernel he)

lemma lifts_weight (he : 0 < ε) : Lifts (throughWeight ε) := by
  obtain ⟨d,hd⟩ := liftsOn_dir
  obtain ⟨e,he'⟩ := lifts_erg
  obtain ⟨s,hs⟩ := lifts_sky he
  refine ⟨fun q => e q.1 * e q.2 * s (d q.1,d q.2), fun p hp q h => ?_⟩
  have hmul := ((he' trivial h.fst).mul (he' trivial h.snd)).mul
    (hs trivial ((KSph.reads_of (d q.1)).pair (KSph.reads_of (d q.2))))
  have e0 : erg 0 = 0 := by simp [erg]
  have eq : throughWeight ε p =
      erg p.1 * erg p.2 * sky ε (KSph.of (d q.1),KSph.of (d q.2)) := by
    change erg p.1 * erg p.2 * sky ε (Pack.dir _, Pack.dir _) = _
    by_cases z1 : p.1 = 0
    · simp only [z1,e0,zero_mul]
    by_cases z2 : p.2 = 0
    · simp only [z2,e0,mul_zero,zero_mul]
    rw [(hd z1 h.fst).uniq (KSph.reads_of _), (hd z2 h.snd).uniq (KSph.reads_of _)]
  exact eq.symm ▸ hmul

lemma swap_weight (ε : K) (q : Duo) :
    throughWeight ε q.swap = throughWeight ε q := by
  unfold throughWeight; rw [mul_comm (erg q.1), dotProduct_comm]; rfl

section

variable [MomentTheory]

lemma dens (hx : RadNice x) (hw : RadNice w) : Lifts (mρ x w) := by
  obtain ⟨_,hp,bx,bw⟩ := DuoBox.both hx hw
  exact (dens_laws.regular hp bx bw).liftsOn

lemma moments (hx : RadNice x) (hw : RadNice w) {g : KS2 → KC} (hg : Lifts g) :
    (∫ᶻ q, g (Pack.dir q) * (erg q • kip (w q) (x q))) =
    ∫ᶻ v, g v * mρ x w v ∂kProb2 := by
  obtain ⟨_,_,bx,bw⟩ := DuoBox.both hx hw
  exact angVal_int (energyWt_angBand (kip_angBand bx bw)) hg

variable [Through] [ThroughTheory]

lemma through (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z) :
    throughBox x y w z =
      ∫ᶻ v, Through.oval (mρ y z) v * mρ x w v ∂kProb2 := by
  rw [← moments hx hw (Through.oval_lifts (dens hy hz))]
  exact integralZ_congr' fun q _ => by
    unfold mADens
    rw [kip_real_right, kip_smul_right, mul_smul_comm]

end

def reg (ε : K) (ρ : KS2 → KC) (v : KS2) : KC :=
  ∫ᶻ u, sky ε (v,u) • ρ u ∂kProb2

section
variable [KAreaRender] [GenericTheory]

lemma lifts_reg (he : 0 < ε) {ρ : KS2 → KC} (h : Lifts ρ) :
    Lifts (reg ε ρ) :=
  .integralZ_finite (((lifts_sky he).smul (.post (.snd .id) h)).mono (Set.subset_univ _))

variable [MomentTheory] [IntegrationTheory]

lemma duo (he : 0 < ε) (hx : RadNice x) (hy : RadNice y)
    (hw : RadNice w) (hz : RadNice z) :
    duoBox (throughWeight ε) x y w z =
      ∫ᶻ v, reg ε (mρ y z) v * mρ x w v ∂kProb2 := by
  rw [DuoBox.dup (lifts_weight he) hx hy hw hz, ← moments hx hw (lifts_reg he (dens hy hz))]
  refine integralZ_congr' fun q _ => ?_
  let g (v : KS2) : KC := sky ε (Pack.dir q,v)
  have hg : Lifts g :=
    ((LiftsOn.pair (.const _) .id).post (lifts_sky he)).ofK
  dsimp only [reg]
  simp only [KC.smul_def]
  change _ = (∫ᶻ v, g v * mρ y z v ∂kProb2) * _
  rw [← moments hy hz hg, ← integralZ_mul_const_c]
  refine integralZ_congr' fun u _ => ?_
  simp only [g, sky, DuoBox.data, throughWeight, KC.smul_def, KC.ofK_mul]
  ring

variable [Through] [ThroughTheory]

lemma approx (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z)
    (p : ℝ) :
    ∃ q : ℝ, ∀ ε : K, 0 < ε → Price q ε →
      Price p (duoBox (throughWeight ε) x y w z - throughBox x y w z) := by
  have compact : CompactZ (Set.univ : Set KS2) := MeasureZ.Finite.compact_set (μ := kProb2)
  obtain ⟨a,ha⟩ := compact.exists_price_image (dens hx hw)
  obtain ⟨b,hb⟩ := compact.exists_price_image (dens hy hz)
  obtain ⟨q,hq⟩ := exists_gt (max 0 (p-a-b))
  obtain ⟨qp,pq⟩ := max_lt_iff.mp hq
  refine ⟨q,fun ε he pe => ?_⟩
  rw [duo he hx hy hw hz, through hx hy hw hz, ← integralZ_sub]
  have mass : Price 0 kProb2.mass := by rw [kProb_mass]; exact .one
  refine (price_integralZ_finite (q := b+q+a) mass
    (((lifts_reg he (dens hy hz)).mul (dens hx hw)).sub
      ((Through.oval_lifts (dens hy hz)).mul (dens hx hw)))
    (fun v _ => ?_)).mono (by linarith)
  have err : Price (b+q) (Through.oval (mρ y z) v - reg ε (mρ y z) v) :=
    Through.oval_error (dens hy hz) (fun u => hb u trivial) qp he pe v
  rw [← sub_mul, ← neg_sub]
  exact err.neg.mul (ha v trivial)

open Filter

lemma limit (hx : RadNice x) (hy : RadNice y) (hw : RadNice w) (hz : RadNice z) :
    LimZ atTop (fun p => duoBox (throughWeight (mon p)) x y w z) (throughBox x y w z) :=
  fun p =>
    let ⟨q,h⟩ := approx hx hy hw hz p
    (eventually_ge_atTop q).mono fun r hr => h (mon r) (mon_pos r) ((Price.mon r).mono hr)

end

/-! ## Parameter liftability

`oval_liftsOn` asks for a family with a common price, which we can arrange
by normalizing using the norms of the two slots.
-/

section

def gain (x : Rad) : KC := ((1 + knorm2 x)⁻¹ : K)

lemma den_pos (x : Rad) : 0 < 1 + knorm2 x :=
  add_pos_of_pos_of_nonneg one_pos (knorm2_nonneg _)

lemma gain_ne (x : Rad) : gain x ≠ 0 := by rw [gain, Ne, KC.ofK_eq_zero]; exact inv_ne_zero (den_pos x).ne'

lemma norm_gain (x : Rad) : Price 0 (knorm2 (gain x • x)) := by
  refine Price.one.of_abs_le ?_
  rw [abs_one, abs_of_nonneg (knorm2_nonneg _), knorm2_smul, gain,
    KC.abs_ofK, abs_of_pos (inv_pos.mpr (den_pos x)), inv_mul_le_iff₀ (den_pos x), mul_one]
  exact le_add_of_nonneg_left zero_le_one

variable [KIPTheory]

lemma lifts_gain {X R : Type} [Reps X R] {x : X → Rad} {s : Set X}
    (hx : ∀ t ∈ s, RadBand p (x t)) (lx : LiftPacket x s) :
    LiftsOn (fun t => gain (x t)) s :=
  .ofK (.inv (.add (.const _) (liftsOn_knorm2 (lx.mono fun _ h => h.1)
    (fun t ht => (hx t ht).band.support))) (fun _ _ => (den_pos _).ne'))

variable [MomentTheory]

lemma price_gain (p : ℝ) :
    ∃ q, ∀ {x y}, RadBand p x → RadBand p y →
      Price q ((gain x * conj (gain y)) • mρ x y) := by
  let c := 0 - Nat.card (Cart.Index Sp) * p / 2
  refine ⟨c+c-100*max p 0, fun {x y} hx hy => ?_⟩
  have x' := hx.smul (gain x)
  have y' := hy.smul (gain y)
  have eq : mρ (gain x • x) (gain y • y) = _ :=
    (dens_laws.lin_left y'.nice).smul hx.nice _
  rw [mul_smul, ← (dens_laws.anti_right hx.nice).smul hy.nice, ← eq]
  exact dens_laws.price (le_max_right ..)
    (x'.mono (le_max_left ..)) (y'.mono (le_max_left ..))
    (KIPTheory.price_of_price_knorm2 x'.band (norm_gain _))
    (KIPTheory.price_of_price_knorm2 y'.band (norm_gain _))

variable [Through] [ThroughTheory]

lemma oval_lifts {X R : Type} [Reps X R] {x y : X → Rad} {s : Set X}
    (hx : ∀ t ∈ s, RadBand p (x t)) (hy : ∀ t ∈ s, RadBand p (y t))
    (lx : LiftPacket x s) (ly : LiftPacket y s) :
    LiftsOn (fun q => Through.oval (mρ (x q.1) (y q.1)) q.2) (s ×ˢ Set.univ) := by
  let g t := gain (x t) * conj (gain (y t))
  have ne t : g t ≠ 0 := mul_ne_zero (gain_ne _) (by simp [gain_ne])
  have lg : LiftsOn (fun q : X × KS2 => g q.1) (s ×ˢ Set.univ) :=
    ((lifts_gain hx lx).mul (lifts_gain hy ly).conj).comp (.fst .id) (fun _ h => h.1)
  obtain ⟨r,hr⟩ := price_gain p
  refine ((lg.inv (fun _ _ => ne _)).smul
    (Through.oval_liftsOn (ρ := fun t => g t • mρ (x t) (y t))
      (lg.smul ((dens_laws.lifts hx hy lx ly).mono fun _ h => h.1))
      (fun t ht => hr (hx t ht) (hy t ht)))).congr ?_
  intro q h
  dsimp only
  rw [Through.oval_smul (dens (hx _ h.1).nice (hy _ h.1).nice), Pi.smul_apply,
    inv_smul_smul₀ (ne _)]

end

variable [Through] [ThroughTheory] [MomentTheory]

lemma dual (hx : RadNice x) (hy : RadNice y) (hz : RadNice z) :
    ∃ b : Rad, Lifts b ∧ ∀ w, RadNice w → throughBox x y w z = kip2 w b := by
  refine ⟨_,?_,fun _ _ => rfl⟩
  obtain ⟨p,hp,by',bz⟩ := DuoBox.both hy hz
  obtain ⟨q,bx⟩ := hx
  let r := max p q
  have hr : 0 ≤ r := hp.trans (le_max_left ..)
  have h := Through.oval_reg (by positivity) (dens_laws.regular hr
    (by'.mono (le_max_left ..)) (bz.mono (le_max_left ..)))
  have hq : q ≤ 2*r := (le_max_right p q).trans (by linarith only [hr])
  exact (dens_laws.act_rad (by positivity) h (bx.mono hq)).nice.ess.1.lifts

variable [KAreaRender] [GenericTheory] [IntegrationTheory] [ArcTheory] [KIPTheory]

lemma core : BoxCore throughBox := by
  apply BoxCore.build _ _ dual

  · intro X R _ U x y w z p hx hy hw hz lx ly lw lz
    refine LiftsOn.congr (f := fun t =>
      ∫ᶻ u, Through.oval (mρ (y t) (z t)) u * mρ (x t) (w t) u ∂kProb2)
      (.integralZ_finite ((oval_lifts hy hz ly lz).mul
        ((dens_laws.lifts hx hw lx lw).mono fun _ h => h.1))) ?_
    exact fun t ht => (through (hx t ht).nice (hy t ht).nice (hw t ht).nice (hz t ht).nice).symm
  · intro x y w z p hx hy hw hz ax ay aw az
    exact arc_of_limZ
      (.of_forall fun r => (DuoBox.core (lifts_weight (mon_pos r)) (swap_weight _)).arc
        hx hy hw hz ax ay aw az)
      (fun t h => limit (hx t h).nice (hy t h).nice (hw t h).nice (hz t h).nice)
  · intro x y w z hx hy hw hz
    exact ((limit hx hy hw hz).congr (.of_forall fun r =>
      DuoBox.swap (lifts_weight (mon_pos r)) (swap_weight _) hx hy hw hz)).uniq (limit hy hx hz hw)
  · intro x y w z hx hy hw hz
    symm
    refine (limit hw hz hx hy).uniq (fun p => ((limit hx hy hw hz) p).mono fun r hr => ?_)
    dsimp only
    rw [← DuoBox.herm, ← map_sub]
    exact hr.conj

lemma laws : BoxLaws throughBox where
  core := core
  overlap {x y w z} hx hy hw hz ne := by
    by_contra h
    refine ne ((limit hx hy hw hz).uniq ((LimZ.const 0).congr (.of_forall fun r => ?_)))
    exact (not_ne_iff.mp (fun hr => h
      ((DuoBox.laws (lifts_weight (mon_pos r)) (swap_weight _)).overlap hx hy hw hz hr))).symm

end ThroughBox

omit [Zoom] in
lemma makeThroughBoxTheory
    [Through] [ThroughTheory] [MomentTheory] [AFTheory] [KBridgeTheory]
    [GenericTheory] [IntegrationTheory] [ArcTheory] [KIPTheory] :
    ThroughBoxTheory where
  through_laws := ThroughBox.laws
  diag_laws := DuoBox.diag_laws'
  throughBox_approx := ThroughBox.approx

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeThroughBoxTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
