module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Frame.Dateline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.KCoreMode

/-!
# Finishing the fixture of pins for the fan

Yaw projection in the spinor plane and implications for localization
of the polar seam profiles. Construction of pins and exact transceiver
laws. Applying the yaw results to the basis furnished by the Hermite
modes. Provider file for `Rotor` and `FixtureTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Frame

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## Yaw projection to perches

For the basis properties of the fan. Use simultaneous axial and helicity
projection of a coherent state. It sees the coherent overlaps against
the wave in the corresponding character space; and lies in a foot-scale
neighborhood of one yaw orbit.

* Exclusion around the ground torus by projecting to a character
  obtained by Fourier uniqueness. The energy of the projection puts that
  character in the fan (`hit_nest`).
* Resolving the oscillator radius: the projected coherent state is
  localized also in seam normals. Thus coherent overlap of two shawls
  implies foot-scale overlap of their normal coherent supports
  (`shawl_brush`).
* Absence of coherent support near the plane if orthogonal to the
  narrow subspace (`hit_local`).
* Also: orthogonality of rays and parity, averaging closure.
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [Kinematics] [TubeTheory] [PolarTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

variable {a d : Y → KC} {A D : Chords}

variable [FourierTheory]

private theorem mode_found {f : K → KC} (l : Lifts f) (p : PeriodicAngle f)
    (ne : f 0 ≠ 0) : ∃ m, IntK m ∧ modeZ f m ≠ 0 := by
  by_contra! no
  have eq : (fun x => f (2*K.pi*x)) = fun _ => 0 := by
    refine FourierTheory.fourierCoeffZ_inj (((LiftsOn.const _).mul .id).post l)
      (periodicAngle_iff.mp p) (.const _) (by unfold PeriodicZ; intros; rfl) ?_
    intro m hm
    simp only [fourierCoeffZ_apply,smul_zero,integralZ_zero]
    rw [← no _ (cartInt_k.mp hm),modeZ,circleZ_eq_unitZ
      (((((LiftsOn.const _).mul .id).neg.phase).smul l).restrict _)]
    refine integralZ_congr (fun x _ => ?_)
    simp [waveZ,KC.wave,mul_left_comm _ m]
  exact ne (by simpa using congrFun eq 0)

abbrev Dial := K × K

def orbit (d : Dial) (t : K) := yaw (d.1*t) (d.2*t)

theorem orbit_add (d t u z) : orbit d (t+u) z = orbit d t (orbit d u z) := by
  simp only [orbit,mul_add,yaw_add]

theorem orbit_zero (d z) : orbit d 0 z = z := by simp [orbit,yaw_zero]

abbrev Voice := Sp → KC

def Solo (d : Dial) (m : K) (f : Voice) : Prop :=
  ∀ t z, f (orbit d t z) = KC.phase (m*t) * f z

def Loops (d : Dial) (f : Voice) : Prop :=
  ∀ z, PeriodicAngle (fun t => f (orbit d t z))

def scan (d : Dial) (m : K) (f : Voice) : Voice :=
  fun z => modeZ (fun t => f (orbit d t z)) m

theorem orbit_lifts {T R : Type} [Reps T R] {S : Set T} {t : T → K} {z : T → Sp}
    (d) (lt : LiftsOn t S) (lz : LiftsOn z S) :
    LiftsOn (fun u => orbit d (t u) (z u)) S :=
  lifts_yaw (.mul (.const _) lt) (.mul (.const _) lt) lz

variable {δ ε : Dial} {f g : Voice} {m : K} {Z W : Zond}

theorem scan_solo (hf : SoftZ f) (hp : Loops δ f) (hm : IntK m) :
    Solo δ m (scan δ m f) := by
  intro t z
  simpa only [scan,orbit_add] using modeZ_translate (hp z)
    ((orbit_lifts δ .id (.const _)).post hf.lifts) t hm

theorem Solo.scan (h : Solo δ m f) (ε u) : Solo δ m (scan ε u f) := by
  intro t z
  have eq (a) : f (orbit ε a (orbit δ t z)) = KC.phase (m*t) * f (orbit ε a z) := by
    rw [← h]
    simp only [orbit,← yaw_add,add_comm]
  simp only [Frame.scan,eq]
  exact modeZ_smul ..

def tray (δ : Dial) (m : K) (f : Voice) (t : K) : Voice :=
  KC.phase (-(m*t)) • (f ∘ orbit δ t)

private theorem tray_band (hf : Band s f) (δ m t) : Band s (tray δ m f t) :=
  ((orth_yaw _ _).band_comp hf).const_smul (KC.phase (-(m*t)))

private theorem tray_lifts (hf : SoftZ f) (δ m) : LiftPacket (tray δ m f) Set.univ :=
  .smul (.phase (.neg (.mul (.const _) (.fst .id))))
    ((orbit_lifts δ (.fst .id) (.snd .id)).post hf.lifts)

private theorem family_finite {T R α B : Type} [Reps T R] [Zero B]
    {μ : MeasureZ T} [μ.Finite] {F : α → T → B} {S : Set α} :
    SupportFamilyZ F S μ.set :=
  ⟨_,MeasureZ.Finite.compact_set,Set.Subset.rfl,fun _ _ _ ht _ => ht⟩

theorem scan_soft (hf : SoftZ f) (δ m) : SoftZ (scan δ m f) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,phaseBand_integralZ (μ := circleZ) (fun t _ => tray_band hp δ m t)
    ((tray_lifts hp.softZ δ m).mono (fun _ _ => trivial)) family_finite⟩

theorem scan_ip (hf : SoftZ f) (hg : SoftZ g) (δ m) :
    kip2 g (scan δ m f) = modeZ (fun t => kip2 g (f ∘ orbit δ t)) m := by
  obtain ⟨p,hp⟩ := hf
  have h := kip2_integralZ (μ := circleZ) hg.lifts
    ((tray_lifts hp.softZ δ m).mono (fun _ _ => trivial))
    ((supportFamilyZ_of_phaseBand (fun t _ => tray_band hp δ m t)).uncurry family_finite)
  simp only [tray,kip2_smul_right] at h
  exact h

theorem scan_ip_eq (hf : SoftZ f) (hg : SoftZ g) (solo : Solo δ m g) :
    kip2 g (scan δ m f) = kip2 g f := by
  have eq (t) : KC.phase (-(m*t)) • kip2 g (f ∘ orbit δ t) = kip2 g f := by
    have h : KOrth (orbit δ t) := orth_yaw _ _
    have a := h.kip2_comp hg hf
    rw [show g ∘ orbit δ t = _ from funext (solo t)] at a
    change kip2 (KC.phase (m*t) • g) _ = _ at a
    rw [kip2_smul_left,KC.conj_phase] at a
    exact a
  rw [scan_ip hf hg]
  simp only [modeZ,eq,circleZ_const]

theorem scan_eye (hf : SoftZ f) (h : eye (scan δ m f) Z ≠ 0) :
    ∃ W, eye f W ≠ 0 ∧ Brush Z W := by
  rw [eye_scalar,kwin] at h
  change kip2 (seed Z) _ ≠ 0 at h
  rw [scan_ip hf (soft_seed Z),modeZ] at h
  obtain ⟨t,_,ht⟩ := someIntegral h
  have o : KOrth (orbit δ t) := orth_yaw _ _
  refine ⟨(orbit δ t Z.1,orbit δ t Z.2), ?_, Brush.symm ⟨δ.1*t,δ.2*t,?_,?_⟩⟩
  · rw [← eye_orth o hf,eye_scalar]
    exact right_ne_zero_of_smul ht
  all_goals simp [orbit,Price.zero]

theorem scan_found (hf : SoftZ f) (hg : SoftZ g) (lp : Loops δ f) (h : kip2 g f ≠ 0) :
    ∃ m, IntK m ∧ kip2 g (scan δ m f) ≠ 0 := by
  simp only [scan_ip hf hg]
  obtain ⟨p,hp⟩ := hg
  refine mode_found
    (liftsOn_kip2 ((LiftsOn.id.snd).post hp.lifts)
      ((orbit_lifts δ (.fst .id) (.snd .id)).post hf.lifts)
      (fun _ _ _ ne _ => hp.support _ ne)) ?_ ?_
  · intro t j hj; exact congrArg (kip2 g) (funext (fun z => lp z t hj))
  · simpa [Function.comp_def,orbit_zero] using h

abbrev az : Dial := (1,0)
abbrev spinD : Dial := (0,1)

theorem orbit_az (t z) : orbit az t z = spin (KS3.az t) z := by
  simp [orbit,yaw,phase_zero]

theorem orbit_spin (t z) : orbit spinD t z = phase t z := by
  simp [orbit,yaw,spindle]

theorem spin_loop (f) : Loops spinD f := by
  intro z t j hj
  dsimp only; rw [orbit_spin,orbit_spin,phase_eq_spC,PeriodicAngle.phase t hj]
  rfl

variable {e : Fin 2}

theorem half_winding (e) : IntK (winding e / 2) := by
  fin_cases e <;> norm_num [winding]
  · exact (IntK.natCast 2).neg
  · exact IntK.natCast 2

theorem win_int (e) : IntK (winding e) := by
  fin_cases e <;> norm_num [winding]
  · exact (IntK.natCast 4).neg
  · exact IntK.natCast 4

theorem az_loop (s : Solo spinD (winding e) f) : Loops az f := by
  intro z t j hj
  have eq (w) : orbit az (2*K.pi*j) w = orbit spinD (j*K.pi) w := by
    rw [orbit_az,spindle,orbit_spin,phase_iy,
      show 2*K.pi*j/2=j*K.pi by ring,K.sin_int_mul_pi hj,zero_smul,zero_smul]
  dsimp only
  rw [add_comm,orbit_add,eq,s,
    show winding e * (j*K.pi) = winding e / 2 * j * (2*K.pi) by ring,
    KC.phase_int_mul_two_pi ((half_winding _).mul hj),one_mul]

def chime (Z : Zond) (e : Fin 2) := scan spinD (winding e) (seed Z)
def beacon (Z : Zond) (e : Fin 2) (m : K) : Rad :=
  fun z j => if j = e then scan az m (chime Z e) z else 0

theorem chime_solo (Z e) : Solo spinD (winding e) (chime Z e) :=
  scan_solo (soft_seed _) (spin_loop _) (win_int _)

theorem chime_soft (Z e) : SoftZ (chime Z e) := scan_soft (soft_seed _) _ _

theorem beacon_ess (Z e m) : ess (beacon Z e m) := by
  constructor
  · refine SoftZ.pi ?_
    intro j
    by_cases h : j=e
    · simp only [beacon, ite_eq_left h]; exact scan_soft (chime_soft _ _) _ _
    · simp only [beacon, ite_eq_right h]; exact SoftZ.zero
  · intro t z j
    rw [beacon,beacon]
    split
    · subst j
      simpa only [orbit_spin] using (chime_solo Z e).scan az m t z
    · rw [mul_zero]

theorem beacon_ax (Z e) (hm : IntK m) : axial m (beacon Z e m) := by
  intro t
  funext z j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,rspin,beacon,beacon]
  split
  · have a := scan_solo (chime_soft Z e) (az_loop (chime_solo Z e)) hm
    rw [← KS3.az_neg,← orbit_az,a,← mul_assoc,← KC.phase_add,mul_neg,
      mul_comm t,add_neg_cancel,KC.phase_zero,one_mul]
  · rw [mul_zero]

theorem seed_eye (h : eye (seed Z) W ≠ 0) : Price 0 (W-Z) := by
  rw [eye_scalar,seed,softZ_kVac.kwin_weylShift_right softZ_kVac] at h
  simpa only [neg_zero] using (band_kVac.kwin band_kVac).support _ (right_ne_zero_of_mul h)

theorem beacon_brush (h : eye (beacon Z e m) W ≠ 0) : Brush W Z := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [eye_apply] at hj
  by_cases eq : j=e
  · simp only [beacon,ite_eq_left eq] at hj
    obtain ⟨V,a,b⟩ := scan_eye (chime_soft _ _) hj
    obtain ⟨U,c,d⟩ := scan_eye (soft_seed Z) a
    exact (b.trans d).trans (Brush.near (seed_eye c))
  · simp [beacon,eq,eye,integralZ_zero] at hj

theorem kip_beacon (x Z e m) :
    kip2 x (beacon Z e m) = kip2 (fun z => x z e) (scan az m (chime Z e)) := by
  rw [kip2_pi,Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · simp [beacon]
  intro j _ ne
  simp [beacon,ne,kip2,kip_zero_right,integralZ_zero]

theorem kip_chime (hx : ess x) (Z e) :
    kip2 (fun z => x z e) (chime Z e) = conj (view x Z e) := by
  change _ = conj (kip2 (seed Z) _)
  rw [kip2_conj_symm]
  exact scan_ip_eq (soft_seed Z) (hx.1.apply e)
    (fun t z => by rw [orbit_spin]; exact hx.2 t z e)

theorem found_beacon (hx : ess x) (h : view x Z ≠ 0) :
    ∃ e m, IntK m ∧ kip2 x (beacon Z e m) ≠ 0 := by
  obtain ⟨e,ne⟩ := Function.ne_iff.mp h
  refine ⟨e,?_⟩
  simp only [kip_beacon]
  exact scan_found (chime_soft ..) (hx.1.apply e) (az_loop (chime_solo _ _))
    (by rw [kip_chime hx]; exact (map_ne_zero _).mpr ne)

theorem hit_beacon (hx : ess x) (ax : axial m x) (h : view x Z ≠ 0) :
    ∃ e, kip2 x (beacon Z e m) ≠ 0 := by
  obtain ⟨e,ne⟩ := Function.ne_iff.mp h
  have s : Solo az m (fun z => x z e) := by
    intro t z
    simpa only [orbit_az,Pi.smul_apply,smul_eq_mul,mul_comm t] using congrFun (ax.rotate t z) e
  refine ⟨e,?_⟩
  rw [kip_beacon,scan_ip_eq (chime_soft ..) (hx.1.apply e) s,kip_chime hx]
  exact (map_ne_zero _).mpr ne

theorem beacon_slim (hs : Scale s) (p : Price (-p⋆) Z) (d : Price (-s) (defect i Z)) (e m) :
    Slim s i (beacon Z e m) := by
  intro W ne
  rw [face] at ne
  obtain ⟨φ,α,a,b⟩ := beacon_brush ne
  let V := (yaw φ α Z.1,yaw φ α Z.2)
  have g := (orth_yaw φ α).free
  have h : Price 0 (W-V) := ⟨a,b⟩
  have q : Price (-p⋆) V := ⟨g.price p.fst,g.price p.snd⟩
  have r : Price (-s) (defect i V) := by
    simp only [defect,V,plane_yaw,← g.sub]
    exact g.price d
  have t := (free_defect i).price h
  rw [(free_defect i).sub] at t
  constructor
  · rw [← sub_add_cancel W V]
    exact (h.mono (by linarith [p_bounds.1])).add q
  · rw [← sub_add_cancel (defect i W) (defect i V)]
    exact (t.mono (neg_nonpos.mpr hs.lo)).add r

theorem beacon_low (hs : Scale s) (hk : GoodK k)
    (p : Price (-p⋆) Z) (d : Price (-s) (defect i Z)) (e) :
    Shawl s i k (beacon Z e (freq i k)) :=
  shawl_slim hs hk (beacon_ess ..) (beacon_slim hs p d _ _) (beacon_ax _ _ (freq_int i hk))

theorem beacon_overlap (hk : GoodK k) (hx : Shawl 0.95 i k x) (ne : view x Z ≠ 0) :
    ∃ y e P, Perched i k Z y ∧ eye (seam i k x e) P ≠ 0 ∧ eye (seam i k y e) P ≠ 0 := by
  obtain ⟨j,h⟩ := hit_beacon hx.home.ess hx.ax ne
  obtain ⟨_,d,p⟩ := eye_home Scale.top hk hx.home ne
  have hy := beacon_low Scale.top hk p d j
  rw [shawl_ip Scale.top hk hx hy] at h
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul h)
  obtain ⟨P,a,d⟩ := eye_overlap (seam_band hk hx.home e).softZ (seam_band hk hy.home e).softZ he
  exact ⟨_,e,P,⟨hy.home,fun _ => beacon_brush⟩,a,d⟩

theorem shawl_brush (hk : GoodK k) (hx : Shawl 0.95 i k x) (hy : Shawl 0.95 i k y)
    (nz : view x Z ≠ 0) (nw : view y W ≠ 0) (d : Brush Z W) :
    ∃ e f P Q, eye (seam i k x e) P ≠ 0 ∧ eye (seam i k y f) Q ≠ 0 ∧ Price 0 (P-Q) := by
  obtain ⟨u,e,P,hu,px,pu⟩ := beacon_overlap hk hx nz
  obtain ⟨v,f,Q,hv,qy,qv⟩ := beacon_overlap hk hy nw
  exact ⟨_,_,_,_,px,qy,perch_close hk (hu.move d) hv pu qv⟩

theorem hit_fit (hs : Scale s) (hk : GoodK k) (hy : Shawl s i k y) (ne : kip2 x y ≠ 0) :
    ∃ b w, Fit s i k b w ∧ kip2 x w ≠ 0 := by
  have h := hy.rf hs hk
  have tw : rf (rf y) = y := by
    refine seam_ext hs hk (h.rf hs hk) hy ?_
    funext j n
    rw [seam_rf hs hk h.home,seam_rf hs hk hy.home,Fin.rev_rev,flip_flip]
  have sh (b) : Fit s i k b (y + shade b • rf y) := by
    have t := hy.add (h.ksmul (shade b))
    refine ⟨t.home,t.ax,?_⟩
    change rf y + shade b • rf (rf y) = _
    rw [tw,smul_add,smul_smul,shade_self,one_smul,add_comm]
  by_contra! no
  have a := no _ _ (sh true)
  have d := no _ _ (sh false)
  apply ne
  rw [kip2_add_right,kip2_real_right,shade] at a d
  simp only [Bool.false_eq_true,↓reduceIte,one_smul,neg_smul] at a d
  rw [← sub_eq_add_neg,sub_eq_zero] at d
  rw [← d,← two_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (by norm_num)

private theorem rf_ip (hx : SoftZ x) (hy : SoftZ y) : kip2 (rf x) (rf y) = kip2 x y :=
  ((rspin_laws _).kip (rflip_laws.soft hx) (rflip_laws.soft hy)).trans (rflip_laws.kip hx hy)

theorem shade_eq (hx : Fit s i k b x) {k' b'} (hy : Fit t j k' b' y)
    (ne : kip2 x y ≠ 0) : b = b' := by
  have h := rf_ip hx.ess.1 hy.ess.1
  rw [hx.parity,hy.parity,kip2_real_left,kip2_real_right] at h
  have n : -kip2 x y ≠ kip2 x y := fun e => ne (neg_eq_self.mp e)
  cases b <;> cases b' <;> first | rfl | exact (n (by simpa [shade] using h)).elim

theorem hit_local (hs : Scale s) (hk : GoodK k) (hx : Fit 0.95 i k b x)
    (ne : view x Z ≠ 0) (p : Price (-s) (defect i Z)) :
    ∃ y, Fit s i k b y ∧ kip2 x y ≠ 0 := by
  obtain ⟨j,h⟩ := hit_beacon hx.ess hx.axial ne
  have hy := beacon_low hs hk (eye_home Scale.top hk hx.tube ne).2.2 p j
  obtain ⟨b',w,g,q⟩ := hit_fit hs hk hy h
  obtain rfl := shade_eq hx g q
  exact ⟨_,g,q⟩

theorem fit_unique (hk : GoodK k) (hx : Fit 0.95 i k b x)
    {k' b'} (hk' : GoodK k') (hy : Fit 0.95 j k' b' y)
    (ne : kip2 x y ≠ 0) : (k,b,i) = (k',b',j) := by
  obtain ⟨Z,h,d⟩ := eye_overlap hx.ess.1 hy.ess.1 ne
  rw [← face] at h d
  obtain ⟨φ,α,p⟩ := (eye_home Scale.top hk hx.tube h).1
  obtain ⟨ψ,δ,q⟩ := (eye_home Scale.top hk' hy.tube d).1
  have di : Dwell 0.95 i Z.1 := ⟨Scale.top.lo,le_rfl,_,_,p.sub_trans (locus_sub _ hk _ _)⟩
  have dj : Dwell 0.95 j Z.1 := ⟨Scale.top.lo,le_rfl,_,_,q.sub_trans (locus_sub _ hk' _ _)⟩
  obtain rfl := di.sep dj
  obtain rfl := shade_eq hx hy ne
  congr 1
  by_contra neq
  let t := K.pi / (k'-k)
  have a := congrArg₂ kip2 (hx.axial t) (hy.axial t)
  rw [kip2_smul_left,kip2_smul_right,(rspin_laws _).kip hx.ess.1 hy.ess.1,← mul_assoc,
    KC.conj_phase,← KC.phase_add,neg_add_eq_sub,← mul_sub,freq,freq,add_sub_add_left_eq_sub,
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm neq)),KC.phase_pi,neg_one_mul] at a
  exact ne (neg_eq_self.mp a)

theorem hit_nest (hx : ess x) (ne : view x Z ≠ 0) (g : Nest 0.91 i Z) :
    ∃ k, GoodK k ∧ ∃ b y, Fit 0.91 i k b y ∧ kip2 x y ≠ 0 := by
  obtain ⟨e,m,hm,h⟩ := found_beacon hx ne
  have hs : Scale 0.91 := ⟨g.lower,g.upper⟩
  have sl := beacon_slim hs g.price g.offset e m
  have ax := beacon_ax Z e hm
  have hy := beacon_ess Z e m
  obtain ⟨W,_,hw⟩ := eye_overlap hx.1 hy.1 h
  obtain ⟨z,nz,d⟩ := primal_of_eye hw
  obtain ⟨φ,α,a,_⟩ := beacon_brush hw
  have r := rotor_moment hs hy.1 sl nz ax
  have t := (orth_yaw (-φ) (-α)).free
  have p := t.price (d.sub_trans a)
  rw [t.sub,yaw_erase] at p
  have q := (g.toDwell.move (p.mono (neg_nonpos.mpr hs.lo))).energy
  rw [erg_yaw] at q
  have F := (div_eq_iff plank_pos.ne').mp (F_zero i).symm
  rw [F,mul_comm _ plank,← mul_sub] at q
  have bk : High (-1.93) (m-omega i) := by
    rw [show omega i = freq i 0 from (add_zero _).symm,← freq_eq,
      ← sub_add_sub_cancel _ (beta i * erg z),← mul_sub]
    zprice [r,q,beta_price i,p_bounds.2,plank_price]
  have hk := GoodK.of_high (hm.sub (omega_int i)) bk
  exact ⟨_,hk,hit_fit hs hk (shawl_slim hs hk hy sl (by rw [freq,add_sub_cancel]; exact ax)) h⟩

section

variable {T R : Type} [Reps T R] {μ : MeasureZ T} [μ.Finite] {F : T → Rad}

def sumRad (μ : MeasureZ T) (F : T → Rad) : Rad :=
  fun z => ∫ᶻ t, F t z ∂μ

theorem sumRad_ip (lx : Lifts x) (l : LiftPacket F μ.set)
    (g : ∀ t ∈ μ.set, Band s (F t)) :
    kip2 x (sumRad μ F) = ∫ᶻ t, kip2 x (F t) ∂μ :=
  kip2_integralZ lx (l.mono (fun _ h => h.1)) ((supportFamilyZ_of_phaseBand g).uncurry family_finite)

theorem view_sum (l : LiftPacket F μ.set)
    (g : ∀ t ∈ μ.set, Band s (F t)) (Z e) :
    view (sumRad μ F) Z e = ∫ᶻ t, view (F t) Z e ∂μ := by
  simp only [view,sumRad,integralZ_apply,kwin]
  exact kip2_integralZ (soft_seed Z).lifts (((l.mono (fun _ h => h.1)).apply e))
    ((supportFamilyZ_of_phaseBand (fun t h => (g t h).apply e)).uncurry family_finite)

theorem fit_band (hs : Scale s) (hk : GoodK k) (hx : Fit s i k b x) :
    Band (p⋆+s) x := (hx.tube.rad (row_good hs i hk)).band

theorem sumRad_fit (hs : Scale s) (hk : GoodK k) (l : LiftPacket F μ.set)
    (g : ∀ t ∈ μ.set, Fit s i k b (F t)) : Fit s i k b (sumRad μ F) := by
  have d := fun t ht => fit_band hs hk (g t ht)
  have a : ess (sumRad μ F) := by
    refine ⟨(phaseBand_integralZ d (l.mono (fun _ h => h.1)) family_finite).softZ,?_⟩
    intro θ z j
    simp only [sumRad, integralZ_apply]
    rw [← smul_eq_mul, ← integralZ_csmul]
    exact integralZ_congr (fun t ht => (g t ht).ess.2 θ z j)
  have ax : axial (freq i k) (sumRad μ F) := by
    intro θ
    funext z
    simp only [Pi.smul_apply,rspin,sumRad]
    rw [← integralZ_csmul]
    exact integralZ_congr (fun t ht => congrFun ((g t ht).axial θ) z)
  refine ⟨(shawl_slim hs hk a ?_ ax).home,ax,?_⟩
  · intro Z ne
    obtain ⟨e,n⟩ := Function.ne_iff.mp ne
    rw [view_sum l d] at n
    obtain ⟨t,ht,f⟩ := someIntegral n
    have h := eye_home hs hk (g t ht).tube (Z := Z) (Function.ne_iff.mpr ⟨e,f⟩)
    exact h.2.symm
  · funext z j
    simp only [rf,rspin,rflip,sumRad,Pi.smul_apply,integralZ_apply]
    rw [← integralZ_smul]
    exact integralZ_congr (fun t ht => congrFun (congrFun (g t ht).parity z) j)

end

theorem fit_scale (hx : Fit s i k b x) (c : KC) : Fit s i k b (c • x) :=
  let h := (shawl_fit hx).smul c
  ⟨h.home,h.ax,by rw [rf_smul,hx.parity,smul_comm]⟩

theorem fit_zero : Fit s i k b 0 :=
  ⟨Tube.locus.zero,fun _ => smul_zero _, (smul_zero _).symm⟩

theorem fit_sub (hx : Fit s i k b x) (hy : Fit s i k b y) : Fit s i k b (x-y) := by
  rw [sub_eq_add_neg, ← neg_one_smul KC y]
  have q := fit_scale hy (-1)
  have h := (shawl_fit hx).add (shawl_fit q)
  exact ⟨h.home,h.ax,by rw [rf_add,hx.parity,q.parity,smul_add]⟩

theorem fit_top (hs : Scale s) (hx : Fit s i k b x) : Fit 0.95 i k b x :=
  ⟨hx.tube.mono (add_le_add le_rfl hs.hi),hx.axial,hx.parity⟩

end

/-!
## Pins for the fan
-/

section

open WGeo Pack Mem ZoomCalc
open scoped ComplexConjugate

open KSpin WGeo.PoseTheory
open WGeo.Prime (pose)
open WGeo.Pose (beta f)
open scoped FastAdd
local notation "p⋆" => (1-a₀)

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Prime] [Through]
variable [PoseTheory] [PrimeLaws]

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [LinChangeTheory] [KIPTheory] [RotateTheory] [PhaseTheory]

variable [Kinematics] [TubeTheory] [PolarTheory]
open WGeo.Prime (stem)
open WGeo.Pose (omega clr)
variable {i j : Side} {s t r : ℝ} {k L : K} {b : Bool} {x y u v : Rad}

open scoped ZoomCalc.ZRead
variable {a d : Y → KC} {A D : Chords}

open Ultra Pack.ModeTheory

/-! ### Mode label set -/

abbrev Tag := Side × Bool

def lid : K := (mon (-1.9)).floor + 1

theorem lt_lid : mon (-1.9) < lid := K.lt_floor_add_one _

theorem lidPrice : Price (-1.9) lid := by
  have h : lid ≤ mon (-1.9)+1 := add_le_add_left (K.floor_le _) _
  have : 0 ≤ lid := ((mon_pos _).trans lt_lid).le
  zprice +sign [h, this]

theorem lid_reads : ∃ n : Hy ℕ, Reads lid (↑n) := by
  have h : ModeIndex (fun _ : Fin 1 => lid) :=
    ⟨fun _ => (IntK.floor _).add .one, fun _ => ((mon_pos _).trans lt_lid).le⟩
  obtain ⟨_, hr⟩ := h.exists_modeReads
  exact ⟨_, hr 0⟩

def capN : Hy ℕ := lid_reads.choose

theorem cap_reads : Reads lid (↑capN) := lid_reads.choose_spec

abbrev Rivet := Tag × (Fin 2 → ℕ)

def wheel : Pins where
  Index := Rivet
  nodes := Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.range (capN+1))
  small := by
    simp only [Finset.card_product, Fintype.card_piFinset, Fin.prod_univ_two,
      Finset.card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h := cap_reads.moderate.add (.const 1)
    exact (.const _ : Moderate _).mul (h.mul h)

abbrev Tooth := wheel.Pin
section
variable {p q : Tooth} {m : Y} {r : Hy Rivet}

theorem mem_nodes [UIdx] {r : Rivet} :
    r ∈ wheel.nodes ↔ ∀ j, r.2 j ≤ capN := by
  change r ∈ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.range (capN+1)) ↔ _
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff]

theorem same_ev (h : Reads p r) {z : Hy Rivet} (g : Reads p z) : Ev (r = z) :=
  (h.ev_pin_eq g).mono fun a => a.mpr rfl

theorem has_tag (p : Tooth) : ∃ t : Tag, ∀ {r : Hy Rivet}, Reads p r → Ev (t = r.1) := by
  obtain ⟨r, hr⟩ := exists_reads p
  suffices ∃ t : Tag, Ev (t = r.1) by
    obtain ⟨t, ht⟩ := this
    refine ⟨t, fun hz => ?_⟩
    filter_upwards [ht, same_ev hr hz] with _ h h'
    rw [h, h']
  by_contra! h
  have : Ev (∀ t : Tag, t ≠ r.1) := Filter.eventually_all.mpr fun t => ev_not.mpr (h t)
  obtain ⟨_, h⟩ := this.exists
  exact h _ rfl

def tag (p : Tooth) : Tag := (has_tag p).choose

theorem tag_ev (h : Reads p r) : Ev (tag p = r.1) := (has_tag p).choose_spec h

theorem has_notch (p : Tooth) : ∃ m : Y, ∀ {r : Hy Rivet}, Reads p r → ModeReads m r.2 := by
  obtain ⟨r, hr⟩ := exists_reads p
  have h (j) : Moderate ↑(r.2 j) := cap_reads.moderate.of_bound (.of_le
    (.of_forall (Nat.cast_nonneg _))
    (hr.pin_mem.mono fun a => Nat.cast_le.mpr (mem_nodes.mp a j)))
  choose m hm using (fun j => (h j).exists_value)
  exact ⟨m, fun hz => ModeReads.congr hm ((same_ev hr hz).mono fun a => congrArg _ a)⟩

def notch (p : Tooth) : Y := (has_notch p).choose

theorem mode_reads (h : Reads p r) : ModeReads (notch p) r.2 := (has_notch p).choose_spec h

theorem notch_valid (p) : ModeIndex (notch p) := by
  obtain ⟨_, hr⟩ := exists_reads p
  exact (mode_reads hr).index

theorem notch_le (p) (j) : notch p j ≤ lid := by
  obtain ⟨_, hr⟩ := exists_reads p
  exact (mode_reads hr j).le cap_reads (hr.pin_mem.mono fun a => Nat.cast_le.mpr (mem_nodes.mp a j))

theorem tooth_ext (h : tag p = tag q) (g : notch p = notch q) : p = q := by
  obtain ⟨_, hr⟩ := exists_reads p
  obtain ⟨_, hz⟩ := exists_reads q
  apply hr.eq hz
  filter_upwards [tag_ev hr, tag_ev hz, ((mode_reads hr).eq_iff (mode_reads hz)).mp g]
    with _ a d e
  exact Prod.ext (a.symm.trans (h.trans d)) e

theorem has_tooth (hm : ModeIndex m) (h : ∀ j, m j ≤ lid) (t : Tag) :
    ∃ p, tag p = t ∧ notch p = m := by
  obtain ⟨r, hr⟩ := hm.exists_modeReads
  have hN : Reads lid (↑(capN:ℤ)) := by simpa only [Int.cast_natCast] using cap_reads
  have he : Ev ((t,r) ∈ wheel.nodes) := by
    simp only [mem_nodes]
    exact Filter.eventually_all.mpr fun j =>
      (((hr.intCast j).le_int_iff hN).mp (h j)).mono fun a => Int.ofNat_le.mp a
  have hp := wheel.reads_pin he
  exact ⟨_, (tag_ev hp).exists.choose_spec, (mode_reads hp).uniq hr⟩

theorem has_low (hm : ModeIndex m) (hs : s < 0.95) (h : Price (-2*s) m) (t : Tag) :
    ∃ p, tag p = t ∧ notch p = m := by
  refine has_tooth hm (fun j => le_trans ?_ lt_lid.le) t
  zprice +sign [h.apply j, hs]

theorem notch_price (p) : Price (-1.9) (notch p) := by
  intro j
  zprice +sign [lidPrice, notch_le p j, (notch_valid p).nonneg j]

theorem lifts_tag {B R : Type} [Reps B R] (F : Tag → B) :
    Lifts fun p => F (tag p) := by
  choose x hx using fun t => exists_reads (F t)
  exact ⟨fun r => x r.1, fun _ _ _ hp => (hx _).congr ((tag_ev hp).mono fun a => by dsimp; rw [a])⟩

theorem lifts_notch : Lifts notch := ⟨fun r j => ↑(r.2 j), fun _ _ _ hp j => mode_reads hp j⟩

abbrev Weight := wheel.V

/-! ### Radii -/

def dia (p : Tooth) : K := K.sqrt (1 + kDeg (notch p))

theorem lifts_dia : Lifts dia :=
  (LiftsOn.add (.const _) (lifts_kDeg.comp lifts_notch (fun _ _ => trivial))).sqrt

theorem dia_price_iff (hs : 0 ≤ s) :
    Price (-s) (dia p) ↔ Price (-2*s) (notch p) := by
  rw [dia, ← (notch_valid p).price_deg_iff]
  constructor <;> intro h <;> zprice +sign [h, hs, (notch_valid p).deg_nonneg]

theorem dia_price (p) : Price (-0.95) (dia p) := by
  rw [dia_price_iff (by norm_num)]
  simpa only [show (-2:ℝ) * 0.95 = -1.9 by norm_num] using notch_price p

def rim : Weight := ⟨fun p => 1 - if kDeg (notch p) ≤ mon (-1.88) then 1 else 0,
  LiftsOn.sub (.const _) ((liftsOn_deg_cut _).comp lifts_notch (fun p _ => (notch_valid p).cartInt))⟩

theorem rim_cases (p) :
    (rim p = 0 ∧ Price (-0.94) (dia p)) ∨ (rim p = 1 ∧ Low (-0.94) (dia p)) := by
  simp only [rim, dia]
  split_ifs with h
  · exact .inl ⟨sub_self _, by zprice +sign [h, (notch_valid p).deg_nonneg]⟩
  · exact .inr ⟨sub_zero _, by zprice +sign [h, (notch_valid p).deg_nonneg]⟩

/-! ### The two signs -/

def reverseTag (t : Tag) : Tag := (t.1, !t.2)

def twin (p : Tooth) : Tooth :=
  (has_tooth (notch_valid p) (notch_le p) (reverseTag (tag p))).choose

@[simp] theorem tag_twin (p) : tag (twin p) = reverseTag (tag p) :=
  (has_tooth (notch_valid p) (notch_le p) _).choose_spec.1

@[simp] theorem notch_twin (p) : notch (twin p) = notch p :=
  (has_tooth (notch_valid p) (notch_le p) _).choose_spec.2

@[simp] theorem twin_twice (p) : twin (twin p) = p :=
  tooth_ext (by simp [reverseTag]) (by simp)

theorem reads_twin (hp : Reads p r) : Reads (twin p) (reverseTag r.1, r.2) := by
  obtain ⟨z, hz⟩ := exists_reads (twin p)
  apply hz.congr
  filter_upwards [tag_ev hz, tag_ev hp,
    ((mode_reads hz).eq_iff (mode_reads hp)).mp (notch_twin p)] with _ e g h
  rw [tag_twin, g] at e
  exact Prod.ext e.symm h

theorem twin_eq : twin p = q ↔ twin q = p := by
  constructor <;> rintro rfl <;> exact twin_twice _

theorem lifts_twin : Lifts twin :=
  ⟨fun r => (reverseTag r.1, r.2), fun _ _ _ hp => reads_twin hp⟩

def swap (v : Weight) : Weight := ⟨fun p => v (twin p), v.lifts.comp lifts_twin (fun _ _ => trivial)⟩

@[simp] theorem swap_apply (v p) : swap v p = v (twin p) := rfl

theorem swapTwice (v) : swap (swap v) = v := by ext : 1; simp

theorem lifts_swap : Lifts swap := by unfold swap; zread [lifts_twin]

theorem hermSwap : Herm swap := by
  have l : IsLinearMap KC swap := by constructor <;> intro a d <;> ext : 1 <;> simp
  apply CoOp.of_entries lifts_swap l lifts_swap l
  intro i j
  simp
  rw [twin_eq]

def cogSharp (v : Weight) : Weight := wheel.bar (swap v)

@[simp] theorem cogSharp_apply (v p) : cogSharp v p = conj (v (twin p)) := by simp [cogSharp]

theorem lifts_sharp : Lifts cogSharp := by unfold cogSharp; zread [lifts_swap]

theorem sharp_add (v w) : cogSharp (v+w) = cogSharp v + cogSharp w := by ext : 1; simp

theorem sharp_smul (z : KC) (v) : cogSharp (z • v) = conj z • cogSharp v := by ext : 1; simp

@[simp] theorem sharp_zero : cogSharp 0 = 0 := by ext : 1; simp

@[simp] theorem sharp_twice (v) : cogSharp (cogSharp v) = v := by ext : 1; simp

theorem ip_sharp (v w) : (cogSharp v).ip (cogSharp w) = conj (v.ip w) := by
  have he : (swap v).ip (swap w) = v.ip w := by rw [hermSwap.ip, swapTwice]
  rw [← he, Pins.V.conj_ip]
  simp only [Pins.V.ip_def, cogSharp, Pins.bar_apply, starRingEnd_self_apply]
  simp only [mul_comm]

@[simp] theorem sharp_e (p) : cogSharp (wheel.e p) = wheel.e (twin p) := by
  ext q : 1
  simp
  rw [twin_eq, eq_comm (a := q)]

@[simp] theorem dia_twin (p) : dia (twin p) = dia p := by simp [dia]

@[simp] theorem rim_twin (p) : rim (twin p) = rim p := by simp [rim]

def signCog : Weight :=
  ⟨_, lifts_tag (fun t => if t.2 then 1 else -1)⟩

theorem signCog_cases (p) : signCog p = 1 ∨ signCog p = -1 := by
  cases h : (tag p).2 <;> simp [signCog, h]

theorem signCog_true (h : tag p = (i,true)) : signCog p = 1 := by simp [signCog, h]

theorem sharp_diag (v) : cogSharp (wheel.diag signCog v) = - wheel.diag signCog (cogSharp v) := by
  ext p : 1
  simp only [cogSharp_apply, Pins.diag_apply, map_mul, Pins.V.neg_apply, signCog, tag_twin]
  cases h : (tag p).2 <;> simp [reverseTag, h]

end

/-! ### Atoms -/

variable [ModeTheory] [FourierTheory]
variable {p q : Tooth} {T R : Type} [Reps T R] {U : Set T}

def tone (p) := kHermite (notch p)

theorem tone_band (hs : 0 ≤ s) (hp : Price (-s) (dia p)) : Band s (tone p) :=
  band_kMode unitary_one hs ((dia_price_iff hs).mp hp)

theorem tone_top (p) : Band 0.95 (tone p) := tone_band Scale.top.lo (dia_price p)

theorem lifts_tone {p : T → Tooth} (lp : LiftsOn p U) : LiftPacket (fun t => tone (p t)) U :=
  (liftsOn_kMode unitary_one).comp (f := fun x : T × Y => (notch (p x.1), x.2))
    (by zread [lifts_notch, lp]; exact fun _ h => h) (fun _ _ => ⟨(notch_valid _).cartInt,trivial⟩)

def lamp (i : Side) (p : Tooth) : KC := if tag p = (i,true) then 1 else 0

theorem lifts_lamp (i) : Lifts (lamp i) :=
  lifts_tag (fun t => if t = (i,true) then 1 else 0)

def atom (i : Side) (k : K) (b : Bool) (p : Tooth) : Rad :=
  lamp i p • sendY i k b (tone p)

theorem atom_on (h : tag p = (i,true)) : atom i k b p = sendY i k b (tone p) := by simp [atom, lamp, h]
theorem atom_off (h : tag p ≠ (i,true)) : atom i k b p = 0 := by simp [atom, lamp, h]

theorem atom_fit (hs : Scale s) (hk : GoodK k) (hp : Price (-s) (dia p)) :
    Fit s i k b (atom i k b p) :=
  fit_scale (fit_send hs hk (tone_band hs.lo hp) _ _) _

theorem atom_top (hk : GoodK k) (i b p) : Fit 0.95 i k b (atom i k b p) :=
  atom_fit .top hk (dia_price p)

theorem atom_lifts {p : T → Tooth} (lp : LiftsOn p U)
    {k : T → K} (lk : LiftsOn k U) (hk : ∀ t ∈ U, GoodK (k t)) (i b) :
    LiftPacket (fun t => atom i (k t) b (p t)) U := by
  have h := lifts_send .top lk hk (lifts_tone lp) (fun _ _ => tone_top _) i b
  exact LiftsOn.smul (f := fun x : T × Sp => lamp i (p x.1)) (by zread [lp, lifts_lamp i]; exact fun _ h => h) h

theorem atom_coeff (hk : GoodK k) (hx : Fit 0.95 i k b x) (hp : tag p = (i,true)) :
    kip2 (atom i k b p) x = kCoeff 1 (unspool i k x) (notch p) := by
  rw [fit_ip .top hk (atom_top hk _ _ _) hx, atom_on hp, unspool_send .top hk (tone_top p)]
  rfl

theorem coeff_support (hs : Scale s) (hk : GoodK k) (hx : Fit s i k b x)
    {m} (ne : kCoeff 1 (unspool i k x) m ≠ 0) : Price (-2*s) m :=
  (modeBand_kCoeff unitary_one hs.lo (unspool_band hk hx.tube)).support _ ne

open scoped Classical

theorem atom_ortho (hk : GoodK k) (b) (hq : tag q = (i,true)) (p) :
    kip2 (atom i k b p) (atom i k b q) = if p = q then 1 else 0 := by
  by_cases hp : tag p = (i,true)
  · have e : notch p = notch q ↔ p = q := ⟨tooth_ext (hp.trans hq.symm), congrArg notch⟩
    rw [atom_coeff hk (atom_top hk _ _ _) hp, atom_on hq,
      unspool_send .top hk (tone_top q), kCoeff, tone, kip2_kMode unitary_one (notch_valid p)]
    simp only [e]
  · have ne : p ≠ q := by rintro rfl; contradiction
    simp [atom_off hp, ne]

theorem atom_ext (hs : Scale s) (hlt : s < 0.95) (hk : GoodK k)
    (hx : Fit s i k b x) (hy : Fit s i k b y)
    (he : ∀ p, tag p = (i,true) → kip2 (atom i k b p) x = kip2 (atom i k b p) y) : x = y := by
  rw [← send_unspool hs hk hx, ← send_unspool hs hk hy]
  refine congrArg _ (kCoeff_ext unitary_one (unspool_band hk hx.tube).softZ
    (unspool_band hk hy.tube).softZ fun m hm => ?_)
  by_cases h : Price (-2*s) m
  · obtain ⟨p,hp,rfl⟩ := has_low hm hlt h (i,true)
    rw [← atom_coeff hk (fit_top hs hx) hp, ← atom_coeff hk (fit_top hs hy) hp, he p hp]
  · exact (not_ne_iff.mp (mt (coeff_support hs hk hx) h)).trans
      (not_ne_iff.mp (mt (coeff_support hs hk hy) h)).symm

/-! ### Single-port transceiver -/

def payload (i : Side) (k : K) (b : Bool) (v : Weight) (p : Tooth) : Rad :=
  v p • atom i k b p

def toot (i : Side) (k : K) (b : Bool) (v : Weight) : Rad :=
  sumRad wheel.pinZ (payload i k b v)

def hear (i : Side) (k : K) (b : Bool) (x : Rad) : Weight :=
  wheel.vec (fun p => kip2 (atom i k b p) x)

theorem lifts_payload (i b) {p : T → Tooth} (lp : LiftsOn p U) {v : T → Weight}
    (lv : LiftsOn v U) {k : T → K} (lk : LiftsOn k U) (hk : ∀ t ∈ U, GoodK (k t)) :
    LiftPacket (fun t => payload i (k t) b (v t) (p t)) U :=
  LiftsOn.smul (f := fun x : T × Sp => v x.1 (p x.1))
    (by zread [lp, lv] <;> exact fun _ h => h) (atom_lifts lp lk hk i b)

theorem lifts_payload' (hk : GoodK k) (i b v) :
    LiftPacket (payload i k b v) wheel.pinZ.set :=
  lifts_payload _ _ (by zread) (.const _) (.const _) (fun _ _ => hk)

theorem toot_lifts (i b) :
    LiftPacket (fun p : K × Weight => toot i p.1 b p.2) {p | GoodK p.1} := by
  apply LiftsOn.integralZ_finite
  let S : Set (Tooth × (K × Weight)) := {p | GoodK p.2.1}
  exact (lifts_payload (U := S) i b (p := Prod.fst) (v := fun x => x.2.2)
    (by zread) (by zread) (k := fun x => x.2.1) (by zread) (fun _ h => h)).comp
      (f := fun x : ((K × Weight) × Sp) × Tooth => ((x.2,x.1.1),x.1.2))
      (by zread) (fun _ h => h.1)

theorem lifts_listen (i b) {p : T → Tooth} (lp : LiftsOn p U)
    {k : T → K} (lk : LiftsOn k U) (hk : ∀ t ∈ U, GoodK (k t))
    {f : T → Rad} (lf : LiftPacket f U) :
    LiftsOn (fun t => kip2 (atom i (k t) b (p t)) (f t)) U :=
  liftsOn_kip2 ((atom_lifts lp lk hk i b).mono fun _ h => h.1) (lf.mono fun _ h => h.1)
    (fun _ ht _ h _ => (fit_band .top (hk _ ht) (atom_top (hk _ ht) _ _ _)).support _ h)

theorem hear_apply (hk : GoodK k) (lx : Lifts x) (i b p) :
    hear i k b x p = kip2 (atom i k b p) x :=
  Pins.vec_apply (lifts_listen i b (by zread) (.const _) (fun _ _ => hk)
    (lx.comp (f := Prod.snd) (by zread) (fun _ _ => trivial))) p

theorem lifts_hear (i b) {k : T → K} (lk : LiftsOn k U) (hk : ∀ t ∈ U, GoodK (k t))
    {f : T → Rad} (lf : LiftPacket f U) :
    LiftsOn (fun t => hear i (k t) b (f t)) U := by
  have l : LiftsOn (fun x : T × Tooth => kip2 (atom i (k x.1) b x.2) (f x.1)) (Prod.fst ⁻¹' U) :=
    lifts_listen (U := (Prod.fst ⁻¹' U : Set (T × Tooth))) i b (by zread) (lk.comp (f := Prod.fst) (by zread) (fun _ h => h)) (fun _ h => hk _ h)
      (lf.comp (f := fun x : (T × Tooth) × Sp => (x.1.1,x.2)) (by zread) (fun _ h => h))
  unfold hear
  zread [l]
  exact fun _ h _ _ => h

variable {v w : Weight}
abbrev Short (s : ℝ) : Weight → Prop := Supported (fun p => Price (-s) (dia p))

theorem toot_low (hs : Scale s) (hk : GoodK k) (hv : Short s v) (i b) :
    Fit s i k b (toot i k b v) := by
  refine sumRad_fit hs hk (lifts_payload' hk _ _ _) fun p _ => ?_
  unfold payload
  by_cases h : v p = 0
  · rw [h, zero_smul]
    exact fit_zero
  · exact fit_scale (atom_fit hs hk (hv p h)) _

theorem toot_top (hk : GoodK k) (i b v) : Fit 0.95 i k b (toot i k b v) :=
  toot_low .top hk (fun p _ => dia_price p) _ _

theorem ip_hear (hk : GoodK k) (lx : Lifts x) (i b) (v : Weight) :
    v.ip (hear i k b x) = kip2 (toot i k b v) x := by
  rw [← kip2_conj_symm, toot, sumRad_ip lx (lifts_payload' hk _ _ _) (fun _ _ =>
      fit_band .top hk (fit_scale (atom_top hk _ _ _) _)), Pins.conj_pinZ, Pins.V.ip_def]
  simp only [hear_apply hk lx, kip2_conj_symm, payload, kip2_smul_left]

theorem hear_off (hk : GoodK k) (lx : Lifts x) (hp : tag p ≠ (i,true)) :
    hear i k b x p = 0 := by simp [hear_apply hk lx, atom_off hp]

theorem hear_atom (hk : GoodK k) (hp : tag p = (i,true)) :
    hear i k b (atom i k b p) = wheel.e p := by
  ext q : 1
  rw [hear_apply hk (fit_band .top hk (atom_top hk _ _ _)).lifts,
    Pins.e_apply, atom_ortho hk b hp]

theorem toot_add (i k b v w) :
    toot i k b (v+w) = toot i k b v + toot i k b w := by
  funext z
  simp only [toot, sumRad, payload, Pins.V.add_apply, add_smul, Pi.add_apply, integralZ_add]

theorem toot_smul (i k b) (c : KC) (v) :
    toot i k b (c • v) = c • toot i k b v := by
  funext z
  simp only [toot, sumRad, payload, Pins.V.smul_apply, mul_smul, Pi.smul_apply, integralZ_csmul]

theorem toot_congr (he : ∀ p, tag p = (i,true) → v p = w p) :
    toot i k b v = toot i k b w := by
  refine congrArg (sumRad _) (funext fun p => ?_)
  by_cases h : tag p = (i,true)
  · rw [payload, payload, he p h]
  · simp [payload, atom_off h]

theorem toot_e (hk : GoodK k) (i b p) :
    toot i k b (wheel.e p) = atom i k b p := by
  have h := fit_band .top hk (fit_sub (toot_top hk i b (wheel.e p)) (atom_top hk i b p))
  apply sub_eq_zero.mp
  apply h.softZ.integrableZ.kip2_self_eq_zero.mp
  rw [kip2_sub_left, ← ip_hear hk h.lifts, Pins.V.e_ip, hear_apply hk h.lifts, sub_self]

theorem atom_toot (hk : GoodK k) (hp : tag p = (i,true)) (v : Weight) :
    kip2 (atom i k b p) (toot i k b v) = v p := by
  have l := (fit_band .top hk (atom_top hk i b p)).lifts
  rw [← kip2_conj_symm, ← ip_hear hk l, hear_atom hk hp, Pins.V.conj_ip, Pins.V.e_ip]

theorem hear_short (hs : Scale s) (hk : GoodK k) (hx : Fit s i k b x) :
    Short s (hear i k b x) := by
  have l := (fit_band hs hk hx).lifts
  intro p hp
  have e : tag p = (i,true) := by_contra fun h => hp (hear_off hk l h)
  rw [hear_apply hk l, atom_coeff hk (fit_top hs hx) e] at hp
  exact (dia_price_iff hs.lo).mpr (coeff_support hs hk hx hp)

theorem toot_hear (hs : Scale s) (hlt : s < 0.95) (hk : GoodK k) (hx : Fit s i k b x) :
    toot i k b (hear i k b x) = x := by
  apply atom_ext hs hlt hk (toot_low hs hk (hear_short hs hk hx) _ _) hx
  intro p hp
  rw [atom_toot hk hp, hear_apply hk (fit_band hs hk hx).lifts]

/-! ### All ports -/

abbrev Signal := Side → Rad

def blow (k : K) (b : Bool) (v : Weight) : Signal := fun i => toot i k b v

def listen (k : K) (b : Bool) (x : Signal) : Weight := ∑ i, hear i k b (x i)

def gather (k : K) (b : Bool) (x y : Signal) : Weight :=
  listen k b x + cogSharp (listen (-k) b y)

theorem gather_turn (k b x y) : cogSharp (gather k b x y) = gather (-k) b y x := by
  rw [gather, sharp_add, sharp_twice, add_comm, gather, neg_neg]

variable {F G : Signal}

theorem ip_listen (hk : GoodK k) (lf : ∀ i, Lifts (F i)) (v : Weight) :
    v.ip (listen k b F) = ∑ i, kip2 (blow k b v i) (F i) := by
  simp only [listen, Pins.V.ip_sum, ip_hear hk (lf _), blow]

theorem ip_gather (hk : GoodK k) (lf : ∀ i, Lifts (F i)) (lg : ∀ i, Lifts (G i)) (v : Weight) :
    v.ip (gather k b F G) =
      ∑ i, (kip2 (blow k b v i) (F i) + conj (kip2 (blow (-k) b (cogSharp v) i) (G i))) := by
  rw [gather, Pins.V.ip_add, ip_listen hk lf, Finset.sum_add_distrib,
    ← map_sum, ← ip_listen hk.neg lg, ← ip_sharp, sharp_twice]

theorem lifts_gather {k : T → K} (lk : LiftsOn k U) (hk : ∀ t ∈ U, GoodK (k t))
    (b) {F G : T → Signal}
    (lf : ∀ i, LiftPacket (fun t => F t i) U)
    (lg : ∀ i, LiftPacket (fun t => G t i) U) :
    LiftsOn (fun t => gather (k t) b (F t) (G t)) U := by
  apply LiftsOn.add
  · exact LiftsOn.sum (fun i _ => lifts_hear i b lk hk (lf i))
  · exact lifts_sharp.comp (LiftsOn.sum (fun i _ =>
      lifts_hear i b lk.neg (fun t h => (hk t h).neg) (lg i))) (fun _ _ => trivial)

theorem gather_tag (hk : GoodK k) (lf : ∀ i, Lifts (F i)) (lg : ∀ i, Lifts (G i))
    (hp : tag p = (i,true)) :
    gather k b F G p = hear i k b (F i) p := by
  simp only [gather, listen, Pins.V.add_apply, cogSharp_apply, Pins.V.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_, Finset.sum_eq_zero ?_, map_zero, add_zero]
  · exact fun j _ => hear_off hk.neg (lg j) (by simp [hp, reverseTag])
  · exact fun j _ h => hear_off hk (lf j) (by simp [hp, Ne.symm h])

def Positive (v w : Weight) : Prop :=
  ∀ p i, tag p = (i,true) → v p = w p

theorem weight_ext (h : Positive v w) (g : Positive (cogSharp v) (cogSharp w)) : v = w := by
  ext p : 1
  rcases hp : tag p with ⟨i,_|_⟩
  · have := g (twin p) i (by simp [hp, reverseTag])
    simpa using congrArg conj this
  · exact h p i hp

theorem blow_lifts (hk : GoodK k) (v b i) : Lifts (blow k b v i) :=
  (fit_band .top hk (toot_top hk _ _ _)).lifts

theorem gather_blow_pos (hk : GoodK k) (b v w) :
    Positive (gather k b (blow k b v) (blow (-k) b w)) v := by
  intro p i hp
  rw [gather_tag hk (blow_lifts hk v b) (blow_lifts hk.neg w b) hp,
    hear_apply hk (blow_lifts hk _ _ _)]
  exact atom_toot hk hp v

theorem gather_blow (hk : GoodK k) (b v) :
    gather k b (blow k b v) (blow (-k) b (cogSharp v)) = v := by
  apply weight_ext (gather_blow_pos hk _ _ _)
  rw [gather_turn]
  simpa only [neg_neg] using gather_blow_pos hk.neg b (cogSharp v) v

theorem listen_short (hs : Scale s) (hk : GoodK k)
    (hf : ∀ i, Fit s i k b (F i)) : Short s (listen k b F) :=
  Supported.sum (fun i _ => hear_short hs hk (hf i))

theorem sharp_short (h : Short s v) : Short s (cogSharp v) := by
  intro p hp
  simpa only [dia_twin] using h (twin p) (fun he => hp (by simp [he]))

theorem blow_gather (hs : Scale s) (hlt : s < 0.95) (hk : GoodK k)
    (hf : ∀ i, Fit s i k b (F i)) (hg : ∀ i, Fit s i (-k) b (G i)) :
    blow k b (gather k b F G) = F := by
  funext i
  exact Eq.trans (toot_congr (fun _ hp => gather_tag hk
    (fun j => (fit_band hs hk (hf j)).lifts)
    (fun j => (fit_band hs hk.neg (hg j)).lifts) hp)) (toot_hear hs hlt hk (hf i))

theorem recover (hs : Scale s) (hlt : s < 0.95) (hk : GoodK k)
    (hf : ∀ i, Fit s i k b (F i)) (hg : ∀ i, Fit s i (-k) b (G i)) :
    Short s (gather k b F G) ∧ blow k b (gather k b F G) = F ∧
      blow (-k) b (cogSharp (gather k b F G)) = G := by
  rw [gather_turn]
  exact ⟨(listen_short hs hk hf).add (sharp_short (listen_short hs hk.neg hg)),
    blow_gather hs hlt hk hf hg, blow_gather hs hlt hk.neg hg (by rwa [neg_neg])⟩

/-! ### Coherent support -/

variable {Z W : Zond}

theorem defect_low (hs : 0 < s) (hv : Supported (fun p => Low (-s) (dia p)) v)
    (hk : GoodK k) (hz : view (toot i k b v) Z ≠ 0) :
    Low (-s) (defect i Z) := by
  rintro ⟨t,ht,hp⟩
  have hx := toot_top hk i b v
  obtain ⟨r,hr,lt,p⟩ : ∃ r, Scale r ∧ r < s ∧ Price (-r) (defect i Z) := by
    by_cases h : 0.95 < s
    · exact ⟨_,.top,h,(eye_home .top hk hx.tube hz).2.1⟩
    · have lt : max 0 (-t) < s := max_lt hs (neg_lt.mp ht)
      exact ⟨_, ⟨le_max_left _ _, lt.le.trans (not_lt.mp h)⟩, lt,
        hp.mono (neg_le.mp (le_max_right _ _))⟩
  obtain ⟨x,hx',hne⟩ := hit_local hr hk hx hz p
  apply hne
  rw [← ip_hear hk (fit_band hr hk hx').lifts, Pins.V.ip_def, ← integralZ_zero wheel.pinZ]
  apply integralZ_congr
  intro p _
  by_cases h : v p = 0
  · simp [h]
  apply mul_eq_zero_of_right
  exact by_contra fun he => hv p h ⟨_,neg_lt_neg lt,hear_short hr hk hx' p he⟩

def hump (P : Y × Y) : K := K.sqrt (1 + pairZ P P / 2)

theorem hump_sq (P) : hump P ^ 2 = 1 + pairZ P P / 2 :=
  K.sq_sqrt (add_nonneg zero_le_one (div_nonneg (pairZ_self_nonneg _) (by norm_num)))

variable {P Q : Y × Y}

theorem hump_close (h : Price 0 (P-Q)) : Price 0 (hump P - hump Q) := by
  have e : (hump P - hump Q)*(hump P + hump Q) = pairZ (P-Q) (P+Q) / 2 := by
    rw [mul_comm, ← sq_sub_sq, hump_sq, hump_sq, pairZ_add_right,
      pairZ_sub_left, pairZ_sub_left, pairZ_comm P Q]
    ring
  have hp (W) : 0 < hump W :=
    K.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (pairZ_self_nonneg _) (by norm_num)))
  obtain ⟨t,ht⟩ := exists_exact (add_pos (hp P) (hp Q)).ne'
  have pc (V) (hv : hump V ≤ hump P + hump Q) : Price t V := by
    apply price_pairZ_self.mp
    have hl : pairZ V V ≤ 2 * hump V ^ 2 := by rw [hump_sq]; linarith only
    zprice +sign [hv, hp V, ht, hl, pairZ_self_nonneg V]
  have p := pc P (le_add_of_nonneg_right (hp Q).le)
  have q := pc Q (le_add_of_nonneg_left (hp P).le)
  zprice [e, ht, h.pairZ (p.add q)]

theorem hump_flip (P) : hump (yflip P.1,yflip P.2) = hump P := by
  simp only [hump, pairZ_prod, orth_flip _ _]

theorem tone_shell (ne : eye (tone p) P ≠ 0) : Price 0 (hump P - dia p) := by
  rw [eye_scalar] at ne
  exact shell_kMode unitary_one ne

theorem eye_desmul {x : Y → KC} {c : K} (h : eye (c • x) P ≠ 0) : eye x P ≠ 0 := by
  intro e
  apply h
  rw [← algebraMap_smul KC c x]
  rw [eye_smul, Pi.smul_apply, e, smul_zero]

theorem atom_shell (hk : GoodK k) {e}
    (ne : eye (seam i k (atom i k b p) e) P ≠ 0) : Price 0 (hump P - dia p) := by
  rw [atom, seam_smul, seam_send .top hk (tone_top p), Pi.smul_apply,
    eye_smul, Pi.smul_apply] at ne
  have h : eye (duplex b gain (tone p) e) P ≠ 0 := fun he => ne (by rw [he, smul_zero])
  fin_cases e
  · change eye (gain • tone p) P ≠ 0 at h
    exact tone_shell (eye_desmul h)
  · change eye (gain • shade b • (fun z => tone p (yflip z))) P ≠ 0 at h
    have d := eye_desmul (eye_desmul h)
    rw [eye_orth orth_flip (tone_top p).softZ] at d
    rw [← hump_flip]; exact tone_shell d

theorem nearby (hk : GoodK k)
    (hz : view (toot i k b (wheel.e p)) Z ≠ 0)
    (hw : view (toot i k b (wheel.e q)) W ≠ 0)
    (h : Price 0 (Z-W)) : Price 0 (dia p - dia q) := by
  rw [toot_e hk] at hz hw
  have sh (r) := shawl_fit (atom_top hk i b r)
  obtain ⟨_,_,_,_,u,v,d⟩ := shawl_brush hk (sh p) (sh q) hz hw (.near h)
  exact ((atom_shell hk u).sub_symm.sub_trans (hump_close d)).sub_trans (atom_shell hk v)

/-! ### Providing the contract -/

@[instance_reducible] def makeRotor : Rotor where
  pins := wheel
  emit := blow
  recv := gather
  sharp := cogSharp
  sgn := signCog
  sizeAt := dia
  tail := rim

attribute [local instance] makeRotor

theorem core_low (hv : Short 0.91 v) : Core v := by
  intro p hp
  change rim p = 1 at hp
  rcases rim_cases p with h|h
  · exact (zero_ne_one (h.1.symm.trans hp)).elim
  · exact by_contra fun ne => h.2 ⟨_,by norm_num, hv p ne⟩

theorem in_core (hk : GoodK k) (hx : Fit 0.91 i k b x) (θ : Side → KC) :
    ∃ v, Core v ∧ join θ k b v = θ i • x := by
  let A : Signal := fun j => if j = i then x else 0
  have ha (j) : Fit 0.91 j k b (A j) := by
    unfold A
    split
    · rename_i h; rw [h]; exact hx
    · exact fit_zero
  obtain ⟨s,h,d⟩ := recover ⟨by norm_num, by norm_num⟩ (by norm_num) hk ha (G := 0) (fun _ => fit_zero)
  refine ⟨_, core_low s, ?_⟩
  change ∑ j, θ j • (blow k b _ j + blow (-k) b (cogSharp _) j) = _
  rw [h,d]
  simp [A]

theorem exclusion {θ : Side → KC} (hθ : ∀ i, (θ i).abs = 1)
    (hx : ess x)
    (perp : ∀ k, GoodK k → ∀ b v, Core v → kip2 (join θ k b v) x = 0)
    (g : Nest 0.91 i Z) : view x Z = 0 := by
  by_contra h
  obtain ⟨k,hk,b,y,hy,ne⟩ := hit_nest hx h g
  obtain ⟨v,hv,e⟩ := in_core hk hy θ
  have z := perp k hk b v hv
  rw [e,← kip2_conj_symm, kip2_smul_right] at z
  have t : θ i ≠ 0 := by
    intro he
    have h' := hθ i
    simp [he] at h'
  exact (mul_ne_zero t ne) (by simpa using congrArg conj z)

theorem blow_sign (k b v) : blow k b (J v) = blow k b v := by
  funext i
  apply toot_congr
  intro p hp
  change wheel.diag signCog v p = _
  rw [Pins.diag_apply, signCog_true hp, one_mul]

theorem rim_core (h : rim p = 0) : Price (-0.94) (dia p) := by
  simpa [h] using rim_cases p

theorem rim_low (h : rim p = 1) : Low (-0.94) (dia p) := by
  simpa [h] using rim_cases p

theorem rim_bool (p) : rim p = 0 ∨ rim p = 1 := (rim_cases p).imp And.left And.left

theorem fixture : FixtureTheory where
  tuned l h i _ hk := tuned ⟨l,h⟩ i hk
  fit_iff hk := fit_iff .zero hk
  kip2_wrap i _ hk b _ _ hx hy := kip_wrap .zero hk hx hy i b
  wrap_split i _ hk b _ hx := wrap_split .zero hk hx i b
  sharp_lifts := lifts_sharp
  sharp_add := sharp_add
  sharp_smul := sharp_smul
  ip_sharp := ip_sharp
  sharp_sharp := sharp_twice
  sharp_J := sharp_diag
  emit_add _ b v w := funext fun i => toot_add i _ b v w
  emit_smul _ b c v := funext fun i => toot_smul i _ b c v
  emit_J _ := blow_sign _
  emit_lifts b i := toot_lifts i b
  kip2_ortho hk hk' _ _ _ _ n v w := by_contra fun h =>
    n (fit_unique hk (toot_top hk _ _ v) hk' (toot_top hk' _ _ w) h)
  ip_recv hk _ v _ _ hf hd :=
    ip_gather hk (fun i => (hf i).lifts) (fun i => (hd i).lifts) v
  recv_lifts lk hk b _ _ lf ld _ _ _ := lifts_gather lk hk b lf ld
  recv_emit hk := gather_blow hk
  sign := signCog_cases
  tail_bool := rim_bool
  tail_low := rim_low
  core_size := rim_core
  size_nonneg _ := K.sqrt_nonneg _
  size_price := dia_price
  size_lifts := lifts_dia
  sharp_basis p := ⟨_, sharp_e p, (dia_twin p).symm, (rim_twin p).symm⟩
  emit_low l h _ hk b _ v i := toot_low ⟨l,h⟩ hk v i b
  recv_low l h _ hk _ _ _ hf hd := recover ⟨l,h.le⟩ h hk hf hd
  slim l h _ _ hk _ _ hx :=
    ⟨fun _ n => (eye_home ⟨l,h⟩ hk hx.tube n).2.symm,
     fun _ n => (eye_home ⟨l,h⟩ hk hx.tube n).1⟩
  fit_of_slim l h _ _ hk _ _ hx ax par g :=
    ⟨(shawl_slim ⟨l,h⟩ hk hx g ax).home, ax, par⟩
  defect_low hs _ v _ _ hk _ _ n := defect_low hs v hk n
  close_size hk _ _ _ _ _ nz nw := nearby hk nz nw
  exclusion hθ _ hx perp _ _ small _ _ close :=
    exclusion hθ hx perp ⟨⟨by norm_num, by norm_num, _, _, close⟩,small⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.WStable.Fan.Frame.makeRotor
  SmoothBranching.ADS.Wave.WStable.Fan.Frame.fixture

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Fan.Frame
