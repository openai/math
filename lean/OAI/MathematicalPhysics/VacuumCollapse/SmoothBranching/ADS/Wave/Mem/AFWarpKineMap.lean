module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFWarpEquipment
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# The packet correspondence

Proof of `Mem.Kinematics` (for ADS, hmem). Given tuned phase and
coordinates, we identify the space, at prescribed bandwidth, of envelopes
with that of radiation. Includes operators, lifting and holomorphic
families.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters

noncomputable section

open ZoomCalc Pack Set
open scoped ComplexConjugate

namespace KineProof
open scoped RealLinear
variable [Zoom] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [ElemTheory] [RibbonTheory] [TubeTheory]

section
variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : K → K}
  (h : Tuned s p r e ℓ L g)
include h

theorem pe : p < 2*e ∧ e ≤ p ∧ 0 < p := by
  rlinear [h.row.lower.lt h.freq.inv.low, h.row.upper.le h.freq.low]

theorem psigma : Price 0 L.σ :=
  (h.valid.radius.price.div h.valid.radius.abs.low).mono (by rlinear)

/-! ## Phase control -/

def tone (ℓ : K) (g : K → K) (ψ : K) := g ψ / ℓ^2

omit h in
theorem tone_eq : tone ℓ g = (ℓ^2)⁻¹ • g := funext fun _ => div_eq_inv_mul ..

theorem tone_ribbon : Ribbon p (tone ℓ g) := by
  rw [tone_eq]
  exact (Ribbon.const ((ℓ^2)⁻¹)).smul h.ribbon

omit h in
theorem stamp_eq (ψ) : stamp ℓ g ψ = KC.phase (primitive (tone ℓ g) ψ) := by
  rw [tone_eq, primitive_smul, Pi.smul_apply, smul_eq_mul, stamp, div_eq_inv_mul]

theorem tone_price (ψ) : Price (-2*p) (tone ℓ g ψ) := by
  have hg : Price (-2*p) (s.G ψ) := by
    rw [← div_mul_cancel₀ (s.G ψ) h.freq.ne_zero]
    exact ((h.row.sizeG ψ).mul h.row.upper).mono (by rlinear)
  rw [← sub_add_cancel (tone ℓ g ψ) (s.G ψ)]
  exact ((h.closeG ψ).mono (by rlinear [pe h])).add hg

theorem lip {ψ φ} (hm : Price (2*e-p) (ψ-φ)) :
    Price (-p) (tone ℓ g ψ - tone ℓ g φ) := by
  let D := fun x => difZ g x 1 / ℓ^2
  have ld : Lifts D := by
    unfold D
    simp only [div_eq_mul_inv]
    exact h.ribbon.deriv.lifts.mul (.const _)
  have hd : ∀ x, HasDifZ (tone ℓ g) x 1 (D x) := by
    intro x
    unfold D
    rw [tone_eq, div_eq_inv_mul]
    exact ((h.ribbon.holAt x).hasDifZ 1).const_smul _
  rw [← integralZ_eq_sub ((tone_ribbon h).lifts.mono (subset_univ _))
    (ld.mono (subset_univ _)) (fun x _ => hd x)]
  rw [← boxZ_mass_k] at hm
  exact (price_integralZ_finite hm (ld.mono (subset_univ _))
    (fun x _ => h.lip x)).mono (by rlinear)

/-- Local primitive minus its expected slope across a small disk. -/
theorem close_carrier {ψ φ a}
    (hψ : Price (2*e-p) (ψ-φ)) (ha : Price p (a-ψ)) :
    Price 0 (primitive (tone ℓ g) a - primitive (tone ℓ g) ψ - (a-ψ)*tone ℓ g φ) := by
  rw [(tone_ribbon h).primitive_sub, ← boxZ_mass_k ψ a, ← smul_eq_mul,
    ← integralZ_const, ← integralZ_sub]
  rw [← boxZ_mass_k] at ha
  refine (price_integralZ_finite ha (((tone_ribbon h).lifts.sub (.const _)).mono
    (subset_univ _)) (fun x hx => lip h (Price.sub_trans ?_ hψ))).mono (by rlinear)
  rw [boxZ_set_k] at hx
  rw [boxZ_mass_k] at ha
  exact (ha.mono (by rlinear [pe h])).of_abs_le (abs_sub_left_of_mem_uIcc hx)

omit h in
theorem shear_sub (z x : Polar) :
    L.shear z - L.shear x = z.2.1 - x.2.1 - (z.1 - x.1)/L.β := by
  unfold Line.shear; ring

theorem shear_maps (x : Polar) : MapsTo L.shear (disc p x) (disc p (L.shear x)) := by
  intro z hz
  have hz := mem_disc.mp hz
  rw [mem_disc, shear_sub]
  exact hz.snd.fst.sub ((hz.fst.div h.valid.radius.low).mono (by rlinear))

omit h in
theorem arc_shear {z : K → Polar} (hz : Arc z) : Arc (fun i => L.shear (z i)) := by
  unfold Line.shear
  simp only [div_eq_mul_inv]
  exact hz.snd.fst.sub ((hz.fst.sub (.const _)).mul (.const _))

def carrier (s : RayRow) (L : Line) (ℓ : K) (g : K → K) (x z : Polar) : K :=
  (s.F x.2.1 * z.1 - s.G x.2.1 * z.2.1) + primitive (tone ℓ g) (L.shear z)

theorem carrier_inc {x z : Polar} (hx : Price (2*e-p) (x.1-L.τ)) (hz : z ∈ disc p x) :
    Price 0 (carrier s L ℓ g x z - carrier s L ℓ g x x) := by
  have hs : Price (2*e-p) (L.shear x - x.2.1) := by
    unfold Line.shear
    rw [sub_right_comm, sub_self, zero_sub]
    exact ((hx.div h.valid.radius.low).neg).mono (by rlinear)
  have A := close_carrier h hs (mem_disc.mp (shear_maps h x hz)).price
  have dz := (mem_disc.mp hz).price
  have cf : Price (-p) (tone ℓ g x.2.1/L.β - s.F x.2.1) := by
    rw [div_sub' h.valid.radius.ne_zero]
    exact ((h.closeF _).div h.valid.radius.low).mono (by rlinear)
  have cg : Price (-p) (tone ℓ g x.2.1 - s.G x.2.1) := h.closeG _
  rw [shear_sub] at A
  have B := (A.sub ((cf.mul dz.fst).mono (by rlinear))).add
    ((cg.mul dz.snd.fst).mono (by rlinear))
  unfold carrier
  simp only [Prod.fst_sub, Prod.snd_sub] at B
  convert B using 1
  ring

theorem hol_phase {x : Polar} (hx : Price (2*e-p) (x.1-L.τ)) :
    Hol (fun z : Polar => KC.phase (s.F x.2.1 * z.1 - s.G x.2.1 * z.2.1) *
      stamp ℓ g (L.shear z)) (disc p x) := by
  intro z hz hm
  simp only [stamp_eq, ← KC.phase_add]
  have hs := arc_shear (L := L) hz
  apply Arc.phase
  · have hsaw := (tone_ribbon h).saw_ribbon.hol _ hs ((shear_maps h x).comp hm)
    exact ((Arc.mul (.const _) hz.fst).sub (Arc.mul (.const _) hz.snd.fst)).add
      (hsaw.add (hs.smul (.const _)))
  · intro i hi
    exact (carrier_inc h hx (hm hi)).sub_trans (carrier_inc h hx (hm zero_mem_delta)).sub_symm

/-! ## Coordinates, support, regularity -/

theorem transverse_maps (x : Polar) :
    MapsTo (L.transverse ℓ) (disc p x) (disc (p-r) (L.transverse ℓ x)) := by
  intro z hz
  have hz := mem_disc.mp hz
  rw [mem_disc, high_pi_iff]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Line.transverse,
    Pi.sub_apply, arr2_0, arr2_1, ← sub_div]
  · rw [sub_sub_sub_cancel_left]
    have hz' : High p (x.1 - z.1) := High.sub_symm hz.fst
    exact (hz'.div (h.valid.radius.abs.mul h.scale).low).mono (by rlinear)
  · exact hz.snd.snd.div h.scale.low

theorem screen_maps (ψ : K) (y : Y) :
    MapsTo (Function.uncurry (L.screen ℓ)) (disc p ψ ×ˢ disc (p-r) y)
      (disc p (L.screen ℓ ψ y)) := by
  rintro ⟨φ, z⟩ ⟨hφ, hz⟩
  have hφ : High p (φ-ψ) := mem_disc.mp hφ
  have hz := mem_disc.mp hz
  apply mem_disc.mpr
  simp only [Function.uncurry, Line.screen, Prod.mk_sub_mk, sub_sub_sub_cancel_left,
    sub_sub_sub_comm φ, ← mul_sub]
  exact High.pair (((h.valid.radius.abs.price.mul h.scale.price).mul_high
    (hz.sub_symm.apply 0)).mono (by rlinear)) (High.pair
    (hφ.sub ((((psigma h).mul h.scale.price).mul_high (hz.apply 0)).mono (by rlinear)))
    ((h.scale.price.mul_high (hz.apply 1)).mono (by rlinear)))

def Near (p e : ℝ) (L : Line) (x : Polar) :=
  Price (2*e-p) (x.1-L.τ) ∧ Price (2*e-p) x.2.2

theorem near_screen (ψ : K) {y : Y} (hy : Price (-(p+r-2*e)) y) :
    Near p e L (L.screen ℓ ψ y) := by
  simp only [Near, Line.screen, sub_right_comm L.τ, sub_self, zero_sub]
  exact ⟨(((h.valid.radius.abs.price.mul h.scale.price).mul (hy.apply 0)).neg).mono
      (by rlinear), (h.scale.price.mul (hy.apply 1)).mono (by rlinear)⟩

theorem near_iff (x : Polar) :
    Near p e L x ↔ Price (-(p+r-2*e)) (L.transverse ℓ x) := by
  constructor
  · rintro ⟨hq,hz⟩ i
    fin_cases i
    · exact (hq.sub_symm.div (h.valid.radius.abs.mul h.scale).low).mono (by rlinear)
    · exact (hz.div h.scale.low).mono (by rlinear)
  · intro hy
    simpa only [h.valid.screen_shear h.scale.ne_zero] using near_screen h (L.shear x) hy

theorem near_row (x : Polar) :
    Near p e L x ↔ Price (-p) (s.F 0 * (x.1-s.τ)) ∧ Price (-p) (s.F 0 * x.2.2) := by
  have iff (z : K) : Price (2*e-p) z ↔ Price (-p) (s.F 0 * z) := by
    refine ⟨fun hz => (h.freq.price.mul hz).mono (by rlinear), fun hz => ?_⟩
    rw [← mul_div_cancel_left₀ z h.freq.ne_zero]
    exact (hz.div h.freq.low).mono (by rlinear)
  rw [← iff, ← iff, ← h.time]
  rfl

theorem near_of_near {x z : Polar} (hx : Near p e L x) (hz : z ∈ disc p x) :
    Near p e L z := by
  have d := (mem_disc.mp hz).price.mono (show 2*e-p ≤ p by rlinear [pe h])
  refine ⟨Price.sub_trans d.fst hx.1, ?_⟩
  rw [← sub_add_cancel z.2.2 x.2.2]
  exact d.snd.snd.add hx.2

theorem near_film {v : Film} (hv : ScreenTube p s v) (x : Polar) (hx : v x ≠ 0) :
    Near p e L x :=
  (near_row h x).mpr (hv.support _ _ _ hx)

theorem near_expose {u : Pattern Hel} (hu : CutWeb p r e u)
    (x : Polar) (hx : L.exposeFilm ℓ g u x ≠ 0) :
    Near p e L x :=
  (near_iff h x).mpr (hu.support (L.shear x) _ (fun eq =>
    hx (by rw [Line.exposeFilm, eq, smul_zero, smul_zero])))

end

/-! ## Liftability of the coordinate changes -/

section
variable {A R : Type} [Reps A R] {S : Set A} {L : A → Line} {ℓ : A → K}

structure LiftCoord (S : Set A) (L : A → Line) (ℓ : A → K) : Prop where
  line : LiftsOn L S
  scale : LiftsOn ℓ S
  valid (a : A) : a ∈ S → (L a).Valid
  ne (a : A) : a ∈ S → ℓ a ≠ 0

namespace LiftCoord

variable (h : LiftCoord S L ℓ)
include h

theorem shear {x : A → Polar} (hx : LiftsOn x S) :
    LiftsOn (fun a => (L a).shear (x a)) S := by
  obtain ⟨-,ht,hb⟩ := liftsOn_line_iff.mp h.line
  exact hx.snd.fst.sub ((hx.fst.sub ht).div hb (fun _ ha => (h.valid _ ha).radius.ne_zero))

theorem transverse {x : A → Polar} (hx : LiftsOn x S) :
    LiftsOn (fun a => (L a).transverse (ℓ a) (x a)) S := by
  obtain ⟨-,ht,hb⟩ := liftsOn_line_iff.mp h.line
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact (ht.sub hx.fst).div (hb.abs.mul h.scale)
      (fun _ ha => mul_ne_zero (h.valid _ ha).radius.abs.ne_zero (h.ne _ ha))
  · exact hx.snd.snd.div h.scale h.ne

theorem screen {ψ : A → K} {y : A → Y} (hψ : LiftsOn ψ S) (hy : LiftsOn y S) :
    LiftsOn (fun a => (L a).screen (ℓ a) (ψ a) (y a)) S := by
  obtain ⟨-,ht,hb⟩ := liftsOn_line_iff.mp h.line
  have hs := hb.div hb.abs (fun _ ha => (h.valid _ ha).radius.abs.ne_zero)
  exact (ht.sub ((hb.abs.mul h.scale).mul (hy.apply 0))).pair
    ((hψ.sub ((hs.mul h.scale).mul (hy.apply 0))).pair (h.scale.mul (hy.apply 1)))

theorem factor : LiftsOn (fun a => (L a).factor) S := by
  obtain ⟨-,-,hb⟩ := liftsOn_line_iff.mp h.line
  exact ((LiftsOn.mul (.const _) hb.abs).sqrt).inv (fun _ ha =>
    (inv_pos.mp (h.valid _ ha).factor_pos).ne')

end LiftCoord

end

section
variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : K → K}
  (h : Tuned s p r e ℓ L g)
include h

theorem lift_const (A R : Type) [Reps A R] :
    LiftCoord univ (fun _ : A => L) (fun _ => ℓ) :=
  ⟨.const _, .const _, fun _ _ => h.valid, fun _ _ => h.scale.ne_zero⟩

theorem expose_lift {u : Pattern Hel} (hu : Lifts (Function.uncurry u)) :
    Lifts (L.exposeFilm ℓ g u) := by
  have hl := lift_const h Polar _
  have hs := hl.shear .id
  exact LiftsOn.smul (.const _) ((hs.post (lifts_stamp h.ribbon.lifts _)).smul
    ((hs.pair (hl.transverse .id)).post hu))

theorem develop_lift {v : Film} (hv : Lifts v) :
    Lifts (Function.uncurry (L.developFilm ℓ g v)) :=
  LiftsOn.smul (.const _) ((LiftsOn.id.fst.post (lifts_stamp h.ribbon.lifts _)).conj.smul
    (((lift_const h _ _).screen LiftsOn.id.fst LiftsOn.id.snd).post hv))

/-! ## Web ↔ film -/

omit h in
theorem arc_transverse {z : K → Polar} (hz : Arc z) :
    Arc (fun i => L.transverse ℓ (z i)) := by
  simp only [Line.transverse, div_eq_mul_inv]
  intro j
  fin_cases j
  · exact (Arc.sub (.const L.τ) hz.fst).mul (.const _)
  · exact hz.snd.snd.mul (.const _)

omit h in
theorem arc_screen {ψ : K → K} {y : K → Y} (hψ : Arc ψ) (hy : Arc y) :
    Arc (fun i => L.screen ℓ (ψ i) (y i)) :=
  Arc.pair (.sub (.const _) (.mul (.const _) (hy.apply 0)))
    (.pair (hψ.sub (.mul (.const _) (hy.apply 0))) (.mul (.const _) (hy.apply 1)))

omit h in
theorem conj_arc {c : K → KC} (hc : Arc c) : Arc (fun i => conj (c i)) :=
  ⟨by simpa only [KC.conj_re] using hc.1, by simpa only [KC.conj_im] using hc.2.neg⟩

omit h in
theorem arc_cs {c : K → KC} {a : K → Hel} (hc : Arc c) (ha : Arc a) :
    Arc (fun i => c i • a i) :=
  fun j => hc.mul (ha.apply j)

omit h in
theorem filmHol_screen {v : Film} :
    FilmHol p s 1 s.F v ↔ ∀ x : Polar,
    Hol (fun z : Polar => KC.phase (s.F x.2.1 * z.1 - s.G x.2.1 * z.2.1) • v z)
      (disc p x) := by
  have E (x : Polar) : disc p x =
      {z : Polar | High p ((z.1 - x.1)/1) ∧ High p (z.2 - x.2)} := by
    ext z
    rw [mem_disc, high_prod_iff, mem_ofPred, div_one]
    rfl
  simp only [FilmHol, E]

theorem expose_tube {u : Pattern Hel} (hu : CutWeb p r e u) :
    ScreenTube p s (L.exposeFilm ℓ g u) where
  lifts := expose_lift h hu.lifts
  periodic t φ z _ hk := by
    simp only [Line.exposeFilm, Line.shear, Line.transverse]
    rw [add_sub_right_comm, h.wind.periodic h.ribbon.periodic _ hk, hu.periodic _ hk]
  support t φ z hx := (near_row h (t,φ,z)).mp (near_expose h hu _ hx)
  hol := by
    rw [filmHol_screen]
    intro x z hz hm
    by_cases hx : Near p e L x
    · have au := hu.hol (L.shear x) (L.transverse ℓ x)
        ((arc_shear hz).pair (arc_transverse hz)) (fun _ hi =>
          ⟨shear_maps h x (hm hi), transverse_maps h x (hm hi)⟩)
      refine (Arc.smul (.const L.factor) (arc_cs (hol_phase h hx.1 hz hm) au)).congr ?_
      intro i _
      beta_reduce
      rw [Line.exposeFilm, mul_smul, smul_comm L.factor]
      rfl
    · refine (Arc.const 0).congr ?_
      intro i hi
      beta_reduce
      rw [show L.exposeFilm ℓ g u (z i) = 0 from by_contra fun ne =>
        hx (near_of_near h (near_expose h hu _ ne)
          (mem_disc.mpr (mem_disc.mp (hm hi)).sub_symm)), smul_zero]

theorem develop_web {v : Film} (hv : ScreenTube p s v) :
    CutWeb p r e (L.developFilm ℓ g v) where
  lifts := develop_lift h hv.lifts
  periodic ψ _ hk := by
    funext y
    simp only [Line.developFilm, Line.screen]
    rw [add_sub_right_comm, h.wind.periodic h.ribbon.periodic _ hk, hv.periodic _ _ _ hk]
  support ψ y hx := by
    have ne : v (L.screen ℓ ψ y) ≠ 0 := fun e => hx (by
      rw [Line.developFilm, e, smul_zero, smul_zero])
    have := (near_iff h _).mp (near_film h hv _ ne)
    rwa [h.valid.transverse_screen h.scale.ne_zero] at this
  hol ψ y := by
    intro a ha hm
    let x := L.screen ℓ ψ y
    have hz := arc_screen (L := L) (ℓ := ℓ) ha.fst ha.snd
    have mz := (screen_maps h ψ y).comp hm
    by_cases hx : Near p e L x
    · have av := (filmHol_screen.mp hv.hol) x hz mz
      refine (Arc.smul (.const L.factor⁻¹)
        (arc_cs (conj_arc (hol_phase h hx.1 hz mz)) av)).congr ?_
      intro i _
      simp only [Function.uncurry, Line.developFilm]
      rw [h.valid.shear_screen, ← mul_smul, map_mul, mul_comm (conj (KC.phase _)),
        mul_assoc, KC.conj_phase, ← KC.phase_add, neg_add_cancel, KC.phase_zero, mul_one]
    · refine (Arc.const 0).congr ?_
      intro i hi
      have vz : v (L.screen ℓ (a i).1 (a i).2) = 0 := by_contra fun ne =>
        hx (near_of_near h (near_film h hv _ ne)
          (mem_disc.mpr (mem_disc.mp (mz hi)).sub_symm))
      simp only [Function.uncurry, Line.developFilm, vz, smul_zero]

/-! ## Passage to radiation -/

theorem pack_tube {u : Pattern Hel} (hu : CutWeb p r e u) :
    Tube p s (L.pack ℓ g u) := by
  rw [Line.pack, h.frame]
  exact h.row.tubeRules.unradiation_tube (expose_tube h hu)

theorem radiation_pack {u : Pattern Hel} (hu : CutWeb p r e u) :
    radiation L.frm (L.pack ℓ g u) = L.exposeFilm ℓ g u := by
  rw [Line.pack, h.frame]
  exact h.row.tubeRules.radiation_unradiation (expose_tube h hu)

theorem unpack_web {a} (ha : Tube p s a) :
    CutWeb p r e (L.unpack ℓ g a) := by
  rw [Line.unpack, h.frame]
  exact develop_web h (h.row.tubeRules.radiation_tube ha)

theorem pack_unpack {a} (ha : Tube p s a) :
    L.pack ℓ g (L.unpack ℓ g a) = a := by
  rw [Line.pack, Line.unpack, h.valid.expose_develop h.scale.ne_zero, h.frame,
    h.row.tubeRules.unradiation_radiation ha]

def place (j : Fin 2) (u : Pattern KC) : Pattern Hel :=
  fun ψ y => Pi.single j (u ψ y)

omit h in
theorem place_web (j) {u} (hu : CutWeb p r e u) :
    CutWeb p r e (place j u) :=
  hu.linear (LinearMap.single K (fun _ => KC) j)

theorem packOne_tube (j) {u} (hu : CutWeb p r e u) :
    Tube p s (L.packOne ℓ j g u) :=
  pack_tube h (place_web j hu)

theorem unpackOne_web (j) {a} (ha : Tube p s a) :
    CutWeb p r e (L.unpackOne ℓ j g a) :=
  (unpack_web h ha).apply j

theorem unpackOne_packOne (j) {u} (hu : CutWeb p r e u) :
    L.unpackOne ℓ j g (L.packOne ℓ j g u) = u := by
  funext ψ y
  change L.unpack ℓ g (L.pack ℓ g (place j u)) ψ y j = _
  rw [Line.unpack, radiation_pack h (place_web j hu),
    h.valid.develop_expose h.scale.ne_zero, place, Pi.single_eq_same]

theorem unpack_one_congr (j) {a b} (hab : ∀ x, radiation L.frm a x j = radiation L.frm b x j) :
    L.unpackOne ℓ j g a = L.unpackOne ℓ j g b := by
  funext ψ y
  simp only [Line.unpackOne, Line.unpack, Line.developFilm, Pi.smul_apply, hab]

theorem radiation_congr (j) {a b} (hab : L.unpackOne ℓ j g a = L.unpackOne ℓ j g b) (x) :
    radiation L.frm a x j = radiation L.frm b x j := by
  rw [← h.valid.expose_develop h.scale.ne_zero g (radiation L.frm a),
    ← h.valid.expose_develop h.scale.ne_zero g (radiation L.frm b)]
  simp only [Line.exposeFilm, Pi.smul_apply]
  change _ • _ • L.unpackOne ℓ j g a _ _ = _
  rw [hab]
  rfl

/-! ## Coarse prices -/

theorem pfactor : ExactPrice 0 L.factor := by
  have two : ExactPrice 0 (2 : K) := by
    rw [← map_ofNat K.real]
    exact ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)
  have nn := mul_nonneg (mul_nonneg (by norm_num : (0:K) ≤ 2) K.pi_pos.le)
    (abs_nonneg L.β)
  simpa only [add_zero, zero_div, neg_zero, Line.factor] using
    (((two.mul .pi_const).mul h.valid.radius.abs).sqrt nn).inv

theorem price_packOne (j) {u} (hu : CutWeb p r e u) {q} (pu : Price q u) :
    Price (q - 100*p) (L.packOne ℓ j g u) := by
  have pu' : Price q (place j u) := by
    intro ψ y k
    by_cases eq : k = j
    · subst k; rw [place, Pi.single_eq_same]; exact pu ψ y
    · rw [place, Pi.single_eq_of_ne eq]; exact .zero
  have pf : Price q (L.exposeFilm ℓ g (place j u)) := fun _ =>
    ((pfactor h).price.smul ((Price.phase _).smul (pu' _ _))).mono (by rlinear)
  unfold Line.packOne Line.pack
  rw [h.frame]
  exact (h.row.tubeRules.price_unradiation (expose_tube h (place_web j hu)) pf).mono
    (by rlinear [pe h])

theorem price_unpackOne (j) {a} (ha : Tube p s a) {q} (pa : Price q a) :
    Price (q - 100*p) (L.unpackOne ℓ j g a) := by
  intro ψ y
  rw [Line.unpackOne, Line.unpack, h.frame]
  exact (((pfactor h).inv.price.smul ((Price.phase _).conj.smul
    (h.row.tubeRules.price_radiation ha pa _))).apply j).mono (by rlinear [pe h])

end

/-! ## Rendering -/

section
variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : Chirps}
  (h : TunedPair s p r e ℓ L g)
include h

theorem tube_add {a b} (ha : Tube p s a) (hb : Tube p s b) : Tube p s (a+b) := by
  rw [← pack_unpack (h 0) ha, ← pack_unpack (h 0) hb, ← Line.pack_add]
  exact pack_tube (h 0) ((unpack_web (h 0) ha).add (unpack_web (h 0) hb))

variable {u : Sheets}

theorem render_tube (hu : ∀ j, CutWeb p r e (u j)) :
    Tube p s (L.render ℓ g u) := by
  rw [Line.render, Fin.sum_univ_two]
  exact tube_add h (packOne_tube (h 0) _ (hu 0)) (packOne_tube (h 1) _ (hu 1))

theorem render_diag (hu : ∀ j, CutWeb p r e (u j)) (j : Fin 2) (x : Polar) :
    radiation L.frm (L.render ℓ g u) x j = radiation L.frm (L.packOne ℓ j (g j) (u j)) x j := by
  unfold Line.render
  change radiationLinear L.frm (∑ k, _) x j = _
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
  · rfl
  · intro k _ hne
    change radiation _ (L.pack ℓ _ (place k (u k))) x j = _
    rw [radiation_pack (h k) (place_web k (hu k))]
    simp only [Line.exposeFilm, Pi.smul_apply, place, Pi.single_eq_of_ne hne.symm, smul_zero]
  · simp

theorem recover_render (hu : ∀ j, CutWeb p r e (u j)) :
    L.recover ℓ g (L.render ℓ g u) = u :=
  funext fun j => (unpack_one_congr (h j) j (render_diag h hu j)).trans
    (unpackOne_packOne (h j) j (hu j))

theorem render_recover {a} (ha : Tube p s a) : L.render ℓ g (L.recover ℓ g a) = a := by
  have hu : ∀ j, CutWeb p r e (L.recover ℓ g a j) := fun j => unpackOne_web (h j) j ha
  have E : radiation s.r (L.render ℓ g (L.recover ℓ g a)) = radiation s.r a := by
    rw [← (h 0).frame]
    exact funext fun x => funext fun j =>
      radiation_congr (h j) j (congrFun (recover_render h hu) j) x
  have := congrArg (unradiation s.r) E
  have R := (h 0).row.tubeRules
  rwa [R.unradiation_radiation (render_tube h hu), R.unradiation_radiation ha] at this

end

/-! ## Liftable families -/

section
variable {A R : Type} [Reps A R] {S : Set A}
  {s : A → RayRow} {p r e : A → ℝ} {ℓ : A → K} {L : A → Line} {g : A → K → K}
  (h : TuneLift S s p r e ℓ L g)
include h

theorem lift_rad {a : A → Rad} (ha : ∀ i ∈ S, Tube (p i) (s i) (a i)) :
    LiftsOn (Function.uncurry fun i => radiation (L i).frm (a i)) (S ×ˢ univ) ↔
    LiftsOn (Function.uncurry a) (S ×ˢ univ) := by
  obtain ⟨b,hb⟩ := h.bound
  have hp : ∀ i ∈ S, p i ≤ b := fun i hi => by rlinear [hb i hi]
  have lr := (liftsOn_line_iff.mp h.liftL).1.congr (fun _ hi => (h.tuned _ hi).frame)
  have iff := lifts_radiation_iff (fun _ hi => (h.tuned _ hi).row) ⟨b,hp⟩ lr ha
  unfold LiftPacket at iff
  rw [prod_univ, prod_univ, ← iff]
  have E : EqOn (Function.uncurry fun i => radiation (L i).frm (a i))
      (Function.uncurry fun i => radiation (s i).r (a i)) (Prod.fst ⁻¹' S) :=
    fun _ hz => by simp only [Function.uncurry, (h.tuned _ hz).frame]
  exact ⟨fun l => l.congr E, fun l => l.congr E.symm⟩

theorem lift_coord (B T : Type) [Reps B T] :
    LiftCoord (S ×ˢ (univ : Set B)) (fun z => L z.1) (fun z => ℓ z.1) :=
  ⟨h.liftL.comp LiftsOn.id.fst (fun _ hz => hz.1),
   h.liftℓ.comp LiftsOn.id.fst (fun _ hz => hz.1),
   fun _ hz => (h.tuned _ hz.1).valid, fun _ hz => (h.tuned _ hz.1).scale.ne_zero⟩

theorem lift_stamp :
    LiftsOn (Function.uncurry fun i => stamp (ℓ i) (g i)) (S ×ˢ univ) :=
  liftsOn_stamp h.liftg h.liftℓ (fun _ hi => (h.tuned _ hi).scale.ne_zero)

theorem lift_pack (j) {u : A → Pattern KC}
    (hu : ∀ i ∈ S, CutWeb (p i) (r i) (e i) (u i))
    (lu : LiftsOn (fun z : A × K × Y => u z.1 z.2.1 z.2.2) (S ×ˢ univ)) :
    LiftsOn (Function.uncurry fun i => (L i).packOne (ℓ i) j (g i) (u i)) (S ×ˢ univ) := by
  apply (lift_rad h (fun _ hi => packOne_tube (h.tuned _ hi) j (hu _ hi))).mp
  have lc := lift_coord h Polar _
  have ls := lc.shear LiftsOn.id.snd
  have lt := lc.transverse LiftsOn.id.snd
  have ls' := (lift_stamp h).comp (LiftsOn.id.fst.pair ls) (fun _ hz => ⟨hz.1,trivial⟩)
  have lu' := lu.comp (LiftsOn.id.fst.pair (ls.pair lt)) (fun _ hz => ⟨hz.1,trivial⟩)
  refine (lc.factor.smul (ls'.smul (lu'.linear (LinearMap.single K (fun _ => KC) j)))).congr ?_
  exact fun z hz => congrFun
    (radiation_pack (h.tuned _ hz.1) (place_web j (hu _ hz.1))).symm z.2

theorem lift_unpack (j) {a : A → Rad} (ha : ∀ i ∈ S, Tube (p i) (s i) (a i))
    (la : LiftsOn (Function.uncurry a) (S ×ˢ univ)) :
    LiftsOn (fun z : A × K × Y =>
      (L z.1).unpackOne (ℓ z.1) j (g z.1) (a z.1) z.2.1 z.2.2) (S ×ˢ univ) := by
  have lc := lift_coord h (K × Y) _
  have lf := lc.factor.inv (fun _ hz => (lc.valid _ hz).factor_pos.ne')
  have lv := ((lift_rad h ha).mpr la).comp
    (LiftsOn.id.fst.pair (lc.screen LiftsOn.id.snd.fst LiftsOn.id.snd.snd))
    (fun _ hz => ⟨hz.1,trivial⟩)
  exact (lf.smul (((lift_stamp h).comp (LiftsOn.id.fst.pair LiftsOn.id.snd.fst)
    (fun _ hz => ⟨hz.1,trivial⟩)).conj.smul lv)).apply j

end

/-! ## Analytic families

Frame, scale and stamp can vary along paths with sufficiently small
increments. We only track coordinate changes on support; for example it
wouldn't work to evaluate across the sheared longitude at arbitrarily
large values of the time.
-/

section
variable {s : K → RayRow} {p r e : ℝ} {ℓ : K → K} {L : K → Line} {g : K → K → K}
  (h : TuneArc s p r e ℓ L g)
include h

theorem pp : 0 < p := (pe (h.tuned 0 zero_mem_delta)).2.2

theorem bscale : Breeze (4*p) r ℓ :=
  ⟨h.arcℓ, fun _ hi => (h.tuned _ hi).scale.price,
    fun _ hi => (h.step _ hi).fst.mono (by rlinear [pp h])⟩

theorem lscale (i) (hi : i ∈ delta) : Low r (ℓ i) :=
  (h.tuned i hi).scale.low

theorem bt : Breeze (4*p) 0 (fun i => (L i).τ) :=
  ⟨h.arcL.2.1, fun _ hi => (h.tuned _ hi).valid.time,
    fun _ hi => (h.step _ hi).snd.snd.fst.mono (by rlinear [pp h])⟩

theorem bb : Breeze (4*p) 0 (fun i => (L i).β) :=
  ⟨h.arcL.2.2, fun _ hi => (h.tuned _ hi).valid.radius.price,
    fun _ hi => (h.step _ hi).snd.snd.snd.fst.mono (by rlinear [pp h])⟩

theorem lb (i) (hi : i ∈ delta) : Low 0 (L i).β :=
  (h.tuned i hi).valid.radius.low

theorem ba : Breeze (4*p) 0 (fun i => |(L i).β|) :=
  (bb h).abs (lb h _ zero_mem_delta)

theorem bs : Breeze (4*p) 0 (fun i => (L i).σ) :=
  ((bb h).div (ba h) (fun _ hi => (lb h _ hi).abs)).mono (by rlinear)

theorem factor_arc : Arc (fun i => (L i).factor) ∧ Arc (fun i => (L i).factor⁻¹) := by
  have ep (i) (hi : i ∈ delta) : ExactPrice 0 (L i).factor⁻¹ := by
    simpa only [neg_zero] using (pfactor (h.tuned _ hi)).inv
  suffices a : Arc (fun i => (L i).factor⁻¹) from ⟨by
    simpa only [inv_inv] using a.inv (fun i hi => (ep i hi).price)
      (ep 0 zero_mem_delta).low, a⟩
  have two : ExactPrice 0 (2 : K) := by
    rw [← map_ofNat K.real]; exact .real (by norm_num)
  have e (i) (hi : i ∈ delta) := (two.mul .pi_const).mul
    (h.tuned _ hi).valid.radius.abs
  simp only [Line.factor, inv_inv]
  exact (Arc.mul (.const _) (ba h).arc).sqrt (e _ zero_mem_delta).low
    (fun _ hi => (e _ hi).price.sub (e _ zero_mem_delta).price)

theorem breeze_tone (ψ) : Breeze (4*p) (-2*p) (fun i => tone (ℓ i) (g i) ψ) := by
  have bg : Breeze (4*p) (-2*p+(r+r)) (fun i => g i ψ) := by
    refine ⟨h.arcg.apply _, fun i hi => ?_, fun i hi =>
      ((h.step i hi).snd.snd.snd.snd.apply ψ).mono (by rlinear [pp h])⟩
    have bt := tone_price (h.tuned i hi) ψ
    unfold tone at bt
    rw [← div_mul_cancel₀ (g i ψ) (pow_ne_zero 2 (lscale h i hi).ne_zero)]
    exact bt.mul ((bscale h).sq.price i hi)
  have l (i) (hi : i ∈ delta) : Low (r+r) (ℓ i ^ 2) := by
    rw [pow_two]; exact (lscale h i hi).mul (lscale h i hi)
  exact (bg.div (bscale h).sq l).mono (by rlinear)

theorem arc_stamp_family : Arc (fun i => stamp (ℓ i) (g i)) := by
  have eq (i) : stamp (ℓ i) (g i) = stamp 1 (tone (ℓ i) (g i)) := by
    funext x
    rw [stamp_eq, stamp, one_pow, div_one]
  simp only [eq]
  refine arc_stamp (fun _ hi => tone_ribbon (h.tuned _ hi))
    (fun ψ => (breeze_tone h ψ).arc) (fun i hi => ?_) (fun i hi ψ => ?_)
  · rw [Wind, one_pow, div_one, tone_eq]
    have hw := (h.tuned i hi).wind
    rw [Wind, div_eq_inv_mul] at hw
    rw [show integralZ circleZ (_ • g i) = _ by exact integralZ_smul _ _ _]
    exact hw
  · beta_reduce
    rw [one_pow, div_one]
    exact ((breeze_tone h ψ).step i hi).price.mono (by rlinear [pp h])

theorem stamp_rib (i) (hi : i ∈ delta) : Ribbon (2*p) (stamp (ℓ i) (g i)) := by
  have t := h.tuned i hi
  exact (t.ribbon.mono (show p ≤ 2*p by rlinear [pp h])).stamp_ribbon t.wind
    (fun ψ => (tone_price t ψ).mono (by rlinear))

theorem arc_expose {u : K → Pattern Hel} (hu : ∀ i ∈ delta, CutWeb p r e (u i)) (au : Arc u) :
    Arc (fun i => (L i).exposeFilm (ℓ i) (g i) (u i)) := by
  intro x
  by_cases hz : Price 0 x.1 ∧ Price 0 x.2.2
  swap
  · refine (Arc.const 0).congr (fun i hi => Eq.symm (by_contra fun ne => ?_))
    have t := h.tuned i hi
    have hn := near_expose t (hu i hi) x ne
    have le : 0 ≤ 2*e-p := by rlinear [pe t]
    apply hz
    refine ⟨?_, hn.2.mono le⟩
    rw [← sub_add_cancel x.1 (L i).τ]
    exact (hn.1.mono le).add t.valid.time
  have bs := ((Breeze.const hz.1).sub (bt h)).div (bb h) (lb h)
  have hs : Arc (fun i => (L i).shear x) := (Arc.const x.2.1).sub bs.arc
  have ds i (hi : i ∈ delta) : High (2*p) ((L i).shear x - (L 0).shear x) := by
    unfold Line.shear
    rw [sub_sub_sub_cancel_left]
    exact (bs.step i hi).sub_symm.mono (by rlinear [pp h])
  have b0 := ((bt h).sub (Breeze.const hz.1)).div ((ba h).mul (bscale h))
    (fun i hi => (lb h i hi).abs.mul (lscale h i hi))
  have b1 := (Breeze.const hz.2).div (bscale h) (lscale h)
  have hy : Arc (fun i => (L i).transverse (ℓ i) x) := by
    intro j
    fin_cases j
    · exact b0.arc
    · exact b1.arc
  have ac := arc_eval_ribbon (stamp_rib h) (arc_stamp_family h) hs ds
  refine (factor_arc h).1.smul (arc_cs ac (arc_eval_web hu au hs
    (fun i hi => (ds i hi).mono (by rlinear [pp h])) hy (fun i hi => high_pi_iff.mpr ?_)))
  intro j
  fin_cases j
  · exact (b0.step i hi).mono (by rlinear [pp h])
  · exact (b1.step i hi).mono (by rlinear [pp h])

theorem move_screen (ψ : K) {y : Y} (hy : Price (-r) y) :
    Arc (fun i => (L i).screen (ℓ i) ψ y) ∧ ∀ i ∈ delta,
      High (2*p) ((L i).screen (ℓ i) ψ y - (L 0).screen (ℓ 0) ψ y) := by
  have y₀ := hy.apply 0
  have bq := (bt h).sub ((((ba h).mul (bscale h)).mul (.const y₀)).mono (by rlinear))
  have bφ := ((bs h).mul (bscale h)).mul (.const y₀)
  have bz := (bscale h).mul (.const (hy.apply 1))
  refine ⟨bq.arc.pair (((Arc.const ψ).sub bφ.arc).pair bz.arc), fun i hi => ?_⟩
  simp only [Line.screen, Prod.mk_sub_mk, sub_sub_sub_cancel_left]
  exact ((bq.step i hi).mono (by rlinear [pp h])).pair
    (((bφ.step i hi).sub_symm.mono (by rlinear [pp h])).pair
      ((bz.step i hi).mono (by rlinear [pp h])))

theorem arc_develop {v : K → Film} (hv : ∀ i ∈ delta, ScreenTube p (s i) (v i)) (av : Arc v) :
    Arc (fun i => (L i).developFilm (ℓ i) (g i) (v i)) := by
  intro ψ y
  by_cases hy : Price (-r) y
  swap
  · refine (Arc.const 0).congr (fun i hi => ?_)
    have t := h.tuned i hi
    exact ((develop_web t (hv i hi)).eq_zero ψ
      (fun py => hy (py.mono (by rlinear [pe t])))).symm
  obtain ⟨hx,dx⟩ := move_screen h ψ hy
  refine (factor_arc h).2.smul (arc_cs (conj_arc ((arc_stamp_family h).apply ψ))
    (arc_diag (fun i j => v i ((L j).screen (ℓ j) ψ y))
      (fun i hi => ?_) (fun _ _ => av.apply _)))
  exact (h.tuned i hi).row.tubeRules.hol_screen (hv i hi) _ hx (fun j hj => mem_disc.mpr (dx j hj))

theorem arc_rad {a : K → Rad} (ha : ∀ i ∈ delta, Tube p (s i) (a i)) :
    Arc (fun i => radiation (L i).frm (a i)) ↔ Arc a := by
  have f := fun i hi => (h.tuned i hi).frame
  have ar : Arc (fun i => (s i).r) := h.arcL.1.congr f
  have d i (hi : i ∈ delta) : High (2*p) ((s i).r.1 - (s 0).r.1) := by
    rw [← f i hi, ← f 0 zero_mem_delta]
    exact (h.step i hi).snd.fst.mono (by rlinear [pp h])
  rw [← arc_radiation_iff (fun i hi => (h.tuned i hi).row) ar d ha]
  constructor <;> refine fun a => a.congr (fun i hi => ?_)
    <;> simp only [f i hi]

theorem arc_pack (j) {u : K → Pattern KC} (hu : ∀ i ∈ delta, CutWeb p r e (u i)) (au : Arc u) :
    Arc (fun i => (L i).packOne (ℓ i) j (g i) (u i)) := by
  apply (arc_rad h (fun i hi => packOne_tube (h.tuned i hi) j (hu i hi))).mp
  have u' := fun i hi => place_web j (hu i hi)
  have a' : Arc (fun i => place j (u i)) := fun ψ y =>
    ((au.apply ψ).apply y).linear (LinearMap.single K (fun _ => KC) j)
  exact (arc_expose h u' a').congr (fun i hi =>
    (radiation_pack (h.tuned i hi) (u' i hi)).symm)

theorem arc_unpack (j) {a : K → Rad} (ha : ∀ i ∈ delta, Tube p (s i) (a i)) (aa : Arc a) :
    Arc (fun i => (L i).unpackOne (ℓ i) j (g i) (a i)) := by
  have v (i) (hi : i ∈ delta) : ScreenTube p (s i) (radiation (L i).frm (a i)) := by
    rw [(h.tuned i hi).frame]
    exact (ha i hi).radiation (h.tuned i hi).row
  exact fun ψ y => (((arc_develop h v ((arc_rad h ha).mpr aa)).apply ψ).apply y).apply j

end

/-! ## Inner product: change of variables -/

section

open WarpCov

theorem slice_pair : Cart.Reindex (fun y : K × K => arr2 y.2 y.1) := by
  refine ⟨?_, ?_⟩
  · change (Σ _ : Fin 2, Unit) ≃ Unit ⊕ Unit
    exact {
      toFun := fun i => if i.1 = 0 then .inr () else .inl ()
      invFun := Sum.elim (fun _ => ⟨1,()⟩) (fun _ => ⟨0,()⟩)
      left_inv := by rintro ⟨i,⟨⟩⟩; fin_cases i <;> rfl
      right_inv := by rintro (_|_) <;> rfl
    }
  · rintro y ⟨i,⟨⟩⟩
    fin_cases i <;> rfl

variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : K → K}
  (h : Tuned s p r e ℓ L g)
include h

-- Latitude integral can be extended to the full line.

theorem cov_strip {f : K → KC} (lf : Lifts f) (sf : ∀ z, f z ≠ 0 → Price (-(p+r-2*e)) z) :
    (∫ᶻ z in -1..1, f (z/ℓ)) = |ℓ| • integralZ volumeZ f := by
  have ne := h.scale.ne_zero
  rw [← cov_scale (lf.integrable_volumeZ ⟨_,sf⟩) ne]
  symm
  refine volumeZ_eq_boxZ ((LiftsOn.div .id (.const _) (fun _ _ => ne)).post lf) ?_ ?_
  · intro i
    change (-1:K) ≤ 1
    norm_num
  intro z hz
  have pz : High 0 z := by
    rw [← div_mul_cancel₀ z ne]
    exact ((sf _ hz).mul h.scale.price).high (by rlinear [pe h])
  have hlt := pz.abs_lt (ExactPrice.one (A := K)).low
  rw [abs_one] at hlt
  rw [boxZ_set_k, uIcc_of_le (by norm_num : (-1:K) ≤ 1)]
  exact abs_le.mp hlt.le

theorem cov_plane {f : Y → KC} (lf : Lifts f)
    (sf : ∀ y, f y ≠ 0 → Price (-(p+r-2*e)) y) (φ : K) :
    (∫ᶻ z in -1..1, ∫ᶻ t, f (L.transverse ℓ (t,φ,z))) =
      (|L.β| * ℓ^2) • integralZ volumeZ f := by
  let w := fun x : K × K => f (arr2 x.2 x.1)
  let F z := ∫ᶻ t, w (z,t)
  have lw : Lifts w := by
    refine LiftsOn.post (LiftsOn.pi ?_) lf
    intro i
    fin_cases i
    · exact LiftsOn.id.snd
    · exact LiftsOn.id.fst
  have sw (x) (hx : w x ≠ 0) : Price (-(p+r-2*e)) x :=
    ⟨sf _ hx 1, sf _ hx 0⟩
  have iw := lw.integrable_volumeZ ⟨_,sw⟩
  have lF : Lifts F := by
    apply LiftsOn.integralZ (lw.mono (subset_univ _))
    obtain ⟨B,hB,b⟩ := encl (A := K) (-(p+r-2*e))
    rw [volumeZ_set]
    exact ⟨_,hB,subset_univ _, fun z _ t _ hz => b _ (sw (z,t) hz).snd⟩
  have sF (z) (hz : F z ≠ 0) : Price (-(p+r-2*e)) z := by
    by_contra hn
    have : ∀ t, w (z,t) = 0 := fun t => by_contra fun ne => hn (sw _ ne).fst
    exact hz (by simp only [F,this,integralZ_zero])
  have i (z) : IntegrableZ (fun t => w (z,t)) volumeZ :=
    ((LiftsOn.pair (.const z) .id).post lw).integrable_volumeZ
      ⟨_, fun t ht => (sw (z,t) ht).snd⟩
  have E (z) : (∫ᶻ t, f (L.transverse ℓ (t,φ,z))) =
      abs (|L.β| * ℓ) • F (z/ℓ) :=
    cov_affine (i (z/ℓ)) (h.valid.radius.abs.mul h.scale).ne_zero L.τ
  simp only [E]
  rw [integralZ_smul, cov_strip h lF sF, ← mul_smul,
    abs_mul, abs_abs, mul_assoc, ← pow_two, sq_abs,
    ← volumeZ_reindex slice_pair (lf.integrable_volumeZ ⟨_,sf⟩), volumeZ_prod iw]

omit h in
theorem circle_swap {f : Pattern KC} (lf : Lifts (Function.uncurry f))
    (q : ℝ) (sf : ∀ ψ y, f ψ y ≠ 0 → Price q y) :
    (∫ᶻ ψ, ∫ᶻ y, f ψ y ∂volumeZ ∂circleZ) = ∫ᶻ y, ∫ᶻ ψ, f ψ y ∂circleZ ∂volumeZ := by
  apply integralZ_swap (lf.mono (subset_univ _))
  rw [volumeZ_set]
  obtain ⟨B,hB,b⟩ := encl (A := Y) q
  exact ⟨_,(MeasureZ.compact_set circleZ).prod hB, prod_mono Subset.rfl (subset_univ _),
    fun z hz ne => ⟨hz.1,b _ (sf z.1 z.2 ne)⟩⟩

theorem cov_screen {u : Pattern KC} (hu : CutWeb p r e u) :
    (∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1, ∫ᶻ t,
      L.factor^2 • u (L.shear (t,φ,z)) (L.transverse ℓ (t,φ,z))) =
    ℓ^2 • ∫ᶻ ψ, integralZ volumeZ (u ψ) ∂circleZ := by
  let f := fun φ y => u (φ + L.σ*ℓ*y 0) y
  have lf : Lifts (Function.uncurry f) :=
    ((LiftsOn.id.fst.add (.mul (.const (L.σ*ℓ)) (LiftsOn.id.snd.apply 0))).pair
      LiftsOn.id.snd).post hu.lifts
  have sf φ y : f φ y ≠ 0 → Price (-(p+r-2*e)) y := hu.support _ y
  have E (t φ z) :
      u (L.shear (t,φ,z)) (L.transverse ℓ (t,φ,z)) = f φ (L.transverse ℓ (t,φ,z)) := by
    have eq := congrArg (·.2.1) (h.valid.screen_shear h.scale.ne_zero (t,φ,z))
    simp only [Line.screen] at eq
    rw [sub_eq_iff_eq_add.mp eq]
  have M : (2*K.pi) * (L.factor^2 * (|L.β| * ℓ^2)) = ℓ^2 := by
    have b := h.valid.radius.abs.ne_zero
    have c := K.pi_pos.ne'
    rw [Line.factor, inv_pow, K.sq_sqrt
      (mul_nonneg (mul_nonneg (by norm_num) K.pi_pos.le) (abs_nonneg _))]
    field_simp
  rw [boxZ_eq_circleZ]
  simp only [integralZ_smul, E]
  simp_rw [cov_plane h (f := f _) ((LiftsOn.pair (.const _) .id).post lf) (sf _)]
  rw [integralZ_smul, ← mul_smul (L.factor^2), ← mul_smul, M, circle_swap lf _ sf,
    circle_swap hu.lifts _ hu.support]
  congr 1
  exact integralZ_congr (fun y _ => circleZ_translate _ (hu.ribbon y).periodic (hu.ribbon y).lifts)

/-- Inner product in one helicity. -/
def oneIP (v w : Film) (j : Fin 2) : KC :=
  ∫ᶻ φ in 0..2*K.pi, ∫ᶻ z in -1..1, ∫ᶻ t, kip (v (t,φ,z) j) (w (t,φ,z) j)

theorem kip_tube {a b} (ha : Tube p s a) (hb : Tube p s b) :
    kip2 a b = ∑ j, oneIP (radiation L.frm a) (radiation L.frm b) j := by
  rw [← filmIP_radiation L.frm (ha.rad h.row).nice (hb.rad h.row).nice]
  simp only [filmIP, kip_pi, Fin.sum_univ_two, integralZ_add, oneIP]

theorem single_rad {u : Pattern KC} (hu : CutWeb p r e u) (j k : Fin 2) (x : Polar) :
    radiation L.frm (L.packOne ℓ j g u) x k =
    L.factor • stamp ℓ g (L.shear x) • place j u (L.shear x) (L.transverse ℓ x) k := by
  change radiation L.frm (L.pack _ _ (place j u)) x k = _
  rw [radiation_pack h (place_web j hu)]
  rfl

theorem oneIP_pack (j) {u v : Pattern KC} (hu : CutWeb p r e u) (hv : CutWeb p r e v) :
    oneIP (radiation L.frm (L.packOne ℓ j g u)) (radiation L.frm (L.packOne ℓ j g v)) j =
    ℓ^2 • ∫ᶻ ψ, kip2 (u ψ) (v ψ) ∂circleZ := by
  have E (ψ) (x y : KC) :
      kip (L.factor • stamp ℓ g ψ • x) (L.factor • stamp ℓ g ψ • y) =
        L.factor^2 • kip x y := by
    rw [kip_real_left, kip_real_right, kip_smul_left, kip_smul_right, ← mul_assoc,
      conj_stamp_mul_self, one_mul, ← mul_smul, sq]
  simp only [oneIP, single_rad h hu, single_rad h hv, place, Pi.single_eq_same, E]
  have hw : CutWeb p r e (fun ψ y => kip (u ψ y) (v ψ y)) := hu.bilinear hv kipLinear
  simp only [kip2]
  have q := cov_screen h hw
  exact q

theorem packOne_kip2 (j) {u v : Pattern KC} (hu : CutWeb p r e u) (hv : CutWeb p r e v) :
    kip2 (L.packOne ℓ j g u) (L.packOne ℓ j g v) =
      ℓ^2 • ∫ᶻ ψ, kip2 (u ψ) (v ψ) ∂circleZ := by
  rw [kip_tube h (packOne_tube h j hu) (packOne_tube h j hv),
    Finset.sum_eq_single j, oneIP_pack h j hu hv]
  · intro k _ hk
    simp only [oneIP, single_rad h hu, place, Pi.single_eq_of_ne hk,
      smul_zero, kip_zero_left, integralZ_zero]
  · simp

omit h in
theorem render_kip2 {g : Chirps} (t : TunedPair s p r e ℓ L g)
    {u v : Sheets} (hu : ∀ j, CutWeb p r e (u j)) (hv : ∀ j, CutWeb p r e (v j)) :
    kip2 (L.render ℓ g u) (L.render ℓ g v) =
      ℓ^2 • ∑ j, ∫ᶻ ψ, kip2 (u j ψ) (v j ψ) ∂circleZ := by
  rw [kip_tube (t 0) (render_tube t hu) (render_tube t hv), Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← oneIP_pack (t j) j (hu j) (hv j)]
  simp only [oneIP, render_diag t hu, render_diag t hv]

end

/-! ## Motions -/

section
variable {s : RayRow} {p r e : ℝ} {ℓ : K} {L : Line} {g : K → K}
  (h : Tuned s p r e ℓ L g)
include h

omit h in
theorem unpack_val (j) (a) (ψ y) :
    L.unpackOne ℓ j g a ψ y = L.factor⁻¹ •
      (conj (stamp ℓ g ψ) * radiation L.frm a (L.screen ℓ ψ y) j) := rfl

theorem shift_amp (t ψ : K) (z : KC) :
    L.factor⁻¹ • (conj (stamp ℓ (fun x => g (x+t)) ψ) * z) =
    KC.phase (t * (integralZ circleZ g / ℓ^2)) *
      (L.factor⁻¹ • (conj (stamp ℓ g (ψ+t)) * z)) := by
  rw [h.ribbon.stamp_translate, map_mul, KC.conj_phase,
    mul_smul_comm, ← mul_assoc, ← mul_assoc, ← KC.phase_add,
    add_neg_cancel, KC.phase_zero, one_mul]

theorem flip (j) {a} (ha : Tube p s a) :
    L.unpackOne ℓ j (fun ψ => g (ψ+K.pi)) (rflip a) =
      fun ψ y => KC.phase (K.pi * (integralZ circleZ g / ℓ^2)) *
        L.unpackOne ℓ j.rev g a (ψ+K.pi) (yflip y) := by
  funext ψ y
  rw [unpack_val, unpack_val, shift_amp h]
  simp only [Line.screen, radiation_rflip _ ha.ess.2, yflip, arr2_0, arr2_1, mul_neg,
    add_sub_right_comm]

theorem spin (j) (t : K) {a} (_ha : Tube p s a) :
    L.unpackOne ℓ j (fun ψ => g (ψ-t))
      (rspin (L.frm * KS3.az t * L.frm⁻¹) a) =
      fun ψ y => KC.phase ((-t) * (integralZ circleZ g / ℓ^2)) *
        L.unpackOne ℓ j g a (ψ-t) y := by
  funext ψ y
  simp only [sub_eq_add_neg, unpack_val, radiation_rspin]
  let fr := (L.frm * KS3.az t * L.frm⁻¹)⁻¹ * L.frm
  have eq : fr * KS3.az t = L.frm := by
    unfold fr
    rw [mul_assoc, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have az : radiation L.frm a (L.screen ℓ (ψ+-t) y) =
      radiation fr a (L.screen ℓ ψ y) := by
    rw [← eq, Line.screen, radiation_az, Line.screen,
      add_sub_right_comm, neg_add_cancel_right]
  rw [shift_amp h, az]

theorem relocate (j) (R t) {b : K} (hb : 0 < b) {a} (ha : Tube p s a) :
    (L.relocate R b t).unpackOne ℓ j g (rshift t (rdil b (rspin R a))) =
      L.unpackOne ℓ j g a := by
  have hn : RadNice (rspin R a) :=
    ((rspin_laws R).rad (pe h).2.2.le (ha.rad h.row)).nice
  have σ : (L.relocate R b t).σ = L.σ := by
    change (_*_) / |b * L.β| = _
    rw [abs_mul, abs_of_pos hb, mul_div_mul_left _ _ hb.ne']
    rfl
  have f : (L.relocate R b t).factor⁻¹ = L.factor⁻¹ * K.sqrt b := by
    simp only [Line.factor, Line.relocate, abs_mul, abs_of_pos hb, inv_inv]
    rw [mul_left_comm _ b, K.sqrt_mul hb.le, mul_comm]
  funext ψ y
  rw [unpack_val, unpack_val, f, Line.screen, σ, radiation_rshift,
    radiation_rdil _ hn hb, radiation_rspin]
  simp only [Line.relocate, abs_mul, abs_of_pos hb, inv_mul_cancel_left, Pi.smul_apply]
  rw [sub_right_comm, add_sub_cancel_right, mul_assoc b, mul_assoc b, ← mul_sub,
    mul_div_cancel_left₀ _ hb.ne', mul_smul_comm, mul_smul,
    smul_inv_smul₀ (K.sqrt_pos.mpr hb).ne']
  rfl

/-! ## Infinitesimal operators -/

def amp (L : Line) (ℓ : K) (g : K → K) (ψ : K) : KC :=
  L.factor⁻¹ • conj (stamp ℓ g ψ)

omit h in
theorem unpack_amp (j) (a) (ψ y) :
    L.unpackOne ℓ j g a ψ y = amp L ℓ g ψ * radiation L.frm a (L.screen ℓ ψ y) j := by
  rw [unpack_val, amp, smul_mul_assoc]

theorem amp_deriv (ψ) :
    HasDifZ (amp L ℓ g) ψ 1 ((g ψ/ℓ^2) • (-KC.I * amp L ℓ g ψ)) := by
  let C : KC →ₗ[K] KC := {
    toFun := conj
    map_add' := map_add _
    map_smul' := by
      intros
      simp only [KC.smul_def, map_mul, KC.conj_ofK, RingHom.id_apply] }
  unfold amp
  rw [mul_smul_comm, smul_comm _ L.factor⁻¹]
  apply HasDifZ.const_smul
  rw [← KC.conj_I, ← map_mul]
  change HasDifZ _ ψ 1 (_ • C _)
  rw [← C.map_smul]
  exact ((h.ribbon.hasDifZ_stamp ℓ ψ).linear C)

variable (j : Fin 2) {a : Rad} (ha : Tube p s a) (ψ : K) (y : Y)
include ha

theorem rad_hol (x) : HolAt (radiation L.frm a) x := by
  rw [h.frame]
  exact ⟨_, h.row.tubeRules.hol_screen (ha.radiation h.row) x⟩

theorem axle_amp :
    axle ℓ g (L.unpackOne ℓ j g a) ψ y =
    amp L ℓ g ψ * (-KC.I * difZ (radiation L.frm a) (L.screen ℓ ψ y) (0,1,0) j) := by
  have hx : HasDifZ (fun x => L.screen ℓ x y) ψ 1 (0,1,0) :=
    .pair (.const _) (.pair (by
      simpa only [sub_zero] using (HasDifZ.id (x := ψ) (v := 1)).sub
        (.const (L.σ*ℓ*y 0))) (.const _))
  have d := (amp_deriv h ψ).mul ((hx.comp (rad_hol h ha _)).apply j)
  simp only [axle, unpack_amp]
  rw [d.difZ, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
    ← mul_assoc, neg_mul_neg, KC.I_mul_I, neg_one_mul, neg_mul, smul_neg,
    ← add_assoc, add_neg_cancel, zero_add, mul_left_comm]

def ydir (L : Line) (ℓ : K) (v : Y) : Polar :=
  (-(|L.β| * ℓ*v 0), -(L.σ*ℓ*v 0), ℓ*v 1)

theorem transverse_amp (v) :
    difZ (L.unpackOne ℓ j g a ψ) y v =
    amp L ℓ g ψ * difZ (radiation L.frm a) (L.screen ℓ ψ y) (ydir L ℓ v) j := by
  have hx : HasDifZ (L.screen ℓ ψ) y v (ydir L ℓ v) := by
    have d (b c : K) : HasDifZ (fun z => b-c*z 0) y v (-(c*v 0)) := by
      rw [← zero_sub]
      exact (HasDifZ.const b).sub ((HasDifZ.id.apply 0).const_smul c)
    exact (d _ _).pair ((d _ _).pair ((HasDifZ.id.apply 1).const_smul _))
  rw [funext (unpack_amp (L := L) (g := g) (ℓ := ℓ) j a ψ)]
  rw [((HasDifZ.const (amp L ℓ g ψ)).mul ((hx.comp (rad_hol h ha _)).apply j)).difZ,
    zero_mul, zero_add]

theorem combo (v : Y) (b c : K) {w}
    (hw : w = b • ((0,1,0) : Polar) + c • ydir L ℓ v) :
    b • axle ℓ g (L.unpackOne ℓ j g a) ψ y +
    c • (-KC.I * difZ (L.unpackOne ℓ j g a ψ) y v) =
    amp L ℓ g ψ * (-KC.I * difZ (radiation L.frm a) (L.screen ℓ ψ y) w j) := by
  have hol := rad_hol h ha (L.screen ℓ ψ y)
  rw [axle_amp h j ha, transverse_amp h j ha, hw, hol.difZ_dir_add,
    hol.difZ_dir_smul, hol.difZ_dir_smul, Pi.add_apply, mul_add, mul_add,
    Pi.smul_apply, Pi.smul_apply, mul_smul_comm, mul_smul_comm,
    mul_smul_comm, mul_smul_comm]
  rw [mul_left_comm (-KC.I) (amp ..)]

theorem energy_amp :
    L.energy ℓ g (L.unpackOne ℓ j g a) ψ y =
      amp L ℓ g ψ * (KC.I * difZ (radiation L.frm a) (L.screen ℓ ψ y) (1,0,0) j) := by
  rw [Line.energy, combo h j ha (w := -(1,0,0)), (rad_hol h ha _).difZ_dir_neg,
    Pi.neg_apply, neg_mul_neg]
  have nb := h.valid.radius.abs.ne_zero
  have nl := h.scale.ne_zero
  simp only [ydir, h.valid.σ_eq, arr2_0, arr2_1, mul_one, mul_zero,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_neg, Prod.snd_neg]
    <;> field_simp <;> ring

variable [MomentTheory]

theorem actions : RadiationAct L.frm a := by
  rw [h.frame]
  exact radiation_act h.row ha

theorem dens (w) :
    L.unpackOne ℓ j g (mADens w a) = fun ψ' y' =>
      w (L.sky ℓ ψ' y') * L.energy ℓ g (L.unpackOne ℓ j g a) ψ' y' := by
  funext x v
  rw [energy_amp h j ha, unpack_amp, Line.sky, Line.screen, (actions h ha).dens,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem clock : L.unpackOne ℓ j g (mATime 1 a) = L.clockOp ℓ g (L.unpackOne ℓ j g a) := by
  funext x v
  rw [Line.clockOp, energy_amp h j ha]
  rw [unpack_amp, unpack_amp, Line.screen, (actions h ha).time (w := 1) ⟨0, .const _⟩]
  rw [Pi.one_apply, one_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm, KC.smul_def (1/2)]
  have half (a b : KC) : a * (KC.I * (KC.ofK (1/2) * b)) = KC.I / 2 * (a * b) := by
    change _ * (_ * (algebraMap K KC (1/2) * _)) = _
    rw [map_div₀, map_one, map_ofNat]
    ring
  rw [half]

open Matrix in
theorem ang (w) :
    L.unpackOne ℓ j g (rang (L.frm.rotate *ᵥ w) a) =
      L.ang ℓ j g w (L.unpackOne ℓ j g a) := by
  funext x v
  have c (b d : K) := combo h j ha x v (arr2 0 1) b (d/ℓ) (w := (0,b,d)) (by
    simp [ydir, div_mul_cancel₀ _ h.scale.ne_zero])
  rw [Line.ang]
  rw [c, unpack_amp, unpack_amp, Line.screen, (actions h ha).ang, mul_add,
    mul_smul_comm]

end

end KineProof

open KineProof in
public theorem makeKinematics [GenericTheory] [IntegrationTheory] [ArcTheory]
    [ElemTheory] [RibbonTheory] [TubeTheory] [MomentTheory] : Kinematics where
  pack_tube := pack_tube
  radiation_pack := radiation_pack
  unpack_web := unpack_web
  pack_unpack := pack_unpack
  packOne_tube := packOne_tube
  unpackOne_web := unpackOne_web
  unpackOne_packOne := unpackOne_packOne
  render_tube := render_tube
  recover_render := recover_render
  render_recover := render_recover
  render_kip2 := render_kip2
  packOne_kip2 := packOne_kip2
  dens h j w _ ha := dens h j ha w
  clock h j _ ha := KineProof.clock h j ha
  ang h j w _ ha := ang h j ha w
  spin := KineProof.spin
  flip := KineProof.flip
  relocate := relocate
  price_packOne := price_packOne
  price_unpackOne := price_unpackOne
  lift_packOne := lift_pack
  lift_unpackOne := lift_unpack
  arc_packOne := arc_pack
  arc_unpackOne := arc_unpack

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.makeKinematics

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
