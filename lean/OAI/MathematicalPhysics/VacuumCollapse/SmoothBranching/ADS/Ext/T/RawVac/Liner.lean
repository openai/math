module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.R
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Book

/-!
# The vortex profile tools in waveform language

The scalar and paired inverse, including the finite-dimensional defects.
We also prepare two tests giving nondegeneracy for later iterations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Tempo

open ZoomCalc
open scoped Matrix ComplexConjugate
open Filter

/-- Positive pure frequency. -/
def solo (i : Fin 2) (m : ℕ+) : Note := Pi.single i (m : ℕ)

lemma solo_pos (i m) : 0 < solo i m i := by
  simp only [solo, Pi.single_eq_same]
  exact_mod_cast m.pos

lemma solo_ne (i m) : solo i m ≠ 0 := fun h =>
  (solo_pos i m).ne' (congrFun h i)

lemma solo_inj (i) : Function.Injective (solo i) := by
  intro m n h
  have e := congrFun h i
  simpa [solo] using e

lemma solo_dot [Zoom] (i m) (v : KV 2) :
    castFreq (solo i m) ⬝ᵥ v = (m : ℕ) * v i := by
  rw [dotProduct, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [solo,castFreq]
  · intro j _ ne; simp [solo,castFreq,ne]

variable [Request] [Design] [Block]

lemma solo_wave (i m) (v : KV 2) :
    waveZ (castFreq (solo i m)) v = KC.wave ((m : ℕ) * v i) := by
  rw [← solo_dot]
  simp [waveZ, pairZ_pi, dotProduct]

variable [Radii.Spec]

namespace R

variable {p : ℝ} {i : Fin 2} {m : ℕ+} {k : Note} {x y : R}

lemma Chord.eq_of_leaf (h : Chord k x) (g : Chord k y)
    (e : ∀ Z ∈ collar, x Z 0 = y Z 0) : x = y :=
  ext fun Z hz ψ => by rw [h Z ψ,g Z ψ,e Z hz]

@[tune_rule] lemma price_leaf (h : Price p x) : Price p x.leaf := fun Z => h Z 0

lemma Chord.price (h : Chord k x) (g : Price p x.leaf) : Price p x := by
  intro Z ψ
  rw [h Z ψ]
  simpa [leaf] using (Price.waveZ (castFreq k) ψ).mul (g Z)

lemma Chord.rapid (h : Chord (solo i m) x) : Vortex.Rapid i m x.leaf := by
  have g := h.thin (solo_ne _ _)
  refine ⟨g.lifts_leaf,fun _ => g.ring, fun _ hz =>
    (x.curve hz 0).congr fun _ _ => ?_⟩
  beta_reduce
  rw [h,solo_wave, zero_sub, Pi.neg_apply, mul_neg, neg_mul]
  rfl

lemma Chord.answer (h : Chord k x) :
    Echo true false x ↔ Vortex.Reversible x.leaf := by
  constructor
  · exact fun e Z => by simpa [turnM,turnP,leaf] using e Z 0
  · intro g Z ψ
    have q : x (turnM true Z) 0 = conj (x Z 0) := g Z
    rw [h Z ψ, h (turnM _ Z),q]
    simp [turnP,waveZ_neg_right,waveZ_neg_left]

variable [Arts]

/-- A waveform at specified frequency reading back given data on a leaf. -/
structure Sleeve (k : Note) (f : Vortex.Wave) (x : R) : Prop where
  chord : Chord k x
  get : leaf x = f

def imprint (k : Note) (f : Vortex.Wave) : R :=
  snap (fun Z ψ => waveZ (castFreq k) ψ * f Z)

lemma imprint_ok {f : Vortex.Wave} (h : Vortex.Rapid i m f) (hp : Price p f) :
    Sleeve (solo i m) f (imprint (solo i m) f) := by
  let k := castFreq (solo i m)
  have form : Form (fun Z ψ => waveZ k ψ * f Z) := {
    lifts := (((LiftsOn.const k).pairZ LiftsOn.id.snd).wave).mul
      (h.lifts.comp LiftsOn.id.fst (fun _ _ => trivial))
    reg := {
      trig := fun _ => Arts.mul (Arts.wave _) (Arts.const _)
      soft := fun {Z} _ n ψ => by rw [show f Z = 0 from by_contra fun e => n (h.ring _ e)]; simp
      arc := fun hz _ ψ => ((Arc.const (waveZ k ψ)).mul (h.core hz)).congr fun _ _ => by
        beta_reduce
        rw [sub_eq_add_neg, waveZ_add_right, mul_assoc]
        simp [k,solo_wave]
    }
    bounded := ⟨_,fun _ _ _ => (Price.waveZ _ _).mul (hp _)⟩ }
  unfold imprint
  refine ⟨Chord.of fun Z hz ψ => by rw [snap_apply form hz]; simp [k],?_⟩
  funext Z; unfold leaf
  by_cases z : Z ∈ collar
  · rw [snap_apply form z]; simp
  · rw [off _ z, show f Z = 0 from by_contra fun e => z (Zone.ring_in (h.ring _ e))]
    rfl

omit [Arts] in
lemma Chord.eq (h : Chord k x) (g : Chord k y) (e : leaf x = leaf y) : x = y :=
  h.eq_of_leaf g fun _ _ => congrFun e _

lemma leaf_combo (x y : R) (a : K) :
    leaf (a • x + y) = a • leaf x + leaf y :=
  funext fun _ => by simp [leaf]

lemma leaf_weave (x y : R) (Z) :
    (weave x y).leaf Z = KC.ofK (Vortex.cross x.leaf y.leaf Z) := by
  ext <;> simp [weave,leaf,Vortex.cross] <;> ring

variable [FourierTheory]

lemma mass_real {f : KV 2 → K} (h : Thin x) (c : Chord 0 x)
    (e : ∀ Z, x.leaf Z = KC.ofK (f Z)) :
    mass x = KC.ofK (∫ᶻ Z, f Z) := by
  rw [mass_leaf h c, funext e]
  exact (map_integralZ _ _ (Algebra.linearMap K KC)).symm

lemma field_real [Soft.LogTheory] [ElemTheory] [ArcTheory] [IntegrationTheory]
    {f : KV 2 → K} (h : Thin x) (c : Chord 0 x)
    (e : ∀ Z, x.leaf Z = KC.ofK (f Z)) {Z} (hz : Z ∈ collar) (ψ) :
    fog x Z ψ = KC.ofK (Soft.field f Z) := by
  rw [fog_apply h hz, c.self, funext e,
    show Soft.pot (fun Y => KC.ofK (f Y)) Z = KC.ofK (Soft.pot f Z) from
      Soft.pot_map f (Algebra.linearMap K KC) Z]
  simp [Soft.field,KC.smul_def]

end R

namespace Poem
open Vortex R

variable [Arts] [Book]

/-- Reference profiles. -/
def seed (i : Fin 2) : R := imprint (solo i 1) (Book.f i)

lemma seed_ok (i) : Sleeve (solo i 1) (Book.f i) (seed i) :=
  imprint_ok (Book.model.rapid i) (Book.model.price i)

@[tune_rule] lemma chord_seed (i) : Chord (solo i 1) (seed i) := (seed_ok i).chord
@[tune_rule] lemma thin_seed (i) : Thin (seed i) := (chord_seed i).thin (solo_ne _ _)
lemma leaf_seed (i) : leaf (seed i) = Book.f i := (seed_ok i).get

@[tune_rule] lemma price_seed (i) : Price (-τVal) (seed i) :=
  (chord_seed i).price (by rw [leaf_seed]; exact Book.model.price i)

@[tune_rule] lemma echo_seed (i) : Echo true false (seed i) :=
  (chord_seed i).answer.mpr (by rw [leaf_seed]; exact Book.model.rev i)

lemma leaf_grain (i) (Z) : leaf (grain (seed i)) Z = KC.ofK (KC.normSq (Book.f i Z)) := by
  rw [← leaf_seed, ← KC.mul_conj]
  exact mul_comm ..

variable [FourierTheory]

def tree (i : Fin 2) : R := fog (grain (seed i.rev)) - r (Book.E i)

lemma mass_seed (i) : mass (grain (seed i)) = 1 := by
  rw [mass_real (thin_seed i).grain (chord_seed i).grain (leaf_grain i),
    Book.model.mass, KC.ofK_one]

section
variable [ElemTheory] [ArcTheory] [IntegrationTheory] [Soft.LogTheory]

@[tune_rule] lemma price_tree (i) : Price 0 (tree i) := by
  unfold tree
  tune_price [Book.model.level]
  tune_time

@[tune_rule] lemma chord_tree (i) : Chord 0 (tree i) := by unfold tree; tune_play []

@[tune_rule] lemma echo_tree (v i) : Echo v false (tree i) := by
  cases v <;> unfold tree <;> tune_play []

lemma tree_real (i) : conj (tree i) = tree i := (echo_tree false i).real

lemma tree_apply (i) {Z} (hz : Z ∈ collar) (ψ) :
    tree i Z ψ = KC.ofK (Vortex.V Book.f i Z - Book.E i) := by
  rw [tree,R.sub_apply,r_apply _ hz,KC.ofK_sub,
    field_real (thin_seed _).grain (chord_seed _).grain (leaf_grain _) hz]
  rfl

lemma sch_leaf (i) (m : ℕ) (x : R) {Z} (hz : Z ∈ collar) :
    leaf (sch (m*Round.kap i) (tree i) x) Z = op Book.f Book.E i m x.leaf Z := by
  rw [op, ← lap_leaf]
  rw [sch_eq, leaf,add_apply,mul_apply,r_apply _ hz,mul_apply,tree_apply i hz]
  simp [KC.smul_def,leaf]

lemma eigen (i) : sch (Round.kap i) (tree i) (seed i) = 0 := by
  refine ((chord_tree i).sch (chord_seed i) _).eq_of_leaf .zero fun Z hz => ?_
  simpa [leaf_seed,Book.model.eigen] using! sch_leaf i 1 (seed i) hz

end

/-! ## Scalar inverse -/

private def pen (i : Fin 2) (m : ℕ+) (x : R) : Vortex.Wave :=
  (Book.scalar i m m.pos).choose (leaf (note (solo i m) x))

/-- Scalar response to a given harmonic. -/
@[no_expose] def line (i : Fin 2) (m : ℕ+) (x : R) : R :=
  imprint (solo i m) (pen i m x)

variable {p : ℝ} {x : R}

private lemma price_pen (h : Price p x) (i m) : Price (p-s 260) (pen i m x) :=
  (Book.scalar i m m.pos).choose_spec.price (chord_note _ _).rapid
    (price_leaf (price_note h _))

private lemma line_ok (i m x) : Sleeve (solo i m) (pen i m x) (line i m x) :=
  let ⟨_,hp⟩ := exists_price x
  imprint_ok ((Book.scalar i m m.pos).choose_spec.rapid (chord_note _ _).rapid)
    (price_pen hp i m)

@[tune_rule] lemma chord_line (i m x) : Chord (solo i m) (line i m x) :=
  (line_ok i m x).chord

@[tune_rule] lemma price_line (h : Price p x) (i m) : Price (p-s 260) (line i m x) :=
  (chord_line _ _ _).price (by rw [(line_ok _ _ _).get]; exact price_pen h i m)

@[tune_rule] lemma echo_line (h : Echo true false x) (i m) : Echo true false (line i m x) := by
  rw [(chord_line _ _ _).answer,(line_ok _ _ _).get]
  exact (Book.scalar i m m.pos).choose_spec.rev (chord_note _ _).rapid
    ((chord_note _ _).answer.mp (h.note _))

lemma line_linear (i m) (x y) (a : K) :
    line i m (a • x + y) = a • line i m x + line i m y := by
  refine (chord_line _ _ _).eq (by tune_play []) ?_
  simp only [leaf_combo,(line_ok _ _ _).get,pen,map_add,
    LinearMap.map_smul_of_tower]
  exact (Book.scalar i m m.pos).choose_spec.linear
    (chord_note _ _).rapid (chord_note _ _).rapid a

@[tune_rule] lemma arc_line [ArcTheory] {x : K → R} (h : Arc x) (i m) :
    Arc (fun t => line i m (x t)) :=
  Audio.linear (line i m) (line_linear i m) _ (fun hp => price_line hp i m) h

lemma line_solves [ElemTheory] [ArcTheory] [IntegrationTheory] [Soft.LogTheory]
    (i) (m : ℕ+) (x : R) :
    ∃ α : KC, sch ((m : ℕ)*Round.kap i) (tree i) (line i m x) =
      note (solo i m) x + if m = 1 then R.c α * seed i else 0 := by
  obtain ⟨α,g⟩ := (Book.scalar i m m.pos).choose_spec.solves
    (chord_note (solo i m) x).rapid
  refine ⟨α, ((chord_tree i).sch (chord_line _ _ _) _).eq_of_leaf
    (.add (chord_note _ _) ?_) (fun Z hz => ?_)⟩
  · split
    · subst m; tune_play []
    · exact .zero
  · have e := sch_leaf i m (line i m x) hz
    rw [(line_ok _ _ _).get,pen,g] at e
    rw [← leaf_seed] at e
    by_cases h : m = 1 <;> simpa [leaf,h,hz] using e

/-! ## Pair inverse -/

private def src (x : Fin 2 → R) : Tandem := (fun i => leaf (note (solo i 1) (x i)),0)

omit [Book] in
private lemma src_admissible (x) : Admissible (src x) :=
  fun i => (chord_note (solo i 1) (x i)).rapid

omit [Book] in
private lemma src_linear (x y) (a : K) : src (a • x+y) = a • src x + src y :=
  Prod.ext (funext fun i => by simp only [src, Prod.fst_add, Prod.smul_fst,
    Pi.add_apply, Pi.smul_apply, map_add, LinearMap.map_smul_of_tower, leaf_combo])
    (by simp [src])

private lemma pair_price {x} (h : Price p x) :
    Price (p-s 260) (Book.pair.choose (src x)) :=
  Book.pair.choose_spec.price (src_admissible _)
    ⟨fun i => price_leaf (price_note (h i) _),.zero⟩

/-- Eigenvalue variations. -/
@[no_expose] def shift (x : Fin 2 → R) : Fin 2 → K :=
  (Book.pair.choose (src x)).2

/-- Coupled positive-helicity profile response. -/
@[no_expose] def span (x : Fin 2 → R) (i : Fin 2) : R :=
  imprint (solo i 1) ((Book.pair.choose (src x)).1 i)

private lemma span_ok (x i) :
    Sleeve (solo i 1) ((Book.pair.choose (src x)).1 i) (span x i) :=
  let ⟨_,hp⟩ := exists_price x
  imprint_ok (Book.pair.choose_spec.rapid (src_admissible x) i) ((pair_price hp).1 i)

@[tune_rule] lemma chord_span (x i) : Chord (solo i 1) (span x i) :=
  (span_ok x i).chord

@[tune_rule] lemma price_span {x} (h : Price p x) : Price (p-s 260) (span x) :=
  fun i => (chord_span x i).price (by rw [(span_ok ..).get]; exact (pair_price h).1 i)

@[tune_rule] lemma price_shift {x} (h : Price p x) : Price (p-s 260) (shift x) :=
  (pair_price h).2

@[tune_rule] lemma echo_span {x} (h : ∀ i, Echo true false (x i)) (i) :
    Echo true false (span x i) := by
  rw [(chord_span x i).answer,(span_ok ..).get]
  exact Book.pair.choose_spec.rev (src_admissible _) (fun j =>
    (chord_note _ _).answer.mp ((h j).note _)) i

lemma shift_linear (x y) (a : K) :
    shift (a • x + y) = a • shift x + shift y := by
  unfold shift
  rw [src_linear, Book.pair.choose_spec.linear (src_admissible _) (src_admissible _)]
  rfl

lemma span_linear (x y) (a : K) :
    span (a • x + y) = a • span x + span y := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply]
  refine (chord_span _ _).eq (by tune_play []) ?_
  simp only [leaf_combo, (span_ok _ _).get,src_linear]
  rw [Book.pair.choose_spec.linear (src_admissible _) (src_admissible _)]
  rfl

@[tune_rule] lemma arc_span [ArcTheory] {x} (h : Arc x) : Arc (fun t => span (x t)) :=
  Audio.linear span span_linear _ price_span h

@[tune_rule] lemma arc_shift [ArcTheory] {x} (h : Arc x) : Arc (fun t => shift (x t)) :=
  Audio.linear shift shift_linear _ price_shift h

lemma tangent (x i) : mass (weave (seed i) (span x i)) = 0 := by
  obtain ⟨_,_,g⟩ := Book.pair.choose_spec.solves (src_admissible x)
  rw [mass_real ((thin_seed i).weave _) ((chord_seed i).weave (chord_span x i)) (leaf_weave _ _),
    leaf_seed,(span_ok x i).get]
  have e := congrFun (congrArg Prod.snd g) i
  simp [lin,src,defects] at e
  simpa [src] using congrArg KC.ofK e

end Poem

namespace R
variable [Arts]

/-- Linear polynomial. -/
def slant (t : KV 2) : R := ∑ a, r (t a) * coord a

lemma slant_apply (t) {Z} (hz : Z ∈ collar) (ψ) :
    slant t Z ψ = KC.ofK (t ⬝ᵥ Z) := by simp [slant,hz]

@[tune_rule] lemma price_slant {p t} (h : Price p t) : Price p (slant t) := by
  unfold slant; tune_price [h]; price []

@[tune_rule] lemma arc_slant [ArcTheory] {t} (h : Arc t) : Arc (fun x => slant (t x)) := by
  unfold slant; tune_play [h]

@[simp] lemma cj_slant (t) : conj (slant t) = slant t := by simp [slant]

@[tune_rule] lemma chord_slant (t) : Chord 0 (slant t) := by unfold slant; tune_play []

@[tune_rule] lemma real_slant (t) : Echo false false (slant t) :=
  Echo.real_iff.mpr (cj_slant _)

@[simp] lemma dz_slant [FourierTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] (a t) :
    dz a (slant t) = r (t a) := by
  rw [slant,map_sum]
  simp only [Derivation.leibniz, dz_r, smul_eq_mul, mul_zero, add_zero, dz_coord, mul_ite,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end R

namespace Poem
open Vortex R

variable [Arts] [Book] [FourierTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] [Soft.LogTheory]

lemma pair_solves (x) :
    ∃ α : Fin 2 → K, ∃ t : KV 2, ∀ i : Fin 2,
      sch (Round.kap i) (tree i) (span x i) +
        (fog (weave (seed i.rev) (span x i.rev)) - r (shift x i)) * seed i =
      note (solo i 1) (x i) +
        (R.c (α i • KC.I) + if i = 0 then slant t else 0) * seed i := by
  obtain ⟨α,t,h⟩ := Book.pair.choose_spec.solves (src_admissible x)
  refine ⟨α,t,fun i => ?_⟩
  refine Chord.eq_of_leaf (k := solo i 1) (by tune_play []) ?_ (fun Z hz => ?_)
  · split <;> tune_play []
  have e := sch_leaf i 1 (span x i) hz
  rw [leaf, Nat.cast_one,one_mul,(span_ok ..).get] at e
  rw [add_apply,e,mul_apply, R.sub_apply,
    field_real ((thin_seed _).weave _) ((chord_seed _).weave (chord_span _ _))
      (leaf_weave _ _) hz,leaf_seed,(span_ok ..).get]
  have ev := congrFun (congrFun (congrArg Prod.fst h) i) Z
  have z i : seed i Z 0 = Book.f i Z := congrFun (leaf_seed i) Z
  by_cases hi : i = 0 <;>
    simpa only [lin, Prod.fst_add, Pi.add_apply, defects, hi, ↓reduceIte, KC.ofK_zero,
      KC.smul_def, KC.ofK_sub,
      R.add_apply, R.mul_apply, c_apply _ hz, r_apply _ hz, R.zero_apply, slant_apply _ hz, z] using! ev

end Poem

namespace R
variable [Arts]

/-- Tangential field. On the collar, nearly the angular form. -/
def rim (a : Fin 2) := ![-coord 1, coord 0] a

lemma rim_sq : ∑ i, rim i * rim i = sq := by simp [rim,sq,add_comm]

@[tune_rule] lemma price_rim (a) : Price 0 (rim a) := by
  fin_cases a <;> simp [rim] <;> tune_price [] <;> tune_time

@[tune_rule] lemma chord_rim (a) : Chord 0 (rim a) := by
  fin_cases a <;> simp [rim] <;> tune_play []

@[tune_rule] lemma echo_rim (v a) : Echo v (v ^^ tint v a) (rim a) := by
  fin_cases a <;> simp [rim] <;> tune_play []

@[simp] lemma cj_rim (a) : conj (rim a) = rim a := (echo_rim false a).real

lemma sq_diff : Price τVal (sq-1) :=
  price_of fun _ hz _ => by simpa [hz,Luma.gap] using (Zone.gap hz).ofK

variable [ArcTheory]

lemma angle_diff (a) : Price τVal (angle a - rim a) := by
  simpa [angle,rim,mul_sub] using (price_rim a).mul (bright_sq.diff .one sq_diff)

attribute [tune_rule] Round.wind_exact Round.kap_exact Round.k_exact Round.kAct_exact

variable [ElemTheory] [IntegrationTheory] [FourierTheory]

lemma fundamental {x : R} {p : ℝ} {i} (h : Chord (solo i 1) x)
    (g : Price p x) (a) :
    Price (p-2*τVal)
      (dz a x - c (KC.I * KC.ofK (Round.wind i)) * rim a * x) := by
  have e := h.drift a g
  rw [solo_dot,PNat.one_coe,Nat.cast_one,one_mul] at e
  apply e.sub_trans
  rw [← sub_mul, ← mul_sub]
  tune_price [angle_diff a,g]
  price []

end R

namespace Poem
open Vortex R

variable [Arts] [Book] [FourierTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] [Soft.LogTheory]

lemma kinetic (i : Fin 2) :
    Price (0.99*τVal)
      (mass (∑ a, grain (r (Round.kap i)⁻¹ * dz a (seed i))) -
        KC.ofK ((Round.wind i / Round.kap i)^2)) := by
  let d := KC.I * KC.ofK (Round.wind i)
  let u := (Round.wind i / Round.kap i)^2
  have pu : Price 0 u := by unfold u; tune_price []; price []
  have pd : Price ℓVal d := by unfold d; tune_price []; tune_time
  have sum :
      ∑ a, grain (r (Round.kap i)⁻¹ * (R.c d * rim a * seed i)) =
      r u * (R.sq * grain (seed i)) := by
    rw [← rim_sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : grain (R.c d) = r (Round.wind i ^ 2) := by
      rw [grain,conj_c,← map_mul, ← c_ofK]
      unfold d
      congr 1
      rw [mul_comm (conj _), KC.mul_conj]
      simp
    rw [grain_mul,grain_mul,grain_mul,h]
    simp only [grain,cj_rim,conj_r,u,div_eq_mul_inv,map_pow,map_mul]
    ring
  have nom : KC.ofK u = mass (r u * grain (seed i)) := by
    rw [← c_ofK,mass_c_mul,mass_seed,mul_one]
  rw [nom]
  apply Price.sub_trans (b := mass (r u * (R.sq * grain (seed i))))
  · rw [← sum]
    have drift a : Price (-τVal-2*τVal) (dz a (seed i) - R.c d * rim a * seed i) :=
      fundamental (chord_seed _) (price_seed _) a
    tune_price (cap := 100*τVal) +contrast [drift,pd]
    tune_time
  · rw [← map_sub,← mul_sub, ← sub_one_mul]
    tune_price [pu,sq_diff]
    tune_time

/-- Virial, testing the spin field made from this profile against the
other hand's density. Note the divergence on the left amounts to the
curl obtained using tangential instead of radial currents. -/
lemma spin_virial (i : Fin 2) :
    Price (0.99*τVal)
      (mass ((∑ a, dz a (fog (coord a * grain (seed i)))) * grain (seed i.rev)) +
        KC.ofK ((Round.wind i / Round.kap i)^2)) := by
  have e : mass ((∑ a, dz a (fog (coord a * grain (seed i)))) * grain (seed i.rev)) =
      -mass (∑ a, grain (r (Round.kap i)⁻¹ * dz a (seed i))) := by
    rw [Finset.sum_mul,map_sum,map_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fog_exchange ((thin_seed i).grain.mul_left _) (thin_seed _).grain,
      ← virial (thin_seed i) (tree_real i) (eigen i), tree, map_sub, dz_r,sub_zero,
      mul_left_comm, mul_assoc]
  rw [e,add_comm,← sub_eq_add_neg,← neg_sub]
  exact (kinetic i).neg

omit [Soft.LogTheory] in
/-- Nondegenerate translation-in-mode defect. -/
lemma trans_seed (i a) (t : KV 2) :
    mass (weave (slant t * seed i) (dz a (seed i))) = -KC.ofK (t a) := by
  have e : weave (slant t * seed i) (dz a (seed i)) =
      slant t * dz a (grain (seed i)) := by
    rw [dz_grain]
    simp only [weave,map_mul,cj_slant]
    ring
  rw [e,mass_ipp ((thin_seed i).grain.mul_left _),dz_slant,← c_ofK,
    mass_c_mul,mass_seed,mul_one]

end Poem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
