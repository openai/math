module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Slices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Pin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Prepayment, regularity and periods on a chord

Here we replay the sewn fields with spatial inversion optional.
Two replays: **stroke** (every chord), or **bar** (one chord). Use
the former for equations through the whole lab, the latter for
actual waves (there we evaluate with phase base zero).

See ADS.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix KArith

section
open ZoomCalc Wave Wave.Pr Screen Filter
open scoped FastInstances Matrix
sb_fix_matrix

section
open Ultra
variable [Zoom]

/-! ## Rounding -/

structure Near (a m : K) : Prop where
  int : IntK m
  near : |a - m| ≤ 1/2

lemma Near.eq {a m n : K} (hm : Near a m) (hn : IntK n) (h : |a - n| < 1/2) : m = n := by
  obtain ⟨l,u⟩ := abs_le.mp hm.near
  obtain ⟨p,q⟩ := abs_lt.mp h
  rcases lt_trichotomy m n with h|h|h
  · karith [hm.int.add_one_le hn h, p, u]
  · exact h
  · karith [hn.add_one_le hm.int h, l, q]

private theorem reads_floor {a : K} {x : Hy ℝ} (hx : Reads a x) :
    ∃ m, IntK m ∧ m ≤ a ∧ a ≤ m+1 ∧ Reads m (↑⌊x⌋) := by
  -- As for IntK.exists_floor, but include both endpoints.
  have h : Moderate (x - ↑⌊x⌋) :=
    (Moderate.const 1).of_bound (.of_le
      (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
      (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
  obtain ⟨b,hb⟩ := (show Moderate ↑⌊x⌋ by
    simpa only [sub_sub_cancel] using hx.moderate.sub h).exists_value
  exact ⟨b, ⟨_,hb⟩, hb.le hx (.of_forall (Int.floor_le _)),
    hx.le (hb.add .one) (.of_forall (Int.lt_floor_add_one _).le), hb⟩

lemma lift_round {A R B S : Type} [Reps A R] [Reps B S] {U : Set A} {g : A → K}
    {f : A → B} (hg : LiftsOn g U)
    (hf : LiftsOn (fun a => f a.1) {a : A × K | a.1 ∈ U ∧ Near (g a.1) a.2}) :
    LiftsOn f U := by
  obtain ⟨z,hz⟩ := exists_reads (1/2 : K)
  refine ⟨fun x => hf.model (x,↑⌊hg.model x + z⌋), fun a ha x hx => ?_⟩
  obtain ⟨m,hm,l,u,h⟩ := reads_floor ((hg.models ha hx).add hz)
  have n : Near (g a) m := ⟨hm, abs_le.mpr ⟨by karith [l], by karith [u]⟩⟩
  exact hf.models (a := (a,m)) ⟨ha,n⟩ (hx.pair h)

end

section
variable [Zoom] {A R B S : Type} [Reps A R] [Reps B S]

lemma lift_equal {U : Set A} {f g : A → K} (hf : LiftsOn f U) (hg : LiftsOn g U)
    (hz : ∀ a ∈ U, IntK (f a - g a)) {j : A → B}
    (h : LiftsOn j {x | x ∈ U ∧ f x = g x}) (k : LiftsOn j {x | x ∈ U ∧ f x ≠ g x}) :
    LiftsOn j U := by
  have d := DetectOn.lt (hf.sub hg).abs (.const 1)
  refine LiftsOn.glue₂ (d.congr ?_) (.ne hf hg) (fun _ _ => em _) h k
  intro a ha
  constructor
  · intro l
    rw [← sub_eq_zero]
    obtain ⟨p,q⟩ := abs_lt.mp l
    rcases lt_trichotomy (f a - g a) 0 with l|l|l
    · karith [p, (hz a ha).add_one_le .zero l]
    · exact l
    · karith [q, IntK.zero.add_one_le (hz a ha) l]
  · intro e; rw [e, sub_self, abs_zero]; exact zero_lt_one

end

/-! ## Chords -/

variable [Request] [Design] [Block] [Loom] [Dress]

abbrev chords : Set K := (Catalyst.chords Dress.D).set

def chord (a : K) : K :=
  a - (a / Dress.D).floor * Dress.D

lemma mem_chords {a : K} : a ∈ chords ↔ IntK a ∧ 0 ≤ a ∧ a ≤ Dress.D - 1 := by
  exact mem_gridBoxZ_set_k

section
variable [DressBasic] {a j : K}

lemma dint : IntK Dress.D :=
  have h := DressBasic.timing.even
  (add_halves Dress.D) ▸ h.add h

lemma dpos : 0 < Dress.D := DressBasic.timing.pos

lemma chord_zero : 0 ∈ chords :=
  mem_chords.mpr ⟨.zero, le_rfl, by karith [IntK.zero.add_one_le dint dpos]⟩

lemma chord_mem (ha : IntK a) : chord a ∈ chords := by
  let b := a / Dress.D
  have h := ha.sub ((IntK.floor b).mul dint)
  refine mem_chords.mpr ⟨h, sub_nonneg.mpr ((le_div_iff₀ dpos).mp b.floor_le), ?_⟩
  have l := (div_lt_iff₀ dpos).mp b.lt_floor_add_one
  exact le_sub_iff_add_le.mpr (h.add_one_le dint (by karith [l]))

lemma chord_spec (hj : j ∈ chords) : chord a = j ↔ ∃ m, IntK m ∧ a = j + m * Dress.D := by
  unfold chord
  constructor
  · rintro rfl
    exact ⟨_, .floor _, (sub_add_cancel _ _).symm⟩
  rintro ⟨m,hm,e⟩
  obtain ⟨-,l,u⟩ := mem_chords.mp hj
  have : (a / Dress.D).floor = m := by
    refine le_antisymm (not_lt.mp fun r => ?_) (hm.le_floor_iff.mpr
      ((le_div_iff₀ dpos).mpr (by karith [l,e])))
    have q := (le_div_iff₀ dpos).mp ((hm.add_one_le (.floor _) r).trans (K.floor_le _))
    karith [q,u,e]
  rw [this]; karith [e]

lemma chord_period (ha : IntK a) (hj : IntK j) : chord (a + j * Dress.D) = chord a := by
  rw [chord_spec (chord_mem ha)]
  obtain ⟨m,hm,e⟩ := (chord_spec (chord_mem ha)).mp (rfl : chord a = _)
  exact ⟨m+j, hm.add hj, by karith [e]⟩

lemma lift_chord {A R : Type} [Reps A R] {U : Set A} {g : A → K}
    (hg : LiftsOn g U) (hz : ∀ a ∈ U, IntK (g a)) :
    LiftsOn (fun a => chord (g a)) U := by
  apply lift_round ((hg.sub (.const ((Dress.D-1)/2))).div (.const Dress.D) (fun _ _ => dpos.ne'))
  refine ((hg.comp LiftsOn.id.fst (fun _ h => h.1)).sub
    (LiftsOn.id.snd.mul (.const Dress.D))).congr ?_
  rintro ⟨a,m⟩ ⟨ha,h⟩
  obtain ⟨-,l,u⟩ := mem_chords.mp (chord_mem (hz a ha))
  unfold chord at l u ⊢
  have e : m = (g a / Dress.D).floor := by
    apply h.eq (.floor _)
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ dpos, div_lt_iff₀ dpos]
    constructor <;> karith [l,u]
  rw [e]

end

-- Uniform context; the intended interface is through Slices.Theory alone.

set_option linter.unusedSectionVars false

/-! ## Rewind -/

def mir (d : Bool) : Sq 4 K := bif d then Lab.mirDisk else 1

lemma tr_mir (d) : (mir d)ᵀ = mir d := by cases d <;> simp [mir, Lab.mirDisk]

lemma mir_mul (d) : mir d * mir d = 1 := by
  cases d
  · exact one_mul _
  change Lab.mirDisk * _ = _
  simp only [mir, Bool.cond_true, Lab.mirDisk, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  cases i using Fin.cases <;> simp

lemma price_mir (d) : Price 0 (mir d) := by
  cases d; · exact Price.one
  intro i j
  change Price _ (Lab.mirDisk i j)
  simp only [Lab.mirDisk, Matrix.diagonal_apply]
  split
  · cases i using Fin.cases
    · exact .one
    · rw [Fin.cons_succ]; exact Price.one.neg
  · exact .zero

lemma mir_ktx (t v) : mir true *ᵥ ktx t v = ktx t (-v) := by
  funext i
  cases i using Fin.cases <;>
    simp [mir, Lab.mirDisk, Matrix.mulVec_diagonal]

def rewind (d : Bool) (m : K) (x : KV 4) : KV 4 :=
  mir d *ᵥ ktx (x 0 - m * K.pi) (ksp x)

/-- Change in base point when rewinding by m. -/
def tab (m : K) : Phase :=
  (m * K.pi) • Dress.speed.ν + m • Phase.deck

lemma tab_add (m n) : tab (m+n) = tab m + tab n := by
  unfold tab
  rw [add_mul, add_smul, add_smul, add_add_add_comm]

lemma tab_zero : tab 0 = 0 := by simp [tab]

lemma lift_tab : Lifts tab :=
  ((LiftsOn.id.mul (.const _)).smul (.const _)).add (LiftsOn.id.smul (.const _))

lemma rewind_eq (d m x) : rewind d m x =
    ktx (x 0 - m * K.pi) (bif d then -ksp x else ksp x) := by
  cases d
  · exact Matrix.one_mulVec _
  · exact mir_ktx ..

lemma time_rewind (d m x) : rewind d m x 0 = x 0 - m * K.pi := by
  rw [rewind_eq, ktx_zero]

lemma chi_rewind (d m x) : chi (rewind d m x) = chi x := by
  unfold chi
  rw [rewind_eq, ksp_ktx]
  cases d; · rfl
  rw [Bool.cond_true, krad_neg]

lemma kZ_rewind (d m x) : kZ (rewind d m x) = kZ x := by
  change KSph.factor (ksp _) - 1 = KSph.factor (ksp _) - 1
  rw [rewind_eq, ksp_ktx]
  cases d; · rfl
  rw [Bool.cond_true]; simp [KSph.factor]

lemma rewind_aff (d m x) : rewind d m x = mir d *ᵥ (x - ktx (m*K.pi) 0) := by
  unfold rewind; congr 1
  exact ktx_ext rfl (by rw [ksp_ktx, ksp_sub, ksp_ktx, sub_zero])

lemma lift_rewind {A R : Type} [Reps A R] (d) {U} {m : A → K} {x : A → KV 4}
    (hm : LiftsOn m U) (hx : LiftsOn x U) :
    LiftsOn (fun a => rewind d (m a) (x a)) U := by
  simp only [rewind_aff]
  refine LiftsOn.mulVec (.const _) (hx.sub (.pi fun i => ?_))
  cases i using Fin.cases
  · exact hm.mul (.const _)
  · simp only [ktx_succ]
    exact .const _

lemma hol_rewind (d m U) : Hol (rewind d m) U := by
  intro f h _
  simp only [rewind_eq]
  refine ((h.apply 0).sub (.const _)).ktx ?_
  cases d
  · exact h.ksp
  · exact h.ksp.neg

lemma disc_rewind (d m) {r x y} (h : y ∈ disc r x) :
    rewind d m y ∈ disc r (rewind d m x) := by
  rw [rewind_aff, rewind_aff]
  change High _ (_ - _)
  rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  obtain ⟨q,l,v⟩ := h
  exact ⟨q,l,by simpa only [zero_add] using (price_mir d).mulVec v⟩

lemma phase_add {f g : K → Phase} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t + g t) := fun i => (h i).add (k i)

lemma phase_sub {f g : K → Phase} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t - g t) := fun i => (h i).sub (k i)

lemma phase_smul {f : K → K} {g : K → Phase} (h : Arc f) (k : Arc g) :
    Arc (fun t => f t • g t) := fun i => h.smul (k i)

/-! ## Replay -/

variable [Beacon] [Lens] [Shade]

/-- The branch returning from the wall is delayed one beat. -/
def delay (σ : Bool) : K := bif σ then 0 else 1
lemma delay_int (σ) : IntK (delay σ) := by cases σ; exact .one; exact .zero

def Accept (cut : Option K) (σ : Bool) (m : K) : Prop :=
  ∀ b ∈ cut, chord (m-delay σ) = b

structure Mark (σ d : Bool) (cut : Option K) (ξ : Dial) (θ : Phase)
    (x : KV 4) (m : K) : Prop where
  int : IntK m
  accept : Accept cut σ m
  foot : (θ + tab m, rewind d m x) ∈ rect σ true ξ

open Classical in
def play (σ d : Bool) (cut : Option K) (ξ : Dial) {A : Type} [Zero A]
    (f : Lab.TField A) : Lab.TField A :=
  fun θ x => if h : ∃ m, Mark σ d cut ξ θ x m
    then f (θ + tab h.choose) (rewind d h.choose x)
    else 0

def beat (σ : Bool) (x : KV 4) : K :=
  (x 0 - (way σ).val * chi x) / K.pi

variable [DressBasic] [Spoke] [StrandTheory]
variable {σ d : Bool} {cut : Option K} {ξ : Dial} {θ : Phase} {x : KV 4} {m : K}

open Screen.Pulse hiding yaw

lemma ready (hξ : Vol ξ) : (stage (1+a₁) ξ).OK :=
  let ⟨_,g⟩ := (Spoke.tablet hξ).payload (.top _)
  g.ready

lemma w_range : 2 ≤ Beacon.pilot.width ∧ Beacon.pilot.width < s 405 :=
  (ready DressBasic.vol).good.width

lemma w_pos : 0 < Beacon.pilot.width := (by norm_num : (0 : ℝ) < 2).trans_le w_range.1

lemma apr_moat : apron ⊆ moat := fun _ h => .inl h

lemma rew_apron (d m x) : rewind d m x ∈ apron ↔ x ∈ apron := by
  change chi _ ∈ lane _ ↔ chi x ∈ lane _
  rw [chi_rewind]

lemma lane_track : lane Beacon.pilot.width ⊆ track (c 160) := by
  refine ((lane_voyage w_pos.le).trans (voyage_track w_pos.le)).trans ?_
  exact kThick_anti (by price [])

lemma foot_time (hξ : Vol ξ) (h : (θ,x) ∈ rect σ true ξ) :
    High 0 (x 0 - (way σ).val * chi x) := by
  let a := (Shade.front ξ).face (way σ) θ (chi x) (rayUnit x)
  have p : Price (s 570) (a - (way σ).val * chi x) :=
    (ready hξ).price _ _ _ _ (lane_track h.1)
  rw [← sub_add_sub_cancel (x 0) a]
  refine High.add ?_ (p.high (by price []))
  have q : Price 0 ((x 0 - a) / pitch) := h.2
  unfold pitch at q; zprice [q]

namespace Mark

variable (h : Mark σ d cut ξ θ x m)
include h

lemma apron : x ∈ Launch.apron := (rew_apron d m x).mp h.foot.1

lemma close' (hξ : Vol ξ) : High 0 (beat σ x - m) := by
  have g := foot_time hξ h.foot
  rw [time_rewind, chi_rewind, sub_right_comm] at g
  unfold beat
  rw [div_sub' K.pi_ne_zero]
  rw [mul_comm K.pi m]
  zprice [g]

lemma close (hξ : Vol ξ) : |beat σ x - m| < 1/2 := by zprice +sign [h.close' hξ]

lemma unique (hξ : Vol ξ) {n} (k : Mark σ d cut ξ θ x n) : m = n :=
  Near.eq ⟨h.int,(h.close hξ).le⟩ k.int (k.close hξ)

/-- The branch selected at a mark is the one actually played. -/
lemma play (hξ : Vol ξ) {A} [Zero A] (f : Lab.TField A) :
    play σ d cut ξ f θ x = f (θ + tab m) (rewind d m x) := by
  have e : ∃ m, Mark σ d cut ξ θ x m := ⟨_,h⟩
  rw [Billing.play, dite_eq_left e, e.choose_spec.unique hξ h]

lemma vol (hξ : Vol ξ) {ξ'} (hξ' : Vol ξ') : Mark σ d cut ξ' θ x m :=
  ⟨h.int,h.accept,by rw [StrandTheory.rect_eq_rect _ _ hξ' hξ]; exact h.foot⟩

end Mark

def Blank (σ d : Bool) (cut : Option K) (ξ : Dial) (θ : Phase) (x : KV 4) : Prop :=
  ¬ ∃ m, Mark σ d cut ξ θ x m

lemma Blank.play (h : Blank σ d cut ξ θ x) {A} [Zero A] (f : Lab.TField A) :
    play σ d cut ξ f θ x = 0 := dite_eq_right h

/-! ### Holomorphy -/

abbrev raft (θ : Phase) (x : KV 4) := disc (s 840) (θ,x)

lemma moves (d m) {θ' x'} (h : (θ',x') ∈ raft θ x) :
    (θ' + tab m, rewind d m x') ∈ kBall (s 840) (θ + tab m, rewind d m x) := by
  rw [raft, disc_prod] at h
  rw [kBall_eq_disc, disc_prod]
  exact ⟨by
    change High _ (θ' + _ - (θ + _))
    rw [add_sub_add_right_eq_sub]
    exact h.1, disc_rewind d m h.2⟩

lemma Mark.wide (h : Mark σ d cut ξ θ x m) (hξ : Vol ξ) {θ' x'}
    (k : (θ',x') ∈ raft θ x) : Mark σ d cut ξ θ' x' m :=
  ⟨h.int,h.accept,StrandTheory.rect_width hξ h.foot (moves d m k)⟩

lemma Blank.wide (h : Blank σ d cut ξ θ x) (hξ : Vol ξ) {θ' x'}
    (k : (θ',x') ∈ raft θ x) : Blank σ d cut ξ θ' x' :=
  fun ⟨_,g⟩ => h ⟨_,g.wide hξ (by rw [raft, disc_eq k]; exact mem_disc_self)⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : Cell A}

lemma play_hol (hf : Strung σ true f) (hξ : Vol ξ) (d cut θ x) :
    Hol (Function.uncurry (play σ d cut ξ (f ξ))) (raft θ x) := by
  by_cases h : ∃ m, Mark σ d cut ξ θ x m
  · obtain ⟨m,h⟩ := h
    have hh : Hol (fun z => (z.1 + tab m, rewind d m z.2)) (raft θ x) :=
      fun _ g _ => (phase_add g.fst (.const _)).pair
        (hol_rewind d m Set.univ g.snd (fun _ _ => trivial))
    exact ((hf.hol hξ h.foot).comp hh (fun _ k => moves d m k)).congr
      (fun _ k => ((h.wide hξ k).play hξ _).symm)
  · exact (Hol.const 0).congr (fun _ k => ((Blank.wide h hξ k).play _).symm)

lemma play_arc (hf : Strung σ true f) {z} (hz : FullLine z) (d cut θ x) :
    Arc (fun t => play σ d cut (z t) (f (z t)) θ x) := by
  by_cases h : ∃ m, Mark σ d cut Dress.z₀ θ x m
  · obtain ⟨m,h⟩ := h
    exact (hf.line hz h.foot).congr (fun t ht =>
      ((h.vol DressBasic.vol (hz.vol t ht)).play (hz.vol t ht) _).symm)
  · exact (Arc.const _).congr (fun t ht =>
      (Blank.play (fun ⟨_,g⟩ => h ⟨_,g.vol (hz.vol t ht) DressBasic.vol⟩) _).symm)

/-! ### Transformations -/

lemma play_eq {ξ' : Dial} {θ' : Phase} {x' : KV 4}
    (hξ : Vol ξ) (hξ' : Vol ξ') (e : K)
    (hm : ∀ m, Mark σ d cut ξ θ x m ↔ Mark σ d cut ξ' θ' x' (m+e))
    (hf : ∀ m, Mark σ d cut ξ θ x m →
      f ξ' (θ' + tab (m+e)) (rewind d (m+e) x') = f ξ (θ+tab m) (rewind d m x)) :
    play σ d cut ξ' (f ξ') θ' x' = play σ d cut ξ (f ξ) θ x := by
  by_cases h : ∃ m, Mark σ d cut ξ θ x m
  · obtain ⟨m,h⟩ := h
    rw [h.play hξ, ((hm m).mp h).play hξ', hf m h]
  · have h' : Blank σ d cut ξ' θ' x' :=
      fun ⟨m,k⟩ => h ⟨m-e,(hm _).mpr (by rwa [sub_add_cancel])⟩
    rw [h'.play, Blank.play h]

lemma mark_def : Mark σ d cut ξ θ x m ↔
    (IntK m ∧ Accept cut σ m) ∧ (θ + tab m, rewind d m x) ∈ rect σ true ξ :=
  ⟨fun h => ⟨⟨h.1,h.2⟩, h.3⟩, fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

lemma play_twist (hf : Strung σ true f) {ξ' φ} (hξ : Vol ξ) (hξ' : Vol ξ')
    (ht : Twist φ ξ ξ') (d cut θ x) :
    play σ d cut ξ' (f ξ') θ x = play σ d cut ξ (f ξ) (θ+φ) x := by
  apply play_eq (f := f) hξ hξ' 0
  · intro m
    rw [add_zero, mark_def, mark_def, StrandTheory.rect_twist hξ hξ' ht,
      add_right_comm θ φ]
  · intro m h
    rw [add_zero, add_right_comm θ φ]
    apply hf.twist hξ hξ' ht
    rw [StrandTheory.rect_twist hξ hξ' ht, add_right_comm]
    exact h.foot

lemma play_period (hf : Strung σ true f) (hξ : Vol ξ) (d cut x) :
    Phase.Per (fun θ => play σ d cut ξ (f ξ) θ x) := by
  intro θ k hk
  apply play_eq (f := f) hξ hξ 0
  · intro m
    rw [add_zero, mark_def, mark_def, add_right_comm θ (_ • k),
      ← StrandTheory.rect_period hξ k hk]
  · intro m h
    rw [add_zero, add_right_comm θ (_ • k)]
    exact hf.period hξ h.foot k hk

lemma play_shift (hξ : Vol ξ) (d) {e} (he : IntK e)
    (ha : ∀ m, IntK m → (Accept cut σ m ↔ Accept cut σ (m+e))) (θ t v) :
    play σ d cut ξ (f ξ) θ (ktx (t+e*K.pi) v) =
      play σ d cut ξ (f ξ) (θ + tab e) (ktx t v) := by
  have s (m) : θ + tab (m+e) = θ + tab e + tab m := by
    rw [add_comm m e, tab_add, add_assoc]
  have r (m) : rewind d (m+e) (ktx (t+e*K.pi) v) = rewind d m (ktx t v) := by
    simp only [rewind_eq, ktx_zero, ksp_ktx, add_mul, add_sub_add_right_eq_sub]
  apply play_eq (f := f) hξ hξ e
  · intro m
    have i : IntK (m+e) ↔ IntK m :=
      ⟨fun h => add_sub_cancel_right m e ▸ h.sub he, fun h => h.add he⟩
    rw [mark_def, mark_def, i, r, s,
      show (IntK m ∧ Accept cut σ m) ↔ (IntK m ∧ Accept cut σ (m+e)) from
        and_congr_right (ha m)]
  · intro m _; rw [s,r]

def units : Phase := Phase.const (fun _ => 1)

lemma deck_units : Phase.deck = K.pi • units := rfl

lemma per_even {h : Phase → A} (p : Phase.Per h) (θ) {e : K} (he : IntK e) :
    h (θ + (2*e) • Phase.deck) = h θ := by
  have k : (e • units).Label := fun _ _ => show IntK (e * 1) from (mul_one e).symm ▸ he
  rw [← p θ _ k]
  rw [deck_units, smul_smul, smul_smul, mul_right_comm]

lemma play_long (hf : Strung σ true f) (hξ : Vol ξ) (d cut θ) :
    RepeatsOn (play σ d cut ξ (f ξ) θ) apron := by
  intro t v _ j hj
  have e := hj.mul DressBasic.timing.even
  rw [show loop * j = j * Dress.D * K.pi by unfold loop; karith,
    play_shift (f := f) hξ _ (hj.mul dint) ?_]
  · have p := play_period hf hξ d cut (ktx t v)
    unfold tab
    rw [← add_assoc]
    have k : ((j * (Dress.D / 2)) • Dress.speed.ν).Label := fun i c => by
      change IntK (_ * _ * Dress.speed.ν i c)
      rw [mul_assoc]; exact hj.mul (DressBasic.timing.phase i c)
    rw [show j * Dress.D * K.pi = 2*K.pi*(j*(Dress.D/2)) by karith, mul_smul,
      show j * Dress.D = 2*(j*(Dress.D/2)) by karith]
    exact (per_even p _ e).trans (p θ _ k)
  · intro m hm
    unfold Accept
    rw [add_sub_right_comm, chord_period (hm.sub (delay_int σ)) hj]

lemma accept_none (σ m) : Accept none σ m := by simp [Accept]

lemma play_lab (hf : Strung σ true f) (hξ : Vol ξ) (d S) :
    let h := Lab.unstamp Dress.speed.ν (play σ d none ξ (f ξ))
    Lab.PerT h S ∧ Lab.DeckT h S := by
  have r {e} (he : IntK e) :=
    play_shift (f := f) (σ := σ) hξ d he (fun _ _ => iff_of_true (accept_none _ _) (accept_none _ _))
  have p := play_period hf hξ d none
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x _
    simp only [Lab.unstamp, sub_eq_add_neg]
    exact (p x).translate _
  · intro θ t v _ j hj
    have e : IntK (2*j) := two_mul j ▸ hj.add hj
    simp only [Lab.unstamp, ktx_zero]
    rw [mul_right_comm, r e, tab, add_smul]
    rw [← add_assoc, ← sub_sub, sub_add_cancel]
    exact per_even (p _) _ hj
  · intro θ t v _
    simp only [Lab.unstamp, ktx_zero]
    rw [← one_mul K.pi, r IntK.one, tab, add_smul,
      ← add_assoc, ← sub_sub, sub_add_cancel, one_smul,
      add_sub_right_comm θ]
    exact (p _).deck_twice _

/-! ### Rewind the stone -/

lemma parity (h : IntK m) : ∃ j, IntK j ∧ (m = 2*j ∨ m = 2*j + 1) := by
  obtain ⟨j,k,l,u⟩ := IntK.exists_floor (m/2)
  have v : IntK (2*j) := two_mul j ▸ k.add k
  refine ⟨j,k,?_⟩
  rcases (show 2*j ≤ m by karith [l]).eq_or_lt with e|e
  · exact .inl e.symm
  refine .inr (le_antisymm (not_lt.mp fun r => ?_) (v.add_one_le h e))
  karith [(v.add .one).add_one_le h r,u]

lemma stone_beat (hξ : Vol ξ) (hm : IntK m) (θ t v)
    (hx : ktx t v ∈ moat) :
    stone ξ (θ + tab m) (ktx t v) = stone ξ θ (ktx (t + m*K.pi) v) := by
  suffices s : ∀ φ, Dress.g ξ (φ + m • Phase.deck) (ktx t v) = Dress.g ξ φ (ktx (t + m*K.pi) v) by
    simp only [stone, Lab.stamp, ktx_zero]
    rw [← s, tab, add_smul]
    rw [← add_assoc θ, add_right_comm _ (_ • Phase.deck), add_right_comm θ,
      add_assoc θ]
  have p := (Spoke.tablet hξ).per
  have q := p.phase _ hx
  intro φ
  obtain ⟨j,hj,rfl|rfl⟩ := parity hm
  · rw [mul_right_comm, p.time _ _ _ hx _ hj]
    exact per_even q φ hj
  · rw [add_smul, one_smul, ← add_assoc, add_right_comm]
    refine (per_even q (φ + Phase.deck) hj).trans ?_
    have hy : ktx (t + K.pi) v ∈ moat := by simpa [moat, chi] using hx
    rw [← (Spoke.tablet hξ).deck _ _ _ hx,
      show t + (2*j+1)*K.pi = t + K.pi + 2*K.pi*j by karith,
      p.time _ _ _ hy _ hj]
    exact (p.phase _ hy).deck_twice φ

def flip (d : Bool) : Sq 4 K →ₗ[K] Sq 4 K where
  toFun a := mir d * a * mir d
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl

lemma flip_twice (d a) : flip d (flip d a) = a := by
  change mir d * (_ * a * _) * _ = _
  rw [mul_assoc, mul_assoc (_ * a), mir_mul, mul_one, ← mul_assoc, mir_mul, one_mul]

lemma flip_false (a) : flip false a = a := by
  change 1 * a * 1 = _
  rw [one_mul]; exact mul_one _

lemma stone_rewind (hξ : Vol ξ) (hm : IntK m) (hx : x ∈ apron) (d θ) :
    flip d (stone ξ (θ + tab m) (rewind d m x)) = stone ξ θ x := by
  have e := stone_beat hξ hm θ _ _ (apr_moat (show ktx (x 0 - m*K.pi) (ksp x) ∈ apron by
    simpa [apron,chi] using hx))
  rw [sub_add_cancel, ktx_ksp] at e
  rw [rewind_eq, ← e]
  cases d
  · exact flip_false _
  · have g : stone ξ (θ + tab m) (ktx (x 0 - m*K.pi) (-ksp x)) =
        flip true (stone ξ (θ + tab m) (ktx (x 0 - m*K.pi) (ksp x))) :=
      (Spoke.tablet hξ).invt _ _ _ (apr_moat (by simpa [apron,chi] using hx))
    rw [Bool.cond_true, g, flip_twice]

/-! ## Joint lifting -/

lemma apron_space (hx : x ∈ apron) : space x ≠ 0 :=
  sea_space_ne w_pos.le ((angleAt_mem_voyage w_pos.le (by price [])).mp
    (lane_voyage w_pos.le hx))

variable {X T : Type} [Reps X T] {U : Set X}

lemma lift_beat (σ) : Lifts (beat σ) :=
  ((LiftsOn.id.apply 0).sub ((LiftsOn.const _).mul lifts_angleAt)).div
    (.const _) (fun _ _ => K.pi_ne_zero)

lemma lift_off (σ) (hξ : Vol ξ) {z : X → Phase} {y : X → KV 4}
    (hz : LiftsOn z U) (hy : LiftsOn y U) (ha : Set.MapsTo y U apron) :
    LiftsOn (fun a => off σ true ξ (z a) (y a)) U := by
  have hc := lifts_angleAt.comp hy (fun _ _ => trivial)
  have hn := lifts_dirAt.comp hy (fun _ h => apron_space (ha h))
  have g := ((ready hξ).glyph (way σ)).lifts_coord ()
  have hf : LiftsOn (fun a =>
      (Shade.front ξ).face (way σ) (z a) (angleAt (y a)) (dirAt (y a))) U :=
    g.comp ((LiftsOn.const 0).pair (hz.pair (hc.pair hn))) (fun _ h => ⟨.zero,ha h⟩)
  exact ((hy.apply 0).sub hf).div (.const _) (fun _ _ => pitch_pos.ne')

/-- Conditions for a variable cut. -/
def Clips (bar : X → Option K) (U : Set X) : Prop :=
  (∀ a ∈ U, bar a = none) ∨
  ∃ b, LiftsOn b U ∧ ∀ a ∈ U, bar a = some (b a) ∧ IntK (b a)

lemma Clips.pull {Y S : Type} [Reps Y S] {bar : X → Option K} {V : Set Y}
    (h : Clips bar U) {j : Y → X} (k : LiftsOn j V) (e : Set.MapsTo j V U) :
    Clips (fun a => bar (j a)) V := by
  rcases h with h | ⟨b,l,r⟩
  · exact .inl fun _ g => h _ (e g)
  · exact .inr ⟨_,l.comp k e, fun _ g => r _ (e g)⟩

variable {R : Type} [Reps A R]

open Classical in
lemma Clips.lifts {bar : X → Option K} (h : Clips bar U)
    (σ) {m : X → K} (hm : LiftsOn m U) (hi : ∀ a ∈ U, IntK (m a))
    {g : X → A} (k : LiftsOn g U) :
    LiftsOn (fun a => if Accept (bar a) σ (m a) then g a else 0) U := by
  rcases h with h | ⟨b,l,r⟩
  · exact k.congr (fun a p => by rw [h a p, ite_eq_left (accept_none _ _)])
  have t (a) (p : a ∈ U) : Accept (bar a) σ (m a) ↔ chord (m a-delay σ) = b a := by
    simp [(r a p).1, Accept]
  have d := fun a p => (hi a p).sub (delay_int σ)
  apply lift_equal (lift_chord (hm.sub (.const _)) d) l
  · exact fun a p => (mem_chords.mp (chord_mem (d a p))).1.sub (r a p).2
  · exact (k.mono fun _ g => g.1).congr (fun a p => (ite_eq_left ((t a p.1).mpr p.2)).symm)
  · exact (LiftsOn.const _).congr (fun a p => (ite_eq_right (mt (t a p.1).mp p.2)).symm)

/-- A profile boundedly supported on a single cell. -/
def Trim (σ : Bool) (ξ : Dial) (f : Lab.TField A) : Prop :=
  ∀ θ x, (θ,x) ∈ rect σ true ξ → 10 < |off σ true ξ θ x| → f θ x = 0

lemma lift_play (hξ : Vol ξ) (d)
    {F : X → Lab.TField A}
    (hf : LiftsOn (fun z => F z.1 z.2.1 z.2.2) (U ×ˢ rect σ true ξ))
    (ht : ∀ a ∈ U, Trim σ ξ (F a))
    {bar : X → Option K} (hb : Clips bar U)
    {θ : X → Phase} {x : X → KV 4}
    (hz : LiftsOn θ U) (hx : LiftsOn x U) (ha : Set.MapsTo x U apron) :
    LiftsOn (fun a => play σ d (bar a) ξ (F a) (θ a) (x a)) U := by
  apply lift_round ((lift_beat σ).comp hx (fun _ _ => trivial))
  let V := {a : X × K | a.1 ∈ U ∧ Near (beat σ (x a.1)) a.2}
  have s : Set.MapsTo Prod.fst V U := fun _ h => h.1
  have hz' := (hz.comp LiftsOn.id.fst s).add
    (lift_tab.comp LiftsOn.id.snd (fun _ _ => trivial))
  have hx' := lift_rewind d LiftsOn.id.snd (hx.comp LiftsOn.id.fst s)
  have a' : Set.MapsTo (fun a => rewind d a.2 (x a.1)) V apron :=
    fun _ h => (rew_apron ..).mpr (ha h.1)
  have p := (lift_off σ hξ hz' hx' a').abs
  have low : ∀ {x : K}, |x| < 11 → Price 0 x := fun h => by zprice +sign [h]
  apply LiftsOn.glue₂ (.lt p (.const 11)) (.lt (.const 10) p)
    (fun _ _ => or_iff_not_imp_left.mpr (fun h => lt_of_lt_of_le (by karith) (not_lt.mp h)))
  · refine (Clips.lifts (hb.pull LiftsOn.id.fst (fun _ h => h.1.1)) σ
      LiftsOn.id.snd (fun _ h => h.1.2.int)
      (hf.comp ((LiftsOn.id.fst.pair (hz'.pair hx')).mono fun _ h => h.1) ?_)).congr ?_
    · intro a h
      refine ⟨h.1.1,a' h.1,?_⟩
      exact low h.2
    · intro a h
      dsimp only
      split
      · exact (Mark.play ⟨h.1.2.int,by assumption,a' h.1,low h.2⟩ hξ _).symm
      next g =>
        exact (Blank.play (fun ⟨_,k⟩ => g
          ((h.1.2.eq k.int (k.close hξ)) ▸ k.accept)) _).symm
  · refine (LiftsOn.const 0).congr (fun a h => ?_)
    by_cases k : ∃ m, Mark σ d (bar a.1) ξ (θ a.1) (x a.1) m
    · obtain ⟨m,k⟩ := k
      obtain rfl := h.1.2.eq k.int (k.close hξ)
      rw [k.play hξ, ht _ h.1.1 _ _ k.foot h.2]
    · exact (Blank.play k _).symm

/-! ## Shells and rims -/

lemma shell_apron : shell5 ⊆ apron :=
  fun _ h => lane_closed ((angleAt_mem_Icc _ _).mpr h)

lemma chi_disc {y} {p : ℝ} (h : y ∈ disc p x) :
    High p (chi y - chi x) := by
  change High p (angleAt y - angleAt x)
  zprice [h, val_angleAt_sub y x]

lemma apron_wide (h : x ∈ apron) : disc (s 840) x ⊆ apron :=
  fun _ g => lane_stay w_pos.le h ((chi_disc g).mono (by price [w_range]))

lemma edge_pos : 0 < edge 5 :=
  div_pos (mul_pos (mon_pos _) (add_pos (by karith)
    (mul_pos (by karith) (mon_pos _)))) zero_lt_two

lemma edge_high : High 0 (edge 5) := by unfold edge; zprice [w_pos]

lemma edge_mono : Monotone edge :=
  fun _ _ h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by karith [h * mon_pos Beacon.pilot.width]) (mon_pos _).le)
    zero_lt_two.le

lemma shell_six : shell6 ⊆ shell5 :=
  fun _ h => ⟨(edge_mono (by karith)).trans h.1,h.2⟩

/-- Wards will be applied between the bottom edge and this upper radius. -/
def crest : K := 1 - mon (c 175 : ℝ)

lemma crest_lt : crest < 1 := sub_lt_self _ (mon_pos _)
lemma crest_edge : edge 5 ≤ crest := by unfold crest; zprice +sign [edge_high]
lemma crest_top : Lab.shell crest 1 ⊆ shell5 := fun _ h => ⟨crest_edge.trans h.1,h.2⟩
lemma crest_low : Lab.shell (edge 5) crest ⊆ shell5 := fun _ h => ⟨h.1,h.2.trans crest_lt.le⟩

lemma kZ_eq : kZ x = (1 - krad (space x)^2) / (1 + krad (space x)^2) := by
  rw [kZ,KSph.factor,← krad_sq,div_sub_one (by
    karith [sq_nonneg (krad (space x))])]
  congr 1; karith

lemma kZ_zero : kZ x = 0 ↔ krad (space x) = 1 := by
  rw [kZ_eq, div_eq_zero_iff, or_iff_left (by karith [sq_nonneg (krad (space x))])]
  rw [sub_eq_zero, ← one_pow 2, sq_eq_sq₀ zero_le_one (krad_nonneg _), eq_comm, one_pow]

lemma kZ_low (hx : x ∈ Lab.shell (edge 5) crest) : Low (c 175) (kZ x) := by
  let a := krad (space x)
  have ha : a ≤ 1 - mon (c 175 : ℝ) := hx.2
  have p : 0 ≤ a := krad_nonneg _
  have u : a ≤ 1 := hx.2.trans crest_lt.le
  have g : mon (c 175 : ℝ) / 2 ≤ kZ x := by
    have : a^2 ≤ a := by karith [u * p]
    rw [kZ_eq]
    change _ ≤ (1-a^2)/(1+a^2)
    exact (le_div_iff₀ (by karith [sq_nonneg a])).mpr (by
      karith [this, ha, (this.trans u) * mon_pos (c 175 : ℝ)])
  zprice +sign [g]

lemma wall_chi (h : kZ x = 0) : chi x = wallAngle := by
  change angle (2 * krad (space x)) = _
  rw [kZ_zero.mp h, mul_one, angle_two]

lemma wall_shell : Lab.shell 1 1 ⊆ shell5 :=
  fun _ h => crest_top ⟨crest_lt.le.trans h.1,h.2⟩

/-- On these quiet zones, marks imply phase independence. -/
def Quiet (x : KV 4) : Prop :=
  chi x ∈ near Beacon.pilot.width ∨ High (c 174) (chi x - wallAngle)

lemma quiet_bottom (hx : x ∈ Lab.shell (edge 5) (edge 5)) : Quiet x := by
  left
  change angle (2 * krad (space x)) ∈ near _
  rw [le_antisymm hx.2 hx.1, edge,
    show ∀ a : K, 2 * (a/2) = a from fun _ => by karith]
  exact near_bottom w_pos.le

lemma quiet_crest (hx : x ∈ Lab.shell crest 1) : Quiet x := by
  right
  let r := krad (space x)
  change High _ (angle (2*r) - _)
  rw [← angle_two]
  have p : |2*r-2| ≤ 2 * mon (c 175 : ℝ) := by
    have l : 1 - mon (c 175 : ℝ) ≤ r := hx.1
    have u : r ≤ 1 := hx.2
    rw [abs_le]; constructor <;> karith [l,u]
  zprice +sign [p, val_angle_sub (2*r) 2]

lemma Quiet.rewind (hx : Quiet x) (d m) : Quiet (rewind d m x) := by
  unfold Quiet; rw [chi_rewind]; exact hx

lemma Quiet.wide (hx : Quiet x) {y} (h : y ∈ disc (s 840) x) : Quiet y := by
  rcases hx with g|g
  · left; apply near_stay w_pos.le g
    rw [mem_relBall]
    zprice [chi_disc h, (near_afloat w_pos.le g).low, w_range]
  · right
    rw [← sub_add_sub_cancel _ (chi x)]
    exact ((chi_disc h).mono (by price [])).add g

section
variable [Capsule] [Capsule.Pin]

lemma neutral (hf : Strung σ true f) (hξ : Vol ξ) (hx : Quiet x)
    (h : (θ,x) ∈ rect σ true ξ) (φ) :
    (φ,x) ∈ rect σ true ξ ∧ f ξ φ x = f ξ θ x := by
  rcases hx with g|g
  · let q := off σ true ξ θ x
    let y (ψ) := pack σ true ξ q ψ (chi x) (rayUnit x)
    have e : y θ = x := StrandTheory.pack_off _ _ _ _ _ h.1
    have e' : y φ = x :=
      ((Strung.glyph (Strung.event (σ := σ) (space := true)) _ hξ _ (.top _)).neutral
        q h.2 φ θ _ g (rayUnit x)).trans e
    constructor
    · rw [← e']; exact StrandTheory.pack_rect _ _ _ q _ _ _ h.2 h.1
    · have k : f ξ φ (y φ) = f ξ θ (y θ) :=
        (hf.glyph _ hξ _ (.top _)).neutral q h.2 φ θ _ g _
      rwa [e,e'] at k
  · exact Capsule.Pin.neutral hf hξ h g φ

lemma Mark.phase (h : Mark σ d cut ξ θ x m) (hξ : Vol ξ) (hx : Quiet x) (φ) :
    Mark σ d cut ξ φ x m :=
  ⟨h.int,h.accept,(neutral Strung.event hξ (hx.rewind d m) h.foot _).1⟩

lemma Blank.phase (h : Blank σ d cut ξ θ x) (hξ : Vol ξ) (hx : Quiet x) (φ) :
    Blank σ d cut ξ φ x := fun ⟨_,g⟩ => h ⟨_,g.phase hξ hx _⟩

lemma Mark.still (h : Mark σ d cut ξ θ x m) (hξ : Vol ξ) (hx : Quiet x) (φ) :
    stone ξ φ x = stone ξ θ x := by
  rw [← stone_rewind hξ h.int h.apron d φ, ← stone_rewind hξ h.int h.apron d θ]
  exact congrArg _ (neutral Strung.stamp hξ (hx.rewind d m) h.foot _).2

lemma play_quiet (hf : Strung σ true f) (hξ : Vol ξ) (hx : Quiet x) (d cut θ φ) :
    play σ d cut ξ (f ξ) φ x = play σ d cut ξ (f ξ) θ x := by
  by_cases h : ∃ m, Mark σ d cut ξ θ x m
  · obtain ⟨m,h⟩ := h
    rw [(h.phase hξ hx φ).play hξ,h.play hξ]
    exact (neutral hf hξ (hx.rewind d m) h.foot _).2
  · rw [Blank.play h,(Blank.phase h hξ hx φ).play]

end

/-! ## Through two time windows -/

structure Frame (σ : Bool) (t χ m : K) : Prop where
  lane : χ ∈ lane Beacon.pilot.width
  int : IntK m
  span : |t - (way σ).val * χ - m*K.pi| ≤ 0.9*K.pi

variable {t χ : K}

lemma center_frame (σ) (hc : χ ∈ Set.Icc (bottomAngle Beacon.pilot.width) 1.1)
    (ht : |t| ≤ wallAngle) : Frame σ t χ 0 := by
  have u : χ ≤ wallAngle := by unfold wallAngle; karith [hc.2,pi_bounds]
  have l := lane_closed ⟨hc.1,u⟩
  have p := (lane_afloat w_pos.le l).pos
  refine ⟨l,.zero,?_⟩
  unfold wallAngle at ht
  cases σ <;> rw [abs_le] <;> constructor
  all_goals
    simp only [way, Bool.cond_false, Bool.cond_true, Echo.Rays.Dir.val]
    karith [abs_le.mp ht,p,hc.2,pi_bounds]

lemma wall_frame (σ) (hc : χ ∈ Set.Icc 0.5 wallAngle)
    (ht : t ∈ Set.Icc 0 K.pi) : Frame σ t χ (delay σ) := by
  refine ⟨lane_closed ⟨le_trans ?_ hc.1,hc.2⟩, delay_int σ, ?_⟩
  · zprice +sign [exact_bottom w_pos.le]
  · unfold wallAngle at hc
    cases σ <;> rw [abs_le] <;> constructor
    all_goals
      simp only [way, delay, Bool.cond_false, Bool.cond_true, Echo.Rays.Dir.val]
      karith [hc.1,hc.2,ht.1,ht.2,pi_bounds]

lemma Frame.chi_pt (g : Frame σ t χ m) (n) : chi (pt t χ n) = χ :=
  let h := lane_afloat w_pos.le g.lane
  angleAt_pt t n h.sector h.pos

lemma Frame.apron (g : Frame σ t χ m) (n) : pt t χ n ∈ apron :=
  show chi (pt t χ n) ∈ Pulse.lane Beacon.pilot.width by rw [g.chi_pt]; exact g.lane

lemma Mark.frame (g : Frame σ t χ m) (hξ : Vol ξ) {n k}
    (h : Mark σ d cut ξ θ (pt t χ n) k) : k = m := by
  have p : |beat σ (pt t χ n) - m| ≤ 0.9 := by
    rw [beat,g.chi_pt,div_sub' K.pi_ne_zero,mul_comm K.pi,abs_div,abs_of_pos K.pi_pos,
      div_le_iff₀ K.pi_pos]
    exact g.span
  have q : |beat σ (pt t χ n) - k| < 0.1 := by zprice +sign [h.close' hξ]
  rcases lt_trichotomy k m with e|e|e
  · karith [h.int.add_one_le g.int e, abs_le.mp p, abs_lt.mp q]
  · exact e
  · karith [g.int.add_one_le h.int e, abs_le.mp p, abs_lt.mp q]

def faceQ (σ : Bool) (ξ : Dial) (θ : Phase) (t χ m : K) (n : KS2) : K :=
  (t - m*K.pi - (Shade.front ξ).face (way σ) (θ + tab m) χ n) / pitch

def antipode (d : Bool) (n : KS2) := bif d then -n else n

lemma Frame.pack (g : Frame σ t χ m) (hξ : Vol ξ) (d θ n) :
    rewind d m (pt t χ n) =
      pack σ true ξ (faceQ σ ξ θ t χ m n) (θ + tab m) χ (antipode d n) := by
  simp only [pt,rewind_eq,ktx_zero,ksp_ktx,Launch.pack,Bool.cond_true,faceQ,
    mul_div_cancel₀ _ pitch_pos.ne']
  cases d
  · simp only [antipode,Bool.cond_false,add_sub_cancel]
  · simp only [antipode,Bool.cond_true, (Spoke.tablet hξ).even _ _ g.lane n,
      add_sub_cancel]
    rw [← smul_neg]; rfl

lemma Frame.sees (g : Frame σ t χ m) (hξ : Vol ξ) (d θ n) :
    Mark σ d none ξ θ (pt t χ n) m ↔ Price 0 (faceQ σ ξ θ t χ m n) := by
  rw [mark_def, g.pack hξ d θ]
  constructor
  · intro h
    simpa only [StrandTheory.off_pack _ _ _ _ _ _ _ g.lane] using h.2.2
  · exact fun h => ⟨⟨g.int,accept_none _ _⟩,
      StrandTheory.pack_rect _ _ _ _ _ _ _ h g.lane⟩

lemma Frame.blank (g : Frame σ t χ m) (hξ : Vol ξ) (d) {θ n}
    (h : ¬ Price 0 (faceQ σ ξ θ t χ m n)) :
    Blank σ d none ξ θ (pt t χ n) :=
  fun ⟨_,k⟩ => h ((g.sees hξ d _ _).mp (k.frame g hξ ▸ k))

/-! ## Bar and visits -/

lemma accept_some {b} : Accept (some b) σ m ↔ chord (m - delay σ) = b := by simp [Accept]

lemma Mark.full (h : Mark σ d cut ξ θ x m) : Mark σ d none ξ θ x m :=
  ⟨h.int,accept_none _ _,h.foot⟩

open Classical in
lemma play_bar (hξ : Vol ξ) (hm : Near (beat σ x) m) (b d θ) (F : Lab.TField A) :
    play σ d (some b) ξ F θ x =
      if b = chord (m-delay σ) then play σ d none ξ F θ x else 0 := by
  by_cases h : ∃ m, Mark σ d (some b) ξ θ x m
  · obtain ⟨n,k⟩ := h
    obtain rfl := hm.eq k.int (k.close hξ)
    rw [ite_eq_left (accept_some.mp k.accept).symm,k.play hξ,k.full.play hξ]
  · rw [Blank.play h]
    split
    next e =>
      symm
      apply Blank.play
      rintro ⟨_,k⟩
      obtain rfl := hm.eq k.int (k.close hξ)
      exact h ⟨_,k.int,accept_some.mpr e.symm,k.foot⟩
    rfl

lemma play_reverse (σ cut ξ) (F : Lab.TField A) (θ t v) :
    play σ true cut ξ F θ (ktx t v) = play σ false cut ξ F θ (ktx t (-v)) := by
  have e : Mark σ true cut ξ θ (ktx t v) = Mark σ false cut ξ θ (ktx t (-v)) := by
    funext m; simp only [mark_def, rewind_eq, ksp_ktx, ktx_zero, Bool.cond_true, Bool.cond_false]
  rw [play,play,e]
  simp only [rewind_eq, ksp_ktx, ktx_zero, Bool.cond_true, Bool.cond_false]

abbrev bar (l : Label K) : Option K := some l.slot.chord
open Slices (reverse Visits)

lemma Mark.visits {l : Label K} (h : Mark σ (reverse l) (bar l) ξ 0 x m)
    (hl : l.slot.chord ∈ chords) :
    ∃ j θ y, Visits ξ l σ x j θ y := by
  refine ⟨m - delay σ,_,_,(chord_spec hl).mp (accept_some.mp h.accept), rfl,rfl,?_⟩
  have e := h.foot
  rw [zero_add] at e
  change (tab (m - delay σ + delay σ), rewind _ (m-delay σ + delay σ) x) ∈ _
  rwa [sub_add_cancel]

lemma visits_play (hξ : Vol ξ) {l : Label K} (hl : l.slot.chord ∈ chords) {j y}
    (h : Visits ξ l σ x j θ y) (F : Lab.TField A) :
    play σ (reverse l) (bar l) ξ F 0 x = F θ y := by
  rcases h with ⟨p,rfl,rfl,g⟩
  have z : IntK j :=
    let ⟨_,k,e⟩ := p
    e ▸ (mem_chords.mp hl).1.add (k.mul dint)
  have M : Mark σ (reverse l) (bar l) ξ 0 x (j+delay σ) :=
    ⟨z.add (delay_int σ),accept_some.mpr (by
      rw [add_sub_cancel_right]; exact (chord_spec hl).mpr p), by rw [zero_add]; exact g⟩
  rw [M.play hξ,zero_add]
  rfl

end

open ZoomCalc Wave Wave.Pr Screen Filter
open scoped FastInstances Matrix
sb_fix_matrix

-- Uniform context; the intended interface is through Slices.Theory alone.

set_option linter.unusedSectionVars false

/-! ## Compact analyticity of replayed fields

The broader width needed at the screen, including a yaw, is preserved.
-/

open Screen.Pulse

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]
variable [DressBasic] [Spoke] [StrandTheory]

variable {x : KV 4}

/-! ## Pose coordinates -/

abbrev Shake := K × K × KV 3

lemma bowl_lane (hx : x ∈ bowl) :
    angleAt x ∈ near Beacon.pilot.width ∧ ExactPrice (s 800) (angleAt x) := by
  have h : bottomAngle Beacon.pilot.width ≤ angleAt x :=
    ((angleAt_mem_Icc x _).mpr ⟨(edge_mono (by karith)).trans hx.1,
      hx.2.trans (by zprice +sign [])⟩).1
  have k : angleAt x ≤ bodyAngle 6 := by
    apply angle_strictMono.monotone
    unfold rhoAt; unfold massUnit
    karith [hx.2]
  refine ⟨near_closed ⟨h,k.trans (six_lt_burn.trans burn_lt_double).le⟩,
    cup_exact w_pos.le ⟨.inl ((gate_lt_bottom).le.trans h),.inl k⟩⟩

lemma roll_eq (φ v) :
    rollLens φ v = (Lens.tri * turntable φ * Lens.triᵀ) *ᵥ v := by
  rw [rollLens, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  generalize (_ *ᵥ v) = u
  ext i; fin_cases i <;>
    simp [ksp_apply, AxK.rot, turntable, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      sub_eq_add_neg] <;> rfl

def shake (d : Bool) (a : Shake) : Shake :=
  (a.1, a.2.1, bif d then -a.2.2 else a.2.2)

lemma shake_pose (d m x a) : rewind d m (pose x a) = pose (rewind d m x) (shake d a) := by
  cases d
  · simp only [rewind_eq,pose,ksp_ktx,ktx_zero,Bool.cond_false,shake]
    rw [add_sub_right_comm]
  · simp only [rewind_eq,pose,ksp_ktx,ktx_zero,Bool.cond_true,shake]
    rw [add_sub_right_comm, roll_eq, roll_eq, Matrix.mulVec_neg, smul_neg, neg_add]

lemma shake_map (d) : Set.MapsTo (shake d) poseSet poseSet := by
  intro _ h
  cases d
  · exact h
  · exact ⟨h.1,h.2.1,h.2.2.neg⟩

lemma shake_hol (d) : Hol (shake d) poseSet := by
  cases d
  · exact .id
  · exact Hol.id.fst.pair (Hol.id.snd.fst.pair Hol.id.snd.snd.neg)

lemma rewind_bowl (d m) (hx : x ∈ bowl) : rewind d m x ∈ bowl := by
  change krad (ksp _) ∈ Set.Icc _ _
  rw [rewind_eq, ksp_ktx]
  cases d; · exact hx
  rw [Bool.cond_true,krad_neg]; exact hx

variable [GlyphTheory]

lemma yaw_axis (x φ) :
    rollLens φ (ksp x) =
      (rho (angleAt x) / 2) • (yaw Lens.tri φ (dirAt x)).1 := by
  rw [roll_eq, yaw_val Spoke.tri, ← Matrix.mulVec_smul]
  rw [← pt_space (x 0), pt_at]
  rfl

variable {a : Shake}

lemma pose_yaw (hx : x ∈ bowl) (ha : a ∈ poseSet) :
    let y := pose x a
    angleAt y ∈ relBall Beacon.pilot.width (angleAt x) ∧
    dirAt y ∈ kBall Beacon.pilot.width (yaw Lens.tri a.2.1 (dirAt x)) ∧
    ExactPrice (s 800) (rhoAt y) := by
  intro y
  let v := pt (x 0 + a.1) (angleAt x) (yaw Lens.tri a.2.1 (dirAt x))
  obtain ⟨n,e⟩ := bowl_lane hx
  have h := near_afloat w_pos.le n
  have r : ExactPrice (s 800) (rhoAt v) := by
    rw [rhoAt_pt _ _ h.sector h.pos]
    zprice [val_rho h.sector,e]
  have p : High ((s 800 : ℝ) + Beacon.pilot.width) (y-v) := by
    dsimp only [v, pt, y, pose]
    rw [yaw_axis, ← ktx_sub, sub_self, add_sub_cancel_left]
    exact High.ktx .zero (by zprice [ha.2.2])
  constructor
  · have l := val_angleAt_sub y v
    rw [angleAt_pt _ _ h.sector h.pos] at l
    rw [mem_relBall]; zprice [p,e,l]
  constructor
  · rw [← dirAt_pt (x 0 + a.1) (yaw _ _ _) h.sector h.pos]
    change High _ ((dirAt y).1 - (dirAt v).1)
    zprice [val_dirAt_sub y v,p,r]

  · zprice [val_rhoAt_sub y v,p,r,w_pos]

lemma pose_hol (x) : Hol (pose x) poseSet := by
  intro a g m
  have u := (yaw_regular Spoke.tri).hol (0,dirAt x) trivial
  have h := u (g.snd.fst.pair (.const (dirAt x))) (by
    rw [kBall_prod]
    exact fun t ht => ⟨by change High 0 ((a t).2.1 - 0); zprice [(m ht).2.1], mem_kBall⟩)
  have k : Arc (fun t => (yaw Lens.tri (a t).2.1 (dirAt x)).1) := h
  simp only [pose,yaw_axis]
  exact ((Arc.const _).add g.fst).ktx
    (((Arc.const _).smul k).add ((Arc.const _).smul g.snd.snd))

def adjust (x : KV 4) (a : Shake) : KS2 :=
  yaw Lens.tri (-a.2.1) (dirAt (pose x a))

lemma adjust_near (hx : x ∈ bowl) (ha : a ∈ poseSet) :
    adjust x a ∈ kBall Beacon.pilot.width (dirAt x) := by
  have h := yaw_ball Spoke.tri w_pos.le
    (mem_kBall (x := -a.2.1)) (pose_yaw hx ha).2.1
  rwa [← yaw_add Spoke.tri, neg_add_cancel, yaw_zero Spoke.tri] at h

lemma adjust_yaw (x a) : yaw Lens.tri a.2.1 (adjust x a) = dirAt (pose x a) := by
  rw [adjust, ← yaw_add Spoke.tri, add_neg_cancel, yaw_zero Spoke.tri]

variable [KmanTheory] [ArcTheory] [ElemTheory]

lemma pose_angle (hx : x ∈ bowl) : Hol (fun a => angleAt (pose x a)) poseSet :=
  (hol_angleAt (s 800)).comp (pose_hol _) (fun _ h => (pose_yaw hx h).2.2)

lemma adjust_hol (hx : x ∈ bowl) : Hol (adjust x) poseSet := by
  intro a g m
  have h := hol_dirAt (s 800) (pose_hol x g m) (fun _ ht => (pose_yaw hx (m ht)).2.2)
  have u := (yaw_regular Spoke.tri).hol (0,dirAt x) trivial
  have E (a) (k : a ∈ poseSet) : dirAt (pose x a) ∈ kBall 0 (dirAt x) := by
    rw [← adjust_yaw]
    have v : a.2.1 ∈ kBall 0 (0 : K) := by change High 0 (_ - _); zprice [k.2.1]
    have z := yaw_ball Spoke.tri le_rfl v (kBall_anti w_pos.le (adjust_near hx k))
    rwa [yaw_zero Spoke.tri] at z
  have k := u (g.snd.fst.neg.pair h) (by
    rw [kBall_prod]
    exact fun t ht => ⟨by change High 0 (-(a t).2.1 - 0); zprice [(m ht).2.1], E _ (m ht)⟩)
  exact k

/-! ## Compact viewing angles

When x is in the bowl, through a pose we stay close to the vertex time,
thanks to the through-axis radial holomorphy of the reference graph.
-/

variable [Channel.Theory] {ξ : Dial} {σ : Bool} {θ : Phase}

lemma pose_lane (hx : x ∈ bowl) (ha : a ∈ poseSet) :
    angleAt (pose x a) ∈ near Beacon.pilot.width ∧
    Price (s 800) (angleAt (pose x a)) := by
  have h := (pose_yaw hx ha).1
  exact ⟨near_stay w_pos.le (bowl_lane hx).1 h,
    by zprice [mem_relBall.mp h,(bowl_lane hx).2,w_pos]⟩

lemma face_vertex (hξ : Vol ξ) {χ : K} (hx : Price (s 800) χ) (σ θ n) :
    High pitchExp ((Shade.front ξ).face (way σ) θ χ n - (Shade.front ξ).vertex) := by
  let S := stage (1+a₁) ξ
  have o : S.OK := ready hξ
  let g u := S.G.face (way σ) θ u n
  have h := ((o.cool (way σ)).closed_regularZ (o.good.wide.mono (by price []))).hol
    (θ,0,n) ⟨le_rfl,wallAngle_pos.le⟩
  have f : Hol g (disc (c 160) 0) := by
    intro a v m
    have k := h ((Arc.const θ).pair (v.pair (.const n))) (by
      rw [kBall_prod,kBall_prod]
      exact fun _ ht => ⟨mem_kBall, m ht, mem_kBall⟩)
    exact k
  have p (u : K) (hu : u ∈ disc (c 160) 0) : Price 0 (g u) := by
    have r := o.price (way σ) θ u n (track_stay track_zero hu)
    have k : Price 0 (way σ).val := by cases σ; exact Price.one.neg; exact .one
    unfold g; zprice [hu,r,k]
  have r := f.price_sub_disc p (show χ ∈ _ by zprice [hx]) mem_disc_self
    (by simpa only [sub_zero] using hx)
  change High pitchExp (g χ - S.G.vertex)
  rw [← o.start (way σ) θ n]
  exact r.high (by unfold pitchExp; price [])

lemma pose_off (hξ : Vol ξ) (hx : x ∈ bowl) (ha : a ∈ poseSet) (σ θ) :
    High 0 (off σ true ξ θ (pose x a) - off σ true ξ θ x) := by
  let v := (Shade.front ξ).vertex
  let g y := (Shade.front ξ).face (way σ) θ (angleAt y) (dirAt y)
  have h : High pitchExp (g (pose x a) - v) := face_vertex hξ (pose_lane hx ha).2 σ θ _
  have k : High pitchExp (g x - v) := face_vertex hξ (bowl_lane hx).2.price σ θ _
  have l : High pitchExp (g (pose x a) - g x) := by
    rw [← sub_sub_sub_cancel_right (g (pose x a)) (g x) v]
    exact h.sub k
  change High 0 ((x 0 + a.1 - g (pose x a)) / pitch - (x 0 - g x) / pitch)
  rw [← sub_div, sub_sub_sub_comm, add_sub_cancel_left]
  unfold pitchExp at l; unfold pitch; zprice [l,ha.1]

lemma pose_rect (hξ : Vol ξ) (hx : x ∈ bowl) (ha : a ∈ poseSet) :
    (θ,pose x a) ∈ rect σ true ξ ↔ (θ,x) ∈ rect σ true ξ := by
  have t := pose_off hξ hx ha σ θ
  exact ⟨fun p => ⟨near_lane w_pos.le (bowl_lane hx).1,by simpa only [sub_sub_cancel] using p.2.sub t.price⟩,
    fun p => ⟨near_lane w_pos.le (pose_lane hx ha).1,by simpa only [sub_add_cancel] using t.price.add p.2⟩⟩

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma pose_glyph (hξ : Vol ξ) (hx : x ∈ bowl)
    {g : Rail A}
    (hg : Glyph (Shade.plan (1+a₁)) Lens.tri Beacon.pilot.width (way σ) g)
    {q : Shake → K} {q₀ : K} (h₀ : Price 0 q₀) (hq : Hol q poseSet)
    (hs : Set.MapsTo q poseSet (kBall 0 q₀)) (θ) :
    Hol (fun a => g (q a) θ (angleAt (pose x a)) (dirAt (pose x a))) poseSet := by
  have k : GlyphOK (Shade.plan (1+a₁)) Lens.tri Beacon.pilot.width := (ready hξ).good
  have e : (Shade.plan (1+a₁)).p ≤ 2 := k.tier.2.trans (by norm_num)
  have h := hg.hol_yaw k q₀ h₀ _ (bowl_lane hx).1 (dirAt x)
  have v := h.comp (hq.pair ((Hol.const θ).pair ((pose_angle hx).pair
    (Hol.id.snd.fst.pair (adjust_hol hx))))) (fun a ha =>
      ⟨hs ha, trivial, (pose_yaw hx ha).1,
        kBall_anti e (by change High 2 (a.2.1 - 0); rw [sub_zero]; exact ha.2.1),
        adjust_near hx ha⟩)
  simpa only [adjust_yaw] using v

lemma pose_off_hol (hξ : Vol ξ) (hx : x ∈ bowl) (σ θ) :
    Hol (fun a => off σ true ξ θ (pose x a)) poseSet := by
  have v := pose_glyph hξ hx ((ready hξ).glyph (way σ)) .zero (.const 0)
    (fun _ _ => mem_kBall) θ
  simp only [off,Bool.cond_true,div_eq_mul_inv]
  exact (((pose_hol x).apply 0).sub v).mul (.const _)

variable {f : Cell A}

lemma pose_strung (hf : Strung σ true f) (hξ : Vol ξ) (hx : x ∈ bowl)
    (hr : (θ,x) ∈ rect σ true ξ) :
    Hol (fun a => f ξ θ (pose x a)) poseSet := by
  have v := pose_glyph hξ hx (hf.glyph _ hξ _ (.top _)) hr.2 (pose_off_hol hξ hx σ θ)
    (fun _ ha => pose_off hξ hx ha σ θ) θ
  exact v.congr (fun _ ha =>
    congrArg (f ξ θ) (StrandTheory.pack_off _ _ _ _ _
      (((pose_rect hξ hx ha).mpr hr).1)))

lemma pose_mark (hξ : Vol ξ) (hx : x ∈ bowl) (ha : a ∈ poseSet) {d m cut} :
    Mark σ d cut ξ θ (pose x a) m ↔ Mark σ d cut ξ θ x m := by
  rw [mark_def,mark_def,shake_pose,pose_rect hξ (rewind_bowl d m hx) (shake_map d ha)]

lemma play_compact (hf : Strung σ true f) (hξ : Vol ξ) (d cut θ) :
    CompactHol (play σ d cut ξ (f ξ) θ) := by
  intro x hx
  by_cases h : ∃ m, Mark σ d cut ξ θ x m
  · obtain ⟨m,h⟩ := h
    have v := (pose_strung hf hξ (rewind_bowl d m hx) h.foot).comp
      (shake_hol d) (shake_map d)
    refine v.congr (fun a ha => ?_)
    have e := ((pose_mark hξ hx ha).mpr h).play hξ (f ξ)
    rw [shake_pose] at e
    exact e.symm
  · exact (Hol.const _).congr fun a ha => (Blank.play
      (fun ⟨_,k⟩ => h ⟨_,(pose_mark hξ hx ha).mp k⟩) (f ξ)).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Billing
