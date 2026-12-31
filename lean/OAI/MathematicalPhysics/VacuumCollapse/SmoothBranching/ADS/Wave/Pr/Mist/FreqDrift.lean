module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.WaveWBaseActionMap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKStripAPI

/-!
# Quadratic sources

From the positive packet to its source interacting with conjugate.
A useful real-variable reduction writes this as a sum of self-sources
of two real waves. Thus conservation, orders at the wall etc. follow
from real versions. We equip the source with regularity on the same
scales as the wave, and give covariance.

Conventions:
* `Cabin`: regularity trait to feed polynomial calculations. `Tent`: the
  family convention for regularity allowing joint tests.
* `Cargo`: decay, symmetry and conservation of an Einstein source,
  permitting division by the fourth power of the defining function.
* `Keel`: real vacuum metric in near-wall gauge.
* `swell`: stripped neutral quadratic Einstein source of a complex wave;
  the `stressH` prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [WAction.Theory] [FG.Theory] [Ward.KStripTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

section

variable {X E : Type} [Field E] [Algebra K E] [Algebra ℚ E] [Prices E] [Arcs E] [Cart E]

abbrev Stage (X : Type) := X × KV 4

/-- A differential scalar subalgebra of families. -/
structure Cabin (X E : Type) [Field E] [Algebra K E] [Prices E] [Arcs E] where
  mem : (Stage X → E) → Prop
  add {f g} : mem f → mem g → mem (fun x => f x + g x)
  neg {f} : mem f → mem (fun x => -f x)
  mul {f g} : mem f → mem g → mem (fun x => f x * g x)
  const (c : E) : mem (fun _ => c)
  partial' {f} : mem f → ∀ i, mem (fun v => D i (fun y => f (v.1,y)) v.2)

namespace Cabin

variable (c : Cabin X E)

def rel : EE.Rel (Stage X → E) (Stage X → E) where
  r _ f _ := c.mem f
  mono h _ := h
  add := c.add
  neg := c.neg
  mul := c.mul
  zero := c.const 0
  one := c.const 1
  half := c.const EE.half

open WAction.Raw (MJ State stackJet stackState stackM stack_d2T stack_weight)

abbrev matrix (h : X → Disk K E) :=
  ∀ i j, c.mem (fun v => h v.1 v.2 i j)

abbrev jets (h : Stage X → MJ (Fin 4) E) :=
  c.rel.jet 0 0 (stackJet h) (stackJet h)

abbrev states (s : Stage X → State (Fin 4) E) :=
  c.rel.state 0 0 (stackState s) (stackState s)

variable {h g k : X → Disk K E}

theorem make (hh : c.matrix h) :
    c.jets (fun v => jet (h v.1) v.2) :=
  ⟨hh, fun _ i j => c.partial' (hh i j) _,
    fun _ _ i j => c.partial' (c.partial' (hh i j) _) _⟩

variable {Z : X → KV 4 → K} (hz : c.mem (fun v => algebraMap K E (Z v.1 v.2)))
include hz

theorem weigh (hh : c.matrix h) :
    c.jets (fun v => wjet (Z v.1) (h v.1) v.2) := by
  unfold jets wjet
  rw [stack_weight]
  exact c.rel.weight (d := 0) (p := 0) (q := 0) hz
    (fun _ => c.partial' hz _) (fun _ _ => c.partial' (c.partial' hz _) _) (c.make hh)

theorem backdrop (hg : c.matrix g) (hu : c.matrix (fun i x => (g i x)⁻¹)) :
    c.states (fun v => data (Z v.1) 0 (g v.1) v.2) :=
  ⟨c.weigh hz hg,hu,c.const 0⟩

omit hz in
private theorem byRel (he : c.rel.mat 0 (stackM (Function.uncurry h)) (stackM (Function.uncurry h))) :
    c.matrix h := he

theorem quad (o) (hg : c.matrix g) (hu : c.matrix (fun i x => (g i x)⁻¹))
    (hh : c.matrix h) (hk : c.matrix k) :
    c.matrix (fun i => d2T o (Z i) 0 (g i) (h i) (k i)) := by
  apply c.byRel
  unfold d2T Function.uncurry
  rw [stack_d2T]
  exact c.rel.d2T o (c.backdrop hz hg hu) (c.weigh hz hh) (c.weigh hz hk)

end Cabin

end

variable {X RX E RE : Type} [Reps X RX] [Arcs X] [KClose X] {r : ℝ}

/-- A regular family on a testing domain. -/
def Tent {Y R : Type} [Reps Y R] [Arcs Y] (r : ℝ) (S : Set (Stage X))
    (h : X → KV 4 → Y) :=
  RegularZ r (fun v => h v.1 v.2) S

section
variable [Field E] [Algebra K E] [Prices E] [Arcs E] [Cart E] [Algebra ℚ E]

def holCabin (S : Set (KV 4)) (w : WideZ S) : Cabin Unit E where
  mem f := Hol (fun x => f ((),x)) S
  add := Hol.add
  neg := Hol.neg
  mul := Hol.mul
  const := Hol.const
  partial' h i := h.hol_difZ_const w (Pi.single i 1)

theorem mat_hol {S : Set (KV 4)} {h : Disk K E} :
    Hol h S ↔ ∀ i j, Hol (fun x => h x i j) S := by
  constructor
  · exact fun H i j _ a m => (H a m) i j
  · exact fun H _ a m i j => H i j a m

theorem hol_quad {Z : KV 4 → K} {g h k : Disk K E} {S : Set (KV 4)}
    (w : WideZ S) (o) (hz : Hol (algebraMap K E ∘ Z) S)
    (hg : Hol g S) (u : Hol (fun y => (g y)⁻¹) S) (a : Hol h S) (b : Hol k S) :
    Hol (d2T o Z 0 g h k) S :=
  mat_hol.mpr ((holCabin S w).quad (Z:=fun _ => Z) (g:=fun _ => g)
    (h:=fun _ => h) (k:=fun _ => k)
    hz o (mat_hol.mp hg) (mat_hol.mp u) (mat_hol.mp a) (mat_hol.mp b))

variable [AddCommGroup RE] [Module ℝ RE] [Reps E RE] [RepsCart E RE]

def regCabin (r : ℝ) (S : Set (Stage X)) : Cabin X E where
  mem f := RegularZ r f S
  add := RegularZ.add
  neg := RegularZ.neg
  mul := RegularZ.mul
  const := RegularZ.const
  partial' h i := h.difZ_snd (.const (Pi.single i 1))

theorem tent_quad {Z : X → KV 4 → K} {g h k : X → Disk K E} {S : Set (Stage X)}
    (o) (hz : Tent r S (fun i y => algebraMap K E (Z i y)))
    (hg : Tent r S g) (u : Tent r S (fun i y => (g i y)⁻¹))
    (a : Tent r S h) (b : Tent r S k) :
    Tent r S (fun i => d2T o (Z i) 0 (g i) (h i) (k i)) :=
  RegularZ.matrix ((regCabin r S).quad (Z:=Z) (g:=g) (h:=h) (k:=k) hz o
    (RegularZ.entry hg) (RegularZ.entry u) (RegularZ.entry a) (RegularZ.entry b))

end

section
variable {S : Set X} {y : X → KV 4}

theorem diag_reg {f : X → K} (h : RegularZ r f S) :
    RegularZ r (fun x => Matrix.diagonal fun i : Fin 4 =>
      if i = 0 then -1 else (f x)^2) S := by
  apply RegularZ.matrix
  intro i j
  by_cases e : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    by_cases q : i=0
    · simp only [q,ite_true]; exact .const _
    · simpa only [ite_eq_right q] using h.pow 2
  · simp only [Matrix.diagonal_apply_ne _ e]; exact .const _

theorem Road.base (t : Road r y S) : RegularZ r (fun x => kBg (y x)) S :=
  diag_reg t.fac

theorem Road.base_inv (t : Road r y S) : RegularZ r (fun x => (kBg (y x))⁻¹) S := by
  change RegularZ r (fun x => (Collar.g (y x))⁻¹) S
  simp only [g_inv]
  exact diag_reg t.facInv

abbrev shore : Disk K KC := FG.base KC

theorem shore_inv (y) : (shore y)⁻¹ = (kBg y)⁻¹.map cc := by
  apply Matrix.inv_eq_right_inv
  change (kBg y).map cc * _ = _
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv,cc_one]
  exact isUnit_iff_ne_zero.mpr (FG.det_base_ne (F:=K) (E:=K) (x:=y))

theorem Road.shore (t : Road r y S) : RegularZ r (fun x => shore (y x)) S :=
  r_zmat t.base

theorem Road.shore_inv (t : Road r y S) : RegularZ r (fun x => (Mist.shore (y x))⁻¹) S := by
  simp only [Mist.shore_inv]
  exact r_zmat t.base_inv

end

/-! ## Matrix real parts -/

def real : M4 KC →ₗ[K] M4 K where
  toFun A := A.map KC.re
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp

def imag : M4 KC →ₗ[K] M4 K where
  toFun A := A.map KC.im
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp

def jacket : M4 KC →ₗ[K] M4 KC where
  toFun A := A.map (starRingEnd KC)
  map_add' A B := by ext <;> simp
  map_smul' c A := by ext <;> simp

def see : M4 K →ₗ[K] M4 KC where
  toFun A := A.map cc
  map_add' A B := Matrix.map_add _ (map_add cc) A B
  map_smul' c A := by ext <;> simp

theorem see_real (A) : real (see A) = A := by ext; simp [real,see]

theorem parts (A) : see (real A) + KC.I • see (imag A) = A := by
  ext <;> simp [real,see,imag]

theorem parts_bar (A) : see (real A) - KC.I • see (imag A) = jacket A := by
  ext <;> simp [real,see,imag,jacket]

theorem jacket_smul (A) (b : KC) : jacket (b • A) = conj b • jacket A := by
  ext i j : 1; simp [jacket]

abbrev face (h : Disk K KC) := real ∘ h
abbrev coin (h : Disk K KC) := imag ∘ h
abbrev dress (h : Disk K K) := see ∘ h

theorem bar_smul (h) (b : KC) : waveBar (b • h) = conj b • waveBar h :=
  funext fun _ => jacket_smul _ _

theorem unfold_parts (h) : dress (face h) + KC.I • dress (coin h) = h :=
  funext fun _ => parts _

theorem unfold_bar (h) : dress (face h) - KC.I • dress (coin h) = waveBar h :=
  funext fun _ => parts_bar _

variable {S : Set X}

theorem breath_family {h : X → Disk K KC} (hr : 0 ≤ r)
    (a : Family r S h) : Family r S (fun i => breath (h i)) := by
  have road := Road.deck_snd (S := S) hr
  have q := tent_quad (Z:=fun _ => z) (g:=fun _ => shore)
    (h:=h) (k:=fun i => waveBar (h i))
    .ein road.boundary.ofK road.shore road.shore_inv a (RegularZ.linear a jacket)
  exact (RegularZ.linear q real).neg

theorem hol_breath {h : Disk K KC} {F : Set (KV 4)}
    (w : WideZ F) (s : ∃ y ∈ deck, F ⊆ kBall 0 y) (a : Hol h F) :
    Hol (breath h) F := by
  obtain ⟨y,hy,e⟩ := s
  have road := Road.deck_id le_rfl
  have q := hol_quad (Z:=z) (g:=shore) (h:=h) (k:=waveBar h) w .ein
    ((road.boundary.ofK.hol y hy).mono e) ((road.shore.hol y hy).mono e)
    ((road.shore_inv.hol y hy).mono e) a (a.linear jacket)
  exact (q.linear real).neg

abbrev crest (o : Kind) (h : Disk K K) :=
  d2T o z 0 kBg h h

theorem crest_family {h : X → Disk K K} (hr : 0 ≤ r) (o)
    (a : Family r S h) : Family r S (fun i => crest o (h i)) :=
  let road := Road.deck_snd (S := S) hr
  tent_quad (Z:=fun _ => z) (g:=fun _ => kBg) (h:=h) (k:=h)
    o road.boundary road.base road.base_inv a a

/-! ## Stripping a source -/

open Ext.EE.Spot
variable {F G : Disk K K} {y : KV 4}

abbrev balance := BalanceC z kBg

theorem bal_add (n : niceM F y) (m : niceM G y)
    (h : balance y F) (k : balance y G) :
    balance y (fun x => F x + G x) := by
  unfold balance BalanceC divC divCov at *
  rw [dm_add n m,(EE.divCov_linear ..).add,EE.pair_add,Matrix.add_mulVec,
      add_smul,smul_add,add_add_add_comm,h,k,smul_add]

theorem bal_smul (n : niceM F y) (h : balance y F) (c : K) :
    balance y (fun x => c • F x) := by
  have e : dm (fun x => c • F x) y = c • dm F y :=
    congrArg (fun j => j.2.1) ((jet_slot y).smul c n)
  unfold balance BalanceC divC divCov at *
  rw [e,(EE.divCov_linear ..).smul,EE.pair_smul,mul_smul,
      smul_comm _ c,← smul_add,h,Matrix.smul_mulVec,smul_comm]

abbrev drop4 : Disk K K → Disk K K := FG.stripM 4

structure Cargo (F : Disk K K) : Prop where
  order (y : _) : y ∈ kTube → FG.OrderM 6 F y
  sym (y : _) : y ∈ kTube → SymAt F y
  bal (y : _) : y ∈ kTube → z y ≠ 0 → balance y F

namespace Cargo

theorem add (a : Cargo F) (b : Cargo G) : Cargo (F+G) where
  order y h := (a.order y h).add (b.order y h)
  sym y h := (a.sym y h).add (b.sym y h)
  bal y h n := bal_add (a.sym y h).nice (b.sym y h).nice (a.bal y h n) (b.bal y h n)

theorem smul (a : Cargo F) (c : K) : Cargo (c • F) where
  order y h := (a.order y h).smul_base (nice_const _)
  sym y h := (a.sym y h).smul (nice_const _)
  bal y h n := bal_smul (a.sym y h).nice (a.bal y h n) c

theorem congr (a : Cargo F) (e : ∀ y ∈ kTube, F =ᶠ[hood y] G) : Cargo G where
  order y h := (a.order y h).congr (e y h)
  sym y h := (a.sym y h).congr (e y h)
  bal y h n := by
    unfold balance BalanceC
    rw [← divC_congr (a.sym y h).nice (e y h),← hood_self (e y h)]
    exact a.bal y h n

theorem four (a : Cargo F) (y) (h : y ∈ kTube) : FG.OrderM 4 F y :=
  (a.order y h).mono (by decide)

theorem two (a : Cargo F) (y) (h : y ∈ kTube) : FG.OrderM 2 (drop4 F) y :=
  fun i j => (a.order y h i j).strip_lower

theorem eqn (a : Cargo F) (y) (h : y ∈ kTube) :
    F =ᶠ[hood y] fun x => z x ^ 4 • drop4 F x :=
  (a.four y h).eqn

theorem drop_sym (a : Cargo F) (y) (h : y ∈ kTube) : SymAt (drop4 F) y where
  nice := (a.two y h).nice
  symm := by
    filter_upwards [(a.two y h).eventually,(a.sym y h).symm,a.eqn y h] with x t s e
    by_cases z₀ : z x = 0
    · rw [t.eq_zero z₀ (by decide)]; exact Matrix.isSymm_zero
    · rw [e] at s
      rw [← inv_smul_smul₀ (pow_ne_zero 4 z₀) (drop4 F x)]
      exact s.smul _

theorem drop_div (a : Cargo F) (y) (h : y ∈ kTube) :
    divC z kBg (drop4 F) y = 0 := by
  by_cases n : z y = 0
  · rw [divC,n,zero_smul,(a.two y h).eq_zero n (by decide),EE.pair_zero,zero_smul,add_zero]
  · exact (balanceC_iff (Fintype.card_fin _) (Collar.nice_z _) (FG.metric_base (F:=K) (E:=K))
      n (a.drop_sym y h) (a.eqn y h)).mp (a.bal y h n)

end Cargo

theorem wall_mem (t : K) (w : KS2) : put t w.val ∈ kTube := by
  change ksp (ktx t w.val) ∈ kDisk
  rw [ksp_ktx]
  exact w.property.le

theorem boundary_mem (n : z y = 0) : y ∈ kTube := by
  exact (FG.z_eq_zero.mp n).le

theorem peel_family (hr : 0 ≤ r) {n : ℕ} {f : X → KV 4 → K}
    (a : Tent r (S ×ˢ kTube) f)
    (nice : ∀ i ∈ kThick r S, ∀ y, z y = 0 → Cal.nice (f i) y)
    (v : ∀ i ∈ kThick r S, ∀ t (w : KS2), FG.Vanish n (f i) t w.val) :
    Tent r (S ×ˢ kTube) (fun i => FG.strip n (f i)) := by
  have m {p} (hp : p ∈ kThick r (S ×ˢ kTube)) : p.1 ∈ kThick r S := by
    rw [kThick_prod] at hp; exact hp.1
  have it (j : ℕ) (h : j ≤ n) : Tent r (S ×ˢ kTube) (fun i => kPeel^[j] (f i)) := by
    induction j with
    | zero => exact a
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      have k := RegularZ.kPeel_snd (ih (Nat.le_of_succ_le h)) hr (fun _ k => k.2)
        (fun p hp => Ward.peel_wall (nice _ (m hp)) (v _ (m hp)) j h p.2)
      exact k
  refine RegularZ.congr (it n le_rfl) (fun p hp => ?_)
  exact congrFun (Ward.strip_iterate (nice _ (m hp)) (v _ (m hp))).symm _

theorem cargo_family (hr : 0 ≤ r) {F : X → Disk K K} (a : Family r S F)
    (g : ∀ i ∈ kThick r S, Cargo (F i)) :
    Tent r (S ×ˢ kTube) (fun i => drop4 (F i)) := by
  refine RegularZ.matrix (fun j k => ?_)
  exact peel_family (f := fun i y => F i y j k) (n:=4) hr
    ((RegularZ.entry a j k).mono (fun _ h => ⟨h.1,subset_kThick h.2⟩))
    (fun i h y n => ((g i h).order y (boundary_mem n)).nice j k)
    (fun i h t w => ((g i h).four _ (wall_mem t w) j k).vanish w.property)

theorem Cargo.drop_reg (a : Cargo F) (hr : 0 ≤ r) (f : RegularZ r F deck) :
    RegularZ r (drop4 F) kTube :=
  RegularZ.right (a:=0) (cargo_family hr (.fixed f) (fun _ _ => a))
    (fun _ h => ⟨trivial,h⟩)

theorem Cargo.source (a : Cargo F) (h : SmoothZ (drop4 F) kTube) : PulseSource (drop4 F) where
  smooth := h
  symm y k := (a.drop_sym y k).isSymm
  divC := a.drop_div
  wall t w := (a.two _ (wall_mem t w)).vanish w.property

/-! ## A real wave -/

structure Keel (r : ℝ) (h : Disk K K) : Prop where
  reg : RegularZ r h deck
  symm (x : KV 4) (hx : x ∈ deck) : (h x).IsSymm
  eqn (x : KV 4) (hx : x ∈ kTube) : dB z kBg h x = 0
  wall (t) (w : KS2) : h (put t w.val) = 0
  rad {x : KV 4} (hx : x ∈ deck) (hz : High r (z x)) : FG.RadialVar h x

theorem hood_z (hy : y ∈ deck) (r) : ∀ᶠ v in hood y, High r (z v - z y) :=
  (show ∀ᶠ v in nhdsZ y, High r (v-y) from disc_mem_nhdsZ r).mono fun _ d =>
    let ⟨_,e,h⟩ := d
    ⟨_,e,p_z_sub hy h⟩

theorem hood_tube (hy : y ∈ kTube) (n : z y ≠ 0) : ∀ᶠ v in hood y, v ∈ kTube := by
  obtain ⟨p,l⟩ : ∃ p, Low p (z y) := exists_low n
  have z₀ : 0 ≤ z y := (kTube_iff _).mp hy
  filter_upwards [hood_z (subset_kThick hy) p] with v d
  have h := d.abs_lt l
  rw [abs_of_nonneg z₀] at h
  apply (kTube_iff _).mpr
  change 0 ≤ z v
  linarith [(abs_lt.mp h).1]

namespace Keel
variable (k : Keel r F) {t : K} {w : V3 K}
include k

theorem sym (hy : y ∈ deck) : SymAt F y where
  nice i j := ⟨r,(k.reg.entry i j).hol y hy⟩
  symm := (show ∀ᶠ v in hood y, v ∈ deck from deck_mem hy).mono k.symm

theorem zero (hw : w ⬝ᵥ w = 1) : FG.wall F t w = 0 := by
  have e : F (put t w) = 0 := k.wall t ⟨w,hw⟩
  simp [FG.wall,FG.gamma,FG.pack,FG.pt_zero,e]

theorem radial (hw : w ⬝ᵥ w = 1) : FG.RadialVar3 F t w := by
  have h := subset_kThick (r:=0) (wall_tube t hw)
  apply FG.radialVar3_side hw (k.sym h).nice
  filter_upwards [side_tube,(hood_z h r).filter_mono FG.side_le] with y hy d
  apply k.rad (subset_kThick hy)
  rwa [FG.z_eq_zero.mpr (show tail (ktx t w) ⬝ᵥ _ = 1 by
    rw [show tail _ = w from ksp_ktx t w]; exact hw),sub_zero] at d

theorem quiet (t) (hw : w ⬝ᵥ w = 1) : FG.Quiet F t w := by
  have e := k.sym (subset_kThick (wall_tube t hw))
  refine (quiet_solution (H:=0) hw ⟨e.nice,e.symm.filter_mono FG.side_le⟩
    (fun _ _ => nice_const 0) (side_tube.mono (fun y h => ?_))
    (.of_forall (fun _ _ => k.radial)) (.of_forall (fun _ _ => k.zero))).1
  rw [Pi.zero_apply,smul_zero]
  exact k.eqn y h

theorem order (hy : y ∈ kTube) : FG.OrderM 3 F y := by
  have n := (k.sym (subset_kThick hy)).nice
  by_cases h : z y = 0
  · have h₁ : FG.Here (y 0) (tail y) (FG.Quiet F) := .of_forall fun _ _ => k.quiet _
    rw [← ktx_ksp y] at n ⊢
    exact h₁.order_quiet n
  · exact FG.OrderM.of_ne h n 3

theorem normal
    (P : ∀ t, ∀ x ∈ kDisk, ∀ j, IntK j → F (ktx (t + 2*K.pi*j) x) = F (ktx t x)) :
    Ward.KNormal F where
  smooth := ⟨_,k.reg.mono subset_kThick⟩
  symm y h := k.symm y (subset_kThick h)
  period := P
  quiet t v := k.quiet t v.property
  radial := by
    refine ⟨mon (r+1), mon_pos _, fun y h d =>
      k.rad (subset_kThick h) ⟨r+1,by linarith,?_⟩⟩
    exact (Price.mon _).of_le ((kTube_iff _).mp h) d

end Keel

theorem metric (y) : IsMetricAt kBg y := FG.metric_base

theorem backN (y) : N z kBg y = 0 := FG.Theory.N_base ..

theorem p2_zero (o F) : p2T o z 0 kBg F F 0 = crest o F := by
  funext y
  rw [p2T,(dT_slot ..).zero,add_zero]

theorem sym_zero : SymAt (0:Disk K K) y :=
  ⟨fun _ _ => nice_const 0, Eventually.of_forall fun _ => Matrix.isSymm_zero⟩

def mirrorRic (y) (A : M4 K) := EE.rev (kBg y) (kBg y)⁻¹ A

theorem mirror_sq (y A) : mirrorRic y (mirrorRic y A) = A :=
  (metric y).isMetric.rev_rev (Fintype.card_fin _) _

theorem ric_d (y) {j} (h : (j y).IsSymm) :
    dB z kBg j y = mirrorRic y (dN z kBg j y) :=
  convert_dT .ein _ 0 (Fintype.card_fin _) (metric y).isMetric h (backN y)

namespace Keel
variable (k : Keel r F)
include k

theorem linear (h : y ∈ kTube) : dN z kBg F y = 0 := by
  rw [← mirror_sq y (dN z kBg F y), ← ric_d y (k.symm y (subset_kThick h)), k.eqn y h,mirrorRic,EE.rev_zero]

theorem reverse (h : y ∈ kTube) : crest .ein F y = mirrorRic y (crest .ric F y) := by
  rw [← p2_zero, ← p2_zero]
  have s := k.symm y (subset_kThick h)
  exact convert_p2T .ein z 0 (Fintype.card_fin _) (metric y).isMetric
    s s sym_zero.isSymm (backN y) (k.linear h) (k.linear h)

theorem graded (o) (h : y ∈ kTube) : FG.OrderM 6 (crest o F) y :=
  FG.graded_d2T o (metric y).nice (metric y).det_ne (nice_const 0) (k.order h) (k.order h)

theorem cargo : Cargo (crest .ein F) where
  order _ := k.graded _
  sym y h := by
    have a := k.sym (subset_kThick h)
    exact ⟨(k.graded .ein h).nice,a.eventually.mono fun _ m =>
      (Theory.regular (Fintype.card_fin _) (Collar.nice_z _) (metric _)).symm_d2T _ _ m m⟩
  bal y h n := by
    rw [← p2_zero]
    have a := k.sym (subset_kThick h)
    have e := (hood_tube h n).mono k.eqn
    exact (Theory.interior (Fintype.card_fin _) (Collar.nice_z _) (metric y) n).bianchiB.second
      a a sym_zero (EventuallyEq.of_eq FG.B_base) e e

end Keel

/-! ## Splitting into real parts -/

theorem prism : EE.Spot.ScalarMap K cc := EE.Spot.scalarMap_algebraMap _ _

theorem see_first (y : _) {h} (a : niceM h y) :
    see (dB z kBg h y) = dB z shore (dress h) y := by
  have e := prism.dT_map .ein 0 (Collar.nice_z _) (metric y).nice a
  simp only [Pi.zero_apply,map_zero] at e
  exact e.symm

theorem see_crest (y : _) {h} (a : niceM h y) (o) :
    see (crest o h y) = d2T o z 0 shore (dress h) (dress h) y := by
  have e := prism.d2T_map o 0 (Collar.nice_z _) (metric y).nice a a
  simp only [Pi.zero_apply,map_zero] at e
  exact e.symm

variable {h : Disk K KC} {W : Weave}

theorem decode_face (A B : M4 K) : real (see A + KC.I • see B) = A := by
  ext; simp [real,see]

theorem decode_coin (A B : M4 K) : imag (see A + KC.I • see B) = B := by
  ext; simp [imag,see]

theorem dress_nice (hF : niceM F y) : niceM (dress F) y :=
  fun i j => HolAt.linear (hF i j) (Algebra.linearMap K KC)

theorem first_split (f : niceM (face h) y) (g : niceM (coin h) y) :
    dB z shore h y = see (dB z kBg (face h) y) + KC.I • see (dB z kBg (coin h) y) := by
  rw [see_first _ f, see_first _ g]
  have k := dB_slot z shore y
  have a := dress_nice f
  have b := dress_nice g
  have i : niceM (KC.I • dress (coin h)) y := b.smul (nice_const _)
  rw [← k.smul KC.I b, ← k.add a i, unfold_parts]

theorem quadratic_pair (y) {a b : Disk K KC} (f : niceM a y) (g : niceM b y) (o) :
    let B := d2T o z 0 shore
    B (a + KC.I • b) (a - KC.I • b) y = B a a y + B b b y := by
  have k := d2T_slot1 o z 0 shore y
  have d := d2T_slot2 o z 0 shore y
  have i : niceM (KC.I • b) y := g.smul (nice_const _)
  dsimp only
  rw [(k _).add f i,(d _).sub f i,(d _).sub f i, d2T_comm o z _ _ a (KC.I • b),
      (k (KC.I • b)).smul _ g,(d b).smul _ g,smul_smul, KC.I_mul_I,neg_one_smul]
  abel

theorem quadratic_split (f : niceM (face h) y) (g : niceM (coin h) y) (o) :
    d2T o z 0 shore h (waveBar h) y = see (crest o (face h) y + crest o (coin h) y) := by
  rw [map_add, see_crest _ f, see_crest _ g,
      ← quadratic_pair y (dress_nice f) (dress_nice g) o, unfold_parts,unfold_bar]

theorem radial_real (k : FG.RadialVar h y) : FG.RadialVar (face h) y := by
  unfold FG.RadialVar at *
  funext i
  have e := congrArg KC.re (congrFun k i)
  simpa [face,real,Matrix.mulVec,dotProduct] using e

theorem radial_imag (k : FG.RadialVar h y) : FG.RadialVar (coin h) y := by
  unfold FG.RadialVar at *
  funext i
  have e := congrArg KC.im (congrFun k i)
  simpa [coin,imag,Matrix.mulVec,dotProduct] using e

namespace Hull
variable (a : Hull r W h)
include a

theorem face_reg : RegularZ r (face h) deck := a.reg.linear real
theorem coin_reg : RegularZ r (coin h) deck := a.reg.linear imag

theorem fnice (hy : y ∈ deck) : niceM (face h) y :=
  fun i j => ⟨r,(a.face_reg.entry i j).hol y hy⟩

theorem inice (hy : y ∈ deck) : niceM (coin h) y :=
  fun i j => ⟨r,(a.coin_reg.entry i j).hol y hy⟩

theorem fzero (hy : y ∈ kTube) :
    see (dB z kBg (face h) y) + KC.I • see (dB z kBg (coin h) y) = 0 :=
  (first_split (a.fnice (subset_kThick hy)) (a.inice (subset_kThick hy))).symm.trans (a.eqn hy)

theorem heads : Keel r (face h) where
  reg := a.face_reg
  symm x _ := (a.symm x).map _
  eqn y hy := by simpa only [decode_face,map_zero] using congrArg real (a.fzero hy)
  wall t w := by
    change real (h (ktx t w.val)) = _
    rw [a.wall t w.property,map_zero]
  rad hx hz := radial_real (a.rad hx hz)

theorem tails : Keel r (coin h) where
  reg := a.coin_reg
  symm x _ := (a.symm x).map _
  eqn y hy := by simpa only [decode_coin,map_zero] using congrArg imag (a.fzero hy)
  wall t w := by
    change imag (h (ktx t w.val)) = _
    rw [a.wall t w.property,map_zero]
  rad hx hz := radial_imag (a.rad hx hz)

theorem breath_eq (hy : y ∈ deck) :
    breath h y = -(crest .ein (face h) y + crest .ein (coin h) y) := by
  change -real (d2T _ z _ shore h _ y) = _
  rw [quadratic_split (a.fnice hy) (a.inice hy),see_real]

theorem cargo : Cargo (breath h) :=
  ((a.heads.cargo.add a.tails.cargo).smul (-1)).congr fun _ hy =>
    (show ∀ᶠ v in hood _, v ∈ deck from deck_mem (subset_kThick hy)).mono fun v hv => by
      rw [neg_one_smul,a.breath_eq hv]; rfl

theorem reg_drop (hr : 0 ≤ r) : RegularZ r (drop4 (breath h)) kTube :=
  a.cargo.drop_reg hr (Family.out (breath_family hr (.fixed a.reg)))

theorem source (hr : 0 ≤ r) : PulseSource (drop4 (breath h)) :=
  a.cargo.source ⟨_, a.reg_drop hr⟩

theorem trace_back (hy : y ∈ kTube) :
    (z y)^4 • EE.rev (kBg y) (kBg y)⁻¹ (drop4 (breath h) y) =
      -real (d2N z shore h (waveBar h) y) := by
  have d : y ∈ deck := subset_kThick hy
  have eq := hood_self (a.cargo.eqn y hy)
  change breath h y = _ • _ at eq
  rw [← EE.rev_smul,←eq,a.breath_eq d,EE.rev_neg,EE.rev_add]
  change -(mirrorRic y _ + mirrorRic y _) = -real (d2T _ _ _ _ _ _ _)
  rw [a.heads.reverse hy,a.tails.reverse hy,mirror_sq,mirror_sq,
      quadratic_split (a.fnice d) (a.inice d), see_real]

end Hull

abbrev swell (h : Disk K KC) := drop4 (breath h)

theorem swell_family (hr : 0 ≤ r) {H : X → Disk K KC} (h : Family r S H)
    (a : ∀ i ∈ kThick r S, ∃ W, Hull r W (H i)) :
    Tent r (S ×ˢ kTube) (fun i => swell (H i)) :=
  cargo_family hr (breath_family hr h) (fun i hi => (a i hi).choose_spec.cargo)

theorem swell_germ_zero (e : h =ᶠ[hood y] 0) : swell h =ᶠ[hood y] 0 := by
  have g : breath h =ᶠ[hood y] 0 := by
    filter_upwards [hood_hood e] with x he
    change -real (d2B z shore h (waveBar h) x) = 0
    have k := d2B_slot1 z shore x (waveBar h)
    have he' : (0 : Disk K KC) =ᶠ[hood x] h := EventuallyEq.symm he
    rw [← k.congr (show niceM (0 : Disk K KC) x from fun _ _ => nice_const 0) he',
        k.zero,map_zero,neg_zero]
  filter_upwards [hood_hood g] with x hx
  exact FG.stripM_factor (g:=0) (fun _ _ => nice_const 0)
    (hx.mono fun _ a => a.trans (smul_zero _).symm)

theorem swell_zero : swell 0 = 0 :=
  funext fun y => by
    have h := hood_self (swell_germ_zero (y:=y) .rfl)
    exact h

theorem swell_hol {S : Set (KV 4)} (w : WideZ S) (s : ∃ y ∈ deck, S ⊆ kBall 0 y)
    (n : ∃ t, ∀ y ∈ S, ExactPrice t (z y)) (a : Hol h S) : Hol (swell h) S := by
  have f := hol_breath w s a
  obtain ⟨y,d,t⟩ := s
  have b := ((Road.deck_id le_rfl).boundary.hol y d).mono t
  obtain ⟨p,n⟩ := n
  have e := (b.pow 4).inv (fun y hy => (n y hy).pow _)
  exact (e.smul f).congr (fun x hx => (FG.stripM_of_ne (n x hx).low.ne_zero).symm)

/-! ## Symmetries of the source -/

open Collar (border)
open Hyp (transform)
variable {Q : M3 K} {t : K}

theorem border_orthogonal (hq : Qᵀ * Q = 1) : (border Q)ᵀ * border Q = 1 := by
  rw [Collar.border_transpose,Collar.border_mul,hq, Collar.border_one]

theorem moves_tube (hq : Qᵀ * Q = 1) (t) (hy : y ∈ kTube) : transform t Q y ∈ kTube := by
  apply (kTube_iff _).mpr
  change 0 ≤ z _
  rw [Hyp.z_transform hq]
  exact (kTube_iff _).mp hy

abbrev spun (t : K) (Q : M3 K) (h : Disk K KC) : Disk K KC :=
  WAction.pull (transform t Q) 1 h

theorem spun_eq (t Q h y) :
    spun t Q h y = (rim Q)ᵀ * h (transform t Q y) * rim Q := by
  rw [spun,WAction.pull,WAction.jac,Hyp.jac_transform,Pi.one_apply,one_pow,one_smul]

theorem spun_shore (hq : Qᵀ * Q = 1) (t) : spun t Q shore = shore := by
  funext x
  rw [spun_eq]
  change _ * (Collar.g _).map cc * _ = (Collar.g x).map cc
  conv_rhs => rw [← Hyp.g_transform hq t x, Matrix.map_mul,Matrix.map_mul]
  rfl

theorem spun_bar (t Q h) : waveBar (spun t Q h) = spun t Q (waveBar h) := by
  have e : (rim Q).map (starRingEnd KC) = rim Q := by ext i j : 1; simp [rim]
  funext x
  rw [spun_eq,waveBar,spun_eq,Matrix.map_mul,Matrix.map_mul,
      Matrix.transpose_map,e]
  rfl

theorem spun_real (t Q h x) :
    real (spun t Q h x) = (border Q)ᵀ * real (h (transform t Q x)) * border Q := by
  rw [spun_eq]
  ext i j
  simp [real,rim,Matrix.mul_apply]

abbrev curl (h : Disk K KC) := d2B z shore h (waveBar h)

theorem spun_curl (hq : Qᵀ * Q = 1) (hn : z y ≠ 0)
    (hh : SymAt h (transform t Q y))
    (hb : SymAt (waveBar h) (transform t Q y)) :
    curl (spun t Q h) y = spun t Q (curl h) y := by
  have d : (Jac (transform t Q) y).det ≠ 0 := by
    have p := congrArg Matrix.det (border_orthogonal hq)
    rw [Matrix.det_mul,Matrix.det_one] at p
    rw [Hyp.jac_transform]
    exact right_ne_zero_of_mul (p.symm ▸ one_ne_zero)
  have f : niceV (transform t Q) y := fun i => (transform_hol t Q y).apply i
  have e := (Theory.covariant (z':=z) (ρ:=1)
    (Fintype.card_fin _) f d (nice_const _) one_ne_zero (Collar.nice_z _)
    (by rwa [Hyp.z_transform hq])
    (Eventually.of_forall (by intro; rw [Hyp.z_transform hq,Pi.one_apply,one_mul]))
    (FG.metric_base (E:=KC)) 0 0 0 (by simp)).d2T_pull .ein hh hb
  rw [curl,spun_bar]
  conv_lhs => rw [← spun_shore hq t]
  exact e

theorem curl_smul {j : Disk K KC} (hh : niceM h y) (hb : niceM (waveBar h) y)
    {c : KC} (e : j =ᶠ[hood y] (c • h)) : curl j y = c.normSq • curl h y := by
  have d : waveBar j =ᶠ[hood y] conj c • waveBar h := by
    rw [← bar_smul]
    exact e.mono fun _ a => congrArg jacket a
  have a : niceM (c • h) y := hh.smul (nice_const _)
  have b : niceM (conj c • waveBar h) y := hb.smul (nice_const _)
  have f := d2B_slot1 z shore y
  have g := d2B_slot2 z shore y
  rw [curl,curl,← (f _).congr a e.symm, ← (g _).congr b d.symm,
      (f _).smul _ hh, (g _).smul _ hb, smul_smul, KC.mul_conj]
  exact IsScalarTower.algebraMap_smul KC _ _

theorem Hull.sym (a : Hull r W h) (hy : y ∈ kTube) : SymAt h y where
  symm := Eventually.of_forall a.symm
  nice i j := ⟨r,(a.reg.entry i j).hol y (subset_kThick hy)⟩

theorem Hull.sym_bar (a : Hull r W h) (hy : y ∈ kTube) : SymAt (waveBar h) y where
  symm := Eventually.of_forall fun v => (a.symm v).map _
  nice i j := ⟨r,((a.reg.linear jacket).entry i j).hol y (subset_kThick hy)⟩

theorem Hull.swell_zero (a : Hull r W h) (n : z y = 0) : swell h y = 0 :=
  (a.cargo.two y (boundary_mem n)).eq_zero n (by decide)

theorem swell_nz (n : z y ≠ 0) :
    swell h y = (z y ^ 4)⁻¹ • (-real (curl h y)) :=
  FG.stripM_of_ne n

variable {r' : ℝ} {W' : Weave} {j : Disk K KC}
theorem swell_move (a : Hull r W h) (b : Hull r' W' j) (hq : Qᵀ * Q = 1) (hy : y ∈ kTube)
    {c : KC} (e : ∀ v ∈ deck, j v =
      c • ((rim Q)ᵀ * h (transform t Q v) * rim Q)) :
    swell j y = c.normSq • ((border Q)ᵀ * swell h (transform t Q y) * border Q) := by
  by_cases n : z y = 0
  · rw [b.swell_zero n,a.swell_zero ((Hyp.z_transform hq t y).trans n),
        mul_zero,zero_mul,smul_zero]
  have hv := moves_tube hq t hy
  have f : niceV (transform t Q) y := fun i => (transform_hol t Q y).apply i
  have m : niceM (spun t Q h) y := nice_pull f (nice_const _) (a.sym hv).nice
  have k : niceM (waveBar (spun t Q h)) y := by
    rw [spun_bar]
    exact nice_pull f (nice_const _) (a.sym_bar hv).nice
  have d : j =ᶠ[hood y] c • spun t Q h := by
    filter_upwards [deck_mem (subset_kThick hy)] with v h
    rw [e _ h, Pi.smul_apply, spun_eq]
  have z₁ : z (transform t Q y) ≠ 0 := by rwa [Hyp.z_transform hq]
  rw [swell_nz n,swell_nz z₁,Hyp.z_transform hq,curl_smul m k d,
      spun_curl hq n (a.sym hv) (a.sym_bar hv),map_smul,spun_real,
      Matrix.mul_smul,Matrix.smul_mul, mul_neg, neg_mul, ← smul_neg, smul_comm]

theorem swell_shift (a : Hull r W h) (b : Hull r' W' j) (hy : y ∈ kTube)
    {c : KC} (e : ∀ v ∈ deck, j v = c • h (v + slide t)) :
    swell j y = c.normSq • swell h (y + slide t) := by
  have m := swell_move a b (Q:=1) (t:=t) (c:=c) (by simp) hy
  simp only [rim,transform_one,Collar.border_one,cc_one,Matrix.transpose_one,
    one_mul,mul_one] at m
  exact m e

theorem swell_scale (a : Hull r W h) (b : Hull r' W' j) (hy : y ∈ kTube)
    {c : KC} (e : ∀ v ∈ deck, j v = c • h v) :
    swell j y = c.normSq • swell h y := by
  have m := swell_shift a b hy (t:=0) (c:=c)
  simp only [slide_zero, add_zero] at m
  exact m e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist
