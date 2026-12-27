module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Radial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.Stripe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Fees
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open SharedCat Probe

variable {p : Nat.Primes} {P : Probe.{0}}
local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "♭" => CategoryTheory.Functor.map Q
local notation "𝒬" => CategoryTheory.Functor.obj Q

open Adic

lemma reflect_eq {X Y : P.RAb} (t : TF p Y) {u v : X ⟶ Y} (h : ♭ u = ♭ v) :
    u = v := by
  have : Mono (Frac.ι (some p) Y) := Frac.mono_ι fun _ => t.mono
  rw [← cancel_mono (Frac.ι (some p) _), ← Frac.ι_map, ← Frac.ι_map, h]

variable {I : Type} [Finite I] {W L : P.RAb}
  {u : I → (W ⟶ L)} {A : CochainComplex P.RAb ℤ}
  {f : Frac.obj (some p.val) L ⟶ Frac.obj (some p.val) (A.homology 1)}

lemma Sharp.clear_all (h : Sharp p u A f) (hu : IsIso (biproduct.desc u)) :
    ∃ (m : ℕ) (x : L ⟶ A.homology 1), ♭ x = p.val^m • f := by
  choose n y hy using h.clear
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  let z i := p.val ^ (m - n i) • y i
  let x := inv (biproduct.desc u) ≫ biproduct.desc z
  refine ⟨m, x, ext_cols (isIso_desc_map Q hu) fun i => ?_⟩
  have e : u i ≫ x = z i := by
    rw [← biproduct.ι_desc u i, Category.assoc, IsIso.hom_inv_id_assoc, biproduct.ι_desc]
  rw [← Functor.map_comp, e, Preadditive.comp_nsmul]
  dsimp only [z]
  rw [Functor.map_nsmul, hy, ← mul_smul, ← pow_add, Nat.sub_add_cancel (hm (Set.mem_range_self i))]

open Parity

private lemma moored_eq {X Y : P.RAb} (m : Moored p Y)
    {u v : X ⟶ Y} (e : ♭ u = ♭ v) :
    ∃ k : ℕ, p.val^k • u = p.val^k • v := by
  obtain ⟨k, hk⟩ := m.bound
  refine ⟨k, sub_eq_zero.mp ?_⟩
  rw [← smul_sub]
  exact hk _ (by rw [← Frac.ι_map, Functor.map_sub, e, sub_self, comp_zero])

private lemma one_side {X Y : P.RAb} {g : X ⟶ Y} (m : Moored p X) (n : Moored p Y)
    [Mono (♭ g)] (a : Y ⟶ X) (k : ℕ) (e : ♭ (a ≫ g) = ♭ (p.val^k • 𝟙 _)) :
    PowerIso p g := by
  obtain ⟨v, hv⟩ := moored_eq n e
  let b := p.val^v • a
  have hv' : b ≫ g = p.val^(v+k) • 𝟙 _ := by
    rw [Preadditive.nsmul_comp, hv, pow_add, mul_smul]
  have e' : ♭ (g ≫ b) = ♭ (p.val^(v+k) • 𝟙 _) := by
    rw [← cancel_mono (♭ g), ← Functor.map_comp, ← Functor.map_comp, Category.assoc, hv']
    simp
  obtain ⟨w, hw⟩ := moored_eq m e'
  exact ⟨w+(v+k), p.val^w • b,
    by rw [Preadditive.comp_nsmul, hw, pow_add _ w, mul_smul],
    by rw [Preadditive.nsmul_comp, hv', pow_add _ w, mul_smul]⟩

lemma Sharp.bound (h : Sharp p u A f) (hu : IsIso (biproduct.desc u))
    {N : P.RAb} (g : A.homology 1 ⟶ N)
    (m₀ : Moored p (A.homology 1)) (m₁ : Moored p N)
    {b : L ⟶ N} (hb : PowerIso p b) (n : ℕ)
    (he : IsIso (p.val^n • f))
    (pitch : p.val^n • (f ≫ ♭ g) = ♭ b) :
    PowerIso p g := by
  have : IsIso (♭ g) := by
    rw [← isIso_comp_left_iff (p.val^n • f), Preadditive.nsmul_comp, pitch]
    exact hb.rational
  obtain ⟨m, x, hx⟩ := h.clear_all hu
  obtain ⟨k, r, _, e⟩ := hb
  apply one_side m₀ m₁ (r ≫ (p.val^n • x)) (m+k)
  rw [Category.assoc, Functor.map_comp, Functor.map_comp, Functor.map_nsmul, hx,
    smul_comm, Preadditive.nsmul_comp, Preadditive.nsmul_comp, pitch,
    Preadditive.comp_nsmul, ← Functor.map_comp, e, ← Functor.map_nsmul, pow_add, mul_smul]

lemma power_cost {M N : PMod p} {a : M ⟶ N} {d : ℤ} (h : Cost a.hom d) :
    PowerIso p a :=
  have := (costSes h).mono
  .mono (costSes h).toExactPair ⟨_, finite_kill h.fin⟩

end BSD.P4.Strict

namespace BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open SharedCat Adic Probe

section
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
  {X Y : A} {p : ℕ}

lemma tf_send (h : TF p X) : TF p (φ.obj X) := by
  have := h.mono
  rw [TF, ← φ.map_id, ← φ.map_nsmul]
  infer_instance

/-- Mono, with quotient embedding in a torsion-free object. -/
def Firmly (p : ℕ) (f : X ⟶ Y) : Prop :=
  Mono f ∧ ∃ (Z : A) (g : Y ⟶ Z), ExactPair f g ∧ TF p Z

lemma Firmly.send [PreservesFiniteColimits φ] {f : X ⟶ Y} (h : Firmly p f)
    {Z : B} (e : φ.obj Y ≅ Z) :
    Firmly p (φ.map f ≫ e.hom) := by
  obtain ⟨h, _, g, ex, t⟩ := h
  refine ⟨by infer_instance, _, e.inv ≫ φ.map g, ?_, tf_send φ t⟩
  exact (ex.map φ).of_iso (.refl _) e (.refl _) (by simp) (by simp)
end

variable {p : Nat.Primes} {P : Probe.{0}}

local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "♭" => CategoryTheory.Functor.map Q
local notation "𝒬" => CategoryTheory.Functor.obj Q

lemma Firmly.factor {X Y U : P.RAb} {f : X ⟶ Y} (h : Firmly p f)
    {u : U ⟶ Y} {x : 𝒬 U ⟶ 𝒬 X} (r : x ≫ ♭ f = ♭ u) :
    ∃ a : U ⟶ X, a ≫ f = u := by
  obtain ⟨h, Z, g, ex, t⟩ := h
  have z : u ≫ g = 0 := by
    apply reflect_eq t
    rw [Functor.map_comp, ← r, Category.assoc, ← Functor.map_comp,
      ex.zero, Functor.map_zero, Functor.map_zero, comp_zero]
  exact ⟨ex.lift _ z, ex.lift_f ..⟩

open P3.Vol in
lemma comp_compare {p : ℕ} {X Y Z : P.RAb}
    {f : Frac.obj (some p) X ⟶ Frac.obj (some p) Y}
    {g : Frac.obj (some p) Y ⟶ Frac.obj (some p) Z}
    (h : Comparable f) (h' : Comparable g) :
    Comparable (f ≫ g) :=
  ⟨h.left, h'.right, by have := h.isIso; have := h'.isIso; infer_instance⟩

variable (I : Type) [Finite I] {J : Type} [Finite J]
  (s : Foredeck p J) (v : J)

abbrev Foredeck.condition := ModuleCat.of ℤ_[p] s.F

/-- Ordinary conditions at the punctures. `w` is the local weight at p,
`away` the off-p weight. -/
structure Pike where
  regular : s.Regular
  torsionFree : Module.IsTorsionFree ℤ_[p] (s.Kh 1)
  N : J → PMod p
  inc (j) : N j ⟶ (s.X.L j).homology 1
  firm (j) : Firmly p (inc j)
  add (j) : N j ⟶ s.condition
  assemble : IsIso (biproduct.desc add)
  add_inc (j) : add j ≫ Clip.sub s.F = inc j ≫ homologyMap (s.X.incl j) 1
  few (j) (h : j ≠ v) : Finite (N j)
  fg : FG (N v)
  away : ℤ
  add_cost : Cost (add v).hom away
  n : ℕ
  w : ℤ
  probe : grid p I ⟶ N v
  probe_cost : Cost probe.hom (w + Nat.card I * (n : ℤ))

variable (φ : PMod p ⥤ P.RAb) [φ.Additive] [PreservesFiniteLimits φ] [PreservesFiniteColimits φ]
  (Y : Plumb J P.RAb)

/-- The socket imposing the given filling. -/
abbrev impose {R F : CochainComplex P.RAb ℤ} (q : Y.P ⟶ R) (r : F ⟶ Y.L v) :
    Socket P.RAb :=
  ⟨_, _, _, (Y.tot.compress q).loc, r ≫ Y.incl v ≫ q⟩

open Parity

/-- Calibration dataset. K is a complex displaying the
synthetic global sections, quasi-isomorphic to the fiber. -/
structure Dividers extends Pike I s v where
  scale : Scale φ
  seam : Seam φ s.X Y
  R : CochainComplex P.RAb ℤ
  q : Y.P ⟶ R
  qi : QuasiIso q
  F : CochainComplex P.RAb ℤ
  r : F ⟶ Y.L v
  K : CochainComplex P.RAb ℤ
  link : K ⟶ (impose v Y q r).K
  link_qi : QuasiIso link
  low (i) : i ≤ 0 → IsZero (K.homology i)
  tf : TF p (K.homology 1)
  promote : Steel p (K.homology ·) → Grade p (K.homology ·)
  braced : ∀ i, Braced p (F.homology i)
  W : P.RAb
  L : P.RAb
  u : I → (W ⟶ L)
  iso : IsIso (biproduct.desc u)
  unit : W ≅ φ.obj (sprig p)
  f : 𝒬 L ⟶ 𝒬 (F.homology 1)
  sharp : Sharp p u F f
  pitch (i) :
    p.val ^ n • (♭ (u i) ≫ f ≫ ♭ (homologyMap r 1)) =
      ♭ (unit.hom ≫ φ.map (grid.col p i ≫ probe ≫ inc v) ≫ (seam.cmp (.L v) 1 le_rfl).hom)

namespace Dividers

attribute [local instance] qi link_qi

variable {I s v φ Y} (x : Dividers I s v φ Y)

abbrev S := impose v Y x.q x.r
abbrev satN := x.seam.satN (Clip.sub s.F) x.q
abbrev Sat := x.S.sat x.satN

def frame : x.L ≅ φ.obj (grid p I) :=
  grid.assemble φ x.unit x.u x.iso

/-- Saturated condition at one puncture. -/
def puncture (j : J) : φ.obj (x.N j) ⟶ (Y.L j).homology 1 :=
  φ.map (x.inc j) ≫ (x.seam.cmp (.L j) 1 le_rfl).hom

lemma saturated (j : J) : Firmly p (x.puncture j) :=
  (x.firm j).send ..

instance (j : J) : Mono (x.puncture j) :=
  (x.saturated j).1

lemma assembled : IsIso (biproduct.desc (fun j => φ.map (x.add j))) :=
  isIso_desc_map φ x.assemble

lemma toSatN (j : J) :
    φ.map (x.add j) ≫ x.satN =
      x.puncture j ≫ homologyMap (Y.incl j) 1 ≫ homologyMap x.q 1 := by
  rw [satN, Seam.satN, puncture, ← Functor.map_comp_assoc, x.add_inc, φ.map_comp_assoc, Category.assoc (φ.map _)]
  exact congrArg (φ.map (x.inc j) ≫ ·) (x.seam.move_assoc (.lp j 1) le_rfl le_rfl _)

lemma far (j : J) (h : j ≠ v) : IsZero (𝒬 (φ.obj (x.N j))) :=
  amp_qzero φ (x.few j h)

@[reassoc]
lemma frame_u (i : I) : x.u i ≫ x.frame.hom = x.unit.hom ≫ φ.map (grid.col p i) :=
  grid.col_assemble ..

lemma hit :
    p.val ^ x.n • (x.f ≫ ♭ (homologyMap x.r 1)) =
      ♭ (x.frame.hom ≫ φ.map x.probe ≫ x.puncture v) := by
  refine ext_cols (isIso_desc_map Q x.iso) (fun i => ?_)
  rw [Preadditive.comp_nsmul, x.pitch, ← Functor.map_comp, frame_u_assoc, puncture,
    φ.map_comp, φ.map_comp]
  simp only [Category.assoc]

private lemma highNote : IsIso (p.val ^ x.n • x.f) := by
  have := x.sharp.iso
  have : IsIso (p.val ^ x.n • 𝟙 (𝒬 x.L)) := by
    rw [← Frac.block_some (n := 0)]
    exact (Frac.isLocal_obj _ _).isIso_block ..
  rw [← Category.id_comp x.f, ← Preadditive.nsmul_comp]
  infer_instance

lemma factor :
    ∃ a, a ≫ x.puncture v = homologyMap x.r 1 := by
  have := x.highNote
  apply (x.saturated v).factor (x := inv (p.val ^ x.n • x.f) ≫ ♭ (x.frame.hom ≫ φ.map x.probe))
  rw [Category.assoc, IsIso.inv_comp_eq, Preadditive.nsmul_comp, x.hit, ← Functor.map_comp,
    Category.assoc]

/-- The p-portion of the restriction into the saturated conditions. -/
def gp : x.F.homology 1 ⟶ φ.obj (x.N v) :=
  x.factor.choose

@[reassoc]
lemma gp_fac : x.gp ≫ x.puncture v = homologyMap x.r 1 :=
  x.factor.choose_spec

lemma cast_gp :
    p.val ^ x.n • (x.f ≫ ♭ x.gp) = ♭ (x.frame.hom ≫ φ.map x.probe) := by
  rw [← cancel_mono (♭ (x.puncture v)), Preadditive.nsmul_comp, Category.assoc,
    ← Functor.map_comp, gp_fac, x.hit, ← Functor.map_comp, Category.assoc]

def g : x.S.F.homology 1 ⟶ φ.obj s.condition :=
  x.gp ≫ φ.map (x.add v)

lemma g_fac : x.g ≫ x.satN = homologyMap x.S.f 1 := by
  dsimp only [S, impose]
  rw [g, Category.assoc, x.toSatN, gp_fac_assoc, homologyMap_comp, homologyMap_comp]

open P3.Vol

local notation:max "H" X:max => (fun i => homology X i)

/-- Integral zigzag, Sat triangle to amplified ordinary triangle. -/
def stitch : x.seam.Change (Clip.sub s.F) x.q :=
  (x.seam.change_nonempty _ _).some

/-- Its comparison on cohomology. -/
def kIso (i) : φ.obj (s.Kh i) ≅ H x.Sat.K i :=
  x.stitch.eqK i

lemma kIso_projection :
    (x.kIso 1).hom ≫ homologyMap x.Sat.kd 1 =
      φ.map (homologyMap s.strict.kd 1) ≫ (x.seam.cmp .D 1 le_rfl).hom :=
  x.stitch.kd _ _ (x.seam.via ..)

lemma mono_kd : Mono (homologyMap x.Sat.kd 1) := by
  have : Mono (homologyMap s.strict.kd 1) :=
    (ModuleCat.mono_iff_injective _).mpr s.kd_inj
  rw [← Iso.inv_hom_id_assoc (x.kIso 1) (homologyMap x.Sat.kd 1), x.kIso_projection]
  infer_instance

lemma outside (i : ℤ) (hi : i < 1 ∨ 3 < i) : IsZero (H x.Sat.K i) :=
  let z : IsZero (s.Kh i) := ModuleCat.isZero_iff_subsingleton.mpr (x.regular.strict.outside i hi)
  (φ.map_isZero z).of_epi (x.kIso i).hom

def cIso (i) : φ.obj (s.X.Ch i) ≅ H x.S.C i :=
  x.seam.cmp .C i trivial ≪≫ asIso (homologyMap (Y.tot.compressC x.q) i)

private lemma cast_diag :
    ♭ (φ.map (p.val^x.n • 𝟙 (grid p I))) ≫ ♭ x.frame.inv ≫ (x.f ≫ ♭ x.gp) = ♭ (φ.map x.probe) := by
  rw [φ.map_nsmul, φ.map_id, Functor.map_nsmul, (Q).map_id,
    Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul, x.cast_gp,
    ← Functor.map_comp, Iso.inv_hom_id_assoc]

include x in
lemma fg_cond : FG s.condition :=
  have := x.regular.fgP 1
  inferInstanceAs (Module.Finite _ s.F)

variable [P.Saturated]

lemma bound_gp : PowerIso p x.gp :=
  x.sharp.bound x.iso x.gp (x.braced 1).moored (x.scale.brace x.fg).moored
    ((PowerIso.iso x.frame.hom).comp ((power_cost x.probe_cost).map φ)) x.n x.highNote x.cast_gp

lemma span : x.S.Span p x.satN x.g where
  fac := x.g_fac
  lowP i hi := by
    have z : IsZero (s.X.Ph i) := ModuleCat.isZero_iff_subsingleton.mpr (by
      rcases lt_or_ge i 0 with h | h
      · exact x.regular.negP i h
      · obtain rfl : i = 0 := by omega
        exact x.regular.zeroP)
    exact (φ.map_isZero z).of_epi ((x.seam.cmp .P i hi.le).hom ≫ homologyMap x.q i)
  lowK i hi := (x.low i (by omega)).of_epi (homologyMap x.link i)
  power := x.bound_gp.comp ((power_cost x.add_cost).map φ)
  high i hi := x.sharp.high i (by omega)

/-- Clearing the global link. -/
abbrev cross : H x.K 1 ⟶ H x.Sat.K 1 :=
  homologyMap x.link 1 ≫ x.span.kn

lemma bound_cross : PowerIso p x.cross :=
  (PowerIso.iso _).comp x.span.kn_power

instance : IsIso (♭ x.cross) := x.bound_cross.rational

lemma cross_kd :
    x.cross ≫ homologyMap x.Sat.kd 1 = homologyMap (x.link ≫ x.S.kd) 1 := by
  rw [cross, Category.assoc, x.span.kn_kd, ← homologyMap_comp]

lemma detection (i : ℤ) :
    IsZero (𝒬 (H x.K i)) ↔ Finite (s.Kh i) := by
  have a : IsZero (𝒬 (H x.K i)) ↔ IsZero (𝒬 (H x.S.K i)) :=
    ⟨fun z => z.of_epi (♭ (homologyMap x.link i)), fun z => z.of_mono (♭ (homologyMap x.link i))⟩
  rw [a, x.span.zero_iff]
  exact ⟨fun z => x.scale.reflect (x.regular.strict.fg i) (z.of_iso ((Q).mapIso (x.kIso i))),
    fun h => (amp_qzero φ h).of_iso ((Q).mapIso (x.kIso i).symm)⟩

/-! ### Summability -/

open Filter

omit x [P.Saturated] in
private lemma eventually_out : ∀ᶠ i : ℤ in cofinite, i < 1 ∨ 3 < i :=
  mem_cofinite.mpr ((Set.finite_Icc 1 3).subset (fun _ h => by simp at h; exact h))

omit [P.Saturated] in
lemma bounded : ∀ᶠ i in cofinite, IsZero (H x.S.C i) :=
  eventually_out.mono fun i hi =>
    have z : IsZero (s.X.Ch i) := ModuleCat.isZero_iff_subsingleton.mpr (x.regular.stripe.outside i hi)
    (φ.map_isZero z).of_epi (x.cIso i).hom

lemma compact : Grade p (H x.S.C) :=
  Grade.bounded (fun i => (x.scale.brace (x.regular.stripe.fg i)).iso (x.cIso i)) x.bounded

lemma gradeSat : Grade p (H x.Sat.K) :=
  Grade.bounded (fun i => (x.scale.brace (x.regular.strict.fg i)).iso (x.kIso i))
    (eventually_out.mono x.outside)

lemma gradeK : Grade p (H x.K) :=
  x.promote ((steel_iff (fun i => PowerIso.iso (homologyMap x.link i))).mpr
    (x.span.steel x.gradeSat))

lemma gradeSK : Grade p (H x.S.K) :=
  x.gradeK.iso (fun i => asIso (homologyMap x.link i))

lemma gradeF : Grade p (H x.F) :=
  x.S.filling x.bounded x.gradeSK x.braced

/-! ### Pricing -/

include x in
lemma adm_grid : Adm p (φ.obj (grid p I)) :=
  x.scale.adm fg_grid

lemma adm_L : Adm p x.L :=
  x.adm_grid.iso x.frame.symm

lemma add_cost_syn :
    Comparable (♭ (φ.map (x.add v))) ∧
    index (♭ (φ.map (x.add v))) = x.away * Real.log p :=
  x.scale.cost x.fg x.fg_cond x.add_cost

private lemma cmp_gp : Comparable (♭ x.gp) :=
  ⟨x.gradeF.sums.member 1, x.scale.adm x.fg, x.bound_gp.rational⟩

private lemma cmp_f : Comparable x.f :=
  ⟨x.adm_L, x.gradeF.sums.member 1, x.sharp.iso⟩

lemma index_gp :
    index (x.f ≫ ♭ x.gp) = x.w * Real.log p := by
  have c := comp_compare x.cmp_f x.cmp_gp
  have c' : Comparable (♭ x.frame.inv) := ⟨x.adm_grid, x.adm_L, inferInstance⟩
  obtain ⟨d, w⟩ := x.scale.cost fg_grid fg_grid (grid.diag p I x.n)
  have e := (x.scale.cost fg_grid x.fg x.probe_cost).2
  rw [← x.cast_diag, index_comp d (comp_compare c' c), index_comp c' c,
    w, x.adm_grid.index_iso, zero_add, Int.cast_add, add_mul, add_comm ((x.w : ℝ) * _),
    add_right_inj] at e
  exact e

lemma charge :
    Based (H x.F) x.f ∧
    Socket.Toll p x.S.left.K x.span.right.K
      (nu (H x.F) x.f - (x.w + (x.away : ℝ)) * Real.log p) := by
  have e : index (x.f ≫ ♭ x.g) = (x.w + (x.away : ℝ)) * Real.log p := by
    rw [g, Functor.map_comp, ← Category.assoc,
      index_comp (comp_compare x.cmp_f x.cmp_gp) x.add_cost_syn.1,
      x.index_gp, x.add_cost_syn.2, add_mul]
  rw [← e]
  exact x.span.charge x.compact.sums x.gradeSK.sums x.gradeSat.sums x.gradeF.sums
    (x.scale.adm x.fg_cond) x.adm_L x.sharp.iso

/-- Compatibility of a pair of columns (integral class on the ordinary
side, rational point on the other). -/
def Holds (z : s.Kh 1) (k : 𝒬 x.W ⟶ 𝒬 (H x.K 1)) : Prop :=
  k ≫ ♭ x.cross = ♭ x.unit.hom ≫ ♭ (φ.map (bit z)) ≫ ♭ (x.kIso 1).hom

lemma holds {z : s.Kh 1} {k : 𝒬 x.W ⟶ 𝒬 (H x.K 1)}
    (e : k ≫ ♭ (homologyMap (x.link ≫ x.S.kd) 1) =
      ♭ (x.unit.hom ≫ φ.map (bit (s.kd 1 z)) ≫ (x.seam.cmp .D 1 le_rfl).hom)) :
    x.Holds z k := by
  have := x.mono_kd
  rw [Holds, ← cancel_mono (♭ (homologyMap x.Sat.kd 1)), Category.assoc,
    ← Functor.map_comp, x.cross_kd, e, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, x.kIso_projection,
    ← φ.map_comp_assoc, bit_comp]

lemma relations {T : Type} [Fintype T]
    {z : T → s.Kh 1} {k : T → (𝒬 x.W ⟶ 𝒬 (H x.K 1))}
    (h : ∀ i, x.Holds (z i) (k i))
    (α : ℤ_[p] →+* End x.W) (a : T → ℤ_[p]) :
    (∑ i, ♭ (α (a i)) ≫ k i) = 0 ↔ ∑ i, a i • z i = 0 := by
  have := x.torsionFree
  rw [← x.scale.relation x.unit z α a, ← cancel_mono (♭ x.cross),
    ← cancel_mono (♭ (x.kIso 1).hom)]
  unfold Holds at h
  simp only [zero_comp, Preadditive.sum_comp, Category.assoc, h]

/-- Compatibility on all columns of a grid. -/
def Aligned (z : I → s.Kh 1) (k : 𝒬 x.L ⟶ 𝒬 (H x.K 1)) : Prop :=
  ∀ i, x.Holds (z i) (♭ (x.u i) ≫ k)

namespace Aligned
variable {x}

lemma eq {z : I → s.Kh 1} {k : 𝒬 x.L ⟶ 𝒬 (H x.K 1)} (h : x.Aligned z k) :
    k ≫ ♭ x.cross =
      ♭ x.frame.hom ≫ ♭ (φ.map (ModuleCat.ofHom (nailgun p z))) ≫ ♭ (x.kIso 1).hom := by
  refine ext_cols (isIso_desc_map Q x.iso) (fun i => ?_)
  rw [← Category.assoc, h i]
  symm
  rw [← Functor.map_comp_assoc, x.frame_u, Functor.map_comp,
    Category.assoc, ← Functor.map_comp_assoc _ (φ.map (grid.col p i)), ← φ.map_comp, grid.col_bit]

lemma necessary {z : I → s.Kh 1} {k : 𝒬 x.L ⟶ 𝒬 (H x.K 1)}
    (h : x.Aligned z k) (hk : Solo p x.K k) :
    Finite (s.Kh 2) ∧ Function.Injective (nailgun p z) := by
  refine ⟨(x.detection 2).mp (hk.2 _ (by decide)), ?_⟩
  have := hk.1
  have : IsIso (♭ (φ.map (ModuleCat.ofHom (nailgun p z)))) := by
    rw [← isIso_comp_right_iff _ (♭ (x.kIso 1).hom), ← isIso_comp_left_iff (♭ x.frame.hom),
      ← h.eq]
    infer_instance
  exact x.scale.injective (ModuleCat.ofHom _) (by infer_instance)

lemma saturated {z : I → s.Kh 1} {k : 𝒬 x.L ⟶ 𝒬 (H x.K 1)}
    (h : x.Aligned z k) {β} (st : s.Stamp z β) :
    Based (H x.Sat.K) (k ≫ ♭ x.cross) ∧
    nu (H x.Sat.K) (k ≫ ♭ x.cross) = - (β : ℝ) * Real.log p := by
  obtain ⟨c, w⟩ := x.scale.cost (f := ModuleCat.ofHom (nailgun p z))
    fg_grid (x.regular.strict.fg 1) st.cost
  have := c.isIso
  have b : Based (H x.Sat.K) (k ≫ ♭ x.cross) := by
    apply x.gradeSat.sums.based (by rw [h.eq]; infer_instance)
    intro i hi
    refine (amp_qzero φ ?_).of_iso ((Q).mapIso (x.kIso i).symm)
    obtain rfl | rfl | bounds : i = 2 ∨ i = 3 ∨ (i < 1 ∨ 3 < i) := by omega
    · exact st.two
    · exact st.three
    · have := x.regular.strict.outside i bounds
      infer_instance
  refine ⟨b, ?_⟩
  have l : Comparable (♭ x.frame.hom) := ⟨x.adm_L, c.left, inferInstance⟩
  have r : Comparable (♭ (x.kIso 1).hom) :=
    ⟨c.right, x.gradeSat.sums.member 1, inferInstance⟩
  rw [nu123 x.outside x.adm_L b, h.eq, index_comp l (comp_compare c r), index_comp c r,
    l.left.index_iso, r.left.index_iso, w]
  rw [← Probe.RAb.entropy_iso (x.kIso 2), ← Probe.RAb.entropy_iso (x.kIso 3),
    x.scale.measure st.two, x.scale.measure st.three]
  simp only [Int.cast_sub, Int.cast_natCast]
  ring

lemma global {z : I → s.Kh 1} {k : 𝒬 x.L ⟶ 𝒬 (H x.K 1)}
    (h : x.Aligned z k) {β} (st : s.Stamp z β) :
    Based (H x.K) k ∧
    nu (H x.K) k = - (β : ℝ) * Real.log p +
      (nu (H x.F) x.f - (x.w + (x.away : ℝ)) * Real.log p) := by
  let k' := k ≫ ♭ (homologyMap x.link 1)
  have e : k ≫ ♭ x.cross = k' ≫ ♭ x.span.kn := by
    rw [cross, Functor.map_comp, ← Category.assoc]
  obtain ⟨b, c⟩ := h.saturated st
  rw [e] at b c
  have := x.S.left_iso 1 le_rfl
  obtain ⟨b', c'⟩ := x.charge.2.based x.adm_L _ x.span.left_kn k' b
  rw [c, sub_eq_iff_eq_add'] at c'
  let g i := (asIso (homologyMap x.link i)).symm
  have a : k' ≫ ♭ (g 1).hom = k := by
    simp [k', g]
  exact ⟨b'.of_iso g a, (nu_iso x.adm_L b' g a).symm.trans c'⟩

end Aligned

/-! ### Integral change -/

lemma mono_g : Mono x.g :=
  x.span.mono (x.tf.of_mono (inv (homologyMap x.link 1))).mono

attribute [local instance] mono_g

lemma mono_cross : Mono x.cross := by unfold cross; infer_instance

lemma mono_gp : Mono x.gp :=
  mono_of_mono_fac (show x.gp ≫ _ = x.g from rfl)

lemma fees : Socket.Fees x.span :=
  x.span.fees x.compact x.bounded x.gradeSK x.gradeSat x.gradeF x.charge.2

lemma finite_cross : LCFinite (cokernel x.cross) :=
  let h : Comparable (♭ x.cross) :=
    ⟨x.gradeK.sums.member 1, x.gradeSat.sums.member 1, inferInstance⟩
  h.lengths.2.1

lemma finite_gp : LCFinite (cokernel x.gp) :=
  x.cmp_gp.lengths.2.1

lemma cok_g :
    (cokernel x.g).entropy.toReal = (cokernel x.gp).entropy.toReal + x.away * Real.log p := by
  have := x.mono_gp
  have c : Comparable (♭ x.g) := ⟨x.cmp_gp.left, x.scale.adm x.fg_cond, x.span.power.rational⟩
  rw [← index_ses (IsSES.cokernel _) c, ← index_ses (IsSES.cokernel _) x.cmp_gp,
    g, Functor.map_comp, index_comp x.cmp_gp x.add_cost_syn.1, x.add_cost_syn.2]

lemma lowKummer :
    nu (H x.F) x.f =
      x.w * Real.log p - (cokernel x.gp).entropy.toReal - drain (H x.F) := by
  have := x.mono_gp
  rw [← x.index_gp, index_comp x.cmp_f x.cmp_gp, index_ses (IsSES.cokernel _) x.cmp_gp,
    add_sub_cancel_right]
  exact x.fees.peel x.adm_L x.charge.1

end Dividers
end BSD.P4.Strict

end OAI.NumberTheory.BirchSwinnertonDyer
