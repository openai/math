module
public import OAI.NumberTheory.BSD.AG.QC.Defs
public import OAI.NumberTheory.BSD.AG.QC.Sub
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Locally free sheaves and unit object

Locally free refers to local families of sections giving bases everywhere
on some neighborhood. We prove quasi-coherence and supply some frames
API, including regularity of coordinates in a local frame.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG.Sh

open Filter Topology

namespace IsFrame

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
variable {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
variable [Module R V] [Module S W]
variable {ι κ : Type*} {s : ι → V}

theorem basis (b : Module.Basis ι R V) : IsFrame R b := ⟨b, fun _ => rfl⟩

theorem reindex (h : IsFrame R s) (e : κ ≃ ι) : IsFrame R (fun i => s (e i)) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.reindex e.symm, by simpa using fun i => hb (e i)⟩

theorem bc_iff (h : IsFrame R s) (u : V →ₛₗ[σ] W) :
    BC u ↔ IsFrame S (fun i => u (s i)) := by
  obtain ⟨b, hb⟩ := h
  have e : (b : ι → V) = s := funext hb
  subst s

  constructor
  · intro hu
    let := σ.toAlgebra
    let := Module.compHom W (algebraMap R S)
    have : IsScalarTower R S W := ⟨fun r s x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    have h := BC.isBaseChange (f := u) hu
    exact ⟨h.basis b, h.basis_apply b⟩
  · rintro ⟨c, hc⟩ Q _ _ g
    beta_reduce at hc
    let l := c.constr S (fun i => g (b i))
    have hl : l.comp u = g := b.ext fun i => by
      rw [LinearMap.comp_apply, ← hc]
      exact c.constr_basis _ _ _
    refine ⟨l, LinearMap.congr_fun hl, fun k hk => c.ext ?_⟩
    intro i
    rw [hc, hk]
    exact (LinearMap.congr_fun hl _).symm

end IsFrame

variable {X Y : Space} {M : Sh X} {N : Sh Y} {f : Hom Y X}
variable {ι : Type}

def Frame {ι : Type*} (s : ι → M.Γ) : Prop :=
  ∀ x, IsFrame (Germ x) (fun i => (s i).val x)

namespace Frame

variable {s : ι → M.Γ}

theorem isChart (h : Frame s) : IsChart (Finsupp.linearCombination (O X) s) := by
  intro x
  obtain ⟨b, hb⟩ := h x

  have e : (M.eval x).comp (Finsupp.linearCombination (O X) s) =
      Finsupp.linearCombination (O X) b := by
    ext i
    simp [hb]
  rw [e]
  exact IsBaseChange.of_basis _ _

theorem isPull_iff (h : Frame s) (φ : Map f M N) :
    φ.IsPull ↔ Frame (fun i => φ.Γ (s i)) :=
  forall_congr' fun y => (h _).bc_iff (φ.semi y)

theorem locallyFree (h : Frame s) : M.LocallyFree ι :=
  fun _ => ⟨fun i => (s i).val, Eventually.of_forall
    fun x => ⟨fun i => (s i).property x, h x⟩⟩

theorem charted (h : Frame s) : M.Charted :=
  ⟨_, _, _, _, h.isChart⟩

end Frame

namespace LocallyFree

theorem reindex (h : M.LocallyFree ι) {κ : Type} (e : κ ≃ ι) :
    M.LocallyFree κ := by
  intro x
  obtain ⟨s, hs⟩ := h x
  exact ⟨fun i => s (e i), hs.mono fun _ hy => ⟨fun i => hy.1 _, hy.2.reindex e⟩⟩

theorem pull (h : M.LocallyFree ι) {φ : Map f M N} (hφ : φ.IsPull) :
    N.LocallyFree ι := by
  intro y
  obtain ⟨s, hs⟩ := h (f.point y)
  exact ⟨fun i => φ.act (s i), ((f.continuous_point.tendsto y).eventually hs).mono
    fun z hz => ⟨fun i => φ.reg (hz.1 i), (hz.2.bc_iff _).mp (hφ z)⟩⟩

theorem locally_frame (h : M.LocallyFree ι) (x) :
    ∃ U : Open X, x ∈ U ∧
      ∀ {Y : Space} (f : Hom Y X), (∀ y, f.point y ∈ U) →
        ∀ {N} (φ : Map f M N), φ.IsPull → ∃ s : ι → N.Γ, Frame s := by
  obtain ⟨s, hs⟩ := h x
  obtain ⟨U, hU, op, hx⟩ := mem_nhds_iff.mp hs
  refine ⟨⟨U, op⟩, hx, ?_⟩
  intro Y f hf N φ hφ
  exact ⟨fun i => ⟨φ.act (s i), fun y => φ.reg ((hU (hf y)).1 i)⟩,
    fun y => ((hU (hf y)).2.bc_iff _).mp (hφ y)⟩

theorem qc (h : M.LocallyFree ι) : M.QC := by
  intro x
  obtain ⟨U, hx, hU⟩ := h.locally_frame x
  refine ⟨U, hx, ?_⟩
  intro Y f hf N φ hφ
  obtain ⟨s, hs⟩ := hU f hf φ hφ
  exact hs.charted

end LocallyFree

/-! ### The unit sheaf -/

abbrev unit (X : Space) : Sh X where
  stalk := Germ
  RegAt x s := ∃ a, AG.RegAt x a ∧ ∀ᶠ y in 𝓝 x, Germ.mouth y a = s y
  congr := by
    rintro x s t ⟨a, ha, e⟩ h
    exact ⟨a, ha, (e.and h).mono fun _ hy => hy.1.trans hy.2⟩
  spread := by
    rintro x s ⟨a, ha, e⟩
    exact (ha.eventually.and (eventually_eventually_nhds.mpr e)).mono
      fun _ h => ⟨a, h.1, h.2⟩
  zero := ⟨0, .zero, Eventually.of_forall fun _ => Germ.mouth_zero⟩
  add := by
    rintro x s t ⟨a, ha, e⟩ ⟨b, hb, f⟩
    refine ⟨_, ha.add hb, ?_⟩
    filter_upwards [ha.eventually, hb.eventually, e, f] with y ha hb e f
    rw [Germ.mouth_add ha hb, e, f]
    rfl
  smul := by
    rintro x s a ⟨b, hb, e⟩ ha
    refine ⟨_, ha.mul hb, ?_⟩
    filter_upwards [ha.eventually, hb.eventually, e] with y ha hb e
    rw [Germ.mouth_mul ha hb, e]
    rfl

  repr := by
    intro x r
    obtain ⟨a, ha, rfl⟩ := Germ.mouth_surj r
    exact ⟨fun y => Germ.mouth y a, ⟨a, ha, Eventually.of_forall fun _ => rfl⟩, rfl⟩
  determines := by
    rintro x s t ⟨a, ha, e⟩ ⟨b, hb, f⟩ h
    have p := (Germ.mouth_eq ha hb).mp
      (e.self_of_nhds.trans (h.trans f.self_of_nhds.symm))
    filter_upwards [e, f, eventually_eventually_nhds.mpr p] with y e f hp
    rw [← e, ← f]
    exact Germ.mouth_congr hp

namespace unit

def ofVal (a : Val X) : (unit X).Raw := fun x => Germ.mouth x a

def toVal (s : (unit X).Raw) : Val X :=
  .ofFun fun {R} x => Germ.eval _ (s ⟨R,x⟩)

theorem toVal_ofVal {x} {a : Val X} (ha : AG.RegAt x a) :
    toVal (ofVal a) x.x = a x.x := Germ.eval_mouth ha

theorem reg_ofVal {x} {a : Val X} (ha : AG.RegAt x a) :
    (unit X).RegAt x (ofVal a) :=
  ⟨a, ha, Eventually.of_forall fun _ => rfl⟩

theorem toVal_spec {x} {s : (unit X).Raw} (hs : (unit X).RegAt x s) :
    AG.RegAt x (toVal s) ∧ ofVal (toVal s) x = s x := by
  obtain ⟨a, ha, e⟩ := hs
  have h : ∀ᶠ y in 𝓝 x, a y.x = toVal s y.x := by
    filter_upwards [e, ha.eventually] with y ey hy
    exact (Germ.eval_mouth hy).symm.trans (congrArg (Germ.eval y) ey)
  exact ⟨ha.congr h, (Germ.mouth_congr h).symm.trans e.self_of_nhds⟩

/-- Global sections of the unit sheaf. -/
def sections (X : Space) : O X ≃ₗ[O X] (unit X).Γ where
  toFun a := ⟨ofVal a.val, fun x => reg_ofVal (a.reg.regAt x)⟩
  invFun s := ⟨toVal s.val, reg_iff_regAt.mpr fun x => (toVal_spec (s.property x)).1⟩
  left_inv a := by
    apply O.ext
    change toVal (ofVal a.val) = a.val
    apply Val.ext
    intro R x
    exact toVal_ofVal (x := ⟨R,x⟩) (a.reg.regAt _)
  right_inv s := Γ.ext fun x => (toVal_spec (s.property x)).2
  map_add' a b := Γ.ext fun x => map_add (algebraMap _ (Germ x)) a b
  map_smul' a b := Γ.ext fun x => map_mul (algebraMap _ (Germ x)) a b

@[simp] theorem sections_val (a : O X) (x) :
    (sections X a).val x = algebraMap _ (Germ x) a := rfl

@[simp] theorem sections_symm_val (s : (unit X).Γ) :
    ((sections X).symm s).val = toVal s.val := rfl

def one (X : Space) : (unit X).Γ :=
  ⟨fun x => (1 : Germ x), fun _ => ⟨1, .one, Eventually.of_forall fun _ => Germ.mouth_one⟩⟩

@[simp] theorem one_val (x : Point X) : (one X).val x = (1 : Germ x) := rfl

@[simp] theorem sections_one : sections X 1 = one X :=
  Γ.ext fun _ => Germ.mouth_one

theorem frame_one : Frame (fun _ : Unit => one X) :=
  fun x => ⟨Module.Basis.singleton Unit (Germ x), by simp⟩

theorem locallyFree : (unit X).LocallyFree Unit :=
  frame_one.locallyFree

theorem isChart : IsChart (sections X).toLinearMap :=
  fun _ => IsBaseChange.linearMap _ _

def map (f : Hom Y X) : Map f (unit X) (unit Y) where
  app y := f.germ y
  map_add _ _ _ := map_add _ _ _
  map_smul _ _ _ := map_mul _ _ _
  reg := by
    rintro y s ⟨a, ha, e⟩
    refine ⟨_, ha.pull, ?_⟩
    filter_upwards [(f.continuous_point.tendsto y).eventually (ha.eventually.and e)]
      with z hz
    rw [← hz.2, f.germ_mouth _ hz.1]

@[simp] theorem map_app (f : Hom Y X) (y) (r) : (map f).app y r = f.germ y r := rfl

theorem map_sections (f : Hom Y X) (a) :
    (map f).Γ (sections X a) = sections Y (f.reg a) :=
  Γ.ext fun y => Map.germ_reg f y a

theorem isPull (f : Hom Y X) : (map f).IsPull := fun y => BC.ring (f.germ y)

end unit

theorem RegAt.smul_unit {r : (unit X).Raw} {s : M.Raw} {x}
    (hs : M.RegAt x s) (hr : (unit X).RegAt x r) :
    M.RegAt x (fun y => (r y : Germ y) • s y) := by
  obtain ⟨a, ha, e⟩ := hr
  exact (hs.smul ha).congr (e.mono fun y => congrArg (fun c : Germ y => c • s y))

def fromUnit (s : M.Γ) : Arrow (unit X) M where
  app x c := (show Germ x from c) • s.val x
  map_add _ _ _ := add_smul _ _ _
  map_smul _ _ _ := by rw [Hom.germ_id]; exact mul_smul _ _ _
  reg hr := (s.property _).smul_unit hr

@[simp] theorem fromUnit_one (s : M.Γ) : (fromUnit s).Γ (unit.one X) = s :=
  Γ.ext fun _ => one_smul _ _

theorem ext_unit {φ ψ : Map f (unit X) N}
    (e : φ.Γ (unit.one X) = ψ.Γ (unit.one X)) : φ = ψ := by
  apply Map.ext
  intro y a
  have e1 : φ.app y 1 = ψ.app y 1 :=
    congrArg (fun s : N.Γ => s.val y) e
  rw [← mul_one a]
  change φ.app y (a • (1 : Germ (f.point y))) = _
  rw [φ.map_smul, e1, ← ψ.map_smul]
  rfl

def unitHom (f : Hom Y X) (N : Sh Y) : Map f (unit X) N ≃ₗ[O Y] N.Γ where
  toFun φ := φ.Γ (unit.one X)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s := (fromUnit s).comp (unit.map f)
  right_inv s := Γ.ext fun y => by
    change f.germ y 1 • s.val y = _
    rw [map_one, one_smul]
  left_inv φ := ext_unit (Γ.ext fun y => by
    change f.germ y 1 • _ = _
    rw [map_one, one_smul])

/-! ### Local coordinates -/

/-- A section locally is a finite linear combination of sections spanning
in the stalk. -/
theorem RegAt.expand {κ : Type*} {s : κ → M.Raw} {x} {t : M.Raw}
    (ht : M.RegAt x t) (hs : ∀ i, M.RegAt x (s i))
    (h : t x ∈ Submodule.span (Germ x) (Set.range fun i => s i x)) :
    ∃ (S : Finset κ) (c : κ → (unit X).Raw), (∀ i, (unit X).RegAt x (c i)) ∧
      ∀ᶠ y in 𝓝 x, ∑ i ∈ S, c i y • s i y = t y := by
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  choose c hc ec using fun i => (unit X).repr (a i)
  have hu := RegAt.sum a.support (fun i _ => (hs i).smul_unit (hc i))
  refine ⟨a.support, c, hc, ?_⟩
  simp_rw [← Finset.sum_apply (g := fun i y => c i y • s i y)]
  apply hu.determines ht
  simpa only [Finset.sum_apply, ec] using! ha

theorem RegAt.linear_of_span {κ : Type*} {s : κ → M.Raw} {x} {t : M.Raw}
    (ht : M.RegAt x t) (hs : ∀ i, M.RegAt x (s i))
    (h : t x ∈ Submodule.span (Germ x) (Set.range fun i => s i x))
    {L : Sh X} (l : ∀ y, M.stalk y →ₗ[Germ y] L.stalk y)
    (hl : ∀ i, L.RegAt x (fun y => l y (s i y))) :
    L.RegAt x (fun y => l y (t y)) := by
  obtain ⟨S, c, hc, e⟩ := ht.expand hs h
  apply (RegAt.sum S (fun i _ => (hl i).smul_unit (hc i))).congr
  filter_upwards [e] with y ey
  rw [Finset.sum_apply, ← ey, map_sum]
  simp only [map_smul]

/-- The coordinates in a family of bases are regular wherever the bases
are. -/
theorem RegAt.coord {κ : Type*} {x} {t : M.Raw} (ht : M.RegAt x t)
    (b : ∀ y, Module.Basis κ (Germ y) (M.stalk y))
    (hb : ∀ i, M.RegAt x (fun y => b y i)) (i : κ) :
    (unit X).RegAt x (fun y => (b y).repr (t y) i) := by

  classical
  refine ht.linear_of_span hb ?_ (L := unit X) (fun y => (b y).coord i) ?_
  · rw [(b x).span_eq]; trivial
  · intro j
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split
    · exact (unit.one X).property _
    · exact (unit X).zero

theorem locallyFree_iff :
    M.LocallyFree ι ↔ ∀ x, ∃ b : ∀ y, Module.Basis ι (Germ y) (M.stalk y),
      ∀ᶠ z in 𝓝 x, ∀ i, M.RegAt z (fun y => b y i) := by
  constructor
  · intro h x
    have hne (y : Point X) : Nonempty (Module.Basis ι (Germ y) (M.stalk y)) := by
      obtain ⟨s, hs⟩ := h y
      obtain ⟨b, -⟩ := hs.self_of_nhds.2
      exact ⟨b⟩
    obtain ⟨s, hs⟩ := h x
    have H (y) : IsFrame (Germ y) (fun i => s i y) →
        ∃ b : Module.Basis ι (Germ y) (M.stalk y), ∀ i, b i = s i y := fun a => a
    choose! b hb using H
    refine ⟨b, ?_⟩
    filter_upwards [hs, eventually_eventually_nhds.mpr hs] with z hz hz'
    exact fun i => (hz.1 i).congr (hz'.mono fun y hy => (hb y hy.2 i).symm)
  · intro h x
    obtain ⟨b, hb⟩ := h x
    exact ⟨_, hb.mono fun _ hy => ⟨hy, IsFrame.basis _⟩⟩

namespace Frame
variable {s : ι → M.Γ}

theorem unique (h : Frame s) (f : Hom Y X) (t : ι → N.Γ) :
    ∃! φ : Map f M N, ∀ i, φ.Γ (s i) = t i := by
  let := Module.compHom N.Γ f.reg
  let l := Finsupp.linearCombination (O X) t
  let v : (ι →₀ O X) →ₛₗ[f.reg] N.Γ := ⟨⟨l, l.map_add⟩, l.map_smul⟩
  have hv (i) : v (Finsupp.single i 1) = t i := by
    change l _ = _
    simp [l]
  obtain ⟨φ, hφ, hU⟩ := h.isChart.rep v
  refine ⟨φ, fun i => ?_, fun ψ hψ => hU ψ ?_⟩
  · simpa [hv] using hφ (Finsupp.single i 1)
  · have e : ψ.Γ.comp (Finsupp.linearCombination (O X) s) = v := by
      ext i
      simp [hv, hψ]
    exact LinearMap.congr_fun e

def map (h : Frame s) (f : Hom Y X) (t : ι → N.Γ) : Map f M N :=
  (h.unique f t).exists.choose

theorem map_Γ (h : Frame s) (f : Hom Y X) (t : ι → N.Γ) (i) :
    (h.map f t).Γ (s i) = t i :=
  (h.unique f t).exists.choose_spec i

theorem map_ext (h : Frame s) {φ ψ : Map f M N}
    (e : ∀ i, φ.Γ (s i) = ψ.Γ (s i)) : φ = ψ :=
  (h.unique f (fun i => ψ.Γ (s i))).unique e (fun _ => rfl)

theorem isPull_map (h : Frame s) (f : Hom Y X) {t : ι → N.Γ} (ht : Frame t) :
    (h.map f t).IsPull := by
  rw [h.isPull_iff]
  simp_rw [h.map_Γ]
  exact ht

end Frame

section

variable (X) (ι) [Finite ι]

@[implicit_reducible] def trivialBundle : Sh X := pi (fun _ : ι => unit X)

namespace trivialBundle

def e (i : ι) : (trivialBundle X ι).Γ :=
  (piIncl (fun _ => unit X) i).Γ (unit.one X)

theorem e_val [DecidableEq ι] (i : ι) (x : Point X) :
    (e X ι i).val x = (Pi.single i 1 : ι → Germ x) := by
  funext j
  change ((piProj _ j).comp (piIncl (fun _ => unit X) i)).app x 1 = _
  by_cases h : j = i
  · subst j
    rw [piProj_comp_piIncl, Pi.single_eq_same]
    rfl
  · rw [piProj_comp_piIncl_ne _ h, Pi.single_eq_of_ne h]
    rfl

theorem frame : Frame (e X ι) := by
  classical
  let := Fintype.ofFinite ι
  intro x
  exact ⟨Pi.basisFun (Germ x) ι, fun i => by beta_reduce; rw [Pi.basisFun_apply, e_val]⟩

def sections : (ι → O X) ≃ₗ[O X] (trivialBundle X ι).Γ :=
  (LinearEquiv.piCongrRight (fun _ => unit.sections X)).trans
    (piΓ (fun _ => unit X)).symm

theorem sections_single [DecidableEq ι] (i : ι) :
    sections X ι (Pi.single i 1) = e X ι i := by
  apply Γ.ext
  intro x
  rw [e_val]
  funext j
  change algebraMap (O X) (Germ x) ((Pi.single i 1 : ι → O X) j) = _
  by_cases h : j = i
  · subst j; simp
  · simp [h]

end trivialBundle
end

theorem Frame.isFrame [Finite ι] {s : ι → M.Γ} (h : Frame s) : IsFrame (O X) s := by
  classical
  let := Fintype.ofFinite ι
  let u := (trivialBundle.frame X ι).map (Hom.id X) s
  have hu : u.Bijective := Map.isPull_id_iff.mp ((trivialBundle.frame X ι).isPull_map _ h)
  let l := (trivialBundle.sections X ι).trans (LinearEquiv.ofBijective u.G hu.Γ)
  refine ⟨(Pi.basisFun (O X) ι).map l, fun i => ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  change u.Γ (trivialBundle.sections X ι _) = _
  rw [trivialBundle.sections_single]
  exact Frame.map_Γ _ _ _ i

end OAI.NumberTheory.BSD.AG.Sh
