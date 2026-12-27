module
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Convex.Contractible

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Topology Function Path.Homotopic.Quotient
namespace BSD.Plate


variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
abbrev PathQ (x y : X) := Path.Homotopic.Quotient x y

/-- A system of fibers with path transport. Paths compose with `.trans`
in travel order. Fundamental group multiplication is right-to-left. -/
structure PathSys (F : X → Type) where
  along {x y} : PathQ x y → F x → F y
  along_refl {x} (u) : along (.refl x) u = u
  along_trans {x y z} (p : PathQ x y) (q : PathQ y z) (u) :
    along (p.trans q) u = along q (along p u)

variable {x y z : X}

namespace PathQ
export Path.Homotopic.Quotient (mk refl)

variable {f : X → Y}

/-- `p.map` for unbundled continuous map. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.Path.Homotopic.Quotient.push (p : PathQ x y) (hf : Continuous f) :
    PathQ (f x) (f y) := p.map ⟨f,hf⟩

theorem push_mk (p : Path x y) (hf : Continuous f) :
    (mk p).push hf = mk (p.map hf) := rfl

@[simp] theorem push_refl (x : X) (hf : Continuous f) :
    (refl x).push hf = refl (f x) := rfl

theorem push_trans (p : PathQ x y) (q : PathQ y z) (hf : Continuous f) :
    (p.trans q).push hf = (p.push hf).trans (q.push hf) := by
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  rw [← mk_trans, push_mk, Path.map_trans]
  rfl

theorem push_cast (p : PathQ x y) (hf : Continuous f)
    {x' y'} (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).push hf = (p.push hf).cast (congrArg f hx) (congrArg f hy) :=
  map_cast p

theorem push_comp (p : PathQ x y) (hf : Continuous f) {g : Y → Z} (hg : Continuous g) :
    p.push (hg.comp hf) = (p.push hf).push hg := by
  induction p using Path.Homotopic.Quotient.ind
  rfl

@[simp] theorem push_id (p : PathQ x y) : p.push continuous_id = p := by
  induction p using Path.Homotopic.Quotient.ind
  rfl

def some [PathConnectedSpace X] (x y : X) : PathQ x y :=
  mk (PathConnectedSpace.somePath x y)

theorem joined (p : PathQ x y) : Joined x y := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => exact ⟨p⟩

end PathQ

namespace PathSys

attribute [simp] along_refl

variable {F G : X → Type}

@[ext] theorem ext {t t' : PathSys F}
    (h : ∀ {x y} (p : PathQ x y) u, t.along p u = t'.along p u) : t = t' := by
  cases t; cases t'
  congr
  exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext (h _)

variable (t : PathSys F)

@[simp] theorem along_symm_along (p : PathQ x y) (u) :
    t.along p.symm (t.along p u) = u := by rw [← along_trans, trans_symm, along_refl]

@[simp] theorem along_along_symm (p : PathQ x y) (u) :
    t.along p (t.along p.symm u) = u := by rw [← along_trans, symm_trans, along_refl]

def equiv (p : PathQ x y) : F x ≃ F y :=
  ⟨t.along p, t.along p.symm, t.along_symm_along p, t.along_along_symm p⟩

@[simp] theorem coe_equiv (p : PathQ x y) : ⇑(t.equiv p) = t.along p := rfl

@[simp] theorem coe_equiv_symm (p : PathQ x y) :
    ⇑(t.equiv p).symm = t.along p.symm := rfl

theorem along_bijective (p : PathQ x y) : Bijective (t.along p) := (t.equiv p).bijective

def monodromy (x : X) : FundamentalGroup X x →* Equiv.Perm (F x) where
  toFun := t.equiv
  map_one' := Equiv.ext (fun _ ↦ t.along_refl _)
  map_mul' p q := Equiv.ext (t.along_trans q p)

theorem monodromy_apply (x : X) (p) (u) : t.monodromy x p u = t.along p u := rfl

def comap {f : Y → X} (hf : Continuous f) : PathSys (fun x ↦ F (f x)) where
  along p := t.along (p.push hf)
  along_refl u := t.along_refl u
  along_trans p q u := by rw [PathQ.push_trans, along_trans]

theorem comap_along {f : Y → X} (hf : Continuous f) {x y : Y} (p : PathQ x y) (u) :
    (t.comap hf).along p u = t.along (p.push hf) u := rfl

theorem comap_comp {f : Y → X} {g : Z → Y} (hf : Continuous f) (hg : Continuous g) :
    t.comap (hf.comp hg) = (t.comap hf).comap hg := by
  ext; rw [comap_along, comap_along, comap_along, PathQ.push_comp _ hg hf]

@[simp] theorem comap_id : t.comap continuous_id = t := by
  ext; rw [comap_along, PathQ.push_id]

def Flat (s : ∀ x, F x) : Prop :=
  ∀ ⦃x y⦄ (p : PathQ x y), t.along p (s x) = s y

def Maps (t' : PathSys G) (φ : ∀ x, F x → G x) : Prop :=
  ∀ ⦃x y⦄ (p : PathQ x y) u, φ y (t.along p u) = t'.along p (φ x u)

def Trivial : Prop :=
  ∀ ⦃x⦄ (p : PathQ x x) u, t.along p u = u

/-- Invariant value at one point. -/
def Fixed {x} (u : F x) : Prop :=
  ∀ p : PathQ x x, t.along p u = u

def const (A : Type) : PathSys (fun _ : X ↦ A) where
  along _ u := u
  along_refl _ := rfl
  along_trans _ _ _ := rfl

@[simp] theorem const_along (A : Type) (p : PathQ x y) (u) : (const A).along p u = u := rfl

def ofEquiv (e : ∀ x, G x ≃ F x) : PathSys G where
  along {x y} p u := (e y).symm (t.along p (e x u))
  along_refl u := by rw [along_refl, Equiv.symm_apply_apply]
  along_trans p q u := by rw [along_trans, Equiv.apply_symm_apply]

theorem ofEquiv_maps (e : ∀ x, G x ≃ F x) : (t.ofEquiv e).Maps t (fun x ↦ e x) :=
  fun _ _ _ _ ↦ Equiv.apply_symm_apply ..

section
variable (a : ∀ {x y}, Path x y → F x → F y)
  (ar : ∀ {x} u, a (Path.refl x) u = u)
  (at' : ∀ {x y z} (p : Path x y) (q : Path y z) u, a (p.trans q) u = a q (a p u))
  (ah : ∀ {x y} (p q : Path x y), p.Homotopic q → ∀ u, a p u = a q u)

/-- Construct from transport on paths. -/
def ofPath : PathSys F where
  along := Quotient.lift a (fun p q h ↦ funext (ah p q h))
  along_refl := ar
  along_trans p q u := by
    induction p using Path.Homotopic.Quotient.ind
    induction q using Path.Homotopic.Quotient.ind
    exact at' _ _ u

theorem ofPath_mk (p : Path x y) (u) : (ofPath @a @ar @at' @ah).along (.mk p) u = a p u := rfl
end

variable {t} {t' : PathSys G}

theorem Flat.comap {s} (h : t.Flat s) {f : Y → X} (hf : Continuous f) :
    (t.comap hf).Flat (fun x ↦ s (f x)) :=
  fun _ _ _ ↦ h _

theorem Maps.comap {φ} (h : t.Maps t' φ) {f : Y → X} (hf : Continuous f) :
    (t.comap hf).Maps (t'.comap hf) (fun x ↦ φ (f x)) :=
  fun _ _ _ _ ↦ h _ _

theorem Trivial.comap (h : t.Trivial) {f : Y → X} (hf : Continuous f) :
    (t.comap hf).Trivial := fun _ _ _ ↦ h _ _

theorem Maps.flat {φ s} (h : t.Maps t' φ) (hs : t.Flat s) : t'.Flat (fun x ↦ φ x (s x)) :=
  fun _ _ p ↦ (h p _).symm.trans (congrArg _ (hs p))

theorem Maps.fixed {φ} (h : t.Maps t' φ) {u : F x} (hu : t.Fixed u) :
    t'.Fixed (φ x u) :=
  fun p ↦ (h p _).symm.trans (congrArg _ (hu p))

theorem Maps.symm {e : ∀ x, F x ≃ G x} (h : t.Maps t' (fun x ↦ e x)) :
    t'.Maps t (fun x ↦ (e x).symm) := by
  intro x y p u
  apply (e y).injective
  have hp := h p ((e x).symm u)
  dsimp only at hp ⊢
  rw [Equiv.apply_symm_apply, hp, Equiv.apply_symm_apply]

theorem Maps.comp {A : X → Type} {t'' : PathSys A} {φ ψ}
    (h : t'.Maps t'' ψ) (h' : t.Maps t' φ) : t.Maps t'' (fun x u ↦ ψ x (φ x u)) := by
  intro x y p u
  dsimp only
  rw [h' p u, h p _]

theorem Flat.fixed {s} (h : t.Flat s) (x : X) : t.Fixed (s x) := fun p ↦ h p

theorem Fixed.along_eq {u : F x} (h : t.Fixed u) (p q : PathQ x y) :
    t.along p u = t.along q u := by
  apply (t.along_bijective q.symm).injective
  rw [along_symm_along, ← along_trans, h _]

theorem Fixed.along {u : F x} (h : t.Fixed u) (p : PathQ x y) :
    t.Fixed (t.along p u) :=
  fun q ↦ (t.along_trans p q u).symm.trans (h.along_eq _ _)

theorem Trivial.fixed (h : t.Trivial) (u : F x) : t.Fixed u := fun p ↦ h p u

theorem Trivial.along_eq (h : t.Trivial) (p q : PathQ x y) (u) :
    t.along p u = t.along q u :=
  (h.fixed u).along_eq _ _

theorem trivial_of_flat (h : ∀ x (u : F x), ∃ s, t.Flat s ∧ s x = u) :
    t.Trivial := by
  intro x p u
  obtain ⟨s,hs,rfl⟩ := h x u
  exact hs p

theorem trivial [SimplyConnectedSpace X] (t : PathSys F) : t.Trivial := by
  intro x p u
  rw [Subsingleton.elim p (.refl x), along_refl]

/-- Extend a fixed value to a flat section, given a fallback section
on other components. -/
theorem Fixed.exists_flat_of_flat {u : F x} (h : t.Fixed u) {d} (hd : t.Flat d) :
    ∃ s, t.Flat s ∧ s x = u := by
  classical
  let s y := if hxy : Joined x y then t.along (.mk hxy.somePath) u else d y
  refine ⟨s, ?_, by rw [show s x = _ from _root_.dite_eq_left (Joined.refl x), h _]⟩
  intro y z p
  dsimp only [s]
  split
  next hxy =>
    rw [_root_.dite_eq_left (hxy.trans p.joined), ← along_trans]
    exact h.along_eq _ _
  next hxy =>
    rw [_root_.dite_eq_right (fun hxz ↦ hxy (hxz.trans p.joined.symm))]
    exact hd p

section Connected
variable [PathConnectedSpace X]

theorem Flat.ext {s s'} (h : t.Flat s) (h' : t.Flat s') (e : s x = s' x) : s = s' :=
  funext fun y ↦ by rw [← h (PathQ.some x y), e, h' _]

theorem Fixed.exists_flat {u : F x} (h : t.Fixed u) : ∃ s, t.Flat s ∧ s x = u :=
  ⟨fun y ↦ t.along (PathQ.some x y) u,
   fun _ _ p ↦ (t.along_trans _ p u).symm.trans (h.along_eq _ _), h _⟩

theorem Trivial.exists_flat (h : t.Trivial) (u : F x) : ∃ s, t.Flat s ∧ s x = u :=
  (h.fixed u).exists_flat

theorem trivial_of_fixed (h : ∀ u : F x, t.Fixed u) : t.Trivial := by
  intro y p v
  obtain ⟨u,rfl⟩ := (t.along_bijective (PathQ.some x y)).surjective v
  exact (h u).along _ p

theorem Maps.ext {φ ψ} (h : t.Maps t' φ) (h' : t.Maps t' ψ) (e : φ x = ψ x) : φ = ψ := by
  funext y v
  obtain ⟨u,rfl⟩ := (t.along_bijective (PathQ.some x y)).surjective v
  rw [h _ _, e, h' _ _]

theorem Maps.bijective {φ} (h : t.Maps t' φ) (hx : Bijective (φ x)) (y : X) :
    Bijective (φ y) := by
  let p := PathQ.some x y
  apply (Bijective.of_comp_iff _ (t.along_bijective p)).mp
  rw [show φ y ∘ _ = t'.along p ∘ φ x from funext (h p)]
  exact (t'.along_bijective p).comp hx

theorem exists_maps (f : F x → G x)
    (h : ∀ (p : PathQ x x) u, f (t.along p u) = t'.along p (f u)) :
    ∃ φ, t.Maps t' φ ∧ φ x = f := by
  let φ y v := t'.along (PathQ.some x y) (f (t.along (PathQ.some x y).symm v))
  have key {y} (p : PathQ x y) (u) : φ y (t.along p u) = t'.along p (f u) := by
    unfold φ
    rw [← along_trans, h, along_trans, along_along_symm]
  refine ⟨φ, ?_, by simpa using funext (key (.refl x))⟩
  intro y z p v
  obtain ⟨u,rfl⟩ := (t.along_bijective (PathQ.some x y)).surjective v
  rw [← along_trans, key, key, along_trans]

/-- Paths to points, normalized at the base. -/
def spoke (x y : X) : PathQ x y := by
  classical
  exact if h : y = x then (PathQ.refl x).cast rfl h else PathQ.some x y

@[simp] theorem spoke_self (x : X) : spoke x x = .refl x := by simp [spoke]

/-- Convert a path to a loop at `x`. -/
def radial (x : X) {y z : X} (p : PathQ y z) : FundamentalGroup X x :=
  (spoke x y).trans (p.trans (spoke x z).symm)

theorem radial_self (x : X) (p : PathQ x x) : radial x p = p := by
  unfold radial
  rw [spoke_self, refl_trans]
  exact trans_refl p

theorem radial_refl (x y : X) : radial x (.refl y) = 1 := by
  unfold radial
  rw [refl_trans, trans_symm]
  rfl

theorem radial_trans (x : X) {y z w : X} (p : PathQ y z) (q : PathQ z w) :
    radial x (p.trans q) = radial x q * radial x p := by
  rw [FundamentalGroup.mul_def]
  unfold radial
  rw [trans_assoc, trans_assoc (spoke x y), trans_assoc p,
      ← trans_assoc (spoke x z).symm, symm_trans, refl_trans]

variable {A : Type}

def ofMonodromy (ρ : FundamentalGroup X x →* Equiv.Perm A) :
    PathSys (fun _ : X ↦ A) where
  along p := ρ (radial x p)
  along_refl _ := by rw [radial_refl, map_one]; rfl
  along_trans _ _ _ := by rw [radial_trans, map_mul]; rfl

theorem monodromy_ofMonodromy (ρ : FundamentalGroup X x →* Equiv.Perm A) :
    (ofMonodromy ρ).monodromy x = ρ :=
  MonoidHom.ext fun p ↦ Equiv.ext fun u ↦ by
    change ρ (radial x p) u = _
    rw [radial_self]

end Connected

section Linear

variable [∀ x, AddCommMonoid (F x)] (t)
  (R : Type) [Semiring R] [∀ x, Module R (F x)]

/-- Transport is linear. -/
structure IsLinear : Prop where
  map_add {x y : X} (p : PathQ x y) (u v) : t.along p (u + v) = t.along p u + t.along p v
  map_smul {x y : X} (p : PathQ x y) (c : R) (u) : t.along p (c • u) = c • t.along p u

variable {R t}

def IsLinear.linearEquiv (h : t.IsLinear R) (p : PathQ x y) : F x ≃ₗ[R] F y where
  toEquiv := t.equiv p
  map_add' := h.map_add p
  map_smul' := h.map_smul p

@[simp] theorem IsLinear.coe_linearEquiv (h : t.IsLinear R) (p : PathQ x y) :
    ⇑(h.linearEquiv p) = t.along p := rfl

theorem IsLinear.map_zero (h : t.IsLinear R) (p : PathQ x y) : t.along p 0 = 0 :=
  _root_.map_zero (h.linearEquiv p)

theorem IsLinear.flat_zero (h : t.IsLinear R) : t.Flat (fun _ ↦ 0) := fun _ _ p ↦ h.map_zero p

theorem IsLinear.comap (h : t.IsLinear R) {f : Y → X} (hf : Continuous f) :
    (t.comap hf).IsLinear R where
  map_add _ := h.map_add _
  map_smul _ := h.map_smul _

end Linear


open TopologicalSpace unitInterval

instance : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) _ _).contractibleSpace ⟨0, unitInterval.zero_mem⟩

/-- Criterion constructing a path system via distinguished sections on
test spaces. No gluing required. -/
structure Plots (F : X → Type) where
  good {A : Type} [TopologicalSpace A] (f : A → X) (hf : Continuous f)
    (s : ∀ a, F (f a)) : Prop
  pull {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : A → X}
    {hf : Continuous f} {s} {g : B → A} (hs : good f hf s) (hg : Continuous g) :
    good (f ∘ g) (hf.comp hg) (fun b ↦ s (g b))
  through {A : Type} [TopologicalSpace A] [MetrizableSpace A] [ContractibleSpace A]
    (f : A → X) (hf : Continuous f) (a : A) (v : F (f a)) :
      ∃! s, good f hf s ∧ s a = v

namespace Plots

variable {A : Type} [TopologicalSpace A] (D : Plots F)

def Law (t : PathSys F) : Prop :=
  ∀ ⦃A : Type⦄ [TopologicalSpace A] ⦃f : A → X⦄ ⦃hf : Continuous f⦄ ⦃s⦄,
    D.good f hf s → (t.comap hf).Flat s

private theorem through_eq [MetrizableSpace A] [ContractibleSpace A]
    (f : A → X) (hf : Continuous f) {a} (hx : f a = x) (u : F x) :
    ∃ s, D.good f hf s ∧ ((hx ▸ s a : F x) = u) := by
  subst x; exact (D.through f hf a u).exists

private def move (f : I → X) (hf : Continuous f)
    (hx : f 0 = x) (hy : f 1 = y) (u : F x) : F y :=
  hy ▸ ((through_eq D f hf hx u).choose 1)

private theorem move_eq {f : A → X} {hf : Continuous f} {s} (hs : D.good f hf s)
    {a b} (hx : f a = x) (hy : f b = y)
    (g : I → A) (hg : Continuous g) (ha : g 0 = a) (hb : g 1 = b)
    {p : I → X} (h : ∀ t, f (g t) = p t)
    (hp : Continuous p) (hx' : p 0 = x) (hy' : p 1 = y) :
    move D p hp hx' hy' (hx ▸ s a) = (hy ▸ s b : F y) := by
  have : f ∘ g = p := funext h
  subst p x y a b
  exact congrFun ((D.through _ hp 0 _).unique
    (through_eq D _ hp (a := 0) rfl (s (g 0))).choose_spec ⟨D.pull hs hg,rfl⟩) 1

private def travel (p : Path x y) : F x → F y :=
  move D p p.continuous p.source p.target

private theorem travel_eq {f : A → X} {hf : Continuous f} {s} (hs : D.good f hf s)
    {a b} (hx : f a = x) (hy : f b = y) (p : Path x y)
    (g : I → A) (hg : Continuous g) (ha : g 0 = a) (hb : g 1 = b)
    (h : ∀ t, f (g t) = p t) :
    travel D p (hx ▸ s a) = (hy ▸ s b : F y) :=
  move_eq D hs hx hy g hg ha hb h _ _ _

private theorem travel_refl (u : F x) : travel D (Path.refl x) u = u := by
  obtain ⟨s,hs,rfl⟩ := (D.through (fun _ : I ↦ x) continuous_const 0 u).exists
  exact travel_eq D hs (a := 0) (b := 0) rfl rfl _ (fun _ ↦ 0)
    continuous_const rfl rfl (fun _ ↦ rfl)

private theorem travel_trans (p : Path x y) (q : Path y z) (u) :
    travel D (p.trans q) u = travel D q (travel D p u) := by
  let r := p.trans q
  let g (t : I) : I := ⟨t/2, by constructor <;> linarith [t.prop.1, t.prop.2]⟩
  let i (t : I) : I := ⟨(1+t)/2, by constructor <;> linarith [t.prop.1, t.prop.2]⟩
  have hg (t : I) : r (g t) = p t := by
    have : (g t : ℝ) ≤ 1 / 2 := by dsimp [g]; linarith [t.prop.2]
    rw [← r.extend_extends', p.extend_trans_of_le_half q this,
      show 2 * (g t : ℝ) = t by dsimp [g]; ring, p.extend_extends']
  have hi (t : I) : r (i t) = q t := by
    have : 1 / 2 ≤ (i t : ℝ) := by dsimp [i]; linarith [t.prop.1]
    rw [← r.extend_extends', p.extend_trans_of_half_le q this,
      show 2 * (i t : ℝ) - 1 = t by dsimp [i]; ring, q.extend_extends']
  obtain ⟨s,hs,rfl⟩ := through_eq D r r.continuous r.source u
  have h := (hg 1).trans p.target
  rw [travel_eq D hs r.source h p g (by fun_prop) (by ext; norm_num [g]) rfl hg,
    travel_eq D hs h r.target q i (by fun_prop)
      (by ext; norm_num [i,g]) (by ext; norm_num [i]) hi]
  exact travel_eq D hs r.source r.target r id continuous_id rfl rfl (fun _ ↦ rfl)

private theorem travel_hom (p q : Path x y) (h : p.Homotopic q) (u) :
    travel D p u = travel D q u := by
  obtain ⟨H⟩ := h
  obtain ⟨s,hs,rfl⟩ := through_eq D H H.continuous (H.source 0) u
  have hx := travel_eq D hs (H.source 0) (H.source 1) (.refl x) (fun t ↦ (t,0))
    (by fun_prop) rfl rfl H.source
  have hy := travel_eq D hs (H.target 0) (H.target 1) (.refl y) (fun t ↦ (t,1))
    (by fun_prop) rfl rfl H.target
  rw [travel_refl] at hx hy
  rw [travel_eq D hs (H.source 0) (H.target 0) p (fun t ↦ (0,t))
    (by fun_prop) rfl rfl (by simp), hx,
    travel_eq D hs (H.source 1) (H.target 1) q (fun t ↦ (1,t))
    (by fun_prop) rfl rfl (by simp)]
  exact hy

theorem exists_law : ∃ t, D.Law t := by
  refine ⟨ofPath (travel D) (travel_refl D) (travel_trans D) (travel_hom D), ?_⟩
  intro A _ f hf s hs a b p
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    exact travel_eq D hs (a := a) (b := b) rfl rfl (p.map hf)
      p p.continuous p.source p.target (fun _ ↦ rfl)

def pathSys : PathSys F := D.exists_law.choose

theorem law : D.Law D.pathSys := D.exists_law.choose_spec

end Plots

/-- Identity path in the interval. -/
def unitPath : PathQ (0:I) 1 :=
  .mk { toFun := id
        source' := rfl
        target' := rfl
        continuous_toFun := continuous_id }

/-- To check a predicate for every path class it suffices to check images
of the identity path in the interval. -/
@[elab_as_elim] theorem path_induction {motive : ∀ ⦃x y : X⦄, PathQ x y → Prop}
    (step : ∀ (p : I → X) (hp : Continuous p), motive (unitPath.push hp))
    (q : PathQ x y) : motive q := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk q =>
    have H {a b : X} (p : PathQ a b) (hp : motive p) (hx : x = a) (hy : y = b) :
        motive (p.cast hx hy) := by
      subst a b; rwa [cast_rfl_rfl]
    exact H _ (step q q.continuous) q.source.symm q.target.symm

theorem maps_of_interval {φ : ∀ x, F x → G x}
    (h : ∀ (p : I → X) (hp : Continuous p),
      (t.comap hp).Maps (t'.comap hp) (fun a ↦ φ (p a))) : t.Maps t' φ := by
  intro x y q
  induction q using path_induction with
  | step p hp => exact h p hp unitPath

theorem flat_of_interval {s : ∀ x, F x}
    (h : ∀ (p : I → X) (hp : Continuous p),
      (t.comap hp).Flat (fun a ↦ s (p a))) : t.Flat s := by
  intro x y q
  induction q using path_induction with
  | step p hp => exact h p hp unitPath

/-- For systems with enough flat sections, check naturality by preservation of sections. -/
theorem maps_of_flat {φ : ∀ x, F x → G x}
    (h : ∀ x (u : F x), ∃ s, s x = u ∧ t.Flat s ∧ t'.Flat (fun y ↦ φ y (s y))) :
    t.Maps t' φ := by
  intro x y p u
  obtain ⟨s,rfl,hs,hs'⟩ := h x u
  exact (congrArg _ (hs p)).trans (hs' p).symm

namespace Plots

variable (D : Plots F)

theorem flat {f : Y → X} {hf : Continuous f} {s} (hs : D.good f hf s) :
    (D.pathSys.comap hf).Flat s := D.law hs

theorem flat_iff [MetrizableSpace Y] [ContractibleSpace Y]
    {f : Y → X} {hf : Continuous f} {s} :
    (D.pathSys.comap hf).Flat s ↔ D.good f hf s := by
  refine ⟨fun h ↦ ?_, D.flat⟩
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨u,hu,e⟩ := (D.through f hf y (s y)).exists
  exact ((D.flat hu).ext h e) ▸ hu

theorem unique (ht : D.Law t) : t = D.pathSys := by
  apply PathSys.ext
  intro x y q
  induction q using path_induction with
  | step p hp =>
    intro u
    obtain ⟨s,hs,rfl⟩ := (D.through p hp 0 u).exists
    exact (ht hs unitPath).trans (D.flat hs unitPath).symm

end Plots

end PathSys

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
