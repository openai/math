module
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.EllipticRank.HX.Tail
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Obj.Sector

variable {X Y : C.Obj} [G.Small I] {A : I → C.Obj}

/-- Componentwise image. -/
def image (f : X ⟶ₕ Y) (a : X.Sector) : Y.Sector :=
  ⟨_,_,f.image_mono a.le⟩

def preimage (f : X ⟶ₕ Y) (b : Y.Sector) : X.Sector :=
  ⟨_,_,f.preimage_mono b.le⟩

def pi (u : ∀ i, (A i).Sector) (hA : Legal A := by legal) (hu : Legal u := by legal) :
    (Πₕ i, A i).Sector :=
  ⟨_,_,Sub.pi_mono (fun i => (u i).le)⟩

def pow (a : X.Sector) (I : NSA.Obj.{0}) [G.Small I] : (X.pow I).Sector :=
  pi (fun _ => a)

def fragment (a : (Πₕ i, A i).Sector) (i : I) : (A i).Sector :=
  ⟨_,_,Sub.fragment_mono a.le i⟩

@[legal] theorem legal_image : Legal (@image G kx C) := by unfold image; legal
@[legal] theorem legal_preimage : Legal (@preimage G kx C) := by unfold preimage; legal
@[legal] theorem legal_pi : Legal (@pi G kx C) := by unfold pi; legal
@[legal] theorem legal_pow : Legal (@pow G kx C) := by unfold pow; legal
@[legal] theorem legal_fragment : Legal (@fragment G kx C) := by unfold fragment; legal

@[simp] theorem lo_image (f : X ⟶ₕ Y) (a : X.Sector) : (image f a).lo = f.image a.lo := rfl
@[simp] theorem lo_preimage (f : X ⟶ₕ Y) (b : Y.Sector) :
    (preimage f b).lo = f.preimage b.lo := rfl
@[simp] theorem lo_pi (u : ∀ i, (A i).Sector) (hA hu) :
    (pi u hA hu).lo = Sub.pi (fun i => (u i).lo) := rfl
@[simp] theorem lo_pow (a : X.Sector) :
    (a.pow I).lo = a.lo.pow I := rfl

@[simp] theorem hi_image (f : X ⟶ₕ Y) (a : X.Sector) : (image f a).hi = f.image a.hi := rfl
@[simp] theorem hi_preimage (f : X ⟶ₕ Y) (b : Y.Sector) :
    (preimage f b).hi = f.preimage b.hi := rfl
@[simp] theorem hi_pi (u : ∀ i, (A i).Sector) (hA hu) :
    (pi u hA hu).hi = Sub.pi (fun i => (u i).hi) := rfl
@[simp] theorem hi_pow (a : X.Sector) :
    (a.pow I).hi = a.hi.pow I := rfl

theorem image_mono (f : X ⟶ₕ Y) : Monotone (image f) :=
  fun _ _ h => ⟨f.image_mono h.1,f.image_mono h.2⟩

theorem image_le {f : X ⟶ₕ Y} {a : X.Sector} {b : Y.Sector} :
    image f a ≤ b ↔ a ≤ preimage f b :=
  and_congr Hom.image_le Hom.image_le

theorem pi_mono {u v : ∀ i, (A i).Sector} (h : ∀ i, u i ≤ v i)
    (hA : Legal A := by legal) (hu : Legal u := by legal) (hv : Legal v := by legal) :
    pi u hA hu ≤ pi v hA hv :=
  ⟨Sub.pi_mono (fun i => (h i).1),Sub.pi_mono (fun i => (h i).2)⟩

theorem pow_mono {a b : X.Sector} (h : a ≤ b) : a.pow I ≤ b.pow I :=
  pi_mono (fun _ => h)

/-- Both component dimensions. -/
def mass (a : X.Sector) : G.R := a.lo.dim + a.hi.dim

/-- Pair leak measuring failure of componentwise inclusion (`a ≤ b`). -/
def totalLeak (a b : X.Sector) : G.R := a.lo.leak b.lo + a.hi.leak b.hi

@[legal] theorem legal_mass : Legal (@mass G kx C) := by unfold mass; legal
@[legal] theorem legal_totalLeak : Legal (@totalLeak G kx C) := by unfold totalLeak; legal

variable (a b c : X.Sector)

@[simp] theorem mass_bot : (⊥ : X.Sector).mass = 0 := by simp [mass]
@[simp] theorem mass_top : (⊤ : X.Sector).mass = 2 * X.dim := by simp [mass,two_mul]

theorem mass_nonneg : 0 ≤ a.mass := add_nonneg a.lo.dim_nonneg a.hi.dim_nonneg

theorem mass_mono {a b : X.Sector} (h : a ≤ b) : a.mass ≤ b.mass :=
  add_le_add (Sub.dim_mono h.1) (Sub.dim_mono h.2)

theorem mass_le : a.mass ≤ 2 * X.dim := (mass_mono le_top).trans_eq mass_top

theorem totalLeak_nonneg : 0 ≤ a.totalLeak b :=
  add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)

theorem totalLeak_inf : a.totalLeak b = a.mass - (a ⊓ b).mass := by
  simp only [totalLeak,mass,Sub.leak,lo_inf,hi_inf]
  ring

theorem totalLeak_sup : a.totalLeak b = (a ⊔ b).mass - b.mass := by
  simp only [totalLeak,mass,Sub.leak_eq,lo_sup,hi_sup]
  ring

theorem totalLeak_flip : a.totalLeak b = b.totalLeak a + a.mass - b.mass := by
  rw [totalLeak_inf, totalLeak_inf, inf_comm]; ring

theorem totalLeak_image (f : X ⟶ₕ Y) (d : Y.Sector) :
    (image f a).totalLeak d = a.totalLeak (preimage f d) := by
  simp [totalLeak,Hom.leak_image]

theorem totalLeak_triangle :
    a.totalLeak c ≤ a.totalLeak b + b.totalLeak c := by
  unfold totalLeak; rw [add_add_add_comm (a.lo.leak b.lo)]
  exact add_le_add (Sub.leak_triangle ..) (Sub.leak_triangle ..)

theorem through_bound : (a.through b).obj.dim ≤ b.totalLeak a := by
  rw [through_dim]
  exact le_trans (Sub.leak_anti_right _ a.le)
    (le_add_of_nonneg_right (Sub.leak_nonneg ..))
