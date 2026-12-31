module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Terms
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Powered
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Allowance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Accrue

/-!
# Cargo lots

Include charged complex wages on eligible weights; cargo on the real parts.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications.Sweep UpperHalfPlane

variable {X Y : Dial} {M V : Type} [SeminormedAddCommGroup V] [NormedSpace ℂ V]

structure CargoLot (u : Parcel M X Y) (t : Terms M V) (c : ℝ)
    (x : V → X.C.Obj → ℂ) (y : V → Y.C.Obj → ℂ) : Prop where
  left : Allowance X t.ok c x
  right : Allowance Y t.ok c y
  cargo : Cargo u t (fun w v => (x w v).re) (fun w v => (y w v).re)

structure Solar (u : Parcel M X Y) (G : Detect.Signal.Grid) (D : Set (Task M))
    (m : Meter) : Prop where
  ready : G.ready (heights X)
  power ⦃τ⦄ : τ ∈ D → u.Powered τ m
  exponent : m.g ≤ G.g

variable {u : Parcel M X Y} {t : Terms M V} {c : ℝ}
  {x : V → X.C.Obj → ℂ} {y : V → Y.C.Obj → ℂ} {m : Meter}

namespace CargoLot

lemma cong {x' y'} (h : CargoLot u t c x y)
    (a : t.ok.EqOn x' x) (b : t.ok.EqOn y' y) :
    CargoLot u t c x' y' where
  left := h.left.cong a
  right := h.right.cong b
  cargo := h.cargo.congr (fun _ hw => by rw [a hw]) (fun _ hw => by rw [b hw])

lemma mono {d} (h : CargoLot u t c x y) (le : c ≤ d) : CargoLot u t d x y :=
  ⟨h.left.mono le, h.right.mono le, h.cargo⟩

lemma restrict (h : CargoLot u t c x y) {D} (sub : D ⊆ t.domain) :
    CargoLot u {t with domain := D} c x y :=
  ⟨h.left, h.right, h.cargo.restrict sub⟩

lemma via (h : CargoLot u t c x y) {V' : Type}
    [SeminormedAddCommGroup V'] [NormedSpace ℂ V'] {t' : Terms M V'}
    (p : V' →ₗ[ℂ] V) (norm : ∀ v ∈ t'.ok, ‖p v‖ = ‖v‖)
    (g : t'.grid = t.grid) (b : t.deg ≤ t'.deg) (sub : t'.domain ⊆ t.domain)
    (ok : ∀ v ∈ t'.ok, p v ∈ t.ok)
    (avg : ∀ Ω, ∀ v ∈ t'.ok, ∀ w ∈ t'.ok, t'.avg Ω v w → t.avg Ω (p v) (p w))
    (light : ∀ v ∈ t'.ok, v ∈ t'.light → p v ∈ t.light) :
    CargoLot u t' c (x ∘ p) (y ∘ p) where
  left := h.left.via p norm fun _ => ok _
  right := h.right.via p norm fun _ => ok _
  cargo := h.cargo.via p g b sub ok avg light

variable [NormedSpace ℝ V]

variable [IsScalarTower ℝ ℂ V]

lemma upgrade {raw : Set V} {K : Submodule ℂ V}
    (h : CargoLot u {t with light := raw} c x y)
    (s : Solar u t.grid t.domain m)
    (ok : (K : Set V) = t.ok)
    (dense : t.ok ∩ t.light ⊆
      closure (t.ok ∩ (Submodule.span ℝ (t.ok ∩ raw) : Set V))) :
    CargoLot u t c x y := by
  refine ⟨h.left, h.right, h.cargo.upgrade (c := c) ?_ dense s.ready
    (fun _ ht => ⟨m, s.exponent, s.power ht⟩)⟩
  have a : Allowance X K c x := ok ▸ (show Allowance X t.ok c x from h.left)
  rw [←ok]
  refine ⟨fun v => ?_, fun v => Complex.continuous_re.comp_continuousOn (a.continuous v),
    fun {_} => a.real, fun {_} => a.bound_real⟩
  obtain ⟨l, hl⟩ := a.extend v
  exact ⟨Complex.reLm.comp (l.restrictScalars ℝ), fun _ hw => congrArg Complex.re (hl hw)⟩

end CargoLot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
