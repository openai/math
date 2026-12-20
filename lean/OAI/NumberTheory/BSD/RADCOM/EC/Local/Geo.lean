module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.KB
public import OAI.NumberTheory.ShaFiniteness.Green.Base
import OAI.NumberTheory.RankCircuits.EC.Model
import OAI.NumberTheory.RankCircuits.EC.MetricExists
import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.RankCircuits.EC.Standard

/-!
# Fixed uniformization, canonical metric and height: definitions

We transfer to the elliptic infrastructure of RankCircuits and
ShaFiniteness via `Curve.geo` and `Curve.uniform`. The raw coordinate
functions commute with `uniform` (including the conventions at zero).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.RankCircuits.EC

variable (E : Curve)

private theorem exists_geo : ∃ g : Geo, g.a = E.a ∧ g.b = E.b := by
  obtain ⟨_, h⟩ := exists_fits E.disc
  obtain ⟨g, hg⟩ := h.model.exists_geo
  exact ⟨g, by rw [hg]; exact ⟨rfl, rfl⟩⟩

public def geoAux : Geo := E.exists_geo.choose

public theorem geoAux_eq : E.geoAux.a = E.a ∧ E.geoAux.b = E.b := E.exists_geo.choose_spec

@[expose] public def geoModel : Model := {
  E.geoAux.toModel with
  a := E.a
  b := E.b
  g2 := by rw [← E.geoAux_eq.1]; exact E.geoAux.g2
  g3 := by rw [← E.geoAux_eq.2]; exact E.geoAux.g3
  disc := E.disc
}

@[expose] public def geo : Geo := {
  E.geoAux with
  toModel := E.geoModel
  coeff := by
    change E.a.natAbs + E.b.natAbs ≤ _
    rw [← E.geoAux_eq.1, ← E.geoAux_eq.2]
    exact E.geoAux.coeff
  x_exact := fun {p} g P hp h => E.geoAux.x_exact g P hp (h.imp_left (by
    unfold Model.Good
    rw [E.geoAux_eq.1, E.geoAux_eq.2]
    exact id))
}

public theorem geo_a : E.geo.a = E.a := rfl

public theorem geo_b : E.geo.b = E.b := rfl

public theorem geo_good (p : Nat.Primes) : E.geo.Good p ↔ E.Good p := .rfl

public theorem geo_tr (p : Nat.Primes) : E.geo.tr p = E.tr p := rfl

private theorem exists_uniform : ∃ e : E.Point ℂ ≃+ Pt,
    (∀ P, E.geo.T.x (e P) = P.x) ∧ (∀ P, E.geo.T.y (e P) = P.y) := by
  let : DecidableEq ℂ := Classical.typeDecidableEq _
  let X : OAI.NumberTheory.RankCircuits.EC.Curve E.a E.b ℂ (E.Point ℂ) :=
    standard.curve E.geo.smooth
  let Y : OAI.NumberTheory.RankCircuits.EC.Curve E.a E.b ℂ Pt := E.geo.curve
  let f := X.map Y (RingHom.id ℂ)
  have h : Function.Bijective f :=
    ⟨X.map_injective .., fun P =>
      (X.mem_range _ _ P).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
  refine ⟨AddEquiv.ofBijective _ h, ?_, ?_⟩
  · exact fun P => (X.x_map Y (RingHom.id ℂ) P).trans (by cases P <;> rfl)
  · exact fun P => (X.y_map Y (RingHom.id ℂ) P).trans (by cases P <;> rfl)

public def uniform : E.Point ℂ ≃+ Pt := E.exists_uniform.choose

public section

@[simp] theorem x_uniform (P : E.Point ℂ) : E.geo.T.x (E.uniform P) = P.x :=
  E.exists_uniform.choose_spec.1 P

@[simp] theorem y_uniform (P : E.Point ℂ) : E.geo.T.y (E.uniform P) = P.y :=
  E.exists_uniform.choose_spec.2 P

@[simp] theorem x_uniform_symm (P : Pt) : (E.uniform.symm P).x = E.geo.T.x P := by
  rw [← x_uniform, AddEquiv.apply_symm_apply]

@[simp] theorem y_uniform_symm (P : Pt) : (E.uniform.symm P).y = E.geo.T.y P := by
  rw [← y_uniform, AddEquiv.apply_symm_apply]

theorem uniform_map (g : ℂ ≃+* ℂ) (P : E.Point ℂ) :
    E.uniform (E.map g.toRingHom P) = E.geo.auto g (E.uniform P) := by
  apply E.geo.curve.ext <;> simp

end

@[expose] public section

/-- Extension to our fixed complex embedding. -/
def uc : E.Point KB →+ E.Point ℂ := E.map (algebraMap KB ℂ)

theorem uc_injective : Function.Injective E.uc := E.map_injective _

@[simp] theorem uc_eq_zero (P : E.Point KB) : E.uc P = 0 ↔ P = 0 :=
  E.map_eq_zero _ P

@[simp] theorem x_uc (P : E.Point KB) : (E.uc P).x = algebraMap KB ℂ P.x := Point.x_map ..

@[simp] theorem y_uc (P : E.Point KB) : (E.uc P).y = algebraMap KB ℂ P.y := Point.y_map ..

/-- Multiplicative local Green function, patched to one at zero. -/
def green (w : World) (P : E.Point ℂ) : ℝ :=
  OAI.NumberTheory.ShaFiniteness.green E.geo w (E.uniform P)

@[simp] theorem green_zero (w : World) : E.green w 0 = 1 := by
  simp [green, OAI.NumberTheory.ShaFiniteness.green]

theorem green_of_ne (w : World) {P : E.Point ℂ} (h : P ≠ 0) :
    E.green w P = E.geo.delta w (E.uniform P) := by
  simp [green, OAI.NumberTheory.ShaFiniteness.green, h]

theorem green_pos (w : World) (P : E.Point ℂ) : 0 < E.green w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  rw [green_of_ne _ _ hp]
  exact E.geo.delta_pos w (by simpa)

/-- Canonical height (normalization corresponds to the origin line). -/
def height (P : E.Point KB) : ℝ :=
  OAI.NumberTheory.ShaFiniteness.height E.geo (E.uniform (E.uc P))

end
end OAI.NumberTheory.BSD.RADCOM.Curve
