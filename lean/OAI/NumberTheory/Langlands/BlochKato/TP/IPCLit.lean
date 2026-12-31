module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools

/-!
# From pairs mod the global scale to pairs mod a prime level

We compare over the same batch for all levels. This file supplies
the coefficient reduction maps underlying that comparison.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open scoped _root_.OAI.Analysis.Langlands
open Filter Function

namespace Scale

variable {m d : ℕ}

def splitCast (h : d ∣ m) : ZMod m × ZMod m →+ (Bool → ZMod d) where
  toFun x i := ZMod.castHom h _ (cond i x.2 x.1)
  map_zero' := by ext i; cases i <;> exact map_zero _
  map_add' x y := by ext i; cases i <;> exact map_add _ _ _

theorem splitCast_surjective (h : d ∣ m) : Surjective (splitCast h) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective h (y false)
  obtain ⟨z, hz⟩ := ZMod.castHom_surjective h (y true)
  exact ⟨(x, z), funext (Bool.rec hx hz)⟩

theorem splitCast_exact (h : d ∣ m) : Exact (d • ·) (splitCast h) := by
  have get {x : ZMod m} (hx : ZMod.castHom h (ZMod d) x = 0) :
      ∃ z, d • z = x := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨z, rfl⟩ := hx
    exact ⟨z, by rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩
  intro x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := get (x := x.1) (congrFun hx false)
    obtain ⟨t, ht⟩ := get (x := x.2) (congrFun hx true)
    exact ⟨(z, t), Prod.ext hz ht⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    ext i; simp [nsmul_eq_mul]

variable (p : ℕ) [Fact p.Prime]

/-- A pair of digit groups at the chosen height. -/
abbrev light (n : ℕ) : Coef := digits p (height p n) Bool

/-- Reduction, where defined. -/
def flit (n : ℕ) : dark n →+ light p n :=
  if h : level p n ∣ mg n then splitCast h else 0

theorem flit_spec : ∀ᶠ n in uf.f,
    Exact (fun x : dark n => level p n • x) (flit p n) ∧ Surjective (flit p n) := by
  filter_upwards [level_dvd_mg (Fact.out (p := p.Prime)).one_lt] with n h
  rw [flit, dite_eq_left h]
  exact ⟨splitCast_exact h, splitCast_surjective h⟩

theorem card_light (n) : Nat.card (light p n) = level p n ^ 2 := by
  change Nat.card (Bool → ZMod (p ^ height p n)) = _
  simp [Nat.card_eq_fintype_card, level, ZMod.card]

theorem log_card_light (n) :
    Real.log (Nat.card (light p n)) = 2 * Real.log (level p n) := by
  rw [card_light, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]

theorem qp_light :
    QP' (fun n => Real.log (Nat.card (light p n))) := by
  growth [Eventually.of_forall (f := uf.f)
    (log_level_bounds (Fact.out (p := p.Prime)).one_lt),
    Eventually.of_forall (f := uf.f) unit_eq,
    Eventually.of_forall (f := uf.f) (log_card_light p), huge_N]

theorem approx_light :
    uf.cls (fun n => Real.log (Nat.card (light p n))) / uf.cls unit ≈ₙ uf.std 2 := by
  growth [approx_log_level (Fact.out (p := p.Prime)).one_lt,
    Eventually.of_forall (f := uf.f) (log_card_light p)]

end Scale

namespace Studio.Fixed
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {S : Fixed K} {U V W : Coef}

private theorem preserves (h : S.Vertical) (d) (hd) :
    Spools.PreservesSES (fun U => Ob.of S.E.R (S.X U d)) (fun f => S.xmap f d hd) :=
  fun _ _ _ f g a b c => h f g a b c d hd

theorem Vertical.of_surjective (h : S.Vertical) (f : U →+ V) (hf : Surjective f)
    (d) (hd) : Surjective (S.xmap f d hd) :=
  (preserves h d hd).surjective f hf

theorem Vertical.x_exact (h : S.Vertical) (f : U →+ V) (g : V →+ W)
    (e : Exact f g)
    (d) (hd) : Exact (S.xmap f d hd) (S.xmap g d hd) :=
  (preserves h d hd).exact
    (fun g f => LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (S.map_comp g f) x.val)) f g e

theorem map_nsmul (S : Fixed K) (f : U →+ V) (n : ℕ) :
    S.map (n • f) = n • S.map f :=
  _root_.map_nsmul (AddMonoidHom.mk' S.map S.map_add) _ _

theorem Vertical.division (h : S.Vertical) (g : U →+ V) (c : ℕ)
    (e : Exact (c • ·) g)
    (d) (hd) : Exact (c • ·) (S.xmap g d hd) := by
  have eq (x) : S.xmap (c • AddMonoidHom.id U) d hd x = c • x := by
    apply Subtype.ext
    change S.map _ x.val = _
    rw [S.map_nsmul, S.map_id]
    rfl
  simpa only [show ⇑(S.xmap (c • AddMonoidHom.id U) d hd) = _ from funext eq] using
    h.x_exact (c • AddMonoidHom.id U) g e d hd

theorem Vertical.mod (h : S.Vertical) (g : U →+ V) (c : ℕ)
    (e : Exact (c • ·) g) (hg : Surjective g)
    (d) (hd : S.P.Null d) :
    (S.X U d).map (S.map g) = S.X V d ∧
    S.X U d ⊓ (S.map g).ker = (S.X U d).map ((c : ℤ) • LinearMap.id) := by
  rw [natCast_zsmul]
  constructor
  · refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (S.goes g d hd)) ?_
    intro x hx
    obtain ⟨y, eq⟩ := h.of_surjective g hg d hd ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val eq⟩
  · ext x
    have he := h.division g c e d hd
    constructor
    · rintro ⟨hx, heq⟩
      obtain ⟨y, eq⟩ := (he ⟨x, hx⟩).mp (Subtype.ext heq)
      exact ⟨y, y.property, congrArg Subtype.val eq⟩
    · rintro ⟨y, hy, rfl⟩
      let z : S.X U d := ⟨y, hy⟩
      exact ⟨(c • z).property, congrArg Subtype.val ((he (c • z)).mpr ⟨z, rfl⟩)⟩

end Studio.Fixed

namespace Studio.Raw
open Scale
open scoped ENNReal
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

variable (U V : Raw P b T)

/-- Right exactness on sections for a reduction map given row-by-row. -/
def Pierces (f : ∀ n, U.M n →ₗ[(E n).R] V.M n) (m : ℕ → ℕ) : Prop :=
  ∀ᶠ n in uf.f, ∀ d, P.Null d →
    (U.X n d).map (f n) = V.X n d ∧
    U.X n d ⊓ (f n).ker = (U.X n d).map ((m n : ℤ) • LinearMap.id)

variable {U V} {f : ∀ n, U.M n →ₗ[(E n).R] V.M n} {m} {I : ℕ → Type} {d : HD I K}

theorem Pierces.map (h : U.Pierces V f m) (hd : (P.hbar I b).Null d) :
    (U.w d).map (T.flock fun n _ => f n) = V.w d := by
  unfold w take
  rw [← T.lane_map]
  apply T.lane_congr
  filter_upwards [h, ((draw d).bar_null P b).mp hd] with n hn hd i using (hn _ (hd i)).1

theorem Pierces.ker (h : U.Pierces V f m) (hd : (P.hbar I b).Null d) :
    U.w d ⊓ (T.flock fun n _ => f n).ker =
      (U.w d).map (T.flock fun n _ => (m n : ℤ) • LinearMap.id) := by
  unfold w take
  rw [← T.lane_ker, ← T.lane_map, ← T.lane_inf]
  apply T.lane_congr
  filter_upwards [h, ((draw d).bar_null P b).mp hd] with n hn hd i using (hn _ (hd i)).2

end Studio.Raw
end OAI.NumberTheory.Langlands.BlochKato.TP
