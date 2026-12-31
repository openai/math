module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.LibraryAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Crystal
import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Study.Snap

/-!
# Native measured reconstruction

A counterpart to the Library's measurement after transfer: under a clarity criterion,
local and global solutions already admit a measured description with simultaneous
raw lifts, restriction and length formulas at the acting point itself.
Uses the portrait argument as in the transferred version.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Scale Studio CX CX.Stream Crown Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {E : Point} {J : Type}
  {F : Fabric E.R (HD I K)} [Fintype J]

namespace Study

variable (s : Study E F J)

/-- Invisible on all local probes. -/
def hidden (y : ℕ) : Submodule E.R (s.Page y) := ⨅ t : s.Test y, t.scan.dark

def tileObject (y : ℕ) : Ob E.R := Ob.of _ ((s.Page y) ⧸ s.hidden y)

abbrev Tile (y : ℕ) := (s.tileObject y).carrier

variable (η : ℝ)

abbrev tile (A : Set ℕ) (y : ℕ) : s.V η A →ₗ[E.R] s.Tile y :=
  (s.hidden y).mkQ ∘ₗ selectLeaf y

/-- Pair relation before transfer. -/
def pair (x y : ℕ) : Submodule E.R (s.Tile x × s.Tile y) :=
  ((s.tile η {x, y} x).prod (s.tile η {x, y} y)).range

/-- Native measured solutions: match the tile pair conditions. -/
abbrev panel := portrait (s.pair η)

/-- Raw solutions lift all measured solutions. The latter identify canonically
with what a reserved observation (even a joint one) sees. -/
def Visible (A : Set ℕ) (g : Gaze E (s.V η A)) : Prop :=
  g.Clear ∧ ∃ f : g.Seen ≃ₗ[E.R] s.panel η A,
    ∀ w y, (f (g.showing w)).val y = s.tile η A y.val w

structure Native (r : s.Recovery η) (m : ℝ≥0∞) : Prop where
  panel_eq (A) : s.panel η A = s.panel 0.06 A
  restriction {A B : Set ℕ} (hb : B.Nontrivial) (sub : B ⊆ A) :
    Bijective (crop (s.pair η) sub)
  unique {A} {v w : s.panel η A} {y : A} : v.val y = w.val y → v = w
  seen {A : Set ℕ} (ha : A.Nontrivial) {x x'} (hx : s.Free x) (hx' : s.Free x') :
    s.Visible η A (duo r ha x x')
  length {A : Set ℕ} (ha : A.Nontrivial) : E.length (s.panel η A) = m
  probe {A : Set ℕ} (ha : A.Nontrivial) {y} (hy : y ∈ A) (t : s.Test y) :
    (t.scan.pull (selectLeaf y)).dark = (s.tile η A y).ker

variable {s η} {A : Set ℕ} {x x' y : ℕ} {m : ℝ≥0∞}

lemma Visible.length {g : Gaze E (s.V η A)} (v : s.Visible η A g) :
    E.length (s.panel η A) = g.mass :=
  (E.length_equiv v.2.choose).symm.trans v.1.length

lemma Visible.unique_lift {g : Gaze E (s.V η A)} (v : s.Visible η A g)
    (p : s.panel η A) :
    ∃! z : g.Seen, ∃ w, g.showing w = z ∧ ∀ y, s.tile η A (y : A) w = p.val y := by
  obtain ⟨-, f, eq⟩ := v
  obtain ⟨z, rfl⟩ := f.surjective p
  obtain ⟨w, rfl⟩ := g.dark.mkQ_surjective z
  refine ⟨_, ⟨w, rfl, fun y => (eq w y).symm⟩, ?_⟩
  rintro _ ⟨u, rfl, h⟩
  exact f.injective (Subtype.ext (funext fun y => (eq u y).trans (h y)))

lemma Native.seen_here {r : s.Recovery η} (h : s.Native η r m)
    (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') (xy : x ∈ A) (x'y : x' ∈ A) :
    s.Visible η A (Gaze.duo (gaze x) (gaze x')) := by
  rw [← duo_here r ha xy x'y]
  exact h.seen ha hx hx'

lemma tile_range {B : Set ℕ} {η' : ℝ} (f : s.V η A ≃ₗ[E.R] s.V η' B)
    (ex : ∀ w, (f w).val x = w.val x) (ey : ∀ w, (f w).val y = w.val y) :
    ((s.tile η A x).prod (s.tile η A y)).range =
      ((s.tile η' B x).prod (s.tile η' B y)).range := by
  exact ran f.toLinearMap f.surjective fun w => Prod.ext
    (congrArg (s.hidden x).mkQ (Subtype.ext (ex w)))
    (congrArg (s.hidden y).mkQ (Subtype.ext (ey w)))

lemma pair_eq (r : s.Recovery η) (ne : x ≠ y) :
    s.pair η x y = ((s.tile η Set.univ x).prod (s.tile η Set.univ y)).range :=
  have ha : ({x,y} : Set ℕ).Nontrivial := ⟨x, by simp, y, by simp, ne⟩
  tile_range (r.extend ha)
    (fun w => r.extend_here ha w (by simp)) (fun w => r.extend_here ha w (by simp))

lemma visible (r : s.Recovery η) (ha : A.Nontrivial) (g : Gaze E (s.V η A)) (gc : g.Clear)
    {k} (n : Negative (s.pair η) (s.tile η Set.univ) k)
    (ker : ∀ y ∈ A, (s.tile η A y).ker = g.dark) :
    s.Visible η A g := by
  exact ⟨gc, iso_portrait n ha (r.extend ha).toLinearMap (r.extend ha).surjective _
    (fun y hy w => congrArg (s.hidden y).mkQ (Subtype.ext (r.extend_here ha w hy)))
    _ ker⟩

section

variable {X : Type} [AddCommGroup X] [Module E.R X] {g h : Gaze E X}

private lemma mass_self (g : Gaze E X) : g.mass = (g.duo g).mass :=
  (g.duo_left g).mass_le.antisymm (Gaze.Covers.mass_le (fun _ => le_inf le_rfl le_rfl))

private lemma dark_le_of_eventually (le : ∀ᶠ δ in atTop, g.ker δ ≤ h.ker δ) :
    g.dark ≤ h.dark := by
  refine le_iInf fun d => ?_
  obtain ⟨d', l, ge⟩ := (le.and (eventually_ge_atTop d)).exists
  exact (iInf_le _ d').trans (l.trans (h.anti ge))

private lemma dark_eq_of_eventually (eq : ∀ᶠ δ in atTop, g.ker δ = h.ker δ) :
    g.dark = h.dark :=
  le_antisymm (dark_le_of_eventually (eq.mono fun _ e => e.le))
    (dark_le_of_eventually (eq.mono fun _ e => e.ge))

end

lemma tile_ker (s : Study E F J) (η A y) :
    (s.tile η A y).ker =
      ⨅ t : s.Test y, (t.scan.pull (selectLeaf y)).dark := by
  refine (ker_mod _ (fun t : s.Test y => t.scan.dark)).trans (iInf_congr fun t => ?_)
  rw [Gaze.dark, Submodule.comap_iInf]
  rfl

lemma panel_eq (eq : ∀ B, volume s.S η B s.M s.spin s.d =
    volume s.S 0.06 B s.M s.spin s.d) : s.panel η A = s.panel 0.06 A := by
  have p : s.pair η = s.pair 0.06 := by
    funext i j
    exact tile_range (LinearEquiv.ofEq _ _ (eq _)) (fun _ => rfl) (fun _ => rfl)
  unfold panel
  rw [p]

variable (e : s.Edition m) (pos : 0 < η)
  (clear : ∀ x, (gaze x : Gaze E (s.V η Set.univ)).Clear)

namespace Edition

local notation "extd" => e.recovery pos

lemma alone (ha : A.Nontrivial) (hx : s.Free x) :
    ((extd).observe ha x).mass = m :=
  (mass_self _).trans (e.mass pos ha hx hx)

include clear

lemma clear_observe (ha : A.Nontrivial) (x : ℕ) :
    ((extd).observe ha x).Clear :=
  (clear x).pull _

lemma clear_duo (ha : A.Nontrivial) (x x' : ℕ) :
    (duo extd ha x x').Clear :=
  (e.clear_observe pos clear ha x).duo (e.clear_observe pos clear ha x')

lemma same_dark (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') :
    ((extd).observe ha x).dark = ((extd).observe ha x').dark :=
  have sm := e.mass pos ha hx hx'
  Gaze.Same.dark_eq
    ⟨(e.alone pos ha hx).trans sm.symm, (e.alone pos ha hx').trans sm.symm⟩
    (e.clear_observe pos clear ha x)
    (e.clear_observe pos clear ha x')
    ((e.alone pos ha hx).trans_ne e.finite)

lemma test_dark (ha : A.Nontrivial) (hy : y ∈ A) (t : s.Test y)
    (hx : s.Free x) (hx' : s.Free x') :
    (t.scan.pull (selectLeaf y)).dark = (duo extd ha x x').dark := by
  rw [dark_eq_of_eventually (e.spy pos ha hy t), e.same_dark pos clear ha t.free hx]
  exact ((Gaze.duo_left _ _).dark_eq
    (e.clear_duo pos clear ha x x')
    (e.clear_observe pos clear ha x)
    ((e.mass pos ha hx hx').trans (e.alone pos ha hx).symm)
    ((e.mass pos ha hx hx').trans_ne e.finite)).symm

lemma tile_dark (ha : A.Nontrivial) (hy : y ∈ A)
    (hx : s.Free x) (hx' : s.Free x') :
    (s.tile η A y).ker = (duo extd ha x x').dark := by
  have := e.tests y
  exact (s.tile_ker ..).trans ((iInf_congr fun t => e.test_dark pos clear ha hy t hx hx').trans
    iInf_const)

include e pos

lemma negative_tile : ∃ k, Negative (s.pair η) (s.tile η Set.univ) k :=
  have hx := (e.tests 0).some.free
  ⟨_, pair_eq extd, fun y => e.tile_dark pos clear Set.nontrivial_univ (Set.mem_univ y) hx hx⟩

lemma sees (ha : A.Nontrivial) (hx : s.Free x) (hx' : s.Free x') :
    s.Visible η A (duo extd ha x x') :=
  visible extd ha _ (e.clear_duo pos clear ha x x')
    (e.negative_tile pos clear).choose_spec (fun _ hy => e.tile_dark pos clear ha hy hx hx')

lemma native_panel (ha : A.Nontrivial) :
    E.length (s.panel η A) = m := by
  have hx := (e.tests 0).some.free
  exact (e.sees pos clear ha hx hx).length.trans (e.mass pos ha hx hx)

lemma native (eq : ∀ B, volume s.S η B s.M s.spin s.d =
    volume s.S 0.06 B s.M s.spin s.d) :
    s.Native η extd m where
  panel_eq _ := panel_eq eq
  restriction := (e.negative_tile pos clear).choose_spec.restriction
  unique := (e.negative_tile pos clear).choose_spec.unique
  seen ha _ _ hx hx' := e.sees pos clear ha hx hx'
  length := e.native_panel pos clear
  probe ha _ hy t := (e.test_dark pos clear ha hy t t.free t.free).trans
    (e.tile_dark pos clear ha hy t.free t.free).symm

end Edition
end Study

section

variable (E : Point) {F : Fabric E.R (HD I K)}
variable (b : ℕ → ℝ) (S : Finset (Place ℚ)) (M : Roll F J) (spin : F.Spin) (w : ℝ≥0∞)

/-- Recovery raw, measured at the native point and measured via transfer. -/
structure Cabinet : Prop extends Library E b S M spin w where
  native {v : Poles K} (hv : Warm b v) {d} (eq : d = offset I v) {η} (h : 0 < η) :
    (⟨b, S, M, spin, v, d⟩ : Study E F J).Native η ((edition hv eq).recovery h) (w * ratio b v)

variable {E b S M spin w}

theorem Library.cabinet (h : Library E b S M spin w)
    (clear : ∀ v, Warm b v → ∀ η x,
      (gaze x : Gaze E (Volume S η Set.univ M spin (offset I v))).Clear) :
    Cabinet E b S M spin w where
  toLibrary := h
  native hv _ eq _ pos := by
    cases eq
    exact (h.edition hv rfl).native pos (clear _ hv _) (fun A => h.eta A _ pos)

end

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
