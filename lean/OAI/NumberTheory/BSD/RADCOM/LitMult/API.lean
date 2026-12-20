module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Basic
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Standard

/-!
# Literal multiplier API

Service `LitMult.Arithmetic`. High powers, substitutions, deck translations,
walls, coordinates. Also see `Tower.BaseMultAPI` for markers.
Use powers of fixed sections scaled to norm ≤ 1 at all finite
places; cost is arch log budget.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter CategoryTheory AG Space

/-- Origin parameter z at a row, relative to a fixed point. -/
def param (E : Curve) (a : Color) (v : QRow ℕ) (P : (a.curve E).Point KB) :
    E.world.Fn :=
  (E.row kbI a color v ≫ translate (-((a.curve E).points KB P))).comap
    ((a.curve E).sz KB)

class Arithmetic : Prop where
  good_bake {E : Curve} {A : HMat ℕ} {f : E.world.Fn} {c : ℝ} {r : ℚ} :
    A.Standard True color → (E.wLine A).Nice f c → 0 ≤ r →
    Good (r • A) (bake f r) (r*c)
  exists_nice {E : Curve} {A : HMat ℕ} {f : E.world.Fn} :
    A.Standard True color → f ∈ (E.wLine A).sects →
    ∃ (n : ℕ), 0 < n ∧ ∃ c : ℝ, (E.wLine A).Nice ((n : KB) • f) c

  good_pull {E : Curve} {A} {m : LitMult E} {c} {P : QMat ℕ ℕ} :
    Good A m c → P.Integral True color color →
    Good (A.pull P) (pull A P m) c
  good_deck {E : Curve} {A} {m : LitMult E} {c} {t : pt KB ⟶ E.world} :
    Good A m c → IsOfFinAddOrder t → Good A (deck A t m) c
  deck_baseMult (T : Tower) [T.Levels] [T.Bridge]
      {A : HMat ℕ} {s : T.A} {t : pt KB ⟶ T.E.world} :
    A.Allowed → s ∈ T.H A → IsOfFinAddOrder t →
    deck A t (T.baseMult A s) =ᶠ[divFilter] T.baseMult A s

  good_wall (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P → 0 ≤ r →
    Good (r • v.sq) (wall E a v P r) (r * wallCost E)
  eventually_wall_small (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P → 0 ≤ r →
    ∀ᶠ D in divFilter, ∀ ⦃p⦄ (w : Abs (some p)),
      (E.dLine D (r • v.sq)).Small w (wall E a v P r D)

  wall_associated (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P → 0 ≤ r →
    ∀ᶠ D in divFilter, Associated (wall E a v P r D) (param E a v P ^ k r D)
  wall_zero (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P →
    wall E a v P 0 =ᶠ[divFilter] 1
  wall_add (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r s : ℚ} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P → 0 ≤ r → 0 ≤ s →
    wall E a v P (r+s) =ᶠ[divFilter] wall E a v P r * wall E a v P s
  pull_wall (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ}
      {B : QMat ℕ ℕ} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P → 0 ≤ r →
    B.Integral True color color →
    pull (r • v.sq) B (wall E a v P r) =ᶠ[divFilter] wall E a (v*B) P r

  deck_wall (E : Curve) {a} {v : QRow ℕ} {P Δ : (Color.curve a E).Point KB} {r : ℚ}
      {t : pt KB ⟶ E.world} :
    v.Integral True (fun _ => a) color → IsOfFinAddOrder P → 0 ≤ r →
    IsOfFinAddOrder t → (t ≫ E.row kbI a color v) = (Color.curve a E).points KB Δ →
    deck (r • v.sq) t (wall E a v P r) =ᶠ[divFilter] wall E a v (P-Δ) r

  nice_theta (E : Curve) :
    (E.theta KB).Nice (theta E KB) (wallCost E)
  nice_un (d : Coord) (E : Curve) (a : Option KB) :
    (d.deg • E.theta KB).Nice (d.un E a) (labelCost E a)
  nice_form (d : Coord) (E : Curve) {i : ℕ} (a : Option KB) :
    color i = .E → (E.wLine (d.baseWidth i)).Nice (d.form E i a) (labelCost E a)
  pencil_good_unit (d : Coord) (E : Curve) {i : ℕ} (hi : color i = .E)
      {p : Nat.Primes} (hp : E.Good p) (v : Abs (some p)) (x : E.world (LR.self KB)) :
    ∃ b, (E.wLine (d.baseWidth i)).size v (d.pencil E i b) x = 1

export Arithmetic (good_bake exists_nice good_wall eventually_wall_small wall_associated
  wall_zero wall_add pull_wall deck_wall nice_theta deck_baseMult)

section
variable [Arithmetic] {E : Curve} {A : HMat ℕ} {m : LitMult E} {c : ℝ}
variable {P : QMat ℕ ℕ} {t : pt KB ⟶ E.world}

lemma Good.pull (hm : Good A m c) (hP : P.Integral True color color) :
    Good (A.pull P) (LitMult.pull A P m) c := Arithmetic.good_pull hm hP

lemma Good.deck (hm : Good A m c) (ht : IsOfFinAddOrder t) :
    Good A (LitMult.deck A t m) c := Arithmetic.good_deck hm ht

lemma Adm.pull (hm : Adm A m) (hP : P.Integral True color color) :
    Adm (A.pull P) (LitMult.pull A P m) :=
  hm.imp fun _ h => h.pull hP

lemma Adm.deck (hm : Adm A m) (ht : IsOfFinAddOrder t) :
    Adm A (LitMult.deck A t m) :=
  hm.imp fun _ h => h.deck ht

lemma adm_wall (E : Curve) {a} {v : QRow ℕ} {P : (Color.curve a E).Point KB} {r : ℚ}
    (hv : v.Integral True (fun _ => a) color) (hP : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Adm (r • v.sq) (wall E a v P r) :=
  (good_wall _ hv hP hr).adm

end

namespace Coord

variable (d : Coord) (E : Curve) {i : ℕ} {r s : ℚ}

lemma standard_baseWidth (i) : (d.baseWidth i).Standard True color := by
  rw [baseWidth, QMat.sq_unitRow]
  exact (HMat.Standard.diagId _).nsmul _

@[simp] lemma ell_zero (i a) : d.ell E i a 0 = 1 := bake_zero_exp _

lemma ell_add (i a) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    d.ell E i a (r+s) =ᶠ[divFilter] d.ell E i a r * d.ell E i a s :=
  bake_add_exp hr hs _

lemma width_add (i r s) : d.width i (r+s) = d.width i r + d.width i s := by
  simp [width_eq, add_smul]

@[simp] lemma width_zero (i) : d.width i 0 = 0 := by simp [width_eq]

export Arithmetic (nice_un nice_form pencil_good_unit)
variable [Arithmetic]

lemma nice_pencil (hi : color i = .E) (b) :
    (E.wLine (d.baseWidth i)).Nice (d.pencil E i b) (pencilCost E) := by
  rw [←labelCost_basic E b]
  exact d.nice_form E _ hi

lemma good_ell (hi : color i = .E) (a) (hr : 0 ≤ r) :
    Good (d.width i r) (d.ell E i a r) (r * labelCost E a) := by
  rw [width_eq]
  exact good_bake (d.standard_baseWidth i) (d.nice_form E a hi) hr

lemma adm_ell (hi : color i = .E) (a) (hr : 0 ≤ r) :
    Adm (d.width i r) (d.ell E i a r) :=
  (d.good_ell E hi a hr).adm

end Coord
end OAI.NumberTheory.BSD.RADCOM.LitMult
