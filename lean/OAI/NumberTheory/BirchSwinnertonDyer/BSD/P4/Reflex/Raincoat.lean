module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Engrave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Currents
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aural
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrictLamp
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo

/-!
# Probe edge columns, uncorrected

The degree-one probe class is to have an explicit raw formula
through Laurent edges. Here is the raw edge column, defined by
tags on the probe extension (paintVal, spritz).
Also notation and conversions for columns at coasts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Opposite
open scoped _root_.Matrix
namespace BSD.P4.Reflex
open Common P3.Raw

variable {C : Context} (Y : Primary) {p : Nat.Primes}
variable (s : Springlet (Y.obj.localRep p))

attribute [local instance_reducible] Sheet.base P2.Box.base
  powerTower Nat.Primes

/-- Edge formula through the ambient probe cocycle. Differential
convention: vertices x, y, x positive; tuple in decreasing order y, x. -/
def paintVal (n : ℕ) (r x y : ℝ) (t : Paint) : (Y.obj.floe p n).obj :=
  ModPow.mk p n ((Y.obj.matRep p).act (t r) *ᵥ s.aural.1 ![t y, t x])

variable {F : Finset ℝ} {r x y : ℝ}

/-- Convenient form of relative agreement in this node. -/
lemma rel_eq {t t' : Paint} (e : (Node.laur (.finite p)).Rel F t t') :
    ∃ g, ∀ i ∈ F, t i * (ratPlace p).loc g = t' i := by
  obtain ⟨_, ⟨g, rfl⟩, h⟩ := e
  exact ⟨_, fun i hi => Node.Agree.laur_iff.mp (h i hi)⟩

lemma paint_label (n : ℕ) (hr : r ∈ F) (hx : x ∈ F) (hy : y ∈ F) :
    (Node.laur (.finite p)).Label F (paintVal Y s n r x y) where
  lc := by
    have hc : Continuous fun t : Paint => ![t y, t x] := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_paint y
      · exact continuous_paint x
    have h := ((ModPow.continuous_mk p n).comp
      (((Y.obj.matRep p).continuous_act.comp (continuous_paint r)).matrix_mulVec
        (s.aural.1.continuous.comp hc)))
    exact (IsLocallyConstant.iff_continuous _).mpr h
  eq_of {t t'} e := by
    obtain ⟨g, hg⟩ := rel_eq e
    have e : ![t' y, t' x] = (fun i => ![t y, t x] i * (ratPlace p).loc g) := by
      rw [← hg x hx, ← hg y hy]
      funext i
      fin_cases i <;> rfl
    have val : s.aural.1 ![t' y, t' x] =
        (Y.obj.matRep p).act ((ratPlace p).loc g⁻¹) *ᵥ s.aural.1 ![t y, t x] := by
      rw [e]
      exact CRep.Amb.equivariance s.aural ![t y, t x] g
    rw [paintVal, paintVal, val, Matrix.mulVec_mulVec, ← map_mul,
      map_inv (ratPlace p).loc, ← hg r hr, mul_inv_cancel_right]

lemma paint_swap (n r x y) :
    paintVal Y s n r y x = - paintVal Y s n r x y := by
  funext t
  rw [Pi.neg_apply, paintVal, paintVal]
  have e : s.aural.1 ![t x, t y] = -s.aural.1 ![t y, t x] := by
    funext i
    rw [Pi.neg_apply, Springlet.aural_apply, Springlet.aural_apply, neg_sub]
    rfl
  rw [e, Matrix.mulVec_neg, map_neg]

/-! ### Columns on the base sheet -/

abbrev Torch (C : Context) (p : Nat.Primes) :=
  lamp p (Sheet.base C).W

abbrev Boat (a : C.Coast) := (C.pond Y).obj a

abbrev Rain (p : Nat.Primes) (a : C.Coast) :=
  (Boat Y a).wave p (.finite p)

/-- Deck at precision n, node Laurent. -/
abbrev table (p : Nat.Primes) (a : C.Coast) (c : ℝ) (n : ℕ) :=
  ((Sheet.base C).deck a.val.uniform Y c p n).band (.finite p)

abbrev wet (p : Nat.Primes) (a : C.Coast) (c : ℝ) (n : ℕ) :
    (table Y p a c n).L ⟶ (Rain Y p a).obj (op n) :=
  ((Boat Y a).waveι p (.finite p) c).app (op n)

/-- Enter the precision column against lamp. -/
def rain (p : Nat.Primes) (a : C.Coast) (c : ℝ) (n : ℕ) :
    ((Sheet.base C).paper p n ⟶ (table Y p a c n).L) →+
      (Torch C p ⟶ (Rain Y p a).obj (op n)) where
  toFun x := lamp.π p _ n ≫ x ≫ wet Y p a c n
  map_zero' := by rw [Limits.zero_comp, Limits.comp_zero]
  map_add' _ _ := by rw [Preadditive.add_comp, Preadditive.comp_add]

variable {Y} {a b : C.Coast} {c d : ℝ} {n : ℕ}

lemma factors_out {A : Type*} [Category* A] [Abelian A]
    {X Y Z : A} {S : Subobject Y} {T : Subobject Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : S.Factors f) (g' : Subobject.MapsTo g S T) : T.Factors (f ≫ g) := by
  rw [← S.factorThru_arrow f h, Category.assoc]
  exact Subobject.factors_of_factors_right _ g'.factors

lemma rain_depth {x} (h : ((table Y p a c n).depth d).Factors x) :
    ((Boat Y a).shingle p (.finite p) c d (op n)).Factors (rain Y p a c n x) :=
  Subobject.factors_of_factors_right _ (factors_out h (.push (wet Y p a c n) _))

/-- Deck transfer on Laurent components. -/
abbrev transfer (D : Sheet C) (a b : Spokes) (Y : Primary) (c d p n) :=
  ((D.deckRes D a b Y c d p n).localMap (.finite p)).mapL

abbrev drift (a b : C.Coast) (Y : Primary) (c d p n) :
    (table Y p a c n).L ⟶ (table Y p b d n).L :=
  transfer (.base C) a.val.uniform b.val.uniform Y c d p n

abbrev melt (Y : Primary) (a : C.Coast) (c p) {n m} (u : op n ⟶ op m) :
    (table Y p a c n).L ⟶ (table Y p a c m).L :=
  (((Sheet.base C).deckMelt a.val.uniform Y c p u).localMap (.finite p)).mapL

@[reassoc] lemma melt_wet {m} (u : op n ⟶ op m) :
    melt Y a c p u ≫ wet Y p a c m =
      wet Y p a c n ≫ (Rain Y p a).map u :=
  (Boat Y a).rinse_waveι p (.finite p) c u

abbrev send (i : a ≤ b) (Y : Primary) (p : Nat.Primes) (n : ℕ) :
    (Rain Y p a).obj (op n) ⟶ (Rain Y p b).obj (op n) :=
  (((C.pond Y).arr i).mapWave p (.finite p)).app (op n)

@[reassoc] lemma wet_send (i : a ≤ b) (w : a.val.uniform.CanSwitch b.val.uniform c d) :
    wet Y p a c n ≫ send i Y p n =
      drift a b Y c d p n ≫ wet Y p b d n :=
  ((C.rock_valid a).rep_ferry (C.rock_valid b) (C.rock_via i) (A := Y)
    (.inl w)).waveι_smooth p (.finite p) (op n)

@[reassoc] lemma drift_self_wet (w : c ≤ d) :
    drift a a Y c d p n ≫ wet Y p a d n = wet Y p a c n :=
  (Boat Y a).waveι_comm p (.finite p) (op n) w

lemma rain_apply (x) :
    rain Y p a c n x = lamp.π p _ n ≫ x ≫ wet Y p a c n := rfl

lemma rain_drift (w : c ≤ d) (x) :
    rain Y p a d n (x ≫ drift a a Y c d p n) = rain Y p a c n x := by
  rw [rain_apply, Category.assoc, drift_self_wet w, rain_apply]

lemma rain_send (i : a ≤ b) (w : a.val.uniform.CanSwitch b.val.uniform c d) (x) :
    rain Y p a c n x ≫ send i Y p n =
      rain Y p b d n (x ≫ drift a b Y c d p n) := by
  rw [rain_apply, rain_apply, Category.assoc, Category.assoc, wet_send i w, Category.assoc]

lemma rain_red {m} (u : op n ⟶ op m) {x y}
    (e : x ≫ melt Y a c p u = (Sheet.base C).W.map ((powerTower p).map u) ≫ y) :
    rain Y p a c n x ≫ (Rain Y p a).map u = rain Y p a c m y := by
  rw [rain_apply, rain_apply, Category.assoc, Category.assoc, ← melt_wet, ← Category.assoc x, e,
    Category.assoc, ← Category.assoc]
  congr 1
  exact lamp.transition p (Sheet.base C).W u

/-! ### The uncorrected edge column -/

lemma uniform_valid (a : C.Coast) : Valid C a.val.uniform :=
  ⟨a.property.1, fun _ => IsLocallyConstant.const _⟩

variable (Y)

/-- Edge column at deck level. -/
def fleck (D : Sheet C) {a : Spokes} (ha : Valid C a) (x y c : ℝ) (n : ℕ) :
    D.paper p n ⟶ ((D.deck a Y c p n).band (.finite p)).L :=
  D.engrave ⟨a, ha.ok (.finite p)⟩ Y c p n (paintVal Y s n a.root x y)

/-- Ambient edge column. -/
def spritz (a : C.Coast) (x y : ℝ) (n : ℕ) :
    Torch C p ⟶ (Rain Y p a).obj (op n) :=
  rain Y p a 0 n (fleck Y s (.base C) (uniform_valid a) x y 0 n)

variable {D : Sheet C}

lemma fleck_transfer {a b : Spokes} (ha : Valid C a) (hb : Valid C b) (i : a ≤ b)
    (r : a.root = b.root) (w : c ≤ d) (hx : x ∈ a.face) (hy : y ∈ a.face) :
    fleck Y s D ha x y c n ≫ transfer D a b Y c d p n = fleck Y s D hb x y d n := by
  unfold fleck transfer
  erw [D.engrave_res Y (a := ⟨a, ha.ok _⟩) (b := ⟨b, hb.ok _⟩) i r w
    (paint_label Y s n a.root_mem hx hy)]
  rw [r]

lemma rain_fleck (hx : x ∈ a.face) (hy : y ∈ a.face) (c : ℝ) :
    rain Y p a c n (fleck Y s (.base C) (uniform_valid a) x y c n) = spritz Y s a x y n := by
  have e {c d : ℝ} (w : c ≤ d) :
      rain Y p a c n (fleck Y s (.base C) (uniform_valid a) x y c n) =
        rain Y p a d n (fleck Y s (.base C) (uniform_valid a) x y d n) := by
    rw [← rain_drift w, drift, fleck_transfer Y s _ (uniform_valid a) le_rfl rfl w hx hy]
  exact (e (le_max_left c 0)).trans (e (le_max_right c 0)).symm

lemma print_neg {N : Node} (a : P3.Raw.Wheel C N) {X : Coeff} {z : Paint → (X.floe p n).obj}
    (h : N.Label a.val.face z) :
    D.print a X p n (-z) = -D.print a X p n z := by
  let f t := X.dart p n (z t)
  let g t := X.dart p n ((-z) t)
  have e : (fun t => g t + f t) = (fun _ => 0) := by
    funext t
    apply Pin.flake_ext
    change (X.dart p n _).hom _ + (X.dart p n _).hom _ = 0
    rw [Coeff.dart_first, Coeff.dart_first, Pi.neg_apply, neg_add_cancel]
  have hf : N.Label a.val.face f := h.map (X.dart p n)
  have hg : N.Label a.val.face g := h.map (fun x => X.dart p n (-x))
  rw [← add_eq_zero_iff_eq_neg, Sheet.print, Sheet.print, ← Preadditive.comp_add,
    ← D.act_add a hg hf, e, Sheet.act_const, Functor.map_zero, Limits.comp_zero]

lemma fleck_swap {a : Spokes} (ha : Valid C a) (hx : x ∈ a.face) (hy : y ∈ a.face) :
    fleck Y s D ha y x c n = -fleck Y s D ha x y c n := by
  rw [fleck, fleck, paint_swap, Sheet.engrave,
    print_neg _ (paint_label Y s n a.root_mem hx hy), Preadditive.neg_comp, Sheet.engrave]

lemma spritz_swap (hx : x ∈ a.face) (hy : y ∈ a.face) :
    spritz Y s a y x n = -spritz Y s a x y n := by
  rw [spritz, spritz, fleck_swap Y s _ hx hy, map_neg]

end BSD.P4.Reflex

end OAI.NumberTheory.BirchSwinnertonDyer
