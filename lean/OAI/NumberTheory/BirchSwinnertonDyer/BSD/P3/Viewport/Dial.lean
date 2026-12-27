module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Viewport.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Basic

/-!
# Promoting varying matrix reductions

`Dial` (implicitly, the depth parameter) advances along our viewport.
`Band` is the full family across frequencies n (prime powers).
`promote` produces a single arrow, even without coherence.
`Synced` bands also give a transformation of adic towers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open Vol P2 Log SharedCat _root_.CategoryTheory CategoryTheory Opposite Adic Filter

namespace Viewport

variable (z : Viewport) {R : Realization} {X Y Z : Raw R.A}

/-! ## At one modulus -/

abbrev compress (R : Realization) (m : ℕ) := Raw.baseChange (R.reduce m)

abbrev Slice (m : ℕ) (X Y : Raw R.A) :=
  (compress R m).obj X ⟶ (compress R m).obj Y

variable (m : ℕ)

abbrev sound (x : Slice m X Y) :
    (R.eval.obj (CoeffMod.cyc m)).obj X ⟶ (R.eval.obj (CoeffMod.cyc m)).obj Y :=
  (Raw.evaluate _).map x

/-- Restate the arrow as one between reduction objects. -/
def render (x : Slice m X Y) :
    Red m (R.evalLat.obj X).disc ⟶ Red m (R.evalLat.obj Y).disc :=
  (R.redIso m X).hom ≫ sound m x ≫ (R.redIso m Y).inv

@[reassoc]
lemma render_iso (x : Slice m X Y) :
    render m x ≫ (R.redIso m Y).hom = (R.redIso m X).hom ≫ sound m x := by
  simp [render]

lemma render_compress (f : X ⟶ Y) :
    render m ((compress R m).map f) =
      Red.map m ((R.evalLat.map f).disc (R.integral_evalLat f)) := by
  rw [← cancel_mono (R.redIso m Y).hom, R.redIso_natural, render_iso]; rfl

lemma render_comp (x : Slice m X Y) (y : Slice m Y Z) :
    render m (x ≫ y) = render m x ≫ render m y := by
  unfold render
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have : sound m (x ≫ y) = sound m x ≫ sound m y := (Raw.evaluate _).map_comp ..
  rw [this, Category.assoc]

lemma render_add (x y : Slice m X Y) :
    render m (x + y) = render m x + render m y := by
  unfold render
  have : sound m (x + y) = sound m x + sound m y := (Raw.evaluate _).map_add
  rw [this, Preadditive.add_comp, Preadditive.comp_add]

lemma render_nsmul (x : Slice m X Y) (n : ℕ) :
    render m (n • x) = n • render m x := by
  unfold render
  have : sound m (n • x) = n • sound m x := (Raw.evaluate _).map_nsmul ..
  rw [this, Preadditive.nsmul_comp, Preadditive.comp_nsmul]

lemma render_injective {x y : Slice m X Y} (e : render m x = render m y) : x = y := by
  unfold render at e
  rw [cancel_epi, cancel_mono] at e
  exact (Raw.evaluate _).map_injective e

variable {m}

/-- Promotion with variable modulus. -/
def promote (x : ∀ i, Slice (z.m i) X Y) :
    (z.eval _).obj (R.evalLat.obj X) ⟶ (z.eval _).obj (R.evalLat.obj Y) :=
  (z.U _).arrow _ _ (fun i => render _ (x i))

lemma promote_compress (f : X ⟶ Y) :
    z.promote (fun _ => (compress R _).map f) = (z.eval _).map (R.evalLat.map f) := by
  simp only [promote, render_compress, eval_integral _ _ (R.integral_evalLat f)]

lemma promote_comp (x : ∀ i, Slice (z.m i) X Y) (y : ∀ i, Slice (z.m i) Y Z) :
    z.promote (fun i => x i ≫ y i) = z.promote x ≫ z.promote y := by
  simp only [promote, render_comp, Ultra.arrow_comp_arrow]

lemma promote_add (x y : ∀ i, Slice (z.m i) X Y) :
    z.promote (fun i => x i + y i) = z.promote x + z.promote y := by
  simp only [promote, render_add, ← Ultra.arrow_add]

lemma promote_nsmul (n : ℕ) (x : ∀ i, Slice (z.m i) X Y) :
    z.promote (fun i => n • x i) = n • z.promote x := by
  simp only [promote, render_nsmul, ← Ultra.arrow_nsmul]

lemma promote_congr {x y : ∀ i, Slice (z.m i) X Y} (e : ∀ᶠ i in z.φ, x i = y i) :
    z.promote x = z.promote y :=
  Ultra.arrow_congr _ _ _ (e.mono (fun _ h => congrArg (render _) h))

/-! ## All depths at one prime -/

variable (p : Nat.Primes)

abbrev Band (X Y : Raw R.A) := ∀ n : ℕ, Slice (p.val ^ n) X Y

abbrev transmit (x : Band p X Y) := (z.power p).promote (fun i => x (z.m i))

lemma transmit_compress (f : X ⟶ Y) :
    z.transmit p (fun _ => (compress R _).map f) = ((z.power p).eval _).map (R.evalLat.map f) :=
  promote_compress _ f

lemma transmit_comp (x : Band p X Y) (y : Band p Y Z) :
    z.transmit p (fun n => x n ≫ y n) = z.transmit p x ≫ z.transmit p y :=
  promote_comp _ _ _

lemma transmit_add (x y : Band p X Y) :
    z.transmit p (x + y) = z.transmit p x + z.transmit p y :=
  promote_add _ _ _

lemma transmit_nsmul (x : Band p X Y) (n : ℕ) :
    z.transmit p (n • x) = n • z.transmit p x :=
  promote_nsmul _ _ _

lemma render_id (X : Raw R.A) :
    render (R := R) (X := X) m (𝟙 _) = 𝟙 _ := by
  unfold render sound
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact Iso.hom_inv_id _

lemma scalar_transmit (X : Raw R.A) (x : ℤ_[p]) :
    End.coeHom (z.scalar p (R.evalLat.obj X).toQ (x : ℚ_[p])) =
      z.transmit (X := X) p (fun n => x.appr n • 𝟙 _) := by
  simp only [transmit,promote, render_nsmul, scalar_coe]
  simp only [power, render_id]
  rfl

abbrev downshift (R : Realization) {m n : ℕ} (h : m ≤ n) :
    R.eye p n ⟶ R.eye p m :=
  R.eval.map (CoeffMod.cast (pow_dvd_pow _ h))

/-- Coherent at all depths. -/
def Synced (x : Band p X Y) : Prop :=
  ∀ {m n} (h : m ≤ n), sound _ (x n) ≫ (downshift p R h).app Y =
    (downshift p R h).app X ≫ sound _ (x m)

@[reassoc] private lemma entry (x : Slice m X Y) (i : X.shape) (j : Y.shape) :
    (R.evalFrame _ X).incl i ≫ sound m x ≫ (R.evalFrame _ Y).proj j =
      x.matrix j i :=
  Raw.evaluate_entry x i j

lemma synced_of_matrix (x : Band p X Y)
    (e : ∀ {m n} (h : m ≤ n), (x m).matrix =
      (x n).matrix.map (R.red (pow_dvd_pow p.val h))) :
    Synced p x := by
  intro m n h
  unfold downshift
  refine (R.evalFrame _ Y).proj_ext fun j => (R.evalFrame _ X).incl_ext fun i => ?_
  rw [Category.assoc, R.eval_map_proj, entry_assoc, Category.assoc,
    R.eval_incl_map_assoc, entry, e h]
  exact (R.trans_red _ _).symm

variable {p} {x : Band p X Y}

lemma Synced.nsmul (h : Synced p x) (n : ℕ) : Synced p (n • x) := by
  intro m n' l
  have e k : sound _ ((n • x) k) = n • sound _ (x k) :=
    (Raw.evaluate _).map_nsmul ..
  rw [e, e, Preadditive.nsmul_comp, Preadditive.comp_nsmul, h]

lemma Synced.render_restrict (h : Synced p x) {m n : ℕ} (l : m ≤ n) :
    render _ (x n) ≫ Red.restrict (pow_dvd_pow _ l) _ =
      Red.restrict (pow_dvd_pow _ l) _ ≫ render _ (x m) := by
  rw [← cancel_mono (R.redIso _ Y).hom, Category.assoc, Category.assoc, render_iso,
    R.restrict_redIso_assoc, R.restrict_redIso, render_iso_assoc]
  exact congrArg (_ ≫ ·) (h l)

/-- The tower transformation for a coherent band. -/
def Synced.tower (h : Synced p x) :
    towerOf p (R.evalLat.obj X) ⟶ towerOf p (R.evalLat.obj Y) where
  app n := render _ (x n.unop)
  naturality _ _ f := (h.render_restrict (leOfHom f.unop)).symm

@[simp] lemma Synced.level_tower (h : Synced p x) (n : ℕ) :
    level p n h.tower = render _ (x n) := rfl

/-- Test criterion on a coherent band. -/
lemma Synced.iff_chart (h : Synced p x) (f : R.evalLat.obj X ⟶ R.evalLat.obj Y) :
    ((z.power p).eval _).map f = z.transmit p x ↔ Chart p f h.tower :=
  test_iff_chart z p f h.tower

lemma Synced.iff_compress (h : Synced p x) (f : X ⟶ Y) :
    ((z.power p).eval _).map (R.evalLat.map f) = z.transmit p x ↔
      ∀ n, (compress R _).map f = x n := by
  rw [h.iff_chart, chart_integral _ _ _ (R.integral_evalLat f)]
  refine forall_congr' fun n => ?_
  rw [← render_compress, h.level_tower]
  exact ⟨render_injective _, congrArg (render _)⟩

lemma Synced.zero (h : Synced p x) (e : z.transmit p x = 0) (n : ℕ) : x n = 0 := by
  rw [← (h.iff_compress z 0).mp (by rw [Functor.map_zero, Functor.map_zero, e]), Functor.map_zero]

end Viewport
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
