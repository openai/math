module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Motion

/-!
# Square crests of a partial motion

We take the additive maps given by a motion on evaluated charts
of square boxes. Each packaged map acts on one coordinate from
a source box total space and writes to one in the target. As the
motion increments, the coordinate changes. Thus the matching
square identities of the motion turn into identities involving
homogeneous shifts.

Main consequences:
* `crest_seam`: transport of shift images at agreed seam costs;
* `crest_lifts`: surrounding larger boxes and shift laws on them.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Log Current Patch Patch.Space

namespace Glint

universe u

variable {T I : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {D : Type*} [Category* D] (F : D ⥤ AddCommGrpCat.{u})
  {D' : Type*} [Category* D'] (F' : D' ⥤ AddCommGrpCat.{u})
  {W X : Sh I T D} {Y Z : Sh I T D'} {a b : T}

/-- After taking charts, arrow at a pair. -/
abbrev Hom (X : Sh I T D) (Y : Sh I T D') (a b : T) :=
  (Across.charts I F).obj (X.obj a) ⟶ (Across.charts I F').obj (Y.obj b)

abbrev here {Y : Sh I T D} (u : X ⟶ Y) (a) : Hom F F X Y a a :=
  (Across.charts I F).map (u.app a)

abbrev there {a a' : T} (X : Sh I T D) (h : a ≤ a') : Hom F F X X a a' :=
  (Across.charts I F).map (X.map (homOfLE h))

/-- The one-coefficient total-space map. -/
def run (g : Hom F F' X Y a b) (c : Chart I) :
    test X F →+ test Y F' :=
  (testWrite Y F' b c).comp ((g.app c).hom.comp (testRead X F a c))

lemma run_apply (g : Hom F F' X Y a b) (c z) :
    run F F' g c z = testWrite Y F' b c (g.app c (testRead X F a c z)) :=
  rfl

lemma run_ext {g h : Hom F F' X Y a b}
    (e : ∀ c z, run F F' g c z = run F F' h c z) : g = h := by
  ext c x
  obtain ⟨z,rfl⟩ := testRead_surjective X F a c x
  exact testWrite_injective Y F' b c (e c z)

lemma run_pre (u : W ⟶ X) (g : Hom F F' X Y a b) (c z) :
    run F F' (here F u a ≫ g) c z = run F F' g c (testNat u F z) := by
  rw [run_apply, run_apply, testRead_nat]
  rfl

lemma run_post (v : Y ⟶ Z) (g : Hom F F' X Y a b) (c z) :
    run F F' (g ≫ here F' v b) c z = testNat v F' (run F F' g c z) := by
  rw [run_apply, run_apply, testNat_write]
  rfl

lemma run_naturality {u : W ⟶ X} {v : Y ⟶ Z}
    {g : Hom F F' W Y a b} {h : Hom F F' X Z a b}
    (eq : here F u a ≫ h = g ≫ here F' v b) (c z) :
    run F F' h c (testNat u F z) = testNat v F' (run F F' g c z) := by
  rw [← run_pre, ← run_post, eq]

private lemma shift_write (d : Cut T) (c : Chart I) (z) :
    (test X F).shift d (testWrite X F a c z) =
      testWrite X F (a + d) c
        (F.map ((X.map (homOfLE (le_add_of_nonneg_right d.2))).app c) z) := by
  rw [← testMap_inc, testMap_write _ _ rfl]
  rfl

lemma run_move {d e : Cut T} {a' b' : T} (ha : a + d = a') (hb : b + e = b')
    {g : Hom F F' X Y a b} {h : Hom F F' X Y a' b'}
    (eq : there F X ((le_add_of_nonneg_right d.2).trans ha.le) ≫ h =
      g ≫ there F' Y ((le_add_of_nonneg_right e.2).trans hb.le))
    (c z) :
    run F F' h c ((test X F).shift d z) =
      (test Y F').shift e (run F F' g c z) := by
  subst a' b'
  rw [run_apply, run_apply, shift_write, testRead_shift _ _ rfl]
  exact congrArg (testWrite Y F' _ c)
    (ConcreteCategory.congr_hom (NatTrans.congr_app eq c) (testRead X F a c z))

lemma run_across {r} (f : Across (Across.charts I F) (Across.charts I F') X Y r)
    {d e : Cut T} {a' b' : T} (ha : a + d = a') (hb : b + e = b')
    (h : r a b) (k : r a' b') (c z) :
    run F F' (f.app a' b' k) c ((test X F).shift d z) =
      (test Y F').shift e (run F F' (f.app a b h) c z) :=
  run_move F F' ha hb (f.naturality _ _ h k) c z

end Glint

namespace Panel
variable {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ)

abbrev Move := Motion P.M P'.M σ.n P.B P'.B P.F P'.F

abbrev Sq (σ : Bench p) (r : MatchRel p σ.I) (m m' : ℝ≥0) :=
  Corners r (σ.square m) (σ.square m')

variable {r} (f : Move P P' r)
  {m m' : ℝ≥0} {a b : σ.Tw} (h : Sq σ r m m' a b) (c : Chart σ.I)

def spotAcross : Across (Across.charts σ.I P.F) (Across.charts σ.I P'.F)
    (slot P m) (slot P' m') (Sq σ r m m') :=
  f.qslot _ _

def spot (h : Sq σ r m m' a b) :
    Glint.Hom P.F P'.F (slot P m) (slot P' m') a b :=
  (spotAcross P P' f).app a b h

def crest (h : Sq σ r m m' a b) (c : Chart σ.I) : Box P m →+ Box P' m' :=
  Glint.run P.F P'.F (spot P P' f h) c

lemma crest_move {d e : Cut σ.Tw} {a' b' : σ.Tw}
    (ha : a + d = a') (hb : b + e = b') (k : Sq σ r m m' a' b') (z) :
    crest P P' f k c ((Box P m).shift d z) =
      (Box P' m').shift e (crest P P' f h c z) :=
  Glint.run_across P.F P'.F (spotAcross P P' f) ha hb h k c z

def narrow {n : ℝ≥0} (e : n ≤ m) : slot P m ⟶ slot P n :=
  QSlot.res P.X _ _ (restr P e)

lemma spot_narrow {n n'} (e : n ≤ m) (e' : n' ≤ m')
    (k : Sq σ r n n' a b) :
    spot P P' f h ≫ Glint.here P'.F (narrow P' e') b =
      Glint.here P.F (narrow P e) a ≫ spot P P' f k :=
  f.qslot_res _ _ _ _ (restr P e) (restr P' e') a b h k

lemma test_narrow {n} (e : n ≤ m) :
    π P e = testNat (narrow P e) P.F :=
  rfl

lemma crest_restrict {n n'} (e : n ≤ m) (e' : n' ≤ m')
    (k : Sq σ r n n' a b) (z) :
    π P' e' (crest P P' f h c z) = crest P P' f k c (π P e z) := by
  rw [test_narrow, test_narrow]
  exact (Glint.run_naturality P.F P'.F (spot_narrow P P' f h e e' k).symm c z).symm

lemma crest_sends {d e : Cut σ.Tw}
    (k : Sq σ r m m' (a - d) (b - e)) (z) :
    ∃ u, (Box P' m').shift e u = crest P P' f h c ((Box P m).shift d z) :=
  ⟨_, (crest_move P P' f k c (sub_add_cancel ..) (sub_add_cancel ..) h z).symm⟩

lemma crest_seam {J} (shape : Shape J r) (E E' : Cut Seam)
    (le : ∀ t ∈ J, E'.val ≤ t • E.val) (z) :
    ∃ u, seam P' m' E' u = crest P P' f h c (seam P m E z) :=
  crest_sends P P' f h c (d := σ.fee E) (e := σ.fee E')
    ((shape.corners _ _).pair_sub h σ.x σ.y E E' le) z

variable (σ) in
lemma square_corner {J} (shape : Shape J r) (hab : r a b)
    (le : (m' : ℝ) ≤ J.lo * m) : Sq σ r m m' a b :=
  (shape.win_corner hab σ.x m m' le).append
    (shape.win_corner hab σ.y m m' le)

private lemma cost_zero (n) :
    (σ.cost n n 0).val = (window p σ.x n).val + (window p σ.y n).val := by
  have : σ.fee 0 = 0 := by
    exact Subtype.ext (_root_.map_zero (Twist.pairHom σ.x σ.y))
  rw [Bench.cost, this, add_zero]
  rfl

private lemma cost_down (a : σ.Tw) (n x y) (E) :
    a + (σ.cost n n 0).val - (σ.cost x y E).val =
      a + (window p σ.x n).val - (window p σ.x x).val +
        (window p σ.y n).val - (window p σ.y y).val - (σ.fee E).val := by
  rw [cost_zero]
  have hc : (σ.cost x y E).val =
    (window p σ.x x).val + (window p σ.y y).val + (σ.fee E).val := rfl
  rw [hc]
  abel

variable (σ) in
private lemma raise {J} (shape : Shape J r) (n : ℝ≥0) (h : Sq σ r m m' a b) :
    Sq σ r m m' (a + (σ.cost n n 0).val) (b + (σ.cost n n 0).val) := by
  rw [cost_zero, ← add_assoc, ← add_assoc]
  have s := shape.corners (σ.square m) (σ.square m')
  exact s.win_add_self (s.win_add_self h _ _) _ _

private lemma crest_full {J} (shape : Shape J r) (n : ℝ≥0) :
    P.Sends P' J n (crest P P' f (raise σ shape n h) c) := by
  intro x y x' y' E E' le z
  apply crest_sends P P' f _ c (d := σ.cost x y E) (e := σ.cost x' y' E')
  rw [cost_down, cost_down]
  have s := shape.corners (σ.square m) (σ.square m')
  apply s.pair_sub _ σ.x σ.y E.val E'.val fun t ht => (le t ht).2.2
  have turn (t : ℝ) (v v' : ℝ≥0) (h : (v' : ℝ) - n ≤ t * (v - n : ℝ)) :
      t * (n - v : ℝ) ≤ (n : ℝ) - v' := by
    linarith
  apply s.win_add_sub _ _ _ _ _ _ fun t ht => turn t y y' (le t ht).2.1
  exact s.win_add_sub h _ _ _ _ _ fun t ht => turn t x x' (le t ht).1

private lemma crest_lift_aux {J} (shape : Shape J r) (n : ℝ≥0) {u v : ℝ≥0}
    (le : (v : ℝ) ≤ J.lo * u) (hn : m ≤ u) (hn' : m' ≤ v) :
    ∃ g j : Box P u →+ Box P' v,
      P.Sends P' J n g ∧
      (∀ z, g (P.shift _ n n 0 z) = P'.shift _ n n 0 (j z)) ∧
      (∀ z, P'.π hn' (j z) = crest P P' f h c (P.π hn z)) :=
  have k := square_corner σ shape h.top le
  ⟨_,crest P P' f k c,crest_full P P' f k c shape n,
    crest_move P P' f k c rfl rfl (raise σ shape n k), crest_restrict P P' f k c hn hn' h⟩

lemma crest_lifts {J} (shape : Shape J r) {α : ℝ≥0} (ha : 0 < α) (ha' : (α : ℝ) ≤ J.lo) :
    P.Lifts P' J α (crest P P' f h c) := by
  intro n hn hn'
  have le : ((2*n : ℝ≥0) : ℝ) ≤ J.lo * ((3*n/α : ℝ≥0) : ℝ) := by
    have : (0 : ℝ) < α := by exact_mod_cast ha
    push_cast
    calc
      _ ≤ (α : ℝ) * (3*n/α) := by
        rw [mul_div_cancel₀ _ this.ne']
        gcongr
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right ha' (by positivity)
  apply crest_lift_aux P P' f h c shape
  exact le

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
