module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Scheme
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Portrait.Gaze
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stylus.Bend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Firm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Molt


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory P3.Vol BSD.Bound

namespace Motion
namespace Funnel

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {J D : Type}
variable (G : EdgeKit W D)
variable {P Q : PMBase W (J × D)} {A B E : Base W J}

variable {O : Stylus J}
variable {X Y : E.FCat D}

lemma follow (r : E.Change id A) (t : A.Change id B)
    {s : J → Log.Shape} (hs : A.Static s) (a : (G.raw E).Hom X X) :
    (G.pullRaw t).edge (G.copies hs ((G.pullRaw r).edge a)) =
      G.copies (t.static hs) ((G.pullRaw (r.trans t)).edge a) := by
  refine (G.pullRaw_tensor A.scalarRight B.scalarRight t t.scalar t
    ((G.pullRaw r).edge a) (G.mask A.scalar hs)).trans ?_
  rw [G.pullMask, G.pullRaw_trans]

variable [CostLinear ℝ C]

/-- On the screen the matrix intertwines edges reindexed from the anchor base E. -/
def Reports (F : Funnel P id O A) (r : E.Change id A)
    (a : (G.raw E).Hom X X) (b : (G.raw E).Hom Y Y)
    {m : PMMF W Y.n X.n} (pm : P.Good m) : Prop :=
  (G.raw A).Equivar (F.send pm)
    (G.copies F.size ((G.pullRaw r).edge a)) (G.copies F.size ((G.pullRaw r).edge b))

/-- Change of stylus at a sufficiently lower precision. Here P, Q may differ
too: just assume the _same_ input matrix is good for both. -/
lemma report
    (F : Funnel P id O.flat A) (K : Funnel Q id O B)
    (r : E.Change id A) (t : A.Change id B)
    (refund : G.Resolute)
    (ρ : Stylus.Roll W O)
    (loss : ∀ j, B.prec j ≤ A.prec j - O.loss ρ.fee j)
    (a : (G.raw E).Hom X X) (b : (G.raw E).Hom Y Y)
    {m : PMMF W Y.n X.n} (pm : P.Good m) (qm : Q.Good m)
    (h : F.Reports G r a b pm) :
    K.Reports G (r.trans t) a b qm := by
  obtain ⟨g, hg, step⟩ := G.mix F.size F.size ρ.mix (Moderate.const _ 1) ρ.bound
    (a := (G.pullRaw r).edge a) (b := (G.pullRaw r).edge b) (f := F.send pm) h
  have w := refund t K.strict (O.loss ρ.fee) loss (g := g) (f := K.send qm)
    (fun p => Matrix.ext fun ⟨x, u⟩ ⟨y, v⟩ => (step p x y u v).trans
      (ρ.works p.1 u v (entire P pm p x y)).symm)
    hg
  rw [follow, follow] at w
  exact w

end Funnel

namespace Ray

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} (R : Ray W)

/-- Pay more, keeping the jet parameters, edge kit and chamber. -/
def boost (k : ℕ) : Ray W :=
  { R with
    prec := fun n => R.prec n + k * (R.O.order n + 1)
    budget := by
      simp only [Nat.cast_add, Nat.cast_mul]
      exact R.budget.add ((ExpLin.const ..).mul (R.order.add (ExpLin.const ..)))
    ample := fun n => le_add_right (R.ample n)
  }

lemma boosted (k n : ℕ) : R.prec n ≤ (R.boost k).prec n := Nat.le_add_right ..

lemma boost_row (s : Region W) (k : ℕ) :
    ((R.boost k).row s).Change id (R.row s) :=
  ⟨Poly.refl _, le_rfl, fun _ => ⟨rfl, fun n => Nat.cast_le.mpr (R.boosted k n)⟩⟩

lemma boost_loss (s : Region W) {fee : ℝ} {k : ℕ} (hk : fee ≤ k) (n : ℕ) :
    (R.row s).prec n ≤ ((R.boost k).row s).prec n - (R.optic false).loss fee n := by
  change (R.prec n : ℝ) ≤ ((R.prec n + k * (R.O.order n + 1) : ℕ) : ℝ)
    - fee * ((R.O.order n : ℝ) + 1)
  rw [le_sub_iff_add_le, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (by positivity))

lemma boost_stride (k : ℕ) : R.stride 1 ≤ (R.boost k).stride 1 :=
  fun n => Nat.mul_le_mul (R.boosted k n) (Nat.sqrt_le_sqrt (R.boosted k n))

lemma boost_floor {j k : ℕ} (h : j ≤ k) : Rise.const lamp j ≤ (R.boost k).stride 1 := by
  intro n
  refine h.trans (le_trans ?_ (Lens.testDepth_ge ((R.boost k).prec n)))
  exact le_add_left (Nat.le_mul_of_pos_right k (Nat.succ_pos _))

end Ray
end Motion

namespace Epoch.Portrait
open Motion

variable {e : Epoch} {s : Finset ℝ} {R : Ray e.R.W.arch} {h : e.Covers R.G s}
variable (X Y : e.Portrait R h)
variable {d t t' : Rise lamp} {f : X.home.y ⟶ Y.home.y}

lemma seat_forward (hf : Forward f) : Forward (X.seat Y f) :=
  hf.map (PCat.reindex (R.fundChange.can e s))

/-- The chamber cut on forward arrows. -/
abbrev glance (bi : Bool) (hf : Forward f) (d : Rise lamp) : X.sky bi d ⟶ Y.sky bi d :=
  (X.gauge bi).cut _ _ (X.seat Y f) ((X.gauge bi).ok_of_del (X.seat_forward Y hf).del)

lemma glance_square (bi : Bool) (hf : Forward f) (hd : R.stride 1 ≤ d) :
    X.skyπ bi d (R.stride 1) ≫ X.glance Y bi hf (R.stride 1) =
    X.glance Y bi hf d ≫ Y.skyπ bi d (R.stride 1) := by
  have hs : (X.gauge bi).Stable (R.charge 1) (R.charge 1) (X.seat Y f) :=
    Precision.stable_forward (X.seat_forward Y hf) le_rfl zero_lt_one fun i => by
      change 1 * (R.depth i.1 : ℝ) * 1 ≤ (R.depth i.1 : ℝ)
      rw [one_mul, mul_one]
  exact (hs.stable (d.cab R.t)).trans ((X.gauge bi).cut_π hs.ok (Rise.cab_le _ hd)).symm

def ClearView (bi : Bool) (hf : Forward f) (g : X.Lit d t) (g' : Y.Lit d t') : Prop :=
  (h.jet bi).Equivar (X.glance Y bi hf d) (X.flare bi g) (Y.flare bi g')

/-- Project equivariance down (like Portrait.inter). -/
lemma lower (hf : Forward f) (g : X.Lit d t) (g' : Y.Lit d t')
    (hd : R.stride 1 ≤ d) (p : X.ClearView Y false hf g g') :
    R.Safe (e.region s) X.pulse.on Y.pulse.on ((e.region s).read hf) := by
  refine (h.fire_test_iff false X.pulse.on Y.pulse.on ((e.region s).read hf)).mp ?_
  change (h.jet false).Equivar (X.glance Y false hf (R.stride 1))
    (X.look false 1) (Y.look false 1)
  have := X.skyπ_split false hd
  apply (X.pulse_flare false g hd).cancel_left.mp
  rw [X.glance_square Y false hf hd]
  exact p.comp (Y.pulse_flare false g' hd)

lemma stride_flare (bi : Bool) (g : X.Lit (R.stride 1) t) :
    X.flare bi g = X.look bi 1 :=
  (h.jet bi).square_id_iff.mp (X.pulse_flare bi g le_rfl)

/-- At lit stride, a clear view from the bilateral test. -/
lemma upper (hf : Forward f) (g : X.Lit (R.stride 1) t) (g' : Y.Lit (R.stride 1) t')
    (p : X.pulse.Inter Y.pulse f) :
    X.ClearView Y true hf g g' := by
  unfold ClearView
  rw [X.stride_flare, Y.stride_flare]
  exact (X.look_test Y f 1 1).mp (p.test (PCat.pStable_forward hf 1))

abbrev glanceRep (bi : Bool) (hf : Forward f) (d : Rise lamp) :=
  (X.gauge bi).cutRep (d.cab R.t) (d.cab R.t) (X.seat Y f)
    ((X.gauge bi).ok_of_del (X.seat_forward Y hf).del)

/-- Compute on representatives from the common exact actions. -/
lemma clear_iff (bi : Bool) (hf : Forward f) (g : X.Lit d t) (g' : Y.Lit d t') :
    X.ClearView Y bi hf g g' ↔
      (h.smoke bi).Reports R.G h.shine (X.glint g).val (Y.glint g').val
        (X.glanceRep Y bi hf d).good :=
  (h.smoke bi).arrow_iff R.G
    ((h.whorl bi).edge (X.glint g)) ((h.whorl bi).edge (Y.glint g'))
    (X.glanceRep Y bi hf d)

abbrev amplify (k : ℕ) : e.Portrait (R.boost k) h := ⟨X.q, X.A⟩

/-- Bend at a common prefix. The two cut representatives in the proof
have definitionally the same underlying PM matrix. The two source
glints are also definitionally the same (and likewise target). -/
lemma bend_view (hf : Forward f) (g : X.Lit d t) (g' : Y.Lit d t')
    (ρ : Stylus.Roll e.R.W.arch (R.optic false))
    {k : ℕ} (hk : ρ.fee ≤ k)
    (p : (X.amplify k).ClearView (Y.amplify k) true hf g g') :
    X.ClearView Y false hf g g' := by
  rw [clear_iff] at p ⊢
  exact Funnel.report R.G (O := R.optic false)
    (h.smoke (R := R.boost k) true) (h.smoke false)
    (h.shine (R := R.boost k)) (R.boost_row (e.region s) k)
    h.resolute ρ (R.boost_loss (e.region s) hk)
    (X.glint g).val (Y.glint g').val
    ((X.amplify k).glanceRep (Y.amplify k) true hf d).good
    (X.glanceRep Y false hf d).good
    p

lemma safe_of_amplify (hf : Forward f)
    (p : ∀ k, (X.amplify k).pulse.Inter (Y.amplify k).pulse f) :
    R.Safe (e.region s) X.pulse.on Y.pulse.on ((e.region s).read hf) := by
  obtain ⟨ρ⟩ := (R.optic false).roll e.R.W.arch
  let k := ⌈ρ.fee⌉₊ ⊔ (X.threshold ⊔ Y.threshold)
  let d := (R.boost k).stride 1
  have fee : ρ.fee ≤ k := (Nat.le_ceil _).trans (Nat.cast_le.mpr le_sup_left)
  have g : X.Lit d (X.high d) := X.lit (R.boost_floor (le_sup_of_le_right le_sup_left)) le_rfl
  have g' : Y.Lit d (Y.high d) := Y.lit (R.boost_floor (le_sup_of_le_right le_sup_right)) le_rfl
  exact X.lower Y hf g g' (R.boost_stride k)
    (X.bend_view Y hf g g' ρ fee
      ((X.amplify k).upper (Y.amplify k) hf g g' (p k)))

end Epoch.Portrait

namespace Epoch
open Motion

/-- Forward arrows intertwining the pro-actions for all covering rays
also pass the positive test (including chart tests). -/
public theorem loft (e : Epoch) {s : Finset ℝ}
    (hs : e.Zone s) (q : ℝ → ℝ)
    {A B : Short s} {f : (e.plasma hs q).obj A ⟶ (e.plasma hs q).obj B}
    (H : ∀ (R : Ray e.R.W.arch) (h : e.Covers R.G s),
      (e.pulse R h (q A.val.root) A).Inter (e.pulse R h (q B.val.root) B) f)
    (hf : Forward f)
    (R : Ray e.R.W.arch) (h : e.Covers R.G s) :
    R.Safe (e.region s) (e.pulse R h (q A.val.root) A).on
      (e.pulse R h (q B.val.root) B).on ((e.region s).read hf) :=
  Portrait.safe_of_amplify (R := R) (h := h) ⟨q A.val.root, A⟩ ⟨q B.val.root, B⟩ hf
    (fun k => H (R.boost k) h)

end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
