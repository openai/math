module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Mill
public import OAI.NumberTheory.BirchSwinnertonDyer.Tag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree

/-!
# The finite-place lens

The mill tests lifts of pulse columns at the sensor by masked
congruences of the wire maps. The desired readings on that side are
scalar multiples given by components of the horizontal column
matrix as a function of place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Preadditive P2 P3 SharedCat

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
  {q : Nat.Primes} {S : Sense R q I}
  {v : Page S} {x y : Wrd I} {K : WKey I → Prop}

def satHom (v : Page S) (x y : Wrd I) :
    (v.slot x ⟶ v.slot y) →+ Sat (v.slot x) (v.slot y) 0 where
  toFun := Sat.ofNat
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_comp]

lemma Visible.sum {A : Type*} [Fintype A] {f : A → (v.slot x ⟶ v.slot y)} {M : A → S.TestMat x y}
    (h : ∀ i, Visible K (f i) (M i)) :
    Visible K (∑ i, f i) (∑ i, M i) := by
  change S.Shows _ (satHom v x y (∑ i, f i)) _
  rw [map_sum]
  exact .sum _ fun i _ => h i

lemma Visible.zsmul {f : v.slot x ⟶ v.slot y} {M}
    (h : Visible K f M) (z : ℤ) : Visible K (z • f) (z • M) := by
  change S.Shows _ (satHom v x y (z • f)) _
  rw [map_zsmul]
  exact h.shows.zsmul _

namespace Msg

variable (m : Msg) (v : Page S) (i : I) (c : ℝ)

/-- Last step of the effective map, available on the sensor wire
even without any pins. -/
abbrev tipMatrix (j : m.shape) : Matrix m.shape Unit ℤ := Matrix.single j () 1

abbrev tip (j : m.shape) :=
  readCoeff S v.ps 1 (m.word i c) (m.tipMatrix j)


omit [Finite I] [LinearOrder I] in
lemma tip_avail (j) : (coeffOp 1 (m.word i c) (m.tipMatrix j)).Avail := by
  have e : m.tipMatrix j = (m.word i c).putVec none (fun a => if j = a then 1 else 0) :=
    Matrix.ext fun a _ => Eq.trans (by simp [tipMatrix,Matrix.single]) (WW.putVec_none_apply ..).symm
  rw [e]
  exact WOp.primary_putVec_avail m.A i c _ none

lemma tip_visible (j) (k : K .glob) :
    Visible K (m.tip v i c j) (fun _ => (m.tipMatrix j).castInt _) :=
  .coeff (m.tip_avail i c j) k

lemma tip_res (j) {w} (e : v.Edge w) :
    S.res _ e ≫ m.tip w i c j = m.tip v i c j ≫ S.res _ e := by
  ext t : 2
  exact (heard_atom ((m.tip_avail i c j).ready S) Sense.listens_glob).res_eval e t t (by simp)

variable (d : ℕ) (j : m.shape)

def ray (q : Nat.Primes) (n : ℕ) : LocallyConstant GQ (ZMod (q.val ^ n)) where
  toFun g := PadicInt.toZModPow n (m.column q d g j ())
  isLocallyConstant := (PadicInt.lc_toZModPow n).comp_continuous
    ((m.column_cont ..).matrix_elem j ())

def facet (q : Nat.Primes) (n : ℕ) : LocallyConstant (PhasePlace m.p) (ZMod (q.val ^ n)) where
  toFun w := m.ray d j q n w.transport
  isLocallyConstant := (m.ray d j q n).isLocallyConstant.comp_continuous PhasePlace.continuous_transport


open _root_.Matrix Matrix

lemma facet_eq (q n) (w : PhasePlace m.p) :
    m.facet d j q n w =
      ((m.A.obj.act q w.transport).map (PadicInt.toZModPow n)).mulVec (m.traceVec d q n) j :=
  (PadicInt.toZModPow n).map_mulVec ..

abbrev pixel (q : Nat.Primes) (n : ℕ) (g : GQ) : Matrix Unit Unit (ZMod (q.val ^ n)) :=
  Matrix.of fun _ _ => m.ray d j q n g

abbrev loupe := m.tone v i 1 1 (m.pixel d j q S.n)

variable {m d}

lemma Paid.ray_right (h : m.Paid d) (ne : q ≠ m.p) (n g) {u}
    (e : u ∈ (Place.finite m.p).decomp) :
    m.ray d j q n (g*u) = m.ray d j q n g :=
  congrArg (fun A => PadicInt.toZModPow n (A j ())) (h.column_decomp ne e g)

lemma Paid.facet (h : m.Paid d) (ne : q ≠ m.p) (n) (g : GQ) :
    m.facet d j q n (g • PlaceOver.origin (.finite m.p)) = m.ray d j q n g := by
  let w : PhasePlace m.p := g • PlaceOver.origin (.finite m.p)
  change m.ray d j q n w.transport = _
  rw [← mul_inv_cancel_left g w.transport]
  apply h.ray_right j ne
  rw [← PlaceOver.stabilizer_origin, MulAction.mem_stabilizer_iff, mul_smul,
      Phase.transport_smul_origin, inv_smul_eq_iff]


lemma Paid.note (h : m.Paid d) (ne : q ≠ m.p) (n) :
    m.Note (m.pixel d j q n) :=
  let paint (z : ZMod (q.val ^ n)) : Matrix Unit Unit _ := Matrix.of fun _ _ => z
  ⟨(m.ray d j q n).isLocallyConstant.comp paint,
    fun g _ k => congrArg paint (h.ray_right j ne n g k)⟩

variable {v i}

lemma loupe_visible (h : m.Paid d) (e : m.Ear v i) (k : K (m.key i 0)) :
    Visible K (m.loupe v i d j) (fun g => m.pixel d j q S.n (g i)) :=
  e.visible (by simp) (by simp) (h.note j e.ne S.n) k

lemma assemble (h : m.Paid d) (e : m.Ear v i) :
    ∑ j, (m.loupe v i d j ≫ m.tip v i c j) = m.send S v.ps i c d := by
  refine Visible.eq e.accurate
    (Visible.sum (v := v) fun j => (loupe_visible j h e (scene_pin ..)).comp
      (m.tip_visible v i c j (.inl rfl)))
    (visible_send h e.ne e.listens c (scene_pin ..)) ?_
  intro g _
  ext l ⟨⟩
  simp [Finset.sum_apply, Matrix.sum_apply, tipMatrix, pixel, Matrix.single, Matrix.mul_apply,ray]


end Msg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
