module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.CoatModel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full

/-!
# A testing cover

Produce the cover of the square on which H¹ classes match up and
to which the special graph lifts, using compatibility of arithmetic
H¹ transport with evaluation of paths.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar


open QP hiding B

section

attribute [local instance] prod_conn PathConnectedSpace.of_locallyPathConnectedSpace

variable {C D E : QP K} {σ : K →+* K}

lemma cx_map (d : D ⟶ C) {x : PtsK D} {z}
    (h : d.hom.app (.id K) x = z) :
    d.hom.app cx (toCx x) = toCx z := by
  subst z; exact d.hom.naturality cx rfl x

abbrev evalProjected {m : ℕ} (d : D ⟶ C) (a : Hm C m) {x y : PtsK D} {z}
    (hx : d.hom.app (.id K) x = z) (hy : d.hom.app (.id K) y = z)
    (p : PathQ (toCx x) (toCx y)) :=
  evalLoop (along d p (cx_map d hx) (cx_map d hy)) a

def twist (s : Step C.space σ) (d : D ⟶ C) : D.bc σ ⟶ C :=
  d.bc σ ≫ ⟨s.hom⟩

lemma twist_spin (s : Step C.space σ) (d : D ⟶ C) {x : PtsK D} {z}
    (h : d.hom.app (.id K) x = z) :
    (twist s d).hom.app (.id K) (spin σ x) = s.run z := by
  subst z
  exact (congrArg (s.hom.app _) (spin_nat ..)).trans (spin_run ..)

variable {m : ℕ}

/-- Compatibility needed of arithmetic action, for making a Tie. -/
structure Stable (s : Step C.space σ) (T : (Hm C m).Hom (Hm C m)) : Prop where
  kill {D : QP K} (d : D ⟶ C) (a : Hm C m) (h : pb d a = 0) :
    pb (twist s d) (T a) = 0
  agree {D : QP K} (d : D ⟶ C) (a : Hm C m)
    (deg : (Hm C m).Deg 1 a) (h : pb d a = 0)
    {x y : PtsK D} {z} (hx : d.hom.app (.id K) x = z) (hy : d.hom.app (.id K) y = z) (p q) :
    evalProjected d a hx hy p =
      evalProjected (twist s d) (T a) (twist_spin s d hx) (twist_spin s d hy) q

def degreeOne (C : QP K) (m : ℕ) : Set (Hm C m) :=
  {a | (Hm C m).Deg 1 a}

def differences (C : QP K) (m : ℕ) (T : (Hm C m).Hom (Hm C m)) :
    Set (Hm (C.prod C) m) :=
  (fun a => pb (prodFst C C) a - pb (prodSnd C C) (T a)) '' degreeOne C m

def Matches (C : QP K) (m : ℕ) (T : (Hm C m).Hom (Hm C m)) (e : E ⟶ C.prod C) : Prop :=
  ∀ a, (Hm C m).Deg 1 a →
    pb e (pb (prodFst C C) a) = pb e (pb (prodSnd C C) (T a))

variable {s : Step C.space σ} {d : D ⟶ C} {e : E ⟶ C.prod C}
variable {T : (Hm C m).Hom (Hm C m)}

lemma track_matches (t : TracksAll e (differences C m T)) : Matches C m T e := by
  intro a deg
  rw [← sub_eq_zero, ← map_sub]
  exact t.pull_zero ⟨a,deg,rfl⟩
    (((pb _).deg₀ deg).sub ((pb _).deg₀ (T.deg₀ deg)))

lemma cross_kills (h : Stable s T) (r : TracksAll d (degreeOne C m)) :
    ∀ a ∈ differences C m T, pb (crossMap s d) a = 0 := by
  rintro _ ⟨a,deg,rfl⟩
  have k : pb d a = 0 := r.pull_zero deg deg
  rw [map_sub, ← pb_comp, ← pb_comp]
  change pb (prodFst .. ≫ d) a - pb (prodSnd .. ≫ twist s d) (T a) = 0
  rw [pb_comp,pb_comp,k,h.kill d a k,map_zero,map_zero,sub_self]

lemma cross_diag (s : Step C.space σ) {x : PtsK D} {z} (hx : d.hom.app (.id K) x = z) :
    (crossMap s d).hom.app cx (toCx x,toCx (X := D.bc σ) (spin σ x)) =
      (toCx z,toCx (s.run z)) :=
  Prod.ext (cx_map d hx) (cx_map _ (twist_spin s d hx))

lemma cross_path (h : Stable s T) (r : TracksAll d (degreeOne C m))
    {x y : PtsK D} {z}
    (hx : d.hom.app (.id K) x = z) (hy : d.hom.app (.id K) y = z) (p) :
    ∀ a ∈ differences C m T, evalLoop
      (along (crossMap s d) p (cross_diag s hx) (cross_diag s hy)) a = 0 := by
  rintro _ ⟨a,deg,rfl⟩
  rw [map_sub,sub_eq_zero,
    eval_along p (cross_diag s hx) (cross_diag s hy) (prodFst ..) a rfl,
    eval_along p (cross_diag s hx) (cross_diag s hy) (prodSnd ..) (T a) rfl]
  induction p using Quotient.inductionOn with
  | _ p =>
    exact h.agree d a deg (r.pull_zero deg deg) hx hy
      (.mk (p.map ((prodFst D (D.bc σ)).hom.continuous_app cx)))
      (.mk (p.map ((prodSnd D (D.bc σ)).hom.continuous_app cx)))

lemma toCx_injective : Function.Injective (toCx (X := E)) := by
  intro x y h
  exact Sch.support_injective ((Sch.support_map cx rfl x).symm.trans
    ((congrArg _ h).trans (Sch.support_map cx rfl y)))

lemma tie_of_track [ConnectedSpace (pts C)] (h : Stable s T)
    (r : TracksAll d (degreeOne C m)) (t : TracksAll e (differences C m T)) :
    Tie s d e := by
  have := r.connected
  have := (conn_iff D).mp r.connected
  have := (conn_iff (D.bc σ)).mpr (D.space.connected_bc_algClosed σ)
  obtain ⟨u,w⟩ := track_factor t (cross_kills h r)
  refine ⟨u,w,fun x y hy => toCx_injective ?_⟩
  rw [toCx,toCx, ← u.hom.naturality, ← u.hom.naturality]
  exact track_same t w (PathQ.some ..) (cross_diag s hy) (cross_diag s rfl)
    (cross_path h r hy rfl _)

end

/-- Generic-fiber Chern test. -/
def Balanced (m : ℕ) (p : Pur m) (C : QP K) {σ : K →+* K} (s : Step C.space σ)
    (T : (Hm C m).Hom (Hm C m)) (a b : ℕ) : Prop :=
  ∀ (d : Decor (C := C) s) {E} (e : E ⟶ C.prod C), Matches C m T e →
    pb e (p.ch _ (d.line a b)) = 0

variable {f : Fr} {C : QP f.R}
variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "G" => C.bc f.gen

variable (pur : Pur ℓ) (ne : ℓ ≠ f.p)
include pur ne

lemma testing (n : ℕ)
    [ConnectedSpace (pts G)]
    {w : Set (Hm G (ℓ^n))} (fin : w.Finite) :
    ∃ (D : QP f.R) (d : D ⟶ C),
      IsFinite d.hom.scheme.left ∧ Etale d.hom.scheme.left ∧
      TracksAll (d.bc f.gen) w := by
  obtain ⟨X,u,t⟩ := exists_trackingAll fin
  have c : IsCoat ℓ u := t.isCoat n (by intro x; simp [nsmul_eq_mul])
  obtain ⟨D,d,e,p,q,h,-⟩ := pur.coat_model ne c
  exact ⟨D,d,p,q,track_transport e h t⟩

/-- End of reduction of compact scalar congruence to generic cohomology. -/
theorem total_test (n : ℕ) (p : Pur (ℓ^n))
    [ConnectedSpace (pts G)] [Finite (Hm G (ℓ^n))]
    (proj : C.Proj) (dim : C.Dim 1)
    (s : Step C.space f.σR)
    {T : (Hm G (ℓ^n)).Hom (Hm G (ℓ^n))}
    (stable : Stable (gen s) T)
    {a b : ℕ} (bal : Balanced _ p G (gen s) T a b) :
    Finite (Cold s) ∧
      (Nat.card (Cold s) : ZMod (ℓ^n)) + a + b * f.q = 0 := by
  have : ConnectedSpace (pts ((C.prod C).bc f.gen)) :=
    prod_conn (X := G) (Y := G)
  have fin := Set.toFinite (degreeOne G (ℓ^n))
  have w : (differences G (ℓ^n) T).Finite := fin.image _
  obtain ⟨D,d,_,_,r⟩ := testing pur ne n fin
  obtain ⟨E,e,_,_,t⟩ := testing (C := C.prod C) pur ne n w
  have := t.connected
  have c := (conn_iff G).mp inferInstance
  obtain ⟨dec⟩ := decor_exists c proj dim s
  refine dec.congr_test proj dim c ((conn_iff _).mp r.connected) ((conn_iff _).mp t.connected)
    (d := d) (e := e) (tie_of_track stable r t) (NeZero.pos _) (p.radical ?_).some
  rw [← p.pb_ch]
  exact bal _ _ (track_matches t)

end BSD.Weight.Scalar

namespace BSD.Weight.Scalar

variable {C E : QP K} {σ : K →+* K} {m : ℕ}

open QP hiding B

/-- Sufficient input for the Chern test: the identity of the diagonal
class on a matching cover. -/
lemma balanced_of_cycle [ConnectedSpace (pts C)]
    (dim : C.Dim 1) (s : Step C.space σ)
    (p : Pur m) (T : (Hm C m).Hom (Hm C m))
    (r χ : ZMod m)
    (diag : ∀ {E} (e : E ⟶ C.prod C), Matches C m T e → ∀ x : PtsK C,
      let P := p.cycle (mark_codim dim x)
      let Q := p.cycle (mark_codim dim (s.run x))
      pb e (p.cycle (diagonal_codim dim)) =
        pb e (pb (prodFst _ _) P) + (χ - r) • pb e (pb (prodSnd _ _) Q))
    {a b : ℕ} (ha : (a : ZMod m) = -1) (hb : (b : ZMod m) = r - χ) :
    Balanced m p C s T a b := by
  intro d E e h
  have := prod_conn (X := C) (Y := C)
  rw [Decor.line, p.mul_ch,p.mul_ch,p.pow_ch,p.pow_ch,
    p.cut_ch _ d.diag_cut (diagonal_codim dim),
    ← p.pb_ch, ← p.pb_ch,
    p.cut_ch _ d.fst_cut (mark_codim dim _), p.cut_ch _ d.snd_cut (mark_codim dim _),
    map_add,map_add,map_nsmul,map_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod m) a, ← Nat.cast_smul_eq_nsmul (ZMod m) b,ha,hb,
    diag e h d.point, neg_one_smul, sub_smul, sub_smul]
  abel

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
