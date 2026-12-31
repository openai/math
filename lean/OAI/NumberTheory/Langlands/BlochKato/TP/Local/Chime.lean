module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Act
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stalk

/-!
# Carillons and Chimes: jump operators and scalar clock calibration
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
section
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric

namespace Local

variable {F} {G : Globe} {n : Pin →+o D}

namespace Act

/-- Through-reading contact as an operator law. -/
def Taylor (A : Act G F n) (cl : Clear F n) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (U : Spot p) (d : ℝ) (hd : 0 ≤ d)
    (i : ℕ) (a b : Intpt) (u s t : ℝ),
    (U.lens d).ge (b-a) u → 0 ≤ u → s ≤ t → d ≤ (t-s) * u →
    A.pen cl (Focus.win U hd) i (.read b s) * A.pen cl (Focus.win U hd) i (.read a t)
      = A.pen cl (Focus.win U hd) i (.read b s)

/-- Jump law on a focused window (with the stated sector imposed). -/
def Sound (A : Act G F n) (cl : Clear F n) (l : Lit p F (timer p n))
    (k : Focus F n (⊤ : Spot p) K) (J : JumpData p) (U : Sector p) : Prop :=
  l.operator k.allSeen U.ind * J.left (A.pen cl k) =
    l.operator k.allSeen (U.ind * Light.teich J.value) * J.right (A.pen cl k)

/-- Jump as law on full p-windows. -/
def Jump (A : Act G F n) (cl : Clear F n) (l : Lit p F (timer p n)) : Prop :=
  ∀ (d : ℝ) (hd : 0 ≤ d) (J : JumpData p) (U : Sector p),
    (∀ x ∈ U, J.Good d x) → A.Sound cl l (Focus.timed hd) J U


variable {A : Act G F n} {cl : Clear F n} {l : Lit p F (timer p n)}
variable {k : Focus F n (⊤ : Spot p) K} {J : JumpData p} {U : Sector p}

set_option backward.isDefEq.respectTransparency.types false in
theorem Sound.restrict (h : A.Sound cl l k J U) (i : F.Covers K L) :
    A.Sound cl l (k.restrict i) J U := by
  change _ = _ at h
  have e := congrArg (Op.restrictRing i) h
  simp only [map_mul, J.map_left,J.map_right,Op.restrictRing_apply, Lit.operator_restrict] at e
  simp only [A.restrict_pen cl k _ _ i (k.restrict i)] at e
  unfold Sound
  rw [map_mul]
  exact e

omit [IsOrderedAddMonoid D] in
theorem focus_of_guard (hd : 0 ≤ t) (h : F.Guard K (timer p n t)) :
    Focus F n (⊤ : Spot p) K := ⟨_,hd,h⟩

theorem Jump.guard (h : A.Jump cl l) (hd : 0 ≤ t)
    (g : F.Guard K (timer p n t))
    (hg : ∀ x ∈ U, J.Good t x) :
    A.Sound cl l (focus_of_guard hd g) J U :=
  (h t hd J U hg).restrict (Covers.singleton g)

set_option backward.isDefEq.respectTransparency.types false in
theorem Sound.diag (h : A.Sound cl l k J U) (d : D) :
    l.act (k.allSeen d) U.ind * J.left (fun i m => (A.pen cl k i m).diag d) =
      l.act (k.allSeen d) (U.ind * Light.teich J.value) *
        J.right (fun i m => (A.pen cl k i m).diag d) := by
  change _ = _ at h
  have e := congrArg (Op.diagRing d) h
  simpa only [map_mul, J.map_left,J.map_right, Op.diagRing_apply,Lit.operator_diag] using e

theorem Sound.read (h : A.Sound cl l k J U) (bright : A.Bright l) :
    J.left (A.pen cl k) * l.operator k.allSeen U.ind =
      l.operator k.allSeen (Light.teich J.value) *
        (J.right (A.pen cl k) * l.operator k.allSeen U.ind) := by
  have c m := (bright.pen cl k J.i m).operator_comm k.allSeen U.ind
  have x : Commute (J.clip (A.pen cl k)) (l.operator k.allSeen U.ind) :=
    (c _).sub_left (c _)
  have y : Commute (J.left (A.pen cl k)) (l.operator k.allSeen U.ind) :=
    (c _).mul_left ((c _).mul_left x)
  have z : Commute (J.right (A.pen cl k)) (l.operator k.allSeen U.ind) :=
    (c _).mul_left x
  unfold Sound at h
  rw [y.eq,h,z.eq,mul_comm U.ind,map_mul,mul_assoc]

theorem Taylor.guard (h : A.Taylor cl)
    (V : Spot p) (d : ℝ) (hd : 0 ≤ d) (g : F.Guard K (V.stepper n d))
    (i : ℕ) {a b : Intpt} {u s t : ℝ}
    (ge : (V.lens d).ge (b-a) u) (hu : 0 ≤ u) (hst : s ≤ t) (cost : d ≤ (t-s) * u)
    {W : Spot p} (k : Focus F n W K) :
    A.pen cl k i (.read b s) * A.pen cl k i (.read a t) =
      A.pen cl k i (.read b s) := by
  have e := congrArg (Op.restrictRing (Covers.singleton g)) (h p V d hd i a b u s t ge hu hst cost)
  simpa only [map_mul,Op.restrictRing_apply,A.restrict_pen cl _ _ _ _ k] using e

end Act
end Local
end

namespace Local

open Function Studio DC Studio.Fabric Filter

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

/-- Compatible deployments with all finite coefficients. -/
structure Carillon (S : Spools R D) (n : ℕ → Pin →+o D) (G : ℕ → Globe) where
  act : ∀ i M, Act (G i) (S.F M) (n i)
  clear : ∀ i M, Clear (S.F M) (n i)
  natural (i) {M N : Coef} (f : M →+ N) (x : (G i).S) :
    (S.map f).comp ((act i M).run x) = ((act i N).run x).comp (S.map f)
  comm {i j} : i ≠ j → ∀ (M x y), Commute ((act i M).run x) ((act j M).run y)

def PPrimary (p : ℕ) (M : Coef) : Prop := ∃ n : ℕ, ∀ x : M, p^n • x = 0

lemma primary_of_kill {p : ℕ} {M : Coef} (h : ∀ x : M, p • x = 0) :
    PPrimary p M := ⟨1, by simpa⟩

variable {S : Spools R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}

/-- Ambient morphism commutes with all sufficiently late markers on this axis. -/
def Carillon.Free (C : Carillon S n G) (i : ℕ) {M N : Coef}
    (f : (S.F M).A ⟶d (S.F N).A) : Prop :=
  ∀ᶠ j in atTop, ∀ m,
    f.comp ((C.act i M).run ((G i).op j m)) = ((C.act i N).run ((G i).op j m)).comp f

/-- Compatible calibrated actions. -/
structure Chimes (C : Carillon S n G) where
  taylor (i M) : (C.act i M).Taylor (C.clear i M)
  clock : ∀ p [Fact p.Prime] (M), PPrimary p M → Clock p (S.F M) n
  jump (p) [Fact p.Prime] (i M) (h : ∀ x : (M : Coef), p • x = 0) :
    (C.act i M).Jump (C.clear i M) ((clock p M (primary_of_kill h)).lit i)
  inter (p) [Fact p.Prime] (i) {M N} (hm : PPrimary p M) (hn : PPrimary p N)
      {f} (hf : C.Free i f) {a} (t : (S.F M).Carries (S.F N) f a) :
    ((clock p M hm).lit i).Inter ((clock p N hn).lit i) (t.op ∅)

variable {p : ℕ} [Fact p.Prime] {M N : Coef}

omit [IsOrderedAddMonoid D] in
theorem Carillon.free_map (C : Carillon S n G) (i) (f : M →+ N) :
    C.Free i (S.map f) :=
  Eventually.of_forall fun _ _ => C.natural i f _

omit [IsOrderedAddMonoid D] in
theorem Carillon.free_run (C : Carillon S n G) (i j M) (x : (G j).S) :
    C.Free i ((C.act j M).run x) := by
  by_cases h : j = i
  · subst i
    exact ((G j).eventually_commute x).mono fun _ k m => (k m).map (C.act j M).run
  · exact Eventually.of_forall fun _ _ => C.comm h _ _ _

namespace Chimes

variable {C : Carillon S n G} (L : Chimes C)

theorem bright (i j) (h : PPrimary p M) :
    (C.act j M).Bright ((L.clock p M h).lit i) :=
  fun x _ => L.inter _ i h h (C.free_run i j M x)

theorem inter_op (i) (hm : PPrimary p M) (hn : PPrimary p N)
    {f} (hf : C.Free i f) {a} (t : (S.F M).Carries (S.F N) f a) (K) :
    ((L.clock p M hm).lit i).Inter ((L.clock p N hn).lit i) (t.op K) := by
  rw [← t.restrict_op ((S.F N).covers_subset (Set.empty_subset K))]
  exact (L.inter _ i hm hn hf t).restrict _

theorem inter_map (i) (hm : PPrimary p M) (hn : PPrimary p N)
    (f : M →+ N) {a} (t : (S.F M).Carries (S.F N) (S.map f) a) (K) :
    ((L.clock p M hm).lit i).Inter ((L.clock p N hn).lit i) (t.op K) :=
  L.inter_op i hm hn (C.free_map i f) t K

theorem natural (i) (hm : PPrimary p M) (hn : PPrimary p N) (f : M →+ N)
    {K d} (src : (S.F M).Seen (timer p (n i)) K d) (tgt : (S.F N).Seen (timer p (n i)) K d)
    (z : Light p) (x) :
    (S.slot f K d).f ((((L.clock p M hm).lit i).act src z).f x) =
      (((L.clock p N hn).lit i).act tgt z).f ((S.slot f K d).f x) := by
  have t : (S.F M).Carries (S.F N) (S.map f) 0 :=
    fun d => by rw [add_zero]; exact S.goes f d
  exact (L.inter_map i hm hn f t K).diag src tgt z x
