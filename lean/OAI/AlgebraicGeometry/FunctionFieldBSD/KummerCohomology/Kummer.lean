module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Chern
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Hilbert90

/-!
# Kummer and Picard
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations.Picard

variable {X Y : Scheme.{0}} {n m : ℕ}

lemma lineClass_bijective (X : Scheme.{0}) : Bijective (lineClass X) := by
  constructor
  · intro a b e
    obtain ⟨L,rfl⟩ := X.pic_surjective a
    obtain ⟨M,rfl⟩ := X.pic_surjective b
    rwa [lineClass_pic, lineClass_pic, neg_inj, frameEt_eq_iff, ← X.pic_eq] at e
  · intro a
    obtain ⟨L,h⟩ := frameEt_surj (-a)
    exact ⟨_, by rw [lineClass_pic, h, neg_neg]⟩

def lineEquiv (X : Scheme.{0}) : X.Pic ≃+ HU X 1 :=
  AddEquiv.ofBijective (lineClass X) (lineClass_bijective X)

lemma lineEquiv_apply (x : X.Pic) : lineEquiv X x = lineClass X x := rfl

/-- From H¹ of μ_n to Pic, via `lineClass`. -/
def toPic (n : ℕ) (X : Scheme.{0}) : H n X 1 →+ X.Pic :=
  (lineEquiv X).symm.toAddMonoidHom.comp (toU n X 1)

lemma lineClass_toPic (x : H n X 1) :
    lineClass X (toPic n X x) = toU n X 1 x :=
  (lineEquiv X).apply_symm_apply _

lemma toPic_pull (f : X ⟶ Y) (x : H n Y 1) :
    toPic n X (pull n 1 f x) = f.picMap (toPic n Y x) := by
  apply (lineClass_bijective X).1
  rw [lineClass_toPic, ← pullU_lineClass, lineClass_toPic, toU_pull]

lemma toPic_lower (d : m ∣ n) (x : H n X 1) :
    toPic m X (lower d X 1 x) = (n/m) • toPic n X x := by
  apply (lineClass_bijective X).1
  rw [lineClass_toPic, toU_lower, map_nsmul, lineClass_toPic]

lemma kill_toPic (x : H n X 1) : n • toPic n X x = 0 := by
  rw [← map_nsmul, kill, map_zero]

lemma range_toPic (h : Good n X) (x : X.Pic) :
    n • x = 0 ↔ ∃ y, toPic n X y = x := by
  rw [← (lineClass_bijective X).1.eq_iff, map_nsmul, map_zero]
  refine ((les h).mid 1 (lineClass X x)).trans (exists_congr fun y => ?_)
  rw [← lineClass_toPic, (lineClass_bijective X).1.eq_iff]

lemma toPic_zero_iff (h : Good n X) (x : H n X 1) :
    toPic n X x = 0 ↔ ∃ u : HU X 0, conn h (j := 1) rfl u = x := by
  rw [← (lineClass_bijective X).1.eq_iff, map_zero, lineClass_toPic]
  exact (les h).left (i := 0) (j := 1) rfl x

lemma toPic_injective_iff (h : Good n X) :
    Injective (toPic n X) ↔ ∀ u : HU X 0, ∃ v, n • v = u := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro k u
    exact ((les h).right (j := 1) rfl u).mp (k _ ((toPic_zero_iff h _).mpr ⟨u,rfl⟩))
  · intro k x hx
    obtain ⟨u,rfl⟩ := (toPic_zero_iff h x).mp hx
    exact ((les h).right (j := 1) rfl u).mpr (k u)

lemma c1_zero_iff (h : Good n X) (c : X.Pic) :
    c1 h c = 0 ↔ ∃ b, n • b = c := by
  refine ((les h).right (j := 2) rfl (lineClass X c)).trans ?_
  change (∃ x, n • x = _) ↔ _
  rw [(lineClass_bijective X).2.exists]
  simp_rw [← map_nsmul, (lineClass_bijective X).1.eq_iff]

lemma toBr_zero_iff (h : Good n X) (x : H n X 2) :
    toBr n X x = 0 ↔ ∃ c, c1 h c = x := by
  refine ((les h).left (i := 1) (j := 2) rfl x).trans ?_
  exact (lineClass_bijective X).2.exists

lemma toBr_c1 (h : Good n X) (c : X.Pic) :
    toBr n X (c1 h c) = 0 := (toBr_zero_iff h _).mpr ⟨_,rfl⟩

lemma kill_toBr (x : H n X 2) : n • toBr n X x = 0 := by
  rw [← map_nsmul, kill, map_zero]

lemma toBr_lower (d : m ∣ n) (x : H n X 2) :
    toBr m X (lower d X 2 x) = (n/m) • toBr n X x := toU_lower d x

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
