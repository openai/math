module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lagoon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Matches
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MeasureCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Concrete

/-!
# Masks on the bare pond

Phase event projectors on a live bare scalar slot, for any selection of
axes. Support under a seam condition, and redundancy of adding a seam
under a heaviness condition, by the edge operations on windows.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.SharedCat.Events

variable {Ω : Type*} [MeasurableSpace Ω]
variable {C : Type*} [Category* C] [Preadditive C] {X : C}

@[expose] def toMCut (e : Events Ω (End X)) : MCut Ω X where
  cut s := e s
  empty := e.empty
  univ := e.univ
  compl h := e.compl h
  inter h k := (e.inter h k).trans (e.commute _ _)

end BSD.SharedCat.Events

namespace BSD.P4.Sense

open P3 P2 Patch SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I J K : Type}
variable [Finite I]
variable (S : Sense R p I) {ps qs : List (Cut (SBase p I))}
variable {a : J ↪ I}

/-- Enabling condition for masks on pond. -/
@[expose] def Dawn (ps : List (Cut (SBase p I))) (a : J ↪ I) : Prop :=
  ∀ j, QSlot.Nil (S.pond ps) (S.unet.c (a j))

variable {S}

namespace Dawn

variable (h : S.Dawn ps a) {x y : J}

include h

lemma live [Finite J] : QSlot.Live S.mat (PhaseActions.axes p a) ps :=
  fun _ hi => by
    obtain ⟨j,rfl⟩ := (PhaseActions.mem_axes p).mp hi
    exact h j

lemma pair (x y) : QSlot.Live S.mat [S.unet.c (a x), S.unet.c (a y)] ps :=
  fun _ hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl <;> exact h _

lemma res (r : QSlot.Restr S.mat ps qs) : S.Dawn qs a := fun j =>
  let ⟨_,w⟩ := h j
  ⟨_, w.res r⟩

lemma sub (b : K ↪ J) : S.Dawn ps (b.trans a) := fun k => h (b k)

variable [LinearOrder I]

def mask (h : S.Dawn ps a) (t) : MCut (J → Phase p) ((S.pond ps).obj t) :=
  letI : Finite J := Finite.of_injective a a.injective
  ((S.phaseActs.joint a).map (TowerEnd.slot ps h.live)).toMCut.map
    ((evaluation _ _).obj t)

lemma mask_cut [Finite J] (t s) :
    (h.mask t).cut s = (TowerEnd.slot ps h.live (S.phaseActs.joint a s)).app t := by rfl

lemma raise {t u} (f : t ⟶ u) :
    (h.mask t).Twine (h.mask u) ((S.pond ps).map f) := by
  let : Finite J := Finite.of_injective a a.injective
  intro s _
  rw [mask_cut,mask_cut]
  exact (NatTrans.naturality _ f).symm

lemma restrict (r : QSlot.Restr S.mat ps qs) (t) :
    (h.mask t).Twine ((h.res r).mask t) ((QSlot.res _ _ _ r).app t) := by
  let : Finite J := Finite.of_injective a a.injective
  intro s _
  rw [mask_cut,mask_cut]
  exact NatTrans.congr_app (TowerEnd.res_slot _ ps qs h.live r).symm t

lemma cut_sub (b : K ↪ J) {s : Set (K → Phase p)} (m : MeasurableSet s) (t) :
    (h.mask t).cut ((fun z => z ∘ b) ⁻¹' s) = ((h.sub b).mask t).cut s := by
  let : Finite J := Finite.of_injective a a.injective
  let : Finite K := Finite.of_injective b b.injective
  rw [mask_cut, mask_cut, S.phaseActs.joint_sub a b m]
  rfl

lemma cut_pair (ne : x ≠ y) {s : Set (PhasePair p)} (m : MeasurableSet s) (t) :
    (h.mask t).cut ((fun z => (z x,z y)) ⁻¹' s) =
      (S.pondPair (a.injective.ne ne) (h.pair x y) s).app t := by
  let : Finite J := Finite.of_injective a a.injective
  rw [mask_cut, S.phaseActs.joint_pair a ne m]
  rfl

lemma twine_pondAct {i} (l : QSlot.Live S.mat [S.unet.c i] ps) (t c) :
    (h.mask t).Twine (h.mask t) ((S.pondAct i l c).app t) := by
  let : Finite J := Finite.of_injective a a.injective
  intro s _
  rw [mask_cut]
  exact NatTrans.congr_app (S.phaseActs.joint_act_comm a i s c ps h.live l).eq.symm t

open _root_.MeasureTheory MeasureTheory

variable {E : Cut Seam}

omit h in
private lemma pondPair_zero {i j : I} (ne : i ≠ j)
    (l : QSlot.Live S.mat [S.unet.c i, S.unet.c j] ps)
    (hc : E.val.Compact)
    (kill : QSlot.Killed (S.pond ps) (seamCut i j E))
    {s} (m : MeasurableSet s) (no : ∀ z ∈ s, ¬ ∃ d, E.val.Matches z d) :
    S.pondPair ne l s = 0 := by
  have covers : (0 : EdgeProfile p).Covers E s :=
    Filter.Eventually.of_forall fun z hz w => not_lt.mp fun hw =>
      no z hz ⟨_, w, rfl, hw⟩
  let K := R.edgeSystem 0 p S.n S.B ne
  refine testNat_ext fun r => ?_
  refine (K.proj_eq _ l s).symm.trans (Eq.trans ?_ (testNat_zero _).symm)
  exact EdgeOps.proj_zero_of_covers _ m E hc (test_shift_zero _ _ _ kill) covers

lemma support (ne : x ≠ y) (hc : E.val.Compact)
    (kill : QSlot.Killed (S.pond ps) (seamCut (a x) (a y) E)) (t) :
    (h.mask t).Supported {z | ∃ d, E.val.Matches (z x, z y) d} := by
  have m := (E.val.measurableSet_any_matches p).compl
  intro s ms hs
  have sub : s ⊆ (fun z => (z x,z y)) ⁻¹' {z | ∃ d, E.val.Matches z d}ᶜ :=
    fun _ hz => Set.disjoint_left.mp hs hz
  rw [← (h.mask t).of_superset (m.preimage (by fun_prop)) ms sub,
    h.cut_pair ne m, pondPair_zero _ _ hc kill m (fun _ hz => hz)]
  exact Limits.zero_comp

lemma redundant (ne : x ≠ y) (hc : E.val.Compact) {c d : NNReal}
    (hx : QSlot.Killed (S.pond ps) (physPin p (a x) c))
    (hy : QSlot.Killed (S.pond ps) (physPin p (a y) d))
    {s} (ms : MeasurableSet s) (heavy : ∀ z ∈ s, E.val.Heavy c d (z x,z y)) (t) :
    QSlot.inc (S.pond ps) (seamCut (a x) (a y) E) t ≫ (h.mask t).cut s = 0 := by
  have m := E.val.measurableSet_heavy p c d
  have sub : s ⊆ (fun z => (z x,z y)) ⁻¹' {z | E.val.Heavy c d z} :=
    heavy
  rw [← (h.mask t).of_superset (m.preimage (by fun_prop)) ms sub, h.cut_pair ne m, ← Category.assoc]
  have step : QSlot.inc (S.pond ps) (seamCut (a x) (a y) E) t ≫
      (S.pondPair (a.injective.ne ne) (h.pair x y) {z | E.val.Heavy c d z}).app t = 0 :=
    (R.edgeSystem 0 p S.n S.B (a.injective.ne ne)).heavy (h.pair x y) c d hx hy E hc m
      (Filter.Eventually.of_forall fun _ hz => Seam.Heavy.bound hz) _
  rw [step, Limits.zero_comp]

end Dawn
end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
