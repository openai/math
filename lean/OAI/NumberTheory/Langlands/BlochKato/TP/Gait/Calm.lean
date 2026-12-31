module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Station.Switch

/-!
# Span under a calm global operator
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Scale Studio CX Fabric.Op REC

section
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J]
  {F : Fabric R (HD I K)}

variable {L : Set (HD I K)} {a b r} {f : Mat F J L r}
  {u : Voice F J a} {v : Voice F J b}

lemma Span.map (h : Span f u v) (strong : Strong pureFees F L) (m : Mat F J ∅ 0)
    (swap : Same pureFees (mcomp (mcut m (Set.empty_subset L)) f)
      (mcomp f (mcut m (Set.empty_subset L)))) :
    Span f (mh m 1 (add_zero _).le u) (mh m 1 (add_zero _).le v) := by
  intro s g eq p
  let m' := mcut m (Set.empty_subset L)
  have changeover : Same pureFees (mcomp g m') (mcomp m' g) :=
    (eq.symm.comp (.refl m')).trans (swap.symm.trans ((Same.refl m').comp eq))
  have cut {a} (u : Voice F J a) :
      see L (mh m 1 (add_zero _).le u) = mh m' 1 (add_zero _).le (see L u) :=
    (mh_mcut ..).symm
  rw [cut,cut, ← LinearMap.comp_apply, ← mh_mcomp,
    changeover.mh_eq strong _ (show b+(s+0) ≤ a by simpa),
    mh_mcomp _ _ _ p (add_zero _).le, LinearMap.comp_apply,h g eq]

lemma Span.act (h : Span f u v) (strong : Strong pureFees F L) (op : F.Op F ∅ 0)
    (swap : ∀ i j, (op.cut (Set.empty_subset L)).comp (f i j) =
      ((f i j).comp (op.cut (Set.empty_subset L))).pay (add_comm ..).le) :
    Span f (fun i => (op.map (add_zero _).le).H 1 (u i))
      (fun i => (op.map (add_zero _).le).H 1 (v i)) := by
  classical
  have act {a} (u : Voice F J a) :
      (fun i => (op.map (add_zero _).le).H 1 (u i)) = mh (diagMatrix J op) 1 (add_zero _).le u :=
    funext fun i => (mh_diagMatrix op _ _ u i).symm
  rw [act,act]
  apply h.map strong
  refine ⟨r+0,le_rfl,(add_comm ..).le,by simp,by simp,?_⟩
  rw [mpay_refl,mcut,mrestrict_diagMatrix]
  ext i j : 1
  rw [mpay_apply,diagMatrix_mcomp_apply,mcomp_diagMatrix_apply]
  exact swap i j

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : Batch} {R : Type} [Ring R] {J : Type} [Fintype J] [DecidableEq J]
  {F : Fabric R (HD I K)}
  {p : Panel K} {d : Desk K} {M : Roll F J} {spin : F.Spin}
  {x y : ℕ} (s : Station p d M spin)

include s

lemma Station.act (ne : x ≠ y) {l k} (dr : Drive l k)
    {u v} (h : d.Match M x y l k u v) (op : F.Op F ∅ 0)
    (calm : M.Calm d.S op) :
    d.Match M x y l k (fun i => (op.map (add_zero _).le).H 1 (u i))
      (fun i => (op.map (add_zero _).le).H 1 (v i)) :=
  let e := dr.envoy I d.S ne
  h.act (s.strong e) op (calm e)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
