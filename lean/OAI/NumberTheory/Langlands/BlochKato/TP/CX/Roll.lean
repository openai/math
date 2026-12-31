module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.MatrixOp

/-!
# Transport matrices

An API for coefficient matrices of seam operators (on X or P).
The geometric criterion for valid seams and fees is a parameter `can`.
We keep the basic laws mutually independent for ease of proof/transport.

Orientation: on a cut `seam x y E`, movement is y → x.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Studio Twist Fabric.Op

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}
variable {J L : Type}

/-- Rank-one index, presented in a suitable form for the winding laws. -/
abbrev MonoT := Unit × Unit

variable (I K) in
/-- Admissibility predicate (seam and fee). -/
abbrev Admit := ℕ → ℕ → HS I K → HD I K → Prop

structure Roll (F : Fabric R (HD I K)) (J : Type) where
  move (x y : ℕ) (E : HS I K) (fee : HD I K) : Matrix J J (F.Op F {seam x y E} fee)

namespace Roll

variable {A B : Set (HD I K)}

/-- Movement restricted. -/
def moveAt (M : Roll F J) (x y : ℕ) (E) (fee)
    (h : F.Covers {seam x y E} A) : Matrix J J (F.Op F A fee) :=
  mrestrict (M.move x y E fee) h

theorem moveAt_refl (M : Roll F J) (x y : ℕ) (E) (fee)
    (h : F.Covers {seam x y E} {seam x y E}) :
    M.moveAt x y E fee h = M.move x y E fee :=
  mrestrict_refl ..

theorem mrestrict_moveAt (M : Roll F J) (x y : ℕ) (E) (fee)
    (h : F.Covers {seam x y E} A) (k : F.Covers A B) :
    mrestrict (M.moveAt x y E fee h) k = M.moveAt x y E fee (h.trans k) :=
  mrestrict_mrestrict ..

/-- Movement on a line. -/
def atom (T : Roll F MonoT) (x y : ℕ) (E) (fee) (h : F.Covers {seam x y E} A) :
    F.Op F A fee :=
  T.moveAt x y E fee h ((), ()) ((), ())

/-- Amplification by passive column indices. -/
def right (M : Roll F J) (L : Type) [DecidableEq L] : Roll F (J × L) where
  move x y E fee := mr L (M.move x y E fee)

theorem moveAt_right (M : Roll F J) (L : Type) [DecidableEq L] (x y : ℕ) (E) (fee)
    (h : F.Covers {seam x y E} A) :
    (M.right L).moveAt x y E fee h = mr L (M.moveAt x y E fee h) :=
  mrestrict_mr ..

/-- Compatibility on smaller seams; round trip law. -/
structure Glides [Fintype J] [DecidableEq J] (M : Roll F J) (can : Admit I K) : Prop where
  smaller {x y E G r s u} : can x y E r → can x y G s → G ≤ E →
    ∀ h (p : r ≤ u) (q : s ≤ u),
      mpay (M.moveAt x y E r h) p = mpay (M.move x y G s) q
  flip {x y E r s} : can x y E r → can y x (turn E) s →
    ∀ h (p : 0 ≤ r+s),
      mcomp (M.moveAt y x (turn E) s h) (M.move x y E r) = mpay (mid F _ J) p

/-- Two families of movements commute entrywise for distinct
pairs of axes. -/
def Pass (M : Roll F J) (N : Roll F L) (can : Admit I K) : Prop :=
  ∀ ⦃x y x' y' E G r s⦄, can x y E r → can x' y' G s →
    ({x,y} : Set ℕ) ≠ {x',y'} →
    ∀ (h : F.Covers {seam x y E} {seam x y E, seam x' y' G}) h' i j k l,
      (N.moveAt x' y' G s h' k l).comp (M.moveAt x y E r h i j) =
        ((M.moveAt x y E r h i j).comp (N.moveAt x' y' G s h' k l)).pay (add_comm ..).le

/-- V = M with an inverse T twist. -/
def Factors (M : Roll F J) (T : Roll F MonoT) (V : Roll F J) (can : Admit I K) : Prop :=
  ∀ ⦃x y E r s v u⦄, can x y E r → can y x (turn E) s → can x y E v →
    ∀ h (p : r+s ≤ u) (q : v ≤ u) i j,
      ((T.atom y x (turn E) s h).comp (M.move x y E r i j)).pay p =
        (V.move x y E v i j).pay q

/-- The triangle identity z→y→x, for an indicated triple of seams. -/
structure Triangle [Fintype J] (M : Roll F J) (can : Admit I K)
    (x y z : ℕ) (D E G : HS I K) : Prop where
  guard : F.Guard {seam y z E, seam x y D} (seam x z G)
  eqn {r s g u} : can y z E r → can x y D s → can x z G g →
    ∀ (h : F.Covers {seam y z E} {seam y z E, seam x y D}) k l
      (p : r+s ≤ u) (q : g ≤ u),
      mcompPay (M.moveAt x y D s k) (M.moveAt y z E r h) p =
        mpay (M.moveAt x z G g l) q

variable {x y z x' y' : ℕ} {D E G : HS I K} {r s g v u : HD I K}
  {M V : Roll F J} {N : Roll F L} {T : Roll F MonoT}
  {can : Admit I K}

theorem cover_flip (h : F.Covers {seam x y E} A) :
    F.Covers {seam y x (turn E)} A := by simpa using h

theorem cover_pair {a b : HD I K}
    (h : F.Covers {a} A) (k : F.Covers {b} A) :
    F.Covers {a,b} A := by
  intro d
  apply F.den_le
  rintro _ (rfl|rfl) hp
  · exact (F.le_den (Set.mem_singleton _) hp d).trans (h d)
  · exact (F.le_den (Set.mem_singleton _) hp d).trans (k d)

theorem cover_smaller (F : Fabric R (HD I K)) (x y : ℕ) (le : G ≤ E) (nonneg : 0 ≤ G) :
    F.Covers {seam x y E} {seam x y G} := by
  intro d
  rw [F.den_singleton (seam_nonneg (nonneg.trans le)), F.den_singleton (seam_nonneg nonneg)]
  exact F.mono (sub_le_sub_left (seam_mono x y le) _)

theorem restrict_moveAt (M : Roll F J) (h : F.Covers {seam x y E} A) (k : F.Covers A B)
    (i j : J) :
    ((M.moveAt x y E r h) i j).restrict k = (M.moveAt x y E r (h.trans k)) i j :=
  restrict_restrict ..

theorem restrict_atom (T : Roll F MonoT) (h : F.Covers {seam x y E} A) (k : F.Covers A B) :
    (T.atom x y E r h).restrict k = T.atom x y E r (h.trans k) :=
  restrict_moveAt ..

namespace Glides
variable [Fintype J] [DecidableEq J]

theorem smallerAt (glide : M.Glides can)
    (ce : can x y E r) (cg : can x y G s) (nonneg : 0 ≤ G) (le : G ≤ E)
    (h : F.Covers {seam x y G} A) (p : r ≤ u) (q : s ≤ u) :
    mpay (M.moveAt x y E r ((cover_smaller F x y le nonneg).trans h)) p =
    mpay (M.moveAt x y G s h) q := by
  have eq := congrArg (mrestrict · h) (glide.smaller ce cg le (cover_smaller F x y le nonneg) p q)
  rw [mrestrict_mpay, mrestrict_moveAt, mrestrict_mpay] at eq
  exact eq

theorem levelAt (glide : M.Glides can)
    (cr : can x y E r) (cs : can x y E s)
    (h : F.Covers {seam x y E} A) (p : r ≤ u) (q : s ≤ u) :
    mpay (M.moveAt x y E r h) p = mpay (M.moveAt x y E s h) q := by
  have eq := congrArg (mrestrict · h) (glide.smaller cr cs le_rfl (.refl _ _) p q)
  rw [moveAt_refl, mrestrict_mpay, mrestrict_mpay] at eq
  exact eq

theorem flipAt (glide : M.Glides can)
    (cr : can x y E r) (cs : can y x (turn E) s)
    (h : F.Covers {seam x y E} A) (p : 0 ≤ r+s) :
    mcomp (M.moveAt y x (turn E) s (cover_flip h)) (M.moveAt x y E r h) =
      mpay (mid F A J) p := by
  have eq := congrArg (mrestrict · h) (glide.flip cr cs (cover_flip (.refl _ _)) p)
  rw [mrestrict_mcomp _ _ h h, mrestrict_moveAt, mrestrict_mpay, mrestrict_mid] at eq
  exact eq
end Glides

theorem Factors.compAt (factors : Factors M T V can)
    (cr : can x y E r) (cs : can y x (turn E) s) (cv : can x y E v)
    (h : F.Covers {seam x y E} A) (p : r+s ≤ u) (q : v ≤ u) (i j : J) :
    ((T.atom y x (turn E) s (cover_flip h)).comp (M.moveAt x y E r h i j)).pay p =
      (V.moveAt x y E v h i j).pay q := by
  have eq := congrArg (restrict · h) (factors cr cs cv (cover_flip (.refl _ _)) p q i j)
  rw [restrict_pay, restrict_comp _ _ h h, restrict_atom, restrict_pay] at eq
  exact eq

theorem Pass.compAt (pass : M.Pass N can)
    (cr : can x y E r) (cs : can x' y' G s)
    (ne : ({x,y} : Set ℕ) ≠ {x',y'})
    (h : F.Covers {seam x y E} A) (h' : F.Covers {seam x' y' G} A)
    (i j : J) (k l : L) :
    (N.moveAt x' y' G s h' k l).comp (M.moveAt x y E r h i j) =
      ((M.moveAt x y E r h i j).comp (N.moveAt x' y' G s h' k l)).pay (add_comm ..).le := by
  have cover := cover_pair h h'
  have eq := congrArg (restrict · cover) (pass cr cs ne
    (F.covers_subset (by simp)) (F.covers_subset (by simp)) i j k l)
  rw [restrict_pay, restrict_comp _ _ cover cover, restrict_comp _ _ cover cover,
    restrict_moveAt, restrict_moveAt] at eq
  exact eq

namespace Triangle
variable [Fintype J]

theorem covers (tr : M.Triangle can x y z D E G)
    (h : F.Covers {seam y z E} A) (k : F.Covers {seam x y D} A) :
    F.Covers {seam x z G} A :=
  (Fabric.Covers.singleton tr.guard).trans (cover_pair h k)

theorem eqnAt (tr : M.Triangle can x y z D E G)
    (cr : can y z E r) (cs : can x y D s) (cg : can x z G g)
    (h : F.Covers {seam y z E} A) (k : F.Covers {seam x y D} A) (p : r+s ≤ u) (q : g ≤ u) :
    mcompPay (M.moveAt x y D s k) (M.moveAt y z E r h) p =
      mpay (M.moveAt x z G g (tr.covers h k)) q := by
  have cover := cover_pair h k
  have eq := congrArg (mrestrict · cover) (tr.eqn cr cs cg
    (F.covers_subset (by simp)) (F.covers_subset (by simp)) (.singleton tr.guard) p q)
  rw [mcompPay, mrestrict_mpay, mrestrict_mcomp _ _ cover cover, mrestrict_moveAt,
    mrestrict_moveAt, mrestrict_mpay, mrestrict_moveAt] at eq
  exact eq

end Triangle

local instance : Unique MonoT where uniq _ := rfl

theorem Triangle.atomAt (tr : T.Triangle can x y z D E G)
    (cr : can y z E r) (cs : can x y D s) (cg : can x z G g)
    (h : F.Covers {seam y z E} A) (k : F.Covers {seam x y D} A) (p : r+s ≤ u) (q : g ≤ u) :
    ((T.atom x y D s k).comp (T.atom y z E r h)).pay p =
      (T.atom x z G g (tr.covers h k)).pay q := by
  have eq := Matrix.ext_iff.mpr (tr.eqnAt cr cs cg h k p q) default default
  rw [mcompPay, mpay_apply, mcomp_apply, Fintype.sum_unique] at eq
  exact eq

theorem Glides.flipAtom (glide : T.Glides can)
    (cr : can x y E r) (cs : can y x (turn E) s)
    (h : F.Covers {seam x y E} A) (p : 0 ≤ r+s) :
    (T.atom y x (turn E) s (cover_flip h)).comp (T.atom x y E r h) =
      (Fabric.Op.id F A).pay p := by
  have eq := Matrix.ext_iff.mpr (glide.flipAt cr cs h p) default default
  rw [mcomp_apply, Fintype.sum_unique, mpay_apply, mid_apply, ite_eq_left rfl] at eq
  exact eq

theorem Glides.right [Fintype J] [DecidableEq J] (glide : M.Glides can)
    (L : Type) [Fintype L] [DecidableEq L] :
    (M.right L).Glides can where
  smaller cr cs le h p q := by
    rw [moveAt_right, mpay_mr, glide.smaller cr cs le h p q]
    exact (mpay_mr ..).symm
  flip cr cs h p := by
    rw [moveAt_right]
    change mcomp _ (mr L _) = _
    rw [mcomp_mr, glide.flip cr cs h p, ← mpay_mr, mr_mid]

end Roll
end OAI.NumberTheory.Langlands.BlochKato.TP.CX
