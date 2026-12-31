module

public import OAI.NumberTheory.Langlands.BUP.Send
public import OAI.NumberTheory.Langlands.DSeries.DMapTempo
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

/-! # Pricing ultraproduct arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory DG DSeries Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {C : I → DGCat.{0}} {D : J → DGCat.{0}}
variable [∀ i, Stable (C i)] [∀ j, Stable (D j)]
variable {K : BUP U C} {L : BUP V D}
variable {s : Series U C} {t : Series V D}

abbrev Matches.fare (m : K.Matches s) : Price K.cat.triCat := K.price s m.priced

variable {r d k : ℝ}

theorem Matches.thin (m : K.Matches s) : K.Thin :=
  fun x h => (m.neg x.2).mpr (s.neg_isZero h)

section
variable [Law] [U.CI]

theorem Matches.stamp (m : K.Matches s) (x : K.pre.Obj) :
    s.Stamp m.fare x.1 (K.ob x) where
  bulk := m.bulk.mp x.2
  tendsto_Z := by rw [Matches.fare,m.charge]; exact (m.bulk.mp x.2).tendsto_Z
  tendsto_mass := by rw [Matches.fare,m.mass]; exact (m.bulk.mp x.2).tendsto_mass
  tendsto_r p := by rw [Matches.fare,m.r]; exact (m.bulk.mp x.2).tendsto_r p

end

/-! ### Arrows into K -/
section Into

variable {X : DGCat.{0}} [Stable X] {P : Price X.triCat}
variable {f : ∀ i, X ⟶ C i} {F : X ⟶ K.cat}


theorem Matches.exec_moves (m : K.Matches s)
    (h : (always U P).Moves s (fun i => (f i).h) d k) :
    K.Exec f (K.roll f) :=
  exec_roll _ _ fun x => m.bulk.mpr (h.bulk (stamp_always U P x).bulk)

theorem Matches.exec_times (m : K.Matches s) (h : (always U P).Times s f r) :
    K.Exec f (K.roll f) := m.exec_moves h.moves.choose_spec

variable [Law] [U.CI]

theorem Exec.gives (a : K.Exec f F) (m : K.Matches s)
    (h : (always U P).Moves s (fun i => (f i).h) d k) :
    (always U P).Gives s f P m.fare F := by
  intro x
  have σ := stamp_always U P x
  let y : K.pre.Obj := ⟨_, m.bulk.mpr (h.bulk σ.bulk)⟩
  exact ⟨_, σ,(m.stamp y).of_iso (a.obj x y (fun _ => ⟨Iso.refl _⟩)).some.symm⟩

theorem Exec.toll (a : K.Exec f F) (m : K.Matches s)
    (h : (always U P).Moves s (fun i => (f i).h) d (Real.exp d)) :
    F.Toll P m.fare d :=
  (a.gives m h).toll h

theorem Exec.shows (a : K.Exec f F) (m : K.Matches s)
    (reg : P.Regular) (h : (always U P).Times s f r) :
    F.Shows P m.fare r :=
  (a.gives m h.moves.choose_spec).shows reg h

end Into

/-! ### Arrows K → L -/
section Send

variable {p : J → I} {f : ∀ j, C (p j) ⟶ D j} {F : K.cat ⟶ L.cat}
variable (m : K.Matches s) (n : L.Matches t) (hp : Tendsto p V.f U.f)

include m n

theorem Matches.admits
    (h : (s.along hp).Moves t (fun j => (f j).h) d k) :
    K.Admits L p f where
  bulk _ b := n.bulk.mpr (h.bulk ((m.bulk.mp b).along hp))
  neg _ b a := by
    apply (n.neg (n.bulk.mpr (h.bulk ((m.bulk.mp b).along hp)))).mpr
    exact h.neg (((m.neg b).mp a).along hp)

variable [Law] [U.CI] [V.CI]

theorem Matches.via_moves
    (h : (s.along hp).Moves t (fun j => (f j).h) d k) :
    K.Via L p f (K.send L p f) :=
  (m.admits n hp h).via m.valid n.valid

theorem Matches.via_times (h : (s.along hp).Times t f r) :
    K.Via L p f (K.send L p f) :=
  m.via_moves n hp h.moves.choose_spec

namespace Via

theorem gives (a : K.Via L p f F)
    (h : (s.along hp).Moves t (fun j => (f j).h) d k) :
    (s.along hp).Gives t f m.fare n.fare F := by
  intro z
  obtain ⟨x,⟨e⟩⟩ := m.valid.exists_rep z
  let y : L.pre.Obj := ⟨_, (m.admits n hp h).bulk _ x.2⟩

  exact ⟨_, ((m.stamp x).along hp).of_iso e, (n.stamp y).of_iso
    ((a.obj x y (fun _ => ⟨Iso.refl _⟩)).some.symm ≪≫ F.h.mapIso e)⟩

theorem toll (a : K.Via L p f F)
    (h : (s.along hp).Moves t (fun j => (f j).h) d (Real.exp d)) :
    F.Toll m.fare n.fare d :=
  (a.gives m n hp h).toll h

theorem shows (a : K.Via L p f F) (h : (s.along hp).Times t f r) :
    F.Shows m.fare n.fare r :=
  (a.gives m n hp h.moves.choose_spec).shows m.complete.regular h

end Via

end Send


/-! ### Now prices -/
section

variable {P : Prices C} {Q : Prices D}
variable {X : DGCat.{0}} [Stable X] {R : Price X.triCat}
variable {f : ∀ i, X ⟶ C i}
variable [Law] [U.CI]
variable (m : K.MatchesNow P)

theorem MatchesNow.roll_toll (h : ∀ᶠ i in U.f, (f i).Toll R (P i) d) :
    (K.roll f).Toll R m.fare d :=
  (m.exec_moves (moves_of_toll h)).toll m (moves_of_toll h)

theorem MatchesNow.roll_shows (reg : R.Regular)
    (h : ∀ᶠ i in U.f, (f i).Shows R (P i) r) :
    (K.roll f).Shows R m.fare r :=
  (m.exec_times (times_of_shows_const h)).shows m reg (times_of_shows_const h)

variable {p : J → I} {g : ∀ j, C (p j) ⟶ D j}
variable [V.CI] (n : L.MatchesNow Q) (hp : Tendsto p V.f U.f)
include hp

theorem MatchesNow.send_toll
    (h : ∀ᶠ j in V.f, (g j).Toll (P (p j)) (Q j) d) :
    (K.send L p g).Toll m.fare n.fare d :=
  (m.via_moves n hp (moves_of_toll h)).toll m n hp (moves_of_toll h)

theorem MatchesNow.send_shows
    (h : ∀ᶠ j in V.f, (g j).Shows (P (p j)) (Q j) r) :
    (K.send L p g).Shows m.fare n.fare r :=
  (m.via_times n hp (times_of_shows_const h)).shows m n hp (times_of_shows_const h)

end


/-! ### Constant embedding -/
section

variable {X : DGCat.{0}} [Stable X]
variable (K : BUP U (fun _ => X))

def diagonal : X ⟶ K.cat := K.roll (fun _ => 𝟙 X)

variable {K} {P : Price X.triCat} (m : K.MatchesNow (fun _ => P))

include m in
theorem MatchesNow.exec_diagonal : K.Exec (fun _ => 𝟙 X) K.diagonal :=
  m.exec_times (times_of_shows_const (Eventually.of_forall fun _ => .refl P))

theorem MatchesNow.diagonal_shows [Law] [U.CI] (h : P.Regular) :
    K.diagonal.Shows P m.fare 1 :=
  m.roll_shows h (Eventually.of_forall fun _ => .refl P)

theorem Via.diagonal_roll (p : J → I) (f : ∀ j, X ⟶ D j) (F : K.cat ⟶ L.cat)
    (a : K.Via L p f F) (e : K.Exec (fun _ => 𝟙 X) K.diagonal) :
    L.roll f = K.diagonal ≫ F :=
  (show L.Exec f (K.diagonal ≫ F) by simpa only [Category.id_comp] using a.after e).roll_eq

end

end OAI.NumberTheory.Langlands.BUP
