module

public import OAI.NumberTheory.Langlands.BUP.Tempo
public import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Diagonal embedding and density -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG CategoryTheory Filter Topology

/-- Objects at small cone-cost. -/
def Price.Bridge {C : TriCat} (P : Price C) (ε : ℝ) (X Y : C) : Prop :=
  ∃ Z, ∃ f : Z ⟶ X, ∃ g : Z ⟶ Y, P.cost f + P.cost g < ε

def Price.Pervades {C : TriCat} (P : Price C) (s : C → Prop) : Prop :=
  ∀ X, ∀ ε > 0, ∃ Y, s Y ∧ P.Bridge ε X Y

namespace BUP

variable {I : Type} {U : UFrame I}

section
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P Q : Prices C}
  {s t : Series U C} {a b c d : ℝ}

theorem Matches.change (m : K.Matches s)
    (h : s.Moves t (fun _ => 𝟭 _) a b)
    (k : t.Moves s (fun _ => 𝟭 _) c d) : K.Matches t where
  priced := m.priced
  bulk X := by rw [m.bulk]; constructor; exact fun x => h.bulk x; exact fun x => k.bulk x
  neg X x := by rw [m.neg x]; constructor; exact fun y => h.neg y; exact fun y => k.neg y

theorem moves_close (h : ∀ᶠ i in U.f, (P i).Close (Q i) a) :
    (series U P).Moves (series U Q) (fun _ => 𝟭 _) a (Real.exp a) := by
  apply h.mono
  intro i hi
  exact Price.moves_delay (by intro _ _ _ _ _ t; exact t) hi.disp.sends hi.mass


theorem MatchesNow.close (m : K.MatchesNow P)
    (h : ∀ᶠ i in U.f, (P i).Close (Q i) a) : K.MatchesNow Q :=
  m.change (moves_close h) (moves_close (h.mono fun _ k => k.symm))

variable [Law] [U.CI] (m : K.MatchesNow P)

/-- Cost of an unlocalized arrow. -/
theorem MatchesNow.tendsto_cost {x y : K.pre.Obj} (f : x ⟶ y) :
    Tendsto (fun i => (P i).cost ((K.eval i).h.map f)) U.f
      (𝓝 (m.fare.cost (K.q.h.map f))) := by
  have := m.valid.pre_stable
  obtain ⟨z,g,t⟩ := K.pre.triCat.cone f
  rw [m.fare.cost_eq (K.q.exact t)]
  apply (m.stamp z).tendsto_mass.congr'
  exact Eventually.of_forall fun i => ((P i).cost_eq ((K.eval i).exact t)).symm


include m in
theorem MatchesNow.bridge {x y} (e : K.ob x ≅ K.ob y) (ha : 0 < a) :
    ∀ᶠ i in U.f, (P i).Bridge a (x.1 i) (y.1 i) := by
  obtain ⟨z,f,g,h,k⟩ := m.valid.verdier.roof e.hom
  have : IsIso (K.q.h.map g) := by rw [← k]; infer_instance
  have t := (m.tendsto_cost f).add (m.tendsto_cost g)
  rw [Price.cost_isIso,Price.cost_isIso,zero_add] at t
  exact (t.eventually (gt_mem_nhds ha)).mono fun _ r => ⟨_,_,_,r⟩

end

variable {C D : DGCat.{0}} [Stable C] [Stable D]
  {K : BUP U (fun _ => C)} {L : BUP U (fun _ => D)}
  {P : Price C.triCat} {Q : Price D.triCat}

abbrev Mirror (K : BUP U (fun _ => C)) (P : Price C.triCat) :=
  K.MatchesNow (fun _ => P)

namespace Mirror

variable (m : K.Mirror P) (n : L.Mirror Q)

def flat (x : C.Obj) : K.pre.Obj :=
  ⟨fun _ => x,m.bulk.mpr (DSeries.stamp_always U P x).bulk⟩

theorem flat_iso (x : C.Obj) : Nonempty (K.diagonal.obj x ≅ K.ob (m.flat x)) :=
  m.exec_diagonal.obj _ _ (fun _ => ⟨(DMap.hId C).app x⟩)


variable [Law] [U.CI] {r : ℝ} {f : C ⟶ D} (h : f.Shows P Q r)

include m n h

theorem via :
    K.Via L id (fun _ => f) (K.send L id (fun _ => f)) :=
  m.via_times n tendsto_id (DSeries.times_of_shows_const (Eventually.of_forall fun _ => h))

theorem square :
    K.diagonal ≫ K.send L id (fun _ => f) = f ≫ L.diagonal := by
  rw [← Via.diagonal_roll id (fun _ => f) _ (m.via n h) m.exec_diagonal]
  apply Exec.roll_eq
  simpa using n.exec_diagonal.pre f

/-- If the diagonal factors through ultrapower application of f,
its range pervades. -/
theorem pervades (R : D ⟶ K.cat)
    (sq : R ≫ K.send L id (fun _ => f) = L.diagonal) :
    Q.Pervades (Set.range f.obj) := by
  intro y ε hε
  let F := K.send L id (fun _ => f)
  obtain ⟨x,⟨e⟩⟩ := m.valid.exists_rep (R.obj y)
  obtain ⟨k,hk⟩ := (DSeries.times_of_shows_const (U := U)
    (Eventually.of_forall fun _ => h)).moves
  let z : L.pre.Obj :=
    ⟨fun i => f.obj (x.1 i),n.bulk.mpr (hk.bulk (m.bulk.mp x.2))⟩
  let g := ((m.via n h).obj x z (fun _ => ⟨Iso.refl _⟩)).some
  have a : Nonempty (L.diagonal.obj y ≅ L.ob z) := by
    rw [← sq]
    exact ⟨(R.hComp F).app y ≪≫ F.h.mapIso e.symm ≪≫ g⟩
  obtain ⟨i,b⟩ := (n.bridge ((n.flat_iso y).some.symm ≪≫ a.some) hε).exists
  exact ⟨_,⟨_,rfl⟩,b⟩

end Mirror
end BUP
end OAI.NumberTheory.Langlands
