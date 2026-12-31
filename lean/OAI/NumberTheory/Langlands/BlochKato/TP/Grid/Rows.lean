module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Shuffle
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Extend

/-!
# Row naturality
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal

variable {P S : Type} [AddCommGroup P] [AddCommGroup S] [Lattice P] [PartialOrder S] [Turn S]
variable {I : ℕ → Type}
variable {X : World P S} {A : System X}

variable {B : System X}
variable {x y i : ℕ} {d e : Plan P S I}

namespace System

omit [PartialOrder S] [Turn S] in
theorem Carries.ker {n} {δ : P} {f : A.StageMap B n} (hi : x ≠ i)
    (h : A.Carries B n i δ f) (m : P) :
    (A.stage n).ker x m 0 ≤ ((B.stage n).ker x m 0).comap f := by
  refine iSup₂_le fun d hd z hz ↦ ?_
  rw [Submodule.mem_comap]
  have ha : Agree x m (d + mark i δ) 0 := by
    simpa [Agree, Ne.symm hi] using hd.2
  refine Model.le_ker_of hd.1.add_mark ha ?_
  rw [← sub_add_eq_add_sub]
  exact h _ hd.1.sub_mark hz

namespace OK

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

/-- A row operation commutes with a pair of transports. -/
theorem transport_rows (ok : B.OK) (hi : x ≠ i) {g : Mesh I P}
    {c c' : Plan P S (Expand g)} (h : A.Screen x d c) (h' : B.Screen x e c')
    {f : ∀ n, I n → A.StageMap B n}
    (shift : ∀ᶠ n in Scale.uf.f, ∀ j, ∃ δ,
      c' n j = c n j + mark i δ ∧ A.Carries B n i δ (f n j.i))
    {z : A.ambient I} {w : B.ambient I}
    {a : A.ambient (Expand g)} {b : B.ambient (Expand g)}
    (ha : a ∈ A.w c) (hb : b ∈ B.w c')
    (ba : A.Beam x z a) (bb : B.Beam x w b)
    (hw : ∀ᶠ ω in X.T.env, ∀ l, X.T.rep w ω l = f _ l (X.T.rep z ω l)) :
    ∀ᶠ ω in X.T.env, ∀ j, X.T.rep b ω j = f _ j.i (X.T.rep a ω j) := by
  filter_upwards [X.pull h.view.thin, X.pull h'.view.thin,
    mem_w.mp ha, mem_w.mp hb, ba, bb, hw, X.pull shift]
    with ω thin thin' ha hb ba bb hw shift j
  obtain ⟨δ,eq,r⟩ := shift j
  refine sub_eq_zero.mp ((ok.stage _).thin_detect (thin' j)
    (Submodule.sub_mem _ (hb j) ?_) ?_)
  · rw [eq]
    exact r _ (thin j).high.1 (ha j)
  · have hm := r.ker hi _ (ba j)
    rw [Submodule.mem_comap, map_sub, ← hw] at hm
    simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (bb j) hm

end OK
end System

namespace Gauge

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
variable {u : Gauge A} {v : Gauge B} {L : A.License B}
variable (ok : A.OK) (ok' : B.OK)
include ok ok'

theorem rows_step (hu : u.Closed) (hv : v.Closed)
    {D D' : Set Pair} (h : Step x y D D') (hi : x ≠ i)
    (ih : u.Rows v (X.s.zone D) i L) :
    u.Rows v (X.s.zone D') i L := by
  intro I d e hd he δ f hr z w hz hw
  have hz' := hu.le hd.1 hz
  have hw' : w ∈ B.w e := by
    apply System.mem_w.mpr
    filter_upwards [System.mem_w.mp hz', hw, X.pull hr, X.pull hd.1.high]
      with ω hz hw hr hd l
    rw [hw,(hr l).1]
    exact (hr l).2.2 _ (hd l).1 (hz l)
  obtain ⟨r,s,s'⟩ := ((ok.cv h.ne hd.1).and
    (ok'.spin h.ne he.1.finite he.1.high (X.s.widths x d))).exists
  have p := s.view.cv_exact ok.space
  have p' : X.s.Exact x e (X.s.net x d r) := by
    filter_upwards [p,hr] with n p hr l
    rw [p l,(hr l).1,Bed.w_add]
    simp [Ne.symm hi]
  have dc := s.view.cv_zone ok.space h hd
  have ec : X.s.zone D _ (X.s.spin x y e r (X.s.net x d r)) :=
    ⟨s'.view.good ok'.space he.1 p'.cheap Space.spin_local, Space.spin_zoned h he.2⟩
  have sh : ∀ᶠ n in Scale.uf.f, ∀ j,
      X.s.spin x y e r (X.s.net x d r) n j = X.s.cv x y d r n j + mark i (δ n j.i) := by
    filter_upwards [hr] with n hr j
    rw [Space.cv, Space.spin, Space.spin, ← sub_eq_iff_eq_add, ← Space.rotate_cut hi,
      (hr j.i).1, add_sub_cancel_right]
  obtain ⟨a,ha,ba⟩ := ok.beam s hz'
  obtain ⟨b,hb,bb⟩ := ok'.beam s' hw'
  apply (ClosedOn.beam (hv.reads x y) he.1 ec.1 s'.view Space.spin_local p' hw' hb bb).mpr
  refine ih dc ec (fun n j ↦ δ n j.i) (fun n j ↦ f n j.i) ?_
    ((ClosedOn.beam (hu.reads x y) hd.1 dc.1 s.view Space.spin_local p hz' ha ba).mp hz)
    (ok'.transport_rows hi s s' ?_ ha hb ba bb hw)
  · filter_upwards [sh,hr] with n sh hr j
    exact ⟨sh j,(hr j.i).2⟩
  · filter_upwards [sh,hr] with n sh hr j
    exact ⟨_,sh j,(hr j.i).2.2⟩

public theorem lift_rows (hu : u.RectRule) (hv : v.RectRule)
    (hr : u.Rows v X.s.rectDomain i L) :
    u.lift.Rows v.lift X.s.fullDomain i L := by
  have h := lift_closed ok hu
  have k := lift_closed ok' hv
  have aux (D : Finset Pair) : u.lift.Rows v.lift (X.s.zone D) i L := by
    refine zone_induction (fun D ↦ u.lift.Rows v.lift (X.s.zone D) i L) ?_ ?_ D
    · rw [Space.zone_empty]
      intro I d e hd he δ f s z w
      rw [h.2 hd.1 hd.2, k.2 he.1 he.2]
      exact hr hd he δ f s
    · intro x y D D' step ih
      by_cases hi : x = i
      · subst x
        exact rows_step ok ok' h.1 k.1 step.flip step.flip.ne ih
      exact rows_step ok ok' h.1 k.1 step hi ih
  intro I d e hd he
  change X.s.Good d at hd
  change X.s.Good e at he
  obtain ⟨D,dD,eD⟩ := (hd.eventually_zone.and he.eventually_zone).exists
  exact aux D dD eD

end Gauge

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
