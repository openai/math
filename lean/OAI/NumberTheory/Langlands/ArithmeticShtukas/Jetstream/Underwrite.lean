module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Dock gives checks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

variable [AddCommGroup D] {e : Edict M D ι}

-- elementary lemmas as in LatticeModifications.Ridge

section

variable {U : UFrame I}


private lemma board {X : Board M D n} (h : X.Comm U) (x) :
    (X.wl x).Comm U where
  id s := by
    have g := (h.id s).wl x.box
    rw [MX.wl_id] at g
    exact g
  seq h₁ h₂ := by
    have g := (h.seq h₁ h₂).wl x.box
    rw [MX.wl_seq] at g
    exact g

private lemma comm {l : Launch M D} {a b} (h : l.OK e a b) :
    l.board.Comm e.st.U where
  id s := h.sound.mono fun i hi => by
    intro j
    funext _ _
    change (l.q i).walk j _ = _
    rw [hi.1.id]
    exact (Mat.id_same _ _ ((l.board.obj s).box i) ()).symm
  seq h₁ h₂ := h.sound.mono fun i hi => by
    intro j
    funext _ _
    change (∑ _ : Unit, ((l.q i).walk j h₁).seq ((l.q i).walk j h₂)) = _
    rw [Fintype.sum_unique]
    exact hi.1.seq _ _ _

private lemma bandComm {l : Launch M D} {a b} (h : l.OK e a b) (d : D) :
    (l.band d).Comm e.st.U where
  id s := (comm h).id (Fin.tail s)
  seq h₁ h₂ := (comm h).seq (fun _ => h₁ _) (fun _ => h₂ _)

end
private lemma away {n} (v : Vtx (n+1)) (h : 2 ≤ level v) : Band.Away v := by
  intro g
  have e (i) : v (Fin.succ i) = false := congrFun g i
  rw [level, Fin.sum_univ_succ] at h
  cases b : v 0 <;> simp [b,e] at h

private lemma tilt {s : Station I} {a} {y : Sheet M.N D} (g : Parcel M s a y) (d) :
    Parcel M s a (y.tilt d) where
  allowed := g.allowed
  approaches := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using g.approaches
  term := by simpa [Sheet.tilt, Sheet.as, Entry.pure] using g.term
  usage := g.usage
  bound := g.bound


variable {p : Passage M D} {a : Dose M D} {r : Reader M D}

/-- It suffices to additionally clear zero-dimensional checks. -/
theorem Dock.checks_of_null (h : Dock e p a r) (adj : e.st.Adjusted)
    (ok : a.Orders e) (good : e.guard.Good e.st.U)
    (valid : p.Valid e)
    (null : ∀ (X : Board M D 0) (x : Context M D),
      e.program.Runs X → e.program.cube X → x.OK e.st →
      (∀ v, x.Use e.st (X.obj v).box.use) →
      (X.wl x.sheet).Live e.head → r.Exact (X.wl x.sheet)) :
    r.Checks e where
  primitive X x run cube hx u live k := by
    have called : Called e p (X.wl x.sheet) k := {
      comm := board run.comm _
      live v _ _ := hx.lit (run.ok v).toParcel (u v) (live v)
      pass g _ :=
        ⟨valid.go _ hx (u _) (u _) (run.ok _) (run.ok _) (live _) (live _) (run.go g.le),
         (Loom.legal good (run.go g.le)).2.wl good _⟩ }
    have mark v := hx.marked_mul (run.ok v).toParcel (u v)
    rcases cube with (⟨rfl,rk⟩|⟨c,hc,rfl⟩|⟨d,hd,rfl⟩)
    · exact null X x run (.inl ⟨rfl,rk⟩) hx u live k
    · rw [← Train.board_convoy, ← Train.board_wl] at called ⊢
      exact h _ k called (.convoy adj hc _ mark live (fun _ => ok.accepts))
    · rw [← Train.relief, ← Train.board_wl] at called ⊢
      have ac := live
      change ∀ v, e.head.live (x.sheet.tag.width + 0) (x.sheet.tag.yaw + wane d v) at ac
      refine h _ k called (.single adj _ _ _ mark ?_ (ok.relief hd _ _ ac k))
      exact Eventually.of_forall fun i => (M.bench i).rank_unit
  launch l x launch hx u live k := by
    have ⟨_,_,g⟩ := launch
    have mark v := hx.marked_mul (g.parcel v)
      (u.mono (.of_forall (l.use_subset_all v)))
    have called : Called e p (l.board.wl x.sheet) k := {
      comm := board (comm g) _
      live v _ _ := ⟨⟨_,mark v⟩,live v⟩
      pass b _ := ⟨valid.launch _ _ launch hx u live _ _ b.le,
                   (g.guard b.le).wl good _⟩ }
    rw [← Train.launch, ← Train.board_wl] at called ⊢
    refine h _ k called (.single adj _ _ _ mark (g.sound.mono fun _ z => z.1.rank) ?_)
    exact ok.accepts (g.motion _ (.of_forall fun _ => rfl))
      (g.sound.mono fun _ z => z.1) _ _ live k

theorem Dock.late (h : Dock e p a r) (adj : e.st.Adjusted)
    (good : e.guard.Good e.st.U) {d : D} {z} {l : Launch M D}
    (ok : ∃ a b, l.OK e a b) (cure : a.Cures e d z l)
    (pass : ∀ x : Context M D, x.OK e.st → x.Use e.st l.all → e.head.lab x.pre.tag = z →
      let B := (l.band d).wl x.sheet
      (∀ v, Band.Away v → e.head.Live (B.obj v).tag) →
      ∀ v w (b : Edge v w), Band.Away v → Band.Away w →
        p.pass false (B.obj v) (B.obj w) (B.map b.le)) :
    r.Late e d z l := by
  intro x hx u lab B live k hk
  obtain ⟨_,_,g⟩ := ok
  have mark v : Marked e.st x.stamp.mark (B.obj v) :=
    hx.marked_mul (tilt (g.parcel (Fin.tail v)) _)
      (u.mono (.of_forall (l.use_subset_all _)))
  have called : Called e p B k := {
    comm := board (bandComm g d) _
    live v i _ := ⟨⟨_,mark v⟩,live v (away _ (by omega))⟩
    pass b i :=
      ⟨pass x hx u lab live _ _ b (away _ (by have := b.level; omega))
        (away _ (by have := b.level; omega)),
       (g.guard (fun _ => b.le _)).wl good _⟩ }
  unfold B at called ⊢
  rw [← Train.launch_band, ← Train.board_wl] at called ⊢
  refine h _ k called (.single adj _ _ _ mark (g.sound.mono fun _ z => z.1.rank) ?_)
  rw [← Context.tag] at lab
  have width v : x.sheet.tag.width + ((l.band d).obj v).tag.width =
      x.sheet.tag.width + Band.steps v • l.fee.width := by
    change _ + (Band.steps v • _ + 0) = _
    rw [add_zero]
  have yaw v : x.sheet.tag.yaw + ((l.band d).obj v).tag.yaw =
      Band.yaw d x.sheet.tag.yaw l.fee.yaw v := by
    change _ + (Band.steps v • _ + _) = _ + _
    rw [← add_assoc, add_right_comm]
    rfl
  rw [funext width, funext yaw]
  refine cure _ _ hx.marked.approaches.supports lab
    (g.sound.mono fun _ z => z.1) ?_ k hk
  intro v hv
  rw [← width, ← yaw]
  exact live v hv
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
