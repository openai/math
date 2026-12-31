module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.DeskCaps
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board.Crosswind
import OAI.NumberTheory.Langlands.Rudder

/-! # Shearing desk readings

At micro level the matrix action is exactly dual to a group shear.
At a station, for a path of arithmetic markers, we get a pull identity
for exterior readings across a main shearing gate of the page, at the level
of cut representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Patchbay.Head

open BTProb Lab

variable [Env] {I : Type} {F : LabelFamily I} {s : ULScale I} {B : Patchbay F s}
  {A : B.C} {D w : I → PosReal} {X : I → BTProb}
  {S : ∀ i, Screen (B.Gs i) (A.rep.seq i).lab (X i)}

local notation "W" => (GradeSeq.win (windows F.U X) w)

lemma cuts_pull (H : B.Head A D S) (u : Focus D w)
    (key : ∀ i, (S i).Keys)
    (g : ∀ i, Gate (A.rep.seq i).lab (A.rep.seq i).lab)
    {m} (hm : B.Writes A A (fun i => g i) m)
    {a f f'} (hf : VReg f) (hf' : VReg f') (hh : f' * m = m * f)
    {c} (hc : (W).Cuts c ((H.book u).pt a f)) :
    (W).Cuts (fun i t => (key i).win (g i).symm (w i) (c i t)) ((H.book u).pt a f') := by
  obtain ⟨b, hr, rfl⟩ := hm
  let e := b.toGate ((Reps.bijective_iff hr).mpr
    (.of_forall fun i => (g i).toEquiv.bijective))
  have hp : ∀ t, push e.gate ((B.S.poles A.tgt).pt a f' t) = (B.S.poles A.tgt).pt a f t :=
    B.S.push_poles A.tgt A.tgt e hh a
  refine H.cuts_push u key (e := e.gate.symm) (g := fun i => (g i).symm)
    ?_ hf hf' (fun t _ => by rw [← hp, push_symm_push]) hc
  intro x
  let y : ∀ i, A.rep.seq i := fun i => (g i).symm (x i)
  have hy : e.gate (A.rep.cls y) = A.rep.cls x :=
    (Replica.Reps.apply_cls hr y).trans
      (congrArg _ (funext fun i => (g i).apply_symm_apply _))
  change e.gate.symm (A.rep.cls x) = A.rep.cls y
  rw [← hy, Gate.symm_apply_apply]

end OAI.NumberTheory.Langlands.EN.Patchbay.Head

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN Sight PageMatrix

variable {p : ℕ} [Fact p.Prime] {B : Blocks p} {J : ℕ}

namespace Blocks

variable {s : Stage}

def tilt (m : Matrix B.Y B.X ℤ_[p]) : B.Tape s J →+ B.Tape s J :=
  (setY J).comp ((whirl m).comp getX)

lemma getX_single (x : B.X) (v : ReelDigit p s.b) :
    getX (Pi.single (B.ix J x) v : B.Tape s J) = Pi.single x v := by
  funext x'
  change (Pi.single (B.ix J x) v : B.Tape s J) (B.ix J x') = _
  simp [Pi.single_apply]

lemma getX_miss {i : B.Ax J} (h : i ∉ Set.range (B.ix J)) (v : ReelDigit p s.b) :
    getX (Pi.single i v : B.Tape s J) = 0 := by
  funext x
  have hn : B.ix J x ≠ i := fun he => h ⟨_, he⟩
  exact Pi.single_eq_of_ne (M := fun _ => ReelDigit p s.b) hn v

lemma setY_miss {i : B.Ax J} (h : i ∉ Set.range (B.iy J)) (v : B.Letter s.b) :
    (setY (s := s) J v) i = 0 := by
  rcases i with _|y|_
  · rfl
  · exact False.elim (h ⟨y, rfl⟩)
  · rfl

end Blocks

namespace Crew

open Blocks

variable [Env] {t : Run} (C : Crew B t J)

lemma mic_tilt (ι : ℤ_[p] →+* AinfC p) (n) (m : Matrix B.Y B.X ℤ_[p]) :
    C.mic (B.Ax J) n
      (paste (B.ix J) (B.iy J) (C.micCol n (m.map ι))) =
        (C.socket n).castMap (tilt m) := by
  apply Socket.grid_cast
  intro a b
  by_cases ha : a ∈ Set.range (B.ix J)
  · by_cases hb : b ∈ Set.range (B.iy J)
    · obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      rw [paste_entry, micCol, Matrix.of_apply, Matrix.map_apply, ink_z]
      apply congrArg
      apply AddMonoidHom.ext
      intro v
      change whirl m (getX (Pi.single (B.ix J x) v : B.Tape (t.s n) J)) y = _
      rw [getX_single, whirl_single]
      rfl
    · rw [paste_miss_col _ _ _ _ hb, ← map_zero (C.socket n).castMap]
      exact congrArg _ (AddMonoidHom.ext fun _ => setY_miss hb _)
  · rw [paste_miss_row _ _ _ ha, ← map_zero (C.socket n).castMap]
    apply congrArg
    apply AddMonoidHom.ext
    intro v
    change setY (s := t.s n) J (whirl m (getX (Pi.single a v : B.Tape (t.s n) J))) b = _
    rw [getX_miss ha, map_zero, map_zero]
    rfl

def row (i : Fin B.r) (l : C.L) (n : ℕ) (m : C.M n) :=
  B.row i (C.shift l n * C.label n m)

namespace Station

open Langlands

variable [PatchTheorem] [SortTheorem] [UltraResults] [CutRepAPI]
variable {C} {w : ℕ → PosReal} (S : C.Station w)
  (r : Rules p (AinfC p)) (i : Fin B.r) (l : C.L)

lemma breeze_print (e) :
    S.Print (fun n => tilt (C.row i l n (e n)))
      ((S.desk.breeze r i l).map (S.path e)) := by
  have h :
      S.Fetch e
        (fun n => paste (B.ix J) (B.iy J) (C.micCol n ((C.row i l n (e n)).map r.ι)))
        (S.desk.breeze r i l) :=
    (S.fetch_col (fun n m => (C.row i l n m).map r.ι) e).paste (B.ix J) (B.iy J)
  rw [Print, h.actor]
  simp_rw [C.mic_tilt]
  exact S.writes_grid_exact _

lemma shear_print (e) :
    S.Print (fun n => shear (C.row i l n (e n)))
      ((1 + S.desk.breeze r i l).map (S.path e)) := by
  rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
  exact (Print.one S).add (S.breeze_print r i l e)

lemma cuts_shear {f} (hf : S.desk.Exterior f) (e : C.batch.Path)
    {a c} (h : (C.passive.win w).Cuts c (S.book.pt a (f.map (S.path e)))) :
    (C.passive.win w).Cuts
      (fun n t => (C.cab n).signals.pull (shear (C.row i l n (e n))) (w n) (c n t))
      (S.book.pt a (((1 + S.desk.breeze r i l) * f).map (S.path e))) := by
  rw [book_pt] at h ⊢
  refine S.head.cuts_pull .one (fun n => (C.cab n).keys)
    (fun n => ⟨shear (C.row i l n (e n)), trivial⟩) (S.shear_print r i l e).writes ?_ ?_ ?_ h
  · exact ((hf.idem.map (S.path e).mapMatrix).map (S.actor _)).vreg
  · exact (((hf.blown_idem r i l).map (S.path e).mapMatrix).map (S.actor _)).vreg
  · rw [← map_mul, ← map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
        mul_assoc, hf.blows]

end Station

end Crew

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
