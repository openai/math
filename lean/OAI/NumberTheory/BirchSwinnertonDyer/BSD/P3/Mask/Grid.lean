module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Cross

/-!
# Contact subdivision

Split the multiplier class along the inactive axis (within the given
contact) then on each active axis. We record that each summand is obtained by a path of arc
projections (all based in a common rectangle).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

variable {R : Realization} {A : Finset ℝ} {d : Desk} {X : R.Rect} {U V : R.sat.C}
  {c : Contact} {n : ℕ}

/-- Path of projections. -/
inductive Via (X : R.Rect) (x : G R U) : ℕ → G R U → Prop where
  | start : Via X x 0 x
  | next {k y} : Via X x k y → (w : Desk) → X w.i = w.p →
      (I : Arc) → Via X x (k+1) (pr w I y)

namespace Scene

/-- Grid indexing. -/
structure Grid (s : Scene R d A X) (c : Contact) (n : ℕ) (P : Finset ℝ := A) where
  ι : Type
  [finite : Fintype ι]
  card : Fintype.card ι = n ^ (P.card + 1)
  idx : ι → Fin n
  center : ι → ℝ → Arc
  short : ∀ i x, x ∈ P ∨ x ∉ A → (center i x).length ≤ 1/n

attribute [instance] Grid.finite

variable {s : Scene R d A X}

def Grid.cell {P} (T : Grid s c n P) (i : T.ι) : R.Rect :=
  d.arc (centerRect R A X (T.center i)) (c.mult.mesh (T.idx i))

theorem Grid.cell_le (T : Grid s c n) (i : T.ι) :
    T.cell i ≤ d.arc X c.mult :=
  d.arc_mono (s.center_le _) (c.mult.mesh_le _)

theorem partial_grid (s : Scene R d A X) (hn : 0 < n) {x : G R U} {g : ℝ → Arc}
    (hx : through (s.stage g c) x) (P : Finset ℝ) (hp : P ⊆ A) :
    ∃ (T : Grid s c n P) (y : T.ι → G R U), ∑ i, y i = x ∧ (∀ i, T.center i ≤ g) ∧
      ∀ i, through (T.cell i) (y i) ∧ Via X x (P.card+1) (y i) := by
  induction P using Finset.induction_on with
  | empty =>
    let T : Grid s c n ∅ :=
      ⟨Fin n, by simp, id, fun i j => if j ∈ A then g j else (g j).mesh i,
        fun i j h => by
          have : j ∉ A := by simpa using h
          rw [_root_.ite_eq_right this]
          exact Arc.mesh_length_le ..⟩
    refine ⟨T, fun i => pr d (c.mult.mesh i) x,
      (sum_project _ _ hn _ _).trans ((sp R).project_id _ hx), ?_,
      fun i => ⟨?_,Via.start.next d s.atDesk _⟩⟩
    · intro i j
      dsimp only [T]; split
      · exact le_rfl
      · exact Arc.mesh_le ..
    · have e : centerRect R A X (T.center i) = centerRect R A X g := Box.ext fun j => by
        by_cases hj : j ∈ A <;> simp [centerRect,hj,T]
      rw [Grid.cell,e]
      exact (hx.mono (d.arc_le _ _)).pr _
  | @insert i P h ih =>
    have l := hp (Finset.mem_insert_self ..)
    have ne := s.ne l
    obtain ⟨T,y,he,le,k⟩ := ih ((Finset.subset_insert _ _).trans hp)
    let I j := T.center j i
    let B : Grid s c n (insert i P) := {
      ι := T.ι × Fin n
      card := by rw [Fintype.card_prod,T.card,Fintype.card_fin,
        Finset.card_insert_of_notMem h,pow_succ _ (P.card+1)]
      idx j := T.idx j.1
      center j p := if p = i then (I j.1).mesh j.2 else T.center j.1 p
      short j p r := by
        split
        · exact Arc.mesh_length_le ..
        · rename_i h
          exact T.short _ _ (by simpa [h] using r) }
    let w : Desk := ⟨i,R.ref,by simpa using R.b_pos,.active⟩
    have fit j : through (w.arc (T.cell j) (I j)) (y j) := by
      have : w.arc (T.cell j) (I j) = T.cell j := Box.ext fun p => by
        by_cases hp : p = i
        · simp [Grid.cell,w,I,hp,ne,l,centerRect,Realization.ref,Desk.arc]
        · exact w.arc_of_ne _ hp _
      rw [this]
      exact (k j).1
    refine ⟨B, fun j => pr w ((I j.1).mesh j.2) (y j.1), ?_, ?_, fun j => ⟨?_,?_⟩⟩
    · refine (Fintype.sum_prod_type
        (fun j : T.ι × Fin n => pr w ((I j.1).mesh j.2) (y j.1))).trans ?_
      exact (Finset.sum_congr rfl (fun j _ =>
        (sum_project _ _ hn (I j) _).trans ((sp R).project_id _ (fit j)))).trans he
    · intro j p
      dsimp only [B]; split
      · subst p; exact (Arc.mesh_le ..).trans (le _ _)
      · exact le _ _
    · have e : B.cell j = w.arc (T.cell j.1) ((I j.1).mesh j.2) := by
        apply Box.ext
        intro p
        by_cases hp : p = i
        · subst p
          simp [B,Grid.cell,w,ne,l,centerRect,Realization.ref,Desk.arc]
        by_cases q : p = d.i
        · subst p; simp [B,w,Grid.cell,hp]
        by_cases g : p ∈ A
        · simp [B,w,Grid.cell,hp,q,centerRect,g]
        · simp [w,Grid.cell,hp,q,centerRect,g]
      rw [e]
      exact ((fit _).mono (w.arc_le _ _)).pr _
    · rw [Finset.card_insert_of_notMem h]
      exact (k _).2.next w (s.ref i l) _

theorem stage_top (s : Scene R d A X) :
    s.stage ⊤ c = d.arc X c.mult := by
  have e : centerRect R A X ⊤ = X := Box.ext fun i => by
    by_cases hi : i ∈ A
    · simp [centerRect,hi,s.ref i hi,Realization.ref]
    · exact on_center _ _ hi
  rw [stage,e]

namespace Grid
variable (T : Grid s c n)

theorem nonempty (hn : 0 < n) : Nonempty T.ι :=
  Fintype.card_pos_iff.mp (by rw [T.card]; exact pow_pos hn _)

abbrev Paths := T.ι × Fin n × Fin n

theorem card_paths : Fintype.card T.Paths = n ^ (A.card + 3) := by
  unfold Paths
  simp [T.card,pow_succ,mul_assoc]

def node (j : T.Paths) := c.mesh (T.idx j.1) j.2.1 j.2.2
def band (j : T.Paths) := (T.node j).band (T.center j.1)

theorem thin {δ} (h : c.Quota n δ) (j : T.Paths) :
    (T.band j).Thin δ :=
  c.mesh_thin _ _ _ h (fun i => T.short _ i (em _))

def act (y : T.ι → L R U) (j : T.Paths) := s.H (T.node j) (y j.1)

def Fits (y : T.ι → L R U) : Prop :=
  ∀ i, through (T.cell i) (cls (y i))

variable {y : T.ι → L R U}

theorem sum (hn : 0 < n) (h : T.Fits y) :
    s.H c (∑ i, y i) = ∑ j, T.act y j :=
  s.H_mesh hn T.idx y fun i => (h i).mono (T.cell_le i)

end Grid

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
