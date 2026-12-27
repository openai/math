module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACMatching
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACRefinements
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Defs

/-! Dictionary for divisors. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

variable {n : ℕ}

abbrev Internal (n) := P2.Synthetic.Divisor (Fin n)

namespace Edge

abbrev l (e : Edge n) := e.val.1
abbrev r (e : Edge n) := e.val.2

lemma lt (e : Edge n) : e.l < e.r := e.prop

lemma left (e : Edge n) : Incident e e.l := Or.inl rfl
lemma right (e : Edge n) : Incident e e.r := Or.inr rfl

def other (e : Edge n) (i : Fin n) : Fin n :=
  if i = e.l then e.r else e.l

lemma incident_other (e : Edge n) (i : Fin n) : Incident e (e.other i) := by
  unfold other; split; exact e.right; exact e.left

@[simp] lemma other_l (e : Edge n) : e.other e.l = e.r := _root_.ite_eq_left rfl
@[simp] lemma other_r (e : Edge n) : e.other e.r = e.l := _root_.ite_eq_right e.lt.ne'

end Edge

variable {e : Edge n} {i j : Fin n}

lemma edge_symm (h : i ≠ j) : edge i j h = edge j i h.symm := by
  rcases h.lt_or_gt with h | h <;> simp [edge,h,h.not_gt]

lemma edge_incident (h : i ≠ j) : Incident (edge i j h) i := by
  unfold edge; split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma Incident.ne (hi : Incident e i) : i ≠ e.other i := by
  change i = e.l ∨ i = e.r at hi
  rcases hi with rfl | rfl
  · rw [Edge.other_l]; exact e.lt.ne
  · rw [Edge.other_r]; exact e.lt.ne'


lemma Edge.edge_eq (e : Edge n) : edge e.l e.r e.lt.ne = e :=
  _root_.dite_eq_left e.lt

lemma Incident.edge_eq (hi : Incident e i) (hj : Incident e j) (h : i ≠ j) :
    edge i j h = e := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · contradiction
  · exact e.edge_eq
  · exact (edge_symm h).trans e.edge_eq
  · contradiction

@[simp] lemma edge_other (h : i ≠ j) : (edge i j h).other i = j := by
  unfold edge; split
  · exact _root_.ite_eq_left rfl
  · exact _root_.ite_eq_right h

lemma edge_sum (i : Fin n) (f : Edge n → ℝ) (g : Fin n → ℝ)
    (zero : ∀ e, ¬ Incident e i → f e = 0)
    (hits : ∀ j (h : i ≠ j), f (edge i j h) = g j) :
    ∑ e, f e = ∑ j ∈ Finset.univ.erase i, g j := by
  classical
  rw [← Finset.sum_subset (Finset.filter_subset (fun e => Incident e i) Finset.univ)
    (show ∀ e ∈ Finset.univ, _ → f e = 0 from by simpa using zero)]
  symm
  refine Finset.sum_bij' (fun j hj => edge i j (Ne.symm (Finset.mem_erase.mp hj).1))
    (fun e _ => e.other i) (by simp [edge_incident]) ?_ (by simp) ?_ (fun j _ => (hits j _).symm)
  · intro e he
    simp [(Finset.mem_filter.mp he).2.ne.symm]
  · intro e he
    exact (Finset.mem_filter.mp he).2.edge_eq (e.incident_other i) _

def twist (D : Divisor n) : Internal n where
  pole i := poles (D.1 i)
  seam := {
    atPair i j :=
      if h : i < j then seams (D.2 ⟨(i,j),h⟩)
      else if h : j < i then P2.rev (seams (D.2 ⟨(j,i),h⟩)) else 0
    diagonal _ := by simp
    symm i j := by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h,h.not_gt]
      · simp
      · simp [h,h.not_gt]
  }

lemma twist_ext {D E : Internal n}
    (p : ∀ i, D.pole i = E.pole i) (s : ∀ e : Edge n, D.seam e.l e.r = E.seam e.l e.r) :
    D = E := by
  refine P2.Twist.ext (funext p) (P2.SeamTuple.ext (funext fun i => funext fun j => ?_))
  rcases lt_trichotomy i j with h | rfl | h
  · exact s ⟨(i,j),h⟩
  · simp
  · rw [← D.seam.symm, ← E.seam.symm]
    exact congrArg _ (s ⟨(j,i),h⟩)

lemma twist_mono : Monotone (twist (n := n)) := by
  intro D E h
  refine ⟨fun i => (poles_le ..).mpr (h.1 i), fun i j => ?_⟩
  dsimp only [twist]
  split
  · exact (seams_le ..).mpr (h.2 _)
  split
  · exact P2.rev.monotone' ((seams_le ..).mpr (h.2 _))
  exact le_rfl

variable (D : Divisor n)

lemma twist_pole (i) : (twist D).pole i = poles (D.1 i) := rfl

lemma twist_lt (h : i < j) :
    (twist D).seam i j = seams (D.2 ⟨(i,j),h⟩) :=
  _root_.dite_eq_left h

lemma twist_seam (e : Edge n) : (twist D).seam e.l e.r = seams (D.2 e) :=
  twist_lt D e.lt

lemma twist_add (E) : twist (D + E) = twist D + twist E := by
  apply twist_ext
  · intro; rfl
  · simp [twist_seam]

lemma twist_sub (E) : twist (D - E) = twist D - twist E := by
  apply twist_ext
  · intro; rfl
  · simp [twist_seam]

lemma twist_width (i) : (twist D).width i = width weights D i := by
  rw [P2.Twist.width,width]
  refine congrArg (_ + ·) ?_
  rw [P2.SeamTuple.offset,finsum_eq_sum_of_fintype,← Finset.sum_erase_add
    _ _ (Finset.mem_univ i), P2.SeamTuple.diagonal,map_zero,add_zero]
  symm
  apply edge_sum
  · intro e he
    simp [Incident] at he
    simp [he]
  · intro j h
    rcases h.lt_or_gt with l | l
    · rw [twist_lt D l, edge,_root_.dite_eq_left l, _root_.ite_eq_left rfl]
      rfl
    · rw [← (twist D).seam.symm, twist_lt D l,edge,_root_.dite_eq_right l.not_gt,
        _root_.ite_eq_right h,_root_.ite_eq_left rfl,P2.Seam.mass_rev]
      rfl

lemma twist_energy (h : i ≠ j) :
    P2.rrEnergy ((twist D).seam i j) = weights.energy (D.2 (edge i j h)) := by
  rcases h.lt_or_gt with l | l
  · rw [twist_lt D l,edge,_root_.dite_eq_left l]
    rfl
  · rw [P2.SeamTuple.rrEnergy_symm,twist_lt D l,edge,_root_.dite_eq_right l.not_gt]
    rfl

lemma twist_matrix : (twist D).rrMatrix = rrMatrix weights D := by
  ext i j
  rw [rrMatrix,Matrix.of_apply]
  rcases eq_or_ne i j with rfl | h
  · rw [_root_.ite_eq_left rfl,P2.Twist.rrMatrix_diag,twist_width]
  rw [_root_.ite_eq_right h,P2.Twist.rrMatrix_off _ h,twist_energy D h]
  rcases h.lt_or_gt with l | l <;> simp [upperEnergy,edge,l,l.not_gt]

lemma twist_graph : (twist D).graph = graph weights D := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
  rw [P2.Twist.graph_adj,← P2.RREnergy.eq_zero,twist_energy D h]
  rcases h.lt_or_gt with l | l <;> simp [graph,upperEnergy,edge,l,l.not_gt]

lemma twist_rect (B : Fin n → Pole) :
    twist (rect B) = P2.Twist.rectangle (fun i => poles (B i)) := by
  apply twist_ext
  · intro; rfl
  · simp [twist_seam,rect]

lemma twist_unary (i : Fin n) (A : Pole) :
    twist (unary i A) = P2.Twist.unary i (poles A) := by
  rw [unary,twist_rect,P2.Twist.unary]
  simp [apply_ite, eq_comm]

open P2.Synthetic

attribute [local instance 2000] Preorder.smallCategory

def orient : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i ≠ 0)
  left_inv := by decide
  right_inv := by decide

@[simp] lemma orient_fst : orient false = 0 := rfl
@[simp] lemma orient_snd : orient true = 1 := rfl

variable (A B : Pole) (s : Seam)

lemma twist_pair_zero :
    twist (pair A B 0) = (pairRect orient).obj (poles A,poles B) := by
  apply twist_ext
  · intro i; fin_cases i <;> rfl
  · simp [twist_seam,pair]

lemma twist_pair_seam :
    (twist (pair A B s)).seam 0 1 = seams s :=
  twist_lt _ (by decide)

lemma pair_ext {D E : Internal 2} (p : ∀ i, D.pole i = E.pole i)
    (s : D.seam 0 1 = E.seam 0 1) : D = E := by
  apply twist_ext p
  rintro ⟨⟨a,b⟩,l⟩
  fin_cases a <;> fin_cases b <;> first | exact s | contradiction

lemma twist_pair_impose :
    twist (pair A B (-s)) =
      (pairRect orient).obj (poles A,poles B) - P2.Twist.pair 0 1 (seams s) := by
  apply pair_ext
  · rw [← twist_pair_zero]; simp [twist_pole,pair]
  · simp [twist_pair_seam]

lemma twist_pair_w0 :
    (twist (pair A B s)).width 0 = weights.width A + weights.μ s := by
  simp [P2.Twist.width,P2.SeamTuple.offset,finsum_eq_sum_of_fintype,Fin.sum_univ_two,twist_pair_seam]
  rfl

lemma twist_pair_w1 :
    (twist (pair A B s)).width 1 = weights.width B + weights.ν s := by
  simp [P2.Twist.width,P2.SeamTuple.offset,finsum_eq_sum_of_fintype,Fin.sum_univ_two]
  rw [← P2.SeamTuple.symm,twist_pair_seam,P2.Seam.mass_rev]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
