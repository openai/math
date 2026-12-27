module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open SharedCat RefinesPole
open scoped List

variable {I J K P : Type*}
  [AddCommGroup P] [Lattice P] [HasOrdinary P]

/-- A unary mark majorized by a constant pin at the given place. -/
def Mark (v : Place ℚ) (i : I) (p : Cut (Twist I P Seam)) : Prop :=
  ∃ c : Cut P, p = unaryCut i c ∧ ∃ w, c ≤ pinCut P v w

/-- Compact seams, with both directions available. -/
def cEdges (s : Cut Seam) := s.val.Compact

/-- A maximally marked edge forest with marks held at the given place. -/
def Held (v : Place ℚ) (ps : List (Cut (Twist I P Seam))) : Prop :=
  ∃ is, Rooted (Mark v) (Twist.EdgePred cEdges) ps is ∧ ∀ i, i ∈ is

variable {v : Place ℚ} {i j : I} {ps qs : List (Cut (Twist I P Seam))}
  {p : Cut (Twist I P Seam)}

lemma Mark.pin (v : Place ℚ) (i : I) (w : Cut ℝ) :
    Mark v i (unaryCut i (pinCut P v w)) :=
  ⟨_,rfl,w,le_rfl⟩

lemma Mark.unary (h : Mark v i p) : Twist.MarkPred i p :=
  ⟨_, h.choose_spec.1⟩

lemma cEdges.rev {s} (h : cEdges s) : cEdges (revCut s) :=
  (Seam.Short.const (fun _ : Unit => 0) h).rev.compact ()

lemma Pinned.held (h : Pinned v ps) : Held v ps := by
  obtain ⟨is,c,nodup,mem,rfl,b⟩ := h
  exact ⟨is, Rooted.marks _ nodup (fun i _ => ⟨_, rfl, b i⟩), mem⟩

lemma Held.length (h : Held v ps) : ps.length = Nat.card I := by
  classical
  obtain ⟨is,r,m⟩ := h
  let : Fintype I := ⟨is.toFinset, by simp [m]⟩
  rw [← r.length, Nat.card_eq_fintype_card]
  exact (List.toFinset_card_of_nodup r.nodup).symm

lemma Held.forest (h : Held v ps) : Twist.EdgeForest cEdges ps :=
  match h with
  | ⟨is,r,_⟩ => ⟨is, r.mono (fun _ _ => Mark.unary) le_rfl⟩

lemma Held.perm (h : Held v ps) (p : ps ~ qs) : Held v qs := by
  obtain ⟨is,r,m⟩ := h
  obtain ⟨js,u,r⟩ := r.perm p
  exact ⟨js,r,fun i => u.mem_iff.mp (m i)⟩

lemma Held.contact (ne : i ≠ j) (cover : ∀ k, k = i ∨ k = j) (h : Mark v i p)
    {s : Cut Seam} (hs : s.val.Compact) :
    Held v [seamCut i j s,p] := by
  suffices Held v [p,seamCut i j s] from this.perm (.swap ..)
  exact ⟨[i,j], (Rooted.edge ne.symm ⟨revCut s, cEdges.rev hs,
    (seamCut_rev ..).symm⟩).cons_mark h (by simp [ne]), by simpa⟩

lemma Held.pair (ne : i ≠ j) (cover : ∀ k, k = i ∨ k = j) (h : Mark v i p)
    {q} (k : Mark v j q) : Held v [p,q] :=
  ⟨[i,j], (Rooted.mark k).cons_mark h (by simp [ne]), by simpa⟩

variable [IsOrderedAddMonoid P]

open P3 TopologicalSpace

lemma mark_wsector {p : Nat.Primes} (s : Clopens (PhasePlace p))
    (i : I) (d : NNReal) :
    Mark (.finite (ratPlace p)) i (wsector (P := P) s i d) := by
  let c : Cut P := ⟨ordinary P (Pole.wsector s d),
    map_nonneg _ (map_nonneg _ d.coe_nonneg)⟩
  refine ⟨c,rfl,⟨d * Real.log p, mul_nonneg d.coe_nonneg (Phase.period_pos p).le⟩, ?_⟩
  show ordinary P _ ≤ ordinary P _
  exact (ordinary P).monotone' (by
    simpa [Pole.window_eq] using Pole.wsector_le_window s d d.coe_nonneg)

lemma mark_window (p : Nat.Primes) (i : I) (d : NNReal) :
    Mark (.finite (ratPlace p)) i (window (P := P) p i d) :=
  mark_wsector ⊤ i d

lemma held_contact (p : Nat.Primes)
    (ne : i ≠ j) (cover : ∀ k, k = i ∨ k = j)
    {s : Cut Seam} (hs : s.val.Compact) (d : NNReal) :
    Held (.finite (ratPlace p)) [seamCut i j s,window (P := P) p i d] :=
  .contact ne cover (mark_window ..) hs

omit [HasOrdinary P] in
lemma extForest (E) (e : I ↪ K) :
    ForestMap Twist.MarkPred (Twist.EdgePred E)
      Twist.MarkPred (Twist.EdgePred E)
      e (Twist.extCut (P := P) (S := Seam) e) where
  mark := by
    rintro _ _ ⟨_,rfl⟩
    exact ⟨_, Twist.extCut_unary ..⟩
  edge := by
    rintro _ _ _ ⟨_,h,rfl⟩
    exact ⟨_, h, Twist.extCut_seam ..⟩

lemma extMark (v : Place ℚ) (E) (e : I ↪ K) :
    ForestMap (Mark v) (Twist.EdgePred E)
      (Mark v) (Twist.EdgePred E)
      e (Twist.extCut (P := P) (S := Seam) e) where
  mark := by
    rintro _ _ ⟨_,rfl,h⟩
    exact ⟨_, Twist.extCut_unary .., h⟩
  edge := (extForest E e).edge

lemma Held.join {e : I ↪ K} {f : J ↪ K}
    {gs : List (Cut (Twist J P Seam))}
    (h : Held v ps) (k : Held v gs)
    (dis : Disjoint (Set.range e) (Set.range f))
    (cov : ∀ i, i ∈ Set.range e ∨ i ∈ Set.range f) :
    Held v (ps.map (Twist.extCut e) ++ gs.map (Twist.extCut f)) := by
  obtain ⟨is,r,m⟩ := h
  obtain ⟨js,s,n⟩ := k
  refine ⟨_, r.join s (extMark ..) (extMark ..) dis, ?_⟩
  simpa [m,n, Set.mem_range] using cov

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
