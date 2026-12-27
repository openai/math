module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Divisor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exterior.Blocks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Det
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GraphTools

/-! Matching polynomial and its forest recurrence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open P2.Exterior
variable {n : ℕ} {s t : Finset (Fin n)} {m : Finset (Edge n)} {i j : Fin n} {e : Edge n}

abbrev Adj (G : SimpleGraph (Fin n)) (e : Edge n) := G.Adj e.l e.r

structure Matches (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (m : Finset (Edge n)) : Prop where
  adj : ∀ e ∈ m, Adj G e
  disj : ∀ e ∈ m, ∀ f ∈ m, ∀ i, Incident e i → Incident f i → e = f
  inside : ∀ e ∈ m, ∀ i, Incident e i → i ∈ s

variable {G : SimpleGraph (Fin n)}

lemma matches_twist (D : Divisor n) (m) :
    Matches (twist D).graph Finset.univ m ↔ Matching weights D m := by
  rw [twist_graph]
  exact ⟨fun h => ⟨h.adj,h.disj⟩,fun h => ⟨h.1,h.2,by simp⟩⟩

lemma incident_edge (h : i ≠ j) (k) :
    Incident (edge i j h) k ↔ k = i ∨ k = j := by
  unfold edge; split; rfl; exact or_comm

lemma adj_edge (h : i ≠ j) : Adj G (edge i j h) ↔ G.Adj i j := by
  unfold edge; split; rfl; exact G.adj_comm _ _

lemma uncovered_iff : i ∈ uncovered m ↔ ∀ e ∈ m, ¬ Incident e i := by simp [uncovered]


lemma Matches.mono (h : Matches G t m) (ht : t ⊆ s) : Matches G s m :=
  ⟨h.adj,h.disj,fun e he _ hi => ht (h.inside e he _ hi)⟩

lemma Matches.uncovered (h : Matches G s m) (hi : i ∉ s) : i ∈ uncovered m :=
  uncovered_iff.mpr fun e he h' => hi (h.inside e he i h')

lemma matches_erase :
    Matches G (s.erase i) m ↔ Matches G s m ∧ i ∈ uncovered m := by
  constructor
  · exact fun h => ⟨h.mono (Finset.erase_subset ..),h.uncovered (by simp)⟩
  · rintro ⟨h,u⟩
    refine ⟨h.adj,h.disj,fun e he k hk => Finset.mem_erase.mpr ⟨?_,h.inside _ he k hk⟩⟩
    rintro rfl
    exact uncovered_iff.mp u _ he hk

lemma matches_insert (hi : i ∈ s) (hj : j ∈ s) (a : G.Adj i j) :
    Matches G ((s.erase i).erase j) m ↔
      Matches G s (insert (edge i j a.ne) m) ∧ edge i j a.ne ∉ m := by
  rw [matches_erase,matches_erase,uncovered_iff,uncovered_iff]
  constructor
  · rintro ⟨⟨h,ui⟩,uj⟩
    have z (e) (he : e ∈ m) (k) (hk : Incident (edge i j a.ne) k) : ¬ Incident e k := by
      rcases (incident_edge ..).mp hk with rfl | rfl
      · exact ui e he
      · exact uj e he
    refine ⟨⟨by simpa [adj_edge,a] using h.adj,?_,?_⟩,
      fun he => ui _ he (edge_incident _)⟩
    · intro e he f hf k p q
      rcases Finset.mem_insert.mp he with rfl|he <;> rcases Finset.mem_insert.mp hf with rfl|hf
      · rfl
      · exact (z _ hf _ p q).elim
      · exact (z _ he _ q p).elim
      · exact h.disj _ he _ hf k p q
    · intro e he k p
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases (incident_edge ..).mp p with rfl | rfl <;> assumption
      · exact h.inside e he k p
  · rintro ⟨h,ne⟩
    let b := edge i j a.ne
    have l := Finset.subset_insert b m
    have z (k) (hk : Incident b k) (e) (he : e ∈ m) (p : Incident e k) : False := by
      have := h.disj _ (l he) _ (Finset.mem_insert_self ..) k p hk
      subst e
      contradiction
    exact ⟨⟨⟨fun _ e => h.adj _ (l e), fun _ e _ f => h.disj _ (l e) _ (l f),
      fun _ e => h.inside _ (l e)⟩,
      z _ (edge_incident _)⟩, z _ ((incident_edge ..).mpr (.inr rfl))⟩

lemma uncovered_insert (h : i ≠ j) :
    s ∩ uncovered (insert (edge i j h) m) = (s.erase i).erase j ∩ uncovered m := by
  ext
  simp [uncovered_iff,incident_edge]
  tauto

structure Leaf (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) (i j : Fin n) : Prop where
  hi : i ∈ s
  hj : j ∈ s
  adj : G.Adj i j
  unique (k) : k ∈ s → G.Adj i k → k = j

namespace Leaf

variable (l : Leaf G s i j)

def b := edge i j l.adj.ne

include l

lemma mem (h : Matches G s m) (u : i ∉ uncovered m) : l.b ∈ m := by
  rw [uncovered_iff] at u
  push Not at u
  obtain ⟨e,he,p⟩ := u
  have g : G.Adj i (e.other i) := by
    rw [← adj_edge p.ne, p.edge_eq (e.incident_other i)]
    exact h.adj e he
  obtain rfl := l.unique _ (h.inside e he _ (e.incident_other i)) g
  rw [b,p.edge_eq (e.incident_other i)]
  exact he

end Leaf

lemma matches_independent (h : Independent s G) :
    Matches G s m ↔ m = ∅ := by
  constructor
  · intro p
    exact Finset.eq_empty_of_forall_notMem (fun e he => h _
      (p.inside e he _ e.left) _ (p.inside e he _ e.right) (p.adj e he))
  · rintro rfl
    constructor <;> simp

variable {D : Internal n}

lemma independent_iff : Independent s D.graph ↔ D.seam.NullOn s := by
  simp [Independent,P2.SeamTuple.NullOn]

lemma induction (ha : (D.graph.induce s).IsAcyclic) (P : Finset (Fin n) → Prop)
    (base : ∀ t, Independent t D.graph → P t)
    (step : ∀ t i j, Leaf D.graph t i j → P (t.erase i) → P ((t.erase i).erase j) → P t) :
    P s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : D.seam.NullOn s
    · exact base _ (independent_iff.mpr hn)
    obtain ⟨i,hi,j,hj,a,u⟩ := P2.Twist.exists_leaf ha hn
    have H (t) (h : t ⊂ s) : P t := ih t h (P2.isAcyclic_induce_mono ha h.subset)
    have h := Finset.erase_ssubset hi
    exact step s i j ⟨hi,hj,a,fun k hk g => by_contradiction fun e => g (u k hk e)⟩
      (H _ h) (H _ (lt_of_le_of_lt (Finset.erase_subset ..) h))

/-! ## Matching polynomial -/

open Finset

def weight (D : Internal n) (e : Edge n) : ℝ := -P2.rrEnergy (D.seam e.l e.r)

def term (D : Internal n) (s : Finset (Fin n)) (m : Finset (Edge n)) : ℝ :=
  (∏ e ∈ m, weight D e) * ∏ i ∈ s ∩ uncovered m, D.width i

open scoped Classical

def pool (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) := univ.filter (Matches G s)

lemma pool_mem : m ∈ pool G s ↔ Matches G s m := by simp [pool]

def matching (D : Internal n) (s : Finset (Fin n)) :=
  ∑ m ∈ pool D.graph s, term D s m

def covered (D : Internal n) (s : Finset (Fin n)) (i) :=
  ∑ m ∈ (pool D.graph s).filter (i ∉ uncovered ·), term D s m

lemma matching_univ (D : Divisor n) : matching (twist D) univ = matchingSum weights D := by
  have e (f : Edge n) : weight (twist D) f = -weights.energy (D.2 f) := by
    rw [weight, twist_seam]
    rfl
  simp [matching,pool,sum_filter,matches_twist,term,e,twist_width,matchingSum]

lemma matching_eq (hi : i ∈ s) :
    matching D s = D.width i * matching D (s.erase i) + covered D s i := by
  have h : pool D.graph (s.erase i) = (pool D.graph s).filter (i ∈ uncovered ·) := by
    ext; simp [pool_mem,matches_erase]
  rw [matching,matching,covered,← sum_filter_add_sum_filter_not _ (i ∈ uncovered ·),h,mul_sum]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [term,term, erase_inter, ← mul_prod_erase _ _ (mem_inter.mpr ⟨hi,(mem_filter.mp hm).2⟩)]
  ring

lemma weight_edge (h : i ≠ j) :
    weight D (edge i j h) = -P2.rrEnergy (D.seam i j) := by
  rw [weight,edge]
  split
  · rfl
  · exact congrArg Neg.neg (D.seam.rrEnergy_symm j i)

lemma covered_leaf (l : Leaf D.graph s i j) :
    covered D s i = -P2.rrEnergy (D.seam i j) * matching D ((s.erase i).erase j) := by
  symm
  rw [covered,matching,mul_sum]
  have f (m) : m ∈ pool D.graph ((s.erase i).erase j) ↔
      Matches D.graph s (insert l.b m) ∧ l.b ∉ m := by
    rw [pool_mem]
    exact matches_insert l.hi l.hj l.adj
  have g (m) (h : m ∈ (pool D.graph s).filter (i ∉ uncovered ·)) : l.b ∈ m :=
    l.mem (pool_mem.mp (mem_filter.mp h).1) (mem_filter.mp h).2
  refine sum_bij' (fun m _ => insert l.b m) (fun m _ => m.erase l.b) ?_ ?_ ?_ ?_ ?_
  · intro m h
    exact mem_filter.mpr ⟨pool_mem.mpr ((f _).mp h).1,
      fun u => uncovered_iff.mp u l.b (mem_insert_self ..) (edge_incident _)⟩
  · intro m h
    rw [f,insert_erase (g m h)]
    exact ⟨pool_mem.mp (mem_filter.mp h).1, by simp⟩
  · exact fun m h => erase_insert ((f _).mp h).2
  · exact fun m h => insert_erase (g m h)
  · intro m h
    rw [term,term,prod_insert ((f _).mp h).2,Leaf.b,uncovered_insert,weight_edge,mul_assoc]

lemma matching_base (h : Independent s D.graph) : matching D s = ∏ i ∈ s, D.width i := by
  have p : pool D.graph s = {∅} := by ext; simp [pool_mem,matches_independent h]
  simp [matching,p,term,uncovered]

lemma matching_det (ha : (D.graph.induce s).IsAcyclic) : matching D s = D.rrDet s := by
  refine induction ha (P := fun s => matching D s = D.rrDet s) ?_ ?_
  · intro s h
    rw [matching_base h, P2.Twist.rrDet_null (independent_iff.mp h)]
  · intro s i j l h k
    rw [matching_eq l.hi, covered_leaf l,h,k,
      P2.Twist.rrDet_leaf l.hi l.hj l.adj.ne
        (fun k hk ne => by_contradiction fun g => ne (l.unique k hk g)), neg_mul]
    ring

lemma matching_change {E : Internal n} (hi : i ∈ s) (same : D.seam = E.seam)
    (w : ∀ k ≠ i, D.width k = E.width k) :
    matching D s - matching E s = (D.width i - E.width i) * matching D (s.erase i) := by
  have g : D.graph = E.graph := by ext; simp [same]
  have t (u : Finset (Fin n)) (m : Finset (Edge n)) (h : i ∉ u ∩ uncovered m) :
      term D u m = term E u m := by
    simp only [term,weight,same]
    rw [prod_congr (s₁ := u ∩ uncovered m) (s₂ := u ∩ uncovered m) rfl
      (fun k hk => w k (ne_of_mem_of_not_mem hk h))]
  have m : matching D (s.erase i) = matching E (s.erase i) :=
    sum_congr (by rw [g]) fun _ _ => t _ _ (by simp)
  have c : covered D s i = covered E s i :=
    sum_congr (by rw [g]) fun _ h => t _ _ (by simp [(mem_filter.mp h).2])
  rw [matching_eq hi, matching_eq (D := E) hi, c,m]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
