module
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts
public import OAI.NumberTheory.RankCircuits.EC.Torus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G

open RankCircuits.EC

@[ext] structure Family (b : GRW) where
  x : Finset ℝ
  p : Fin b.g → Finset Pt

variable {b : GRW}

namespace Round

variable (r : Round b)

/-- One item in a high-level join. -/
@[ext] structure Trial where
  x : ℝ
  P : Fin b.g → Pt
  bin : Fin r.n
  idx : r.Grid

variable {r} in
def Trial.lo (t : r.Trial) (j : r.J) : ℝ := t.x + r.ell j * r.offset t.bin t.idx

variable {r} in
lemma Trial.lo_bounds (t : r.Trial) (j : r.J) :
    t.x - r.ell j ≤ t.lo j ∧ t.lo j ≤ t.x := by
  unfold Trial.lo
  money

attribute [scoped money_add Trial.lo] Trial.lo_bounds

/-- Exponent of the torsion subgroup in the initial list
(i.e., we take all points killed by this integer). -/
def tor : ℕ := r.T * r.n ^ (r.n^2)

lemma tor_sq : r.tor ^ 2 = r.T^2 * r.N := by
  unfold tor
  rw [mul_pow, ← pow_mul, Nat.mul_comm (r.n^2), ← r.N_def]

attribute [scoped money_add tor] tor_sq

lemma tor_pos : 0 < r.tor := by money

instance : NeZero r.tor := ⟨r.tor_pos.ne'⟩

def torList : Finset Pt :=
  (Finset.univ : Finset (RankCircuits.EC.Grid r.tor)).map (Function.Embedding.subtype _)

lemma mem_torList {P : Pt} : P ∈ r.torList ↔ P ∈ grid r.tor := by
  simp [torList]

lemma card_torList (i : Fin b.g) : r.torList.card = r.count i.succ := by
  unfold torList
  rw [Finset.card_map, Finset.card_univ, RankCircuits.EC.Grid.card, r.tor_sq, count_succ]

def initialFamily (xs : Finset ℝ) : Family b := ⟨xs, fun _ => r.torList⟩

end Round

namespace Family

variable (l : Family b) (r : Round b)

open scoped Classical

def pack :
    ((ℝ × (Fin b.g → Pt)) × (Fin r.n × r.Grid)) ↪ r.Trial :=
  ⟨fun t => ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩, by
    rintro ⟨⟨_,_⟩,_,_⟩ ⟨⟨_,_⟩,_,_⟩ h
    injection h
    aesop⟩

def groups : Finset (ℝ × (Fin b.g → Pt)) :=
  l.x ×ˢ Fintype.piFinset l.p

def trials : Finset r.Trial := (l.groups ×ˢ Finset.univ).map (pack r)

lemma card_groups : l.groups.card = l.x.card * ∏ i, (l.p i).card := by
  simp [groups]

lemma card_trials : (l.trials r).card = l.groups.card * (r.n * r.gridN) := by
  simp [trials, Round.Grid]

lemma mem_groups (x : ℝ) (P : Fin b.g → Pt) :
    (x,P) ∈ l.groups ↔ x ∈ l.x ∧ ∀ i, P i ∈ l.p i := by
  simp [groups]

variable {l r} in
lemma mem_trials {t : r.Trial} :
    t ∈ l.trials r ↔ t.x ∈ l.x ∧ ∀ i, t.P i ∈ l.p i := by
  cases t
  simp [trials, pack, mem_groups]

/-- Operation replacing centers by one. -/
def setCenter (x : ℝ) : Family b := ⟨{x}, l.p⟩

/-- Operation replacing the list on an axis by one point. -/
def setPoint (i : Fin b.g) (P : Pt) : Family b := ⟨l.x, Function.update l.p i {P}⟩

lemma card_groups_setCenter (x : ℝ) :
    l.x.card * (l.setCenter x).groups.card = l.groups.card := by
  simp [card_groups, setCenter]

lemma card_groups_setPoint (i : Fin b.g) (P : Pt) :
    (l.p i).card * (l.setPoint i P).groups.card = l.groups.card := by
  simp only [card_groups, setPoint, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, Finset.card_singleton, one_mul]
  rw [mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl (by
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

end Family

namespace Round

lemma initialFamily_card_groups (r : Round b) {xs : Finset ℝ} (hx : xs.card = r.count 0) :
    (r.initialFamily xs).groups.card = r.countTail 0 := by
  rw [Family.card_groups, countTail_zero, Fin.prod_univ_succ]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => r.card_torList i)

end Round

end OAI.NumberTheory.BSD.C04.G
