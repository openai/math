module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.PathSlot

/-!
# Running paired paths

An existential calculus for comparing generators of coefficient relations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {U V W X Y Z : Node R D}
variable {a b c d e : D}

variable {p : Path X Y} {q : Path Y Z} {x : X.obj a} {y : Y.obj b} {z : Z.obj c}

namespace Lands

theorem le (h : Lands p x y) : a + p.fee ≤ b :=
  let ⟨_, r, _⟩ := h
  r.le

theorem of_le (h : Lands p x y) {p' : Path X Y} (k : p ≤ p') (l : a+p'.fee ≤ b) :
    Lands p' x y :=
  let ⟨_, r, e⟩ := h
  ⟨_, ⟨l, ((eq_of_le k l).symm.trans r.eqn)⟩, e⟩

theorem slot (x : X.obj a) (k : a ≤ b) : Lands (unit X) x (X.up k x) :=
  (show Runs (unit X) a b (X.up k) from ⟨(add_zero _).le.trans k, rfl⟩).lands x

theorem self (x : X.obj a) : Lands (unit X) x x := by
  have := slot x le_rfl
  rwa [X.refl] at this

theorem incSrc (h : Lands p x y) (k : a ≤ c) (le : c+p.fee ≤ b) :
    Lands p (X.up k x) y := by
  obtain ⟨y', r⟩ := p.land le (X.up k x)
  rw [h.uniq (by simpa using (slot x k).seq r)]
  exact r

theorem of_seq (h : Lands (p ≫ₛ q) x z) (k : Lands p x y) (le : b+q.fee ≤ c) :
    Lands q y z := by
  obtain ⟨_, r, s⟩ := h.split k.le le
  exact r.uniq k ▸ s

theorem of_seq_eq (h : Lands (p ≫ₛ q) x z) (k : Lands p x y) (e : a+p.fee = b) :
    Lands q y z :=
  h.of_seq k (by rw [← e, add_assoc]; exact h.le)

theorem splitBefore (h : Lands (p ≫ₛ q) x z) (e : b+q.fee = c) :
    ∃ y : Y.obj b, Lands p x y ∧ Lands q y z :=
  h.split ((add_le_add_iff_right q.fee).mp (by rw [e, add_assoc]; exact h.le)) e.le

theorem splitAfter (h : Lands (p ≫ₛ q) x z) (e : a+p.fee = b) :
    ∃ y : Y.obj b, Lands p x y ∧ Lands q y z :=
  h.split e.le (by rw [← e, add_assoc]; exact h.le)

theorem zero (k : a+p.fee ≤ b) : Lands p (0 : X.obj a) (0 : Y.obj b) := by
  simpa using (p.runs k).lands 0

end Lands

variable {ι : Type}

theorem Lands.coeff {x : ι → X.obj a} {y : ι → Y.obj b} (h : Lands (p.pow ι) x y)
    (i : ι) : Lands p (x i) (y i) := by
  rw [h.uniq (((p.pow ι).runs h.le).lands x)]
  exact (p.runs h.le).lands _

theorem lands_coeff {x : ι → X.obj a} {y : ι → Y.obj b}
    (le : a+p.fee ≤ b) (h : ∀ i, Lands p (x i) (y i)) : Lands (p.pow ι) x y := by
  obtain ⟨y', k⟩ := (p.pow ι).land le x
  rw [show y = y' from funext fun i => (h i).uniq (k.coeff i)]
  exact k

theorem Runs.pow {f} (h : Runs p a b f) (ι : Type) :
    Runs (p.pow ι) a b (LinearMap.pi fun i => f.comp (LinearMap.proj i)) := by
  rw [← h.eqn]; exact ⟨h.le, rfl⟩

theorem Runs.neg {f} (h : Runs p a b f) : Runs (-p) a b (-f) := by
  rw [← h.eqn]; exact ⟨h.le, rfl⟩

/-- A pair obtained by applying two paths with common source. -/
def Twins (p : Path X Y) (r : Path X Z) {b} (y : Y.obj b) (z : Z.obj b) : Prop :=
  ∃ a, ∃ x : X.obj a, Lands p x y ∧ Lands r x z

namespace Twins

variable {r : Path X Z} {z : Z.obj b}

theorem start (h : Lands p x y) (k : Lands r x z) : Twins p r y z :=
  ⟨_, _, h, k⟩

theorem witness (h : Twins p r y z) (hp : a+p.fee = b) (hr : a+r.fee = b) :
    ∃ x : X.obj a, Lands p x y ∧ Lands r x z :=
  let ⟨_, _, m, n⟩ := h
  let k := (add_le_add_iff_right _).mp (m.le.trans hp.ge)
  ⟨_, m.incSrc k hp.le, n.incSrc k hr.le⟩

theorem cheaper (h : Twins p r y z) {p' : Path X Y} {r' : Path X Z}
    (l : p' ≤ p) (k : r' ≤ r) : Twins p' r' y z :=
  let ⟨_, _, m, n⟩ := h
  start (m.cheaper l) (n.cheaper k)

theorem inc (h : Twins p r y z) (k : b ≤ c) : Twins p r (Y.up k y) (Z.up k z) :=
  let ⟨_, _, m, n⟩ := h
  start (m.inc k) (n.inc k)

theorem seq (h : Twins p r y z) {s : Path Y V} {t : Path Z W} {v : V.obj c} {w : W.obj c}
    (l : Lands s y v) (k : Lands t z w) : Twins (p ≫ₛ s) (r ≫ₛ t) v w :=
  let ⟨_, _, m, n⟩ := h
  start (m.seq l) (n.seq k)

theorem remove {s : Path U X} (h : Twins (s ≫ₛ p) (s ≫ₛ r) y z) : Twins p r y z :=
  let ⟨_, _, m, n⟩ := h
  let ⟨_, k, l⟩ := m.splitAfter rfl
  start l (n.of_seq_eq k rfl)

theorem factor (h : Twins p r y z) {p' : Path U Y} {r' : Path U Z} (s : Path X U)
    (l : s ≫ₛ p' ≤ p) (k : s ≫ₛ r' ≤ r) :
    Twins p' r' y z :=
  (h.cheaper l k).remove

theorem split {s : Path Y V} {t : Path Z W} {v : V.obj c} {w : W.obj c}
    (h : Twins (p ≫ₛ s) (r ≫ₛ t) v w) (l : b+s.fee = c) (k : b+t.fee = c) :
    ∃ (y : Y.obj b) (z : Z.obj b), Twins p r y z ∧ Lands s y v ∧ Lands t z w :=
  let ⟨_, _, m, n⟩ := h
  let ⟨_, i, j⟩ := m.splitBefore l
  let ⟨_, i', j'⟩ := n.splitBefore k
  ⟨_, _, start i i', j, j'⟩

theorem coeff {y : ι → Y.obj b} {z : ι → Z.obj b}
    (h : Twins (p.pow ι) (r.pow ι) y z) (i : ι) : Twins p r (y i) (z i) :=
  let ⟨_, _, m, n⟩ := h
  start (m.coeff i) (n.coeff i)

end Twins

theorem twins_coeff {r : Path X Z} {y : ι → Y.obj b} {z : ι → Z.obj b}
    (fee : p.fee = r.fee) (h : ∀ i, Twins p r (y i) (z i)) :
    Twins (p.pow ι) (r.pow ι) y z := by
  have a := sub_add_cancel b p.fee
  have b' : b - p.fee + r.fee = b := by rw [← fee, a]
  choose x m n using fun i => (h i).witness a b'
  exact Twins.start (lands_coeff a.le m) (lands_coeff b'.le n)


/-- Follow a cheaper program, given an intermediate at the exact cost. -/
theorem Lands.slide {m : Path X Z}
    (hz : Lands m x z) (hy : Lands p x y)
    (fee : a+p.fee = b) (sq : p ≫ₛ q ≤ m) : Lands q y z :=
  (hz.cheaper sq).of_seq_eq hy fee

open Function

/-- An isomorphism at specified twists. -/
structure Bij (p : Path X Y) (a b : D) : Prop where
  le : a+p.fee ≤ b
  bijective : Bijective (p.map le)

theorem Runs.bij {f} (h : Runs p a b f) (hf : Bijective f) : Bij p a b :=
  ⟨h.le, h.eqn.symm ▸ hf⟩

namespace Bij

theorem seq (h : Bij p a b) (k : Bij q b c) : Bij (p ≫ₛ q) a c :=
  ((p.runs h.le).seq (q.runs k.le)).bij (k.bijective.comp h.bijective)

theorem lift (h : Bij p a b) (y : Y.obj b) :
    ∃ x : X.obj a, Lands p x y :=
  let ⟨x, hx⟩ := h.bijective.surjective y
  ⟨x, _, p.runs h.le, hx⟩

theorem uniq (h : Bij p a b) {x' : X.obj a} (i : Lands p x y) (j : Lands p x' y) :
    x = x' :=
  h.bijective.injective (by
    rw [← i.uniq ((p.runs h.le).lands x), ← j.uniq ((p.runs h.le).lands x')])

theorem zero_iff (h : Bij p a b) (i : Lands p x y) : x = 0 ↔ y = 0 := by
  constructor <;> rintro rfl
  · exact i.uniq (.zero h.le)
  · exact h.uniq i (.zero h.le)


theorem pow (h : Bij p a b) (ι : Type) : Bij (p.pow ι) a b :=
  ⟨h.le, Bijective.piMap (fun _ => h.bijective)⟩

/-- Two-sided inverse criterion by running a composite each way. -/
theorem of_inverse {r : Path Y X} (h : Path.unit X ≤ p ≫ₛ r) (k : Path.unit Y ≤ r ≫ₛ p)
    (i : a+p.fee ≤ b) (j : b+r.fee ≤ a) : Bij p a b :=
  ⟨i,
    LeftInverse.injective (g := r.map j) (fun x =>
      ((((p.runs i).lands x).seq ((r.runs j).lands _)).cheaper h).uniq (.self x)),
    RightInverse.surjective (g := r.map j) (fun y =>
      ((((r.runs j).lands y).seq ((p.runs i).lands _)).cheaper k).uniq (.self y))⟩

end Bij
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
