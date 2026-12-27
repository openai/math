module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan.Fork

@[expose] public section
noncomputable section

/-!
# Multi-slot trim and sign setup

Trim across a whole axis. Sign setup for a certificate separating slot
z: on the first axis, x and y have opposite signs; on the second
axis, z has negative slope.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan

variable {W : Type} [CommRing W] {α : Type} {s : Scene W α}

def Away (s t : Scene W α) (a b : Fin 7) :=
  ∀ i p, p ≠ a → p ≠ b → Keep s t i p

variable [Shop W] [Fintype α] {M : Clock W} {D : α → ℝ} {d : ℕ}

namespace Fit

private lemma trim_slots {a} (h : Fit M D d s) (S : Finset Slot)
    (L : Triple Line) (ax : ∀ i, (L i).axis = a) (A : Triple Span)
    (ba : ∀ i, (A i).bound (M d))
    (w : ∀ i ∈ S, Holds s i (L i) (A i)) :
    Spread M D d (d+3*S.card) s (fun t =>
      (∀ i p, i ∉ S ∨ p ≠ a → Keep s t i p) ∧
      ∀ i ∈ S, Bounded t i (M (d+3*S.card)) ∧
        ∃ J : Span, J.sub (A i) ∧ J.width ≤ 1 / M d ∧ Holds t i (L i) J) := by
  induction S using Finset.induction_on generalizing d s with
  | empty => exact .pure h (by simp) ⟨fun _ _ _ => .refl,by simp⟩
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi,
        show d+3*(S.card+1) = d+2+1+3*S.card by omega]
    refine (h.trim (w i (by simp)) (ba i)).bind (by omega) ?_
    rintro t ht ⟨k,b,J,j,r,g⟩
    rw [ax] at k
    have w' (m) (hm : m ∈ S) : Holds t m (L m) (A m) :=
      (w m (Finset.mem_insert_of_mem hm)).keep
        (k m _ (.inl (ne_of_mem_of_not_mem hm hi)))
    have e : M d ≤ M (d+2+1) := M.mono (by omega)
    refine (ih ht (fun m => (ba m).mono e) w').map ?_
    rintro u ⟨l,c⟩
    constructor
    · rintro m p (v|v)
      · simp at v
        exact (k m p (.inl v.1)).trans (l m p (.inl v.2))
      · exact (k m p (.inr v)).trans (l m p (.inr v))
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl|v
      · exact ⟨(b.keep (fun p => l m p (.inl hi))).mono (M.mono (by omega)),
          J,j,r,g.keep (l m _ (.inl hi))⟩
      · obtain ⟨bd,K,x,y,z⟩ := c m v
        exact ⟨bd,K,x,y.trans (one_div_le_one_div_of_le (M.pos d) e),z⟩

lemma trim_all {a} (h : Fit M D d s)
    (L : Triple Line) (ax : ∀ i, (L i).axis = a) (A : Triple Span)
    (ba : ∀ i, (A i).bound (M d))
    (w : ∀ i, Holds s i (L i) (A i)) :
    Spread M D d (d+9) s (fun t =>
      (∀ i p, p ≠ a → Keep s t i p) ∧
      (∀ i, Bounded t i (M (d+9))) ∧
      ∃ B : Triple Span, (∀ i, (B i).sub (A i)) ∧
        (∀ i, (B i).width ≤ 1 / M d) ∧ (∀ i, Holds t i (L i) (B i))) := by
  have e := trim_slots h Finset.univ L ax A ba (fun i _ => w i)
  rw [show 3 * (Finset.univ : Finset Slot).card = 9 by simp [Slot]] at e
  refine e.map ?_
  rintro t ⟨k,g⟩
  choose B c f v using fun i => (g i (Finset.mem_univ i)).2
  exact ⟨fun i p n => k i p (.inr n),fun i => (g i (Finset.mem_univ i)).1,
    B,c,f,v⟩

end Fit

structure Trio (x y z : Slot) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  cases (i : Slot) : i = x ∨ i = y ∨ i = z

lemma trio (z : Slot) : ∃ x y, Trio x y z := by
  exact ⟨z+1,z+2,by
    constructor
    · fin_cases z <;> decide
    · fin_cases z <;> decide
    · fin_cases z <;> decide
    · fin_cases z <;> decide⟩

variable {x y z : Slot}

/-- Sign setup at clock bound T. -/
def Signs (s : Scene W α) (x y z : Slot) (l k : Line) (q : Bool) (T : ℝ) :=
  (∀ i, Bounded s i T) ∧ Wall s x l (1/T) T ∧ Wall s y l (-T) (-(1/T)) ∧
    Wall s z (k.paired q) (-T) (-(1/T))

lemma Fit.signs (h : Fit M D d s) (r : Trio x y z) (a : Fin 7) (k : Line) :
    Spread M D d (d+8) s (fun t =>
      Away s t a k.axis ∧
      ∃ l : Line, l.axis = a ∧ ∃ q, Signs t x y z l k q (M (d+8))) := by
  let m : Line := ⟨a, default⟩
  refine (h.sign x m).bind (by omega) ?_
  rintro t ht ⟨o,b,p,v⟩
  refine (ht.negative y (m.dir p)).bind (by omega) ?_
  rintro u hu ⟨o',b',p',v'⟩
  rw [Line.dir_axis] at o'
  refine (hu.negative z k).map ?_
  rintro w ⟨o'',b'',q,v''⟩
  have tx (j) := (o' x j (.inl r.xy)).trans (o'' x j (.inl r.xz))
  have ty (j) := o'' y j (.inl r.yz)
  have ex : M (d+2) ≤ M (d+8) := M.mono (by omega)
  have ey : M (d+2+1+2) ≤ M (d+8) := M.mono (by omega)
  refine ⟨fun i j ja jb => (o i j (.inr ja)).trans
      ((o' i j (.inr ja)).trans (o'' i j (.inr jb))),
    (m.dir p).paired p', by simp [m], q, ?_,
    ((v.paired b p').keep (tx _)).mono
      (one_div_le_one_div_of_le (M.pos _) ex) ex,
    (v'.keep (ty _)).mono (neg_le_neg ey)
      (neg_le_neg (one_div_le_one_div_of_le (M.pos _) ey)),
    v''⟩
  intro i
  rcases r.cases i with e|e|e <;> rw [e]
  · exact (b.keep tx).mono ex
  · exact (b'.keep ty).mono ey
  · exact b''

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Fan
