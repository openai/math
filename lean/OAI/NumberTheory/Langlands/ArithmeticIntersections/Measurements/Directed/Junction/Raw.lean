module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction.Booth

/-!
# Slot insertion and its passage through slices at a directed junction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [SemTensor C]

lemma yang (X W : C) :
    (tSwapRight (X ⊗ₒ W) W W).hom ≫ₐ (tSwapRight X W W).hom ▷ₐ W ≫ₐ
      (tSwapRight (X ⊗ₒ W) W W).hom =
    (tSwapRight X W W).hom ▷ₐ W ≫ₐ (tSwapRight (X ⊗ₒ W) W W).hom ≫ₐ
      (tSwapRight X W W).hom ▷ₐ W := by
  have nat : (X ⊗ₒ W) ◁ₐ (tBraid W W).hom ≫ₐ (tSwapRight ..).hom =
      (tSwapRight X W (W ⊗ₒ W)).hom ≫ₐ (X ◁ₐ (tBraid W W).hom) ▷ₐ W := by
    simpa only [tMap_aid] using tSwapRight_nat (aid X) (aid W) (tBraid W W).hom
  have iso := ((tRight W).iso (tAssoc X W W)).hom_isIso
  change (Mor.IsIso ((tAssoc X W W).hom ▷ₐ W)) at iso
  apply iso.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [tSwapRight_mul, ← Mor.seq_assoc, tSwapRight_assoc, Mor.seq_assoc, nat]

  rw [← wr_seq, tSwapRight_assoc, wr_seq, ← Mor.seq_assoc, ← tSwapRight_mul]
  simp only [Mor.seq_assoc]

/-- A reverse factorization of an endochannel, through M. -/
def Cross (M : C) {W U : C} (f : Channel W U U) : Prop :=
  ∃ (g : Mor U (M ⊗ₒ W)) (h : Mor (M ⊗ₒ W) U),
    f = g ▷ₐ W ≫ₐ (tSwapRight M W W).hom ≫ₐ h ▷ₐ W

lemma Cross.lift {M W U : C} {f : Channel W U U} (hf : Cross M f) :
    Cross (M ⊗ₒ W)
      ((tSwapRight U W W).hom ≫ₐ f ▷ₐ W ≫ₐ (tSwapRight U W W).hom) := by
  obtain ⟨g,h,rfl⟩ := hf
  refine ⟨g ▷ₐ W ≫ₐ (tSwapRight M W W).hom, (tSwapRight M W W).hom ≫ₐ h ▷ₐ W, ?_⟩
  simp only [wr_seq, Mor.seq_assoc]
  rw [← Mor.seq_assoc, ← tSwapRight_nat g, tSwapRight_nat h]
  simp only [← Mor.seq_assoc]
  congr 1
  simp only [Mor.seq_assoc, yang]

/-- Family of endomaps used for forward insertion and emission. -/
structure Slots (W U : C) (n : ℕ) where
  ins : Fin (n+1) → Channel W U U
  emit : Fin (n+1) → Channel W U U
  diag (i) : ins i ≫ₐ emit i = aid _

namespace Slots

variable {W U : C} {n : ℕ}

def Valid (s : Slots W U n) (M : C) : Prop :=
  ∀ i j, i ≠ j → Cross M (s.ins i ≫ₐ s.emit j)

def more (s : Slots W U n) : Slots W (U ⊗ₒ W) (n+1) where
  ins := Fin.cases (aid _) (fun i => (tSwapRight U W W).hom ≫ₐ s.ins i ▷ₐ W)
  emit := Fin.cases (aid _) (fun i => s.emit i ▷ₐ W ≫ₐ (tSwapRight U W W).hom)
  diag i := by
    cases i using Fin.cases
    · simp
    · simp only [Fin.cases_succ, Mor.seq_assoc]
      rw [← Mor.seq_assoc (_ ▷ₐ _), ← wr_seq, diag, tMap_aid, Mor.aid_seq, tSwapRight_invol]

lemma valid_more (s : Slots W U n)
    (h : ∀ i j, i ≠ j → Cross U
      ((tSwapRight U W W).hom ≫ₐ (s.ins i ≫ₐ s.emit j) ▷ₐ W ≫ₐ (tSwapRight U W W).hom)) :
    s.more.Valid U := by
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · rename_i j
    exact ⟨s.emit j, aid _, by simp [more]⟩
  · rename_i i
    exact ⟨aid _, s.ins i, by simp [more]⟩
  · rename_i i j
    simpa only [more, Fin.cases_succ, wr_seq, Mor.seq_assoc] using h i j (ne ∘ congrArg Fin.succ)

end Slots

def pile (W seed : C) : ℕ → C
  | 0 => seed
  | n+1 => pile W seed n ⊗ₒ W

lemma pile_succ (W seed : C) (n) : pile W seed (n+1) = pile W seed n ⊗ₒ W := rfl

lemma slots (W seed : C) (n : ℕ) :
    ∃ s : Slots W (pile W seed (n+1)) (n+1), s.Valid (pile W seed n) := by
  induction n with
  | zero =>
    let s : Slots W (pile W seed 0) 0 := ⟨fun _ => aid _, fun _ => aid _, fun _ => by simp⟩
    exact ⟨s.more, s.valid_more fun i j h => (h (by omega)).elim⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s.more, s.valid_more fun i j h => (hs i j h).lift⟩


/-! ## Passing templates to successive slices -/

/-- A roof defining a slice. -/
structure Slice (X : C) where
  top : C
  obj : C
  i : Mor top X
  p : Mor top obj

namespace Slice

variable {X Y M W : C}

structure Clean (W : C) (s : Slice X) : Prop where
  mono {T : C} : Function.Injective (fun f : Mor T _ => f ≫ₐ s.i ▷ₐ W)
  epi {T : C} : Function.Injective (fun f : Mor _ T => s.p ▷ₐ W ≫ₐ f)

/-- Step descends by restriction and quotient. -/
def Carries (s : Slice X) (t : Slice Y) {o} (f : Step W o X Y) (g : Step W o s.obj t.obj) : Prop :=
  ∃ h : Step W o s.top t.top,
    h ≫ₐ (carry W (!o)).map t.i = (carry W o).map s.i ≫ₐ f ∧
    h ≫ₐ (carry W (!o)).map t.p = (carry W o).map s.p ≫ₐ g

def Shadow (s : Slice X) (t : Slice Y) (f : Channel W X Y) (g : Channel W s.obj t.obj) : Prop :=
  ∃ h : Channel W s.top t.top,
    h ≫ₐ t.i ▷ₐ W = s.i ▷ₐ W ≫ₐ f ∧
    h ≫ₐ t.p ▷ₐ W = s.p ▷ₐ W ≫ₐ g

def Shift (s t : Slice X) (g : Mor s.obj t.obj) : Prop :=
  ∃ h : Mor s.top t.top, h ≫ₐ t.i = s.i ∧ h ≫ₐ t.p = s.p ≫ₐ g

variable {s : Slice X} {t : Slice Y} {m : Slice M}

theorem Shadow.unique (hs : Clean W s) (ht : Clean W t)
    {f f' g g'} (h : Shadow s t (W := W) f g) (h' : Shadow s t (W := W) f' g')
    (he : f = f') : g = g' := by
  obtain rfl := he
  obtain ⟨k,hk,hg⟩ := h
  obtain ⟨k',hk',hg'⟩ := h'
  obtain rfl := ht.mono (hk.trans hk'.symm)
  exact hs.epi (hg.symm.trans hg')

theorem Shift.shadow (W : C) {t : Slice X} {g} (h : s.Shift t g) :
    s.Shadow t (aid _) (g ▷ₐ W) := by
  obtain ⟨k,hk,hg⟩ := h
  refine ⟨k ▷ₐ W, ?_, ?_⟩
  · rw [← wr_seq, hk, Mor.seq_aid]
  · rw [← wr_seq, hg, wr_seq]

theorem Carries.shadow {o} {f : Step W o X M} {g : Step W (!o) M Y}
    {f' g'} (hf : Carries s m f f') (hg : Carries m t g g') :
    Shadow s t (pair o f g) (pair o f' g') := by
  obtain ⟨F,Fi,Fp⟩ := hf
  obtain ⟨G,Gi,Gp⟩ := hg
  refine ⟨pair o F G, ?_, ?_⟩
  · rw [← pair_post, Gi, ← pair_slide, Fi, pair_pre]
  · rw [← pair_post, Gp, ← pair_slide, Fp, pair_pre]

def Allows (W : C) (o : Bool) (s : Slice X) (t : Slice Y) : Prop :=
  ∀ f : Step W o X Y, ∃ g, Carries s t f g

/-- Slice the raw insertion family, producing a template. -/
theorem template (x : Micro) (f : Slots W X (x.n+1)) (hf : f.Valid M)
    (s t : Slice X) (u : Slice (X ⊗ₒ W)) (v : Slice M)
    (hs : Clean W s) (ht : Clean W t) {q} (hq : Shift s t q)
    (hsu : Allows W false s u) (hut : Allows W (!false) u t)
    (hsv : Allows W true s v) (hvt : Allows W (!true) v t) :
    ∃ a : Template W x, a.b = ⟨s.obj,t.obj,q⟩ ∧ a.M false = u.obj ∧ a.M true = v.obj := by
  choose ins hi using fun i : x.Slot => hsu (f.ins i)
  choose emit he using fun i : x.Slot => hut (f.emit i)
  have aux (ij : x.Holes) :
      ∃ (g : Step W true s.obj v.obj) (h : Step W (!true) v.obj t.obj),
        pair true g h = pair false (ins ij.1) (emit ij.2.val) := by
    obtain ⟨G,H,h⟩ := hf _ _ (Micro.Holes.ne ij)
    obtain ⟨g,hg⟩ := hsv G
    obtain ⟨k,hk⟩ := hvt H
    refine ⟨g,k,Shadow.unique hs ht (hg.shadow hk) ((hi _).shadow (he _)) ?_⟩
    rw [pair_true]
    exact h.symm
  choose g k e using aux

  refine ⟨⟨⟨s.obj,t.obj,q⟩, (fun o => cond o v.obj u.obj), ins, emit, g, k, e, ?_⟩, rfl, rfl, rfl⟩
  intro i
  exact Shadow.unique hs ht ((hi i).shadow (he i)) (hq.shadow W) (f.diag i)

end Slice

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
