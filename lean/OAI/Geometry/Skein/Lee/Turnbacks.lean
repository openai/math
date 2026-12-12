import OAI.Geometry.Skein.Lee.SupportRigidity

/-!
Counting the boundary components of cups, caps and turnbacks gives the minimum filtration degree of
the corresponding maps.
-/

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical

abbrev Orientations (n : ℕ) := Fin n → Bool

def checkerboard {n} (i : Fin n) : Bool := decide (i.val%2 = 0)

def boundary (n : ℕ) : Boundary := ⟨{i : Fin n//checkerboard i}, {i : Fin n//¬ checkerboard i}⟩

def endpointEquiv (n) : (boundary n).Points ≃ Fin n :=
  Equiv.sumCompl (fun i : Fin n => checkerboard i)

variable {m n p : ℕ}

abbrev CountingMatrix (m n : ℕ) := Matrix (Orientations m) (Orientations n) ℕ

def colorVector (n) : ((boundary n).Points → Bool) ≃ Orientations n :=
  Equiv.arrowCongr (endpointEquiv n) (Equiv.refl Bool)

abbrev Resolution (m n : ℕ) := Boundary.Resolution (boundary m) (boundary n)

abbrev sourceColors {x : Diagram.Resolution m n} (v : State x) :=
  colorVector m (Boundary.sourceColors v)

abbrev targetColors {x : Diagram.Resolution m n} (v : State x) :=
  colorVector n (Boundary.targetColors v)

lemma aligned_iff {x y : Diagram.Resolution m n} (v : State x) (w : State y) :
    SameEnds v w ↔ Diagram.sourceColors v = Diagram.sourceColors w ∧ Diagram.targetColors v =
      Diagram.targetColors w := by
  simp only [Diagram.sourceColors, Diagram.targetColors, Equiv.apply_eq_iff_eq]
  exact sameEnds_iff _ _

abbrev StatesWithEnds (x : Diagram.Resolution m n) (a : Orientations m) (b : Orientations n) :=
   {v : State x// Diagram.sourceColors v = a ∧ Diagram.targetColors v = b}

def counts (x : Diagram.Resolution m n) : CountingMatrix m n :=
  Matrix.of fun i j => Fintype.card (StatesWithEnds x i j)

lemma counts_apply (x : Diagram.Resolution m n) (a b) :
    counts x a b = Fintype.card (StatesWithEnds x a b) := rfl

lemma counts_comp (x : Diagram.Resolution m n) (y : Diagram.Resolution n p) :
   counts (x◆y) = counts x * counts y := by
  ext i j
  let f (v : StatesWithEnds (x◆y) i j) : Σ k, StatesWithEnds x i k × StatesWithEnds y k j :=
    ⟨Diagram.targetColors (Boundary.components v.val).1,
     ⟨(Boundary.components v.val).1, (congrArg _ (colors_components _).1.symm).trans v.prop.1, rfl⟩,
     ⟨(Boundary.components v.val).2, congrArg _ (compatible _).symm, (congrArg _ (colors_components _).2.symm).trans v.prop.2⟩⟩
  have u : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (Tangle.state_ext (congrArg (fun g => (g.2.1.val, g.2.2.val))
            h)), ?_⟩
    rintro ⟨k, ⟨a, la, rfl⟩, ⟨b, j, g⟩⟩
    let t := glueColorings a b ((colorVector n).injective j.symm)
    refine ⟨⟨t, congrArg (colorVector m) (colors_components t).1 |>.trans ?_,
          (congrArg (colorVector p) (colors_components t).2).trans ?_⟩, ?_⟩
    · rw [show Boundary.components t = (_, _) from components_glue ..]; exact la
    · rw [show Boundary.components t = (_, _) from components_glue ..]; exact g

    dsimp only [f]
    generalize_proofs _ _ _ e w
    generalize ht : Boundary.components t = z at *
    have := ht.symm.trans (components_glue ..)
    cases this
    rfl
  rw [counts_apply, Fintype.card_congr (Equiv.ofBijective _ u)]
  simp [Matrix.mul_apply, counts_apply]

lemma counts_pos_iff {x : Diagram.Resolution m n} {a b} :
    0 < counts x a b ↔ Nonempty (StatesWithEnds x a b) :=
  Fintype.card_pos_iff

lemma counts_pos_of_state {x : Diagram.Resolution m n} (s : State x) :
    0 < counts x (Diagram.sourceColors s) (Diagram.targetColors s) :=
  counts_pos_iff.mpr ⟨⟨s, rfl, rfl⟩⟩

lemma counts_eq_pow {x : Diagram.Resolution m n} {π} {V : Type} [Fintype V] (w : Components x π V)
    (s : State x) :
    counts x (Diagram.sourceColors s) (Diagram.targetColors s) = 2^ Fintype.card V := by
  let f (i : V→Bool) := w.coloringEquiv Bool (s.L, i)
  let e : (V→Bool) ≃ StatesWithEnds x (Diagram.sourceColors s) (Diagram.targetColors s) :=
    ⟨fun i => ⟨f i, (aligned_iff _ _).mp ((w.aligned w).mpr (w.left_extend ..))⟩,
     fun t => w.loop t.val, fun i => w.loop_at _ _,
     fun t=>Subtype.ext (by change w.coloringEquiv _ (s.L,_) = _; rw [← ((aligned_iff ..).mpr t.prop).1,w.extend_restrict])⟩
  rw [counts_apply, Fintype.card_congr e.symm]
  simp

def MultiplicityFree (M : CountingMatrix m n) := ∀a b, M a b ≤ 1

lemma multiplicityFree_counts {x : Diagram.Resolution m n} {π} (w : ThroughMatching x π) :
    MultiplicityFree (counts x) := by
  intro a b
  by_cases o : 0 < counts x a b
  · obtain ⟨⟨i, rfl, rfl⟩⟩ := counts_pos_iff.mp o
    simp [counts_eq_pow w]
  omega

private lemma state_unique {ι : Type} {i j : ι} (e : ∀ f : ι→Bool, f i = f j) : i = j := by
  by_contra q
  simpa [Ne.symm q] using e (fun a => decide (a = i))

lemma permutation_unique {x y : Diagram.Resolution m n} {π ρ} {V W : Type}
  (u : Components x π V) (v : Components y ρ W)
  (w : ∀a b, 0 < counts x a b → 0 < counts y a b) : π = ρ := by
  apply Equiv.symm_bijective.injective
  ext1 c
  apply state_unique
  intro f
  let g := u.coloringEquiv Bool (f, fun _ => true)
  obtain ⟨⟨i, t⟩⟩ := counts_pos_iff.mp (w _ _ (counts_pos_of_state g))
  obtain ⟨e, j⟩ := (aligned_iff ..).mpr t
  have := congrFun j c
  rw [u.right_eq g, v.right_eq i, e, u.left_extend] at this
  exact this.symm

lemma transport_components {A B V W : Type} {x : Matching A B} {π} (e : V≃W)
    (v : Components x π V) : Nonempty (Components x π W) := by
  refine ⟨⟨fun U => (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e.symm
   (Equiv.refl _))).trans (v.coloringEquiv U), fun f g => v.left_extend .., v.right_eq, fun f i j => v.natural ..⟩⟩

def positiveColoring {A B : Type} (x : Matching A B) : State x :=
  ⟨fun _ => true, fun _ => true,
      fun _ => true, by intro i; generalize x.strands i = v; cases i <;> cases v <;>rfl⟩

lemma exists_throughMatching {x : Diagram.Resolution m n} (u : MultiplicityFree (counts x)) :
    ∃ π, Nonempty (ThroughMatching x π) := by
  obtain ⟨v, _, π, ⟨p⟩⟩ := Components.exists_components x
  let := Fintype.ofFinite v
  have o :=
    u (Diagram.sourceColors (positiveColoring x)) (Diagram.targetColors (positiveColoring x))
  rw [counts_eq_pow p] at o
  have : Fintype.card v = 0 := by
    by_contra d
    exact (lt_self_iff_false (1 : ℕ)).mp
      ((one_lt_pow₀ (by decide) d).trans_le o)
  exact ⟨_, transport_components (Fintype.equivOfCardEq
      (show Fintype.card v=Fintype.card Empty from by simp [this])) p⟩

lemma exists_components {x y : Diagram.Resolution m n} {π} (u : ThroughMatching x π) {V : Type}
    [Fintype V]
   (d : counts y = (2^Fintype.card V : ℕ) • counts x) : Nonempty (Components y π V) := by
  obtain ⟨v, _, ρ, ⟨w⟩⟩ := Components.exists_components y
  let := Fintype.ofFinite v
  have := permutation_unique u w fun a b h=> by rw [d]; exact mul_pos (by positivity) h
  subst ρ
  obtain ⟨⟨a, j⟩⟩ := counts_pos_iff.mp (by rw [d]; exact mul_pos (by positivity) (counts_pos_of_state (positiveColoring x)))
  have := counts_eq_pow w a
  rw [d, j.1, j.2, Matrix.smul_apply, counts_eq_pow u, smul_eq_mul, Fintype.card_empty, pow_zero,
      mul_one] at this
  exact transport_components (Fintype.equivOfCardEq ((pow_right_strictMono₀ (by decide)).injective
        this.symm)) w

lemma exists_coloringEquiv {x y : Diagram.Resolution m n} (u : MultiplicityFree (counts x))
    (w : counts x = counts y) :
   Nonempty (ColoringEquiv x y) := by
  obtain ⟨π, ⟨v⟩⟩ := exists_throughMatching u
  obtain ⟨t⟩ := exists_components v (V := Empty) (show counts y = _ from by simp [w])
  exact ⟨v.ofLoopEquiv t (Equiv.refl _)⟩

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

abbrev Position (n : ℕ) := Fin (n+1)

namespace Position

def top (i : Position n) : Fin (n+2) := ⟨i, by omega⟩

def bot (i : Position n) : Fin (n+2) := ⟨i.val+1, by omega⟩

def skipPair (i : Position n) (k : Fin n) : Fin (n+2) :=
   ⟨if k.val < i then k.val else k.val+2, by split<;>omega⟩

lemma injective (i : Position n) : Function.Injective (skipPair i) := by
  intro a b e
  simp only [skipPair, Fin.mk.injEq] at e
  exact Fin.ext (by split_ifs at e <;> omega)

lemma not_top (i : Position n) (k) : skipPair i k ≠ top i := by
  simp only [skipPair, top, ne_eq, Fin.mk.injEq]; split<;>omega

lemma not_bot (i : Position n) (k) : skipPair i k ≠ bot i := by
  simp only [skipPair, bot, ne_eq, Fin.mk.injEq]; split<;>omega

lemma top_ne_bot (i : Position n) : top i ≠ bot i := Fin.ne_of_val_ne (by simp [top, bot])

lemma cover (i : Position n) (k : Fin (n+2)) : k = top i ∨ k = bot i ∨ ∃j, k = skipPair i j := by
  by_cases h : k = top i ∨ k = bot i
  · rcases h with h|h <;>simp [h]
  simp [Fin.ext_iff, top, bot] at h
  exact Or.inr (Or.inr ⟨⟨if k.val < i then k.val else k.val-2, by split<;>omega⟩,
    Fin.ext (by simp only [skipPair]; split_ifs<;> omega)⟩)

@[simp] lemma checkerboard_skipPair (i : Position n) (k) :
    checkerboard (skipPair i k) = checkerboard k := by
  have h : (skipPair i k).val % 2 = k.val % 2 := by simp only [skipPair]; split_ifs <;> omega
  simp only [checkerboard, h]

def insertPairEquiv (i : Position n) : Fin n ⊕ Bool ≃ Fin (n+2) := by
  refine Equiv.ofBijective (Sum.elim (skipPair i)
    (fun b => if b then top i else bot i)) ⟨?_, fun j => ?_⟩
  · rintro (a|(_|_)) (b|(_|_)) e
    all_goals first| rfl | exact (not_top i _ e).elim | exact (not_bot i _ e).elim | exact (not_top i _ e.symm).elim | exact (not_bot i _ e.symm).elim | exact (top_ne_bot i e).elim | exact (top_ne_bot i e.symm).elim | exact congrArg Sum.inl (injective i e)
  obtain e|e|⟨j,e⟩:=cover i j
  exacts [⟨.inr true, e.symm⟩, ⟨.inr false, e.symm⟩, ⟨.inl _, e.symm⟩]

def extendColoring (i : Position n) (a : Orientations n) (b : Bool) : Orientations (n+2) :=
  (Sum.elim a (fun _ => b)) ∘ (insertPairEquiv i).symm

@[simp] lemma add_top (i : Position n) (a b) : Position.extendColoring i a b (top i) = b :=
  congrArg (Sum.elim a _) ((insertPairEquiv i).symm_apply_apply (.inr true))

@[simp] lemma add_bot (i : Position n) (a b) : Position.extendColoring i a b (bot i) = b :=
  congrArg (Sum.elim a _) ((insertPairEquiv i).symm_apply_apply (.inr false))

@[simp] lemma add_go (i : Position n) (a b j) :
    Position.extendColoring i a b (skipPair i j) = a j :=
  congrArg (Sum.elim a _) ((insertPairEquiv i).symm_apply_apply (.inl j))

lemma inj {i : Position n} {a b c d} (u : Position.extendColoring i a b =
      Position.extendColoring i c d) :
    a = c ∧ b = d := by
  exact ⟨funext fun j=>by simpa using congrFun u (skipPair i j),
    by simpa using congrFun u (top i)⟩

lemma eq_add {i : Position n} {v a b} (t : v (top i) = b)
    (u : v (bot i) = b) (g : ∀j, v (skipPair i j) = a j) :
    v = Position.extendColoring i a b := by
  funext j; obtain rfl|rfl|⟨_,rfl⟩:= cover i j
  all_goals simp [t, u, g]

def Near (i j : Position n) := i.val+1 = j.val ∨ j.val+1 = i.val

lemma Near.symm {i j : Position n} (h : Near i j) : Near j i := Or.symm h

def Apart (i j : Position (n+2)) (k l : Position n) :=
  k.val ≤ l.val ∧ i.val = k.val ∧ j.val = l.val+2 ∨
  l.val ≤ k.val ∧ j.val = l.val ∧ i.val = k.val+2

lemma apart_symm {i j k} {l : Position n} (h : Apart i j k l) : Apart j i l k := h.symm

lemma skipPair_eq {i j : Position n} (d : i.val+1 = j.val) (k : Fin n) (e : k.val ≠ i.val) :
  skipPair i k = skipPair j k := Fin.ext (by simp only [skipPair]; split_ifs <;>omega)

lemma adjacent_aux {i j : Position n} (d : i.val+1 = j.val) :
  ∃ k : Fin n, top j = bot i ∧
    skipPair j k = top i ∧ skipPair i k = bot j ∧ ∀ t : Fin n, t ≠ k → skipPair i t =
      skipPair j t := by
  refine ⟨⟨i.val, by omega⟩, Fin.ext d.symm, Fin.ext ?_, Fin.ext ?_, fun t e => skipPair_eq d _
      (fun h => e (Fin.ext h))⟩
  all_goals simp only [skipPair, top, bot]; split<;> omega

lemma tops {i j l} {k : Position n} (h : Apart i j k l) : top i = skipPair j (top k) := by
 unfold Apart at h
 apply Fin.ext; change i.val = if k.val < j.val then k.val else k.val + 2; split <;> omega

lemma bots {i j l} {k : Position n} (h : Apart i j k l) : bot i = skipPair j (bot k) := by
 unfold Apart at h
 apply Fin.ext; change i.val+1 = if k.val+1 < j.val then k.val+1 else k.val+1+2; split <;> omega

lemma skipPair_comm {i j l} {k : Position n} (h : Apart i j k l) (t : Fin n) :
   skipPair i (skipPair l t) = skipPair j (skipPair k t) := by
 unfold Apart at h
 apply Fin.ext; simp only [skipPair]; split_ifs<;> omega

end Position

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Position
variable {m : ℕ}
variable {i j : Position n}

def cupMatrix (i : Position n) : CountingMatrix n (n+2) := Matrix.of fun a b =>
  if ∃ k, Position.extendColoring i a k = b then 1 else 0

def capMatrix (i : Position n) := (cupMatrix i)ᵀ

def turnbackMatrix (i : Position n) := capMatrix i * cupMatrix i

lemma cupMatrix_apply (i : Position n) (a b) :
    cupMatrix i a b = if ∃ k, Position.extendColoring i a k = b then 1 else 0 := rfl

lemma multiplicityFree_cup (i : Position n) : MultiplicityFree (cupMatrix i) :=
  fun a b => by rw [cupMatrix_apply]; split <;>simp

lemma exists_add (i : Position n) {x : Orientations (n+2)}
   (h : x (top i) = x (bot i)) : x = Position.extendColoring i (x ∘ skipPair i) (x (top i)) :=
  eq_add rfl h.symm (fun _ => rfl)

lemma exists_extension_iff {x : Orientations (n+2)} {a} :
    (∃ b, Position.extendColoring i a b = x) ↔ x (top i) = x (bot i) ∧ x ∘ skipPair i = a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨by simp, funext fun j => add_go ..⟩
  rintro ⟨e, rfl⟩
  exact ⟨_, (exists_add _ e).symm⟩

lemma cap_mul (i : Position n) (y : CountingMatrix n m) (a b) :
  (capMatrix i*y) a b = if a (top i) = a (bot i) then y (a∘skipPair i) b else 0 := by
  simp_rw [Matrix.mul_apply, capMatrix, Matrix.transpose_apply, cupMatrix_apply, exists_extension_iff]
  split <;> rename_i e <;> simp [e]

lemma mul_cup (i : Position n) (y : CountingMatrix m n) (a b) :
  (y*cupMatrix i) a b = if b (top i) = b (bot i) then y a (b∘skipPair i) else 0 := by
  rw [← Matrix.transpose_apply (M := y*cupMatrix i) (i := b) (j := a), Matrix.transpose_mul,
      ←capMatrix, cap_mul]
  rfl

lemma cup_mul (i : Position n) (y : CountingMatrix (n+2) m) (a b) :
  (cupMatrix i*y) a b = ∑ c, y (Position.extendColoring i a c) b := by
  have r x : cupMatrix i a x=∑ c, (if Position.extendColoring i a c = x then 1 else 0) := by
    rw [cupMatrix_apply]; split
    · rename_i h
      obtain ⟨k, rfl⟩ := h
      have r c : Position.extendColoring i a c = Position.extendColoring i a k ↔ c = k := ⟨fun u => (inj u).2, by simp (config := {contextual := true})⟩
      simp [r]
    rename_i h
    push Not at h
    simp_rw [ite_eq_right (h _)]
    simp
  simp_rw [Matrix.mul_apply, r, Finset.sum_mul]
  rw [Finset.sum_comm]; simp

lemma multiplicityFree_turnback (i : Position n) : MultiplicityFree (turnbackMatrix i) := by
 intro x y
 rw [turnbackMatrix, cap_mul]; split
 exacts [multiplicityFree_cup i _ _, Nat.zero_le _]

lemma turnbackMatrix_pos_iff (i : Position n) (x y) :
  0 < turnbackMatrix i x y ↔ x (top i) = x (bot i) ∧ y (top i) = y (bot i) ∧ x ∘skipPair i =
    y ∘skipPair i := by
 simp_rw [turnbackMatrix, cap_mul, cupMatrix_apply, exists_extension_iff]
 split_ifs <;> grind

lemma bubble (i : Position n) : cupMatrix i * capMatrix i = (2 : ℕ) • (1 : CountingMatrix n n) := by
  ext a b
  simp_rw [cup_mul, capMatrix, Matrix.transpose_apply, cupMatrix_apply, exists_extension_iff, add_top, add_bot,
    show ∀ c, Position.extendColoring i a c ∘skipPair i = a from fun c => funext fun _ => add_go ..]
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases e : a = b <;> simp [e]

lemma cup_cap_cancel (h : Near i j) : cupMatrix i * capMatrix j = 1 := by
  suffices ∀ i j : Position n, i.val+1 = j.val → cupMatrix i*capMatrix j = 1 by
    obtain h|h:=h
    · exact this i j h
    simpa [Matrix.transpose_mul, capMatrix] using congrArg Matrix.transpose (this j i h)
  intro i j d
  obtain ⟨k, v, u, w, r⟩ := adjacent_aux d
  ext x y
  rw [cup_mul]
  have q c :
      (∃ a, Position.extendColoring j y a = Position.extendColoring i x c) ↔ c = x k ∧ x = y := by
    rw [exists_extension_iff, v, ← w, add_bot, add_go]
    refine and_congr_right (fun e => ?_)
    rw [show Position.extendColoring i x c ∘skipPair j = x from funext fun l => by
       by_cases t : l = k
       · simp [t, u, e]
       simp [←r l t]]
  simp_rw [capMatrix, Matrix.transpose_apply, cupMatrix_apply, q]
  rw [Matrix.one_apply]; split <;> rename_i e <;> simp [e]

variable {i j : Position (n+2)} {k l : Position n}

lemma cup_cup_disjoint (p : Apart i j k l) :
    cupMatrix k * cupMatrix j = cupMatrix l * cupMatrix i := by
  ext x y
  have f := tops p; have g := tops (apart_symm p)
  simp_rw [mul_cup, cupMatrix_apply, exists_extension_iff, Function.comp_apply,
    ←f, ← g, ←bots p, ←bots (apart_symm p),
    show ((y ∘ skipPair j) ∘ skipPair k) = ((y ∘skipPair i) ∘ skipPair l) from
      funext fun _ => congrArg y (skipPair_comm p _).symm]
  split_ifs <;> grind

lemma cup_cap_disjoint (p : Apart i j k l) :
    cupMatrix i * capMatrix j = capMatrix l * cupMatrix k := by
  ext x y
  have w c : (∃b, Position.extendColoring j y b = Position.extendColoring i x c) ↔
      x (top l) = x (bot l) ∧ y (bot k) = y (top k) ∧
      x ∘ skipPair l = y ∘ skipPair k ∧ c = y (top k) := by
    rw [exists_extension_iff, tops (apart_symm p), bots (apart_symm p), add_go, add_go,
       show Position.extendColoring i x c ∘ skipPair j = Position.extendColoring k (x ∘ skipPair l) c from ?_]
    · refine and_congr_right fun _ => ?_
      refine ⟨?_, fun z => eq_add z.2.2.symm (z.1.trans z.2.2.symm)
          (fun t => congrFun z.2.1.symm t) |>.symm⟩
      rintro rfl
      simp; exact funext fun _ => (add_go ..).symm
    · apply eq_add
      · simp [← tops p]
      · simp [← bots p]
      · simp [← skipPair_comm p]
  simp_rw [cup_mul, capMatrix, Matrix.transpose_apply, cupMatrix_apply, w]
  rw [←capMatrix, cap_mul, cupMatrix_apply]; simp_rw [exists_extension_iff]
  by_cases u : x (top l) = x (bot l)
  · by_cases a : y (bot k) = y (top k)
    · by_cases e : x ∘ skipPair l = y ∘ skipPair k
      · simp only [u, a, e, true_and, ite_true]
        simp
      simp [u, a, e, Ne.symm e]
    simp [u, a, Ne.symm a]
  simp [u]

-- Required distant slide relations.
lemma cup_turnback_commute (p : Apart i j k l) :
   cupMatrix j*turnbackMatrix i = turnbackMatrix k*cupMatrix j := by
  rw [turnbackMatrix, ←Matrix.mul_assoc, cup_cap_disjoint (apart_symm p), Matrix.mul_assoc,
      ←cup_cup_disjoint p, ←Matrix.mul_assoc]
  rfl

lemma cap_turnback_commute (p : Apart i j k l) :
   turnbackMatrix i*capMatrix j = capMatrix j*turnbackMatrix k := by
  simpa [turnbackMatrix, capMatrix, Matrix.transpose_mul] using congrArg Matrix.transpose
    (cup_turnback_commute p)

lemma multiplicityFree_remote (p : Apart i j k l) :
    MultiplicityFree (cupMatrix j * turnbackMatrix i) := by
  rw [cup_turnback_commute p]
  intro x y
  rw [mul_cup]
  split
  exacts [multiplicityFree_turnback _ _ _, Nat.zero_le _]

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

variable {m : ℕ}
open Position

/-- Positions assign using arc ids u,v bijective on matching inputs. -/
def combineColors {P : Type} (u : Fin m→P) (v : Fin n→P) :
 (boundary m).incoming ⊕ (boundary n).outgoing → P :=
 Sum.elim (fun i => u i.val) (fun j => v j.val)

variable {P : Type} (u : Fin m→P) (v : Fin n→P)

def endpointMatching (g : Function.Bijective (combineColors u v))
    (h : Function.Bijective (combineColors v u)) : Diagram.Resolution m n :=
  through ((Equiv.ofBijective _ g).trans (Equiv.ofBijective _ h).symm)

variable (g : Function.Bijective (combineColors u v)) (h : Function.Bijective (combineColors v u))

lemma multiplicityFree_endpointMatching : MultiplicityFree (counts (endpointMatching u v g h)) :=
  multiplicityFree_counts (Components.throughComponents ..)

lemma counts_endpointMatching_pos_iff (x y) :
    0 < counts (endpointMatching u v g h) x y ↔
    ∃ f : P→Bool, x = f∘u ∧ y = f∘v := by
  let P₀ :=
    Components.throughComponents ((Equiv.ofBijective _ g).trans (Equiv.ofBijective _ h).symm) Empty
  let z (f : P→Bool) : State (endpointMatching u v g h) :=
    ThroughMatching.extend P₀ (f ∘ combineColors u v)
  have w f : Diagram.sourceColors (z f) = f∘u ∧ Diagram.targetColors (z f) = f∘v := by
    have l : (z f).L = f∘ combineColors u v := ThroughMatching.left_extend ..
    have r : (z f).R = f∘ combineColors v u := by
      erw [P₀.right_eq, l]
      ext i
      change f ((Equiv.ofBijective _ g) ((Equiv.ofBijective _ g).symm _)) = _
      rw [Equiv.apply_symm_apply];rfl
    constructor
    · rw [Diagram.sourceColors, ← Equiv.eq_symm_apply]
      ext (k|k)
      · exact congrFun l _
      exact congrFun r _
    rw [Diagram.targetColors, ←Equiv.eq_symm_apply]
    ext (k|k)
    · exact congrFun r _
    exact congrFun l _
  constructor
  · intro c
    obtain ⟨⟨t, b, d⟩⟩ := counts_pos_iff.mp c
    let f := t.L ∘ (Equiv.ofBijective _ g).symm
    have e : z f = t := by
      refine ThroughMatching.unique P₀ ?_
      change (ThroughMatching.extend P₀ (f∘combineColors u v)).L = _
      rw [ThroughMatching.left_extend]
      ext i
      exact congrArg t.L ((Equiv.ofBijective _ g).symm_apply_apply i)
    exact ⟨f, b.symm.trans (e ▸ (w _).1), d.symm.trans (e ▸ (w _).2)⟩
  rintro ⟨f, rfl, rfl⟩
  exact counts_pos_iff.mpr ⟨⟨z _, w _⟩⟩

def throughEndpoint (n : ℕ) (j : Fin n) : Fin n ⊕ Unit := .inl j

def cupEndpoint (i : Position n) (j : Fin (n+2)) : Fin n ⊕ Unit :=
  Sum.map id (fun _ => ()) ((insertPairEquiv i).symm j)

lemma cupEndpoint_apply (i : Position n) :
    cupEndpoint i (top i)=.inr () ∧ cupEndpoint i (bot i)=.inr ()
   ∧ ∀j, cupEndpoint i (skipPair i j)=.inl j :=
   ⟨congrArg (Sum.map id (fun _ => ())) ((insertPairEquiv i).symm_apply_apply (.inr true)),
    congrArg (Sum.map id (fun _ => ())) ((insertPairEquiv i).symm_apply_apply (.inr false)),
    fun j => congrArg (Sum.map id (fun _ => ())) ((insertPairEquiv i).symm_apply_apply (.inl j))⟩

lemma settle (i : Position n) (p : Bool→Prop) (q : Bool→Prop) (e : ∀b, q b ↔ ¬p b)
   (w : ∀b, p b↔¬p (!b)) :
   Function.Bijective
     (Sum.elim (fun j => throughEndpoint n (Subtype.val j)) (fun j => cupEndpoint i
           (Subtype.val j)) :
       {j:Fin n//p (checkerboard j)} ⊕ {j:Fin (n+2)//q (checkerboard j)} → _) := by
  obtain ⟨a, b, c⟩ := cupEndpoint_apply i
  have t : p (checkerboard (top i)) ↔ ¬p (checkerboard (bot i)) := by
    nth_rw 1 [w]
    rw [show checkerboard (bot i)=!(checkerboard (top i)) by simp only [checkerboard, top, bot, show (i.val+1)%2 = 0 ↔ ¬ i.val % 2 = 0 by omega, decide_not]; rfl]
  clear w
  constructor
  · rintro (⟨j,x⟩|⟨j,x⟩) (⟨k,y⟩|⟨k,y⟩) v
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, throughEndpoint] at v
    · grind
    · obtain rfl|rfl|⟨_,rfl⟩:=cover i k <;> (simp [a,b,c] at v <;> grind [checkerboard_skipPair])
    · obtain rfl|rfl|⟨_,rfl⟩:=cover i j <;> (simp [a,b,c] at v <;> grind [checkerboard_skipPair])
    obtain rfl|rfl|⟨_,rfl⟩:=cover i k <;>
      obtain rfl|rfl|⟨_,rfl⟩:=cover i j <;> (simp [a,b,c] at v <;> grind [checkerboard_skipPair])
  rintro (j|⟨⟩)
  · by_cases h : p (checkerboard j)
    · exact ⟨.inl ⟨j, h⟩, rfl⟩
    exact ⟨.inr ⟨skipPair i j, by simp [e, h]⟩, c j⟩
  by_cases h : p (checkerboard (top i))
  · exact ⟨.inr ⟨bot i, (e _).mpr (t.mp h)⟩, b⟩
  exact ⟨.inr ⟨top i, (e _).mpr h⟩, a⟩

private theorem bijective_cup_endpoints (i : Position n) :
    Function.Bijective (combineColors (throughEndpoint n) (cupEndpoint i)) :=
  settle i (fun b => b) (fun b=>¬b) (fun _ => Iff.rfl) (by intro b; cases b<;> simp)

private theorem bijective_cap_endpoints (i : Position n) :
    Function.Bijective (combineColors (cupEndpoint i) (throughEndpoint n)) :=
  by
    have s := settle i (fun b=>¬b) (fun b => b) (by simp)
      (by intro b; cases b<;>simp)
    let f :=
      (Sum.elim (fun j => throughEndpoint n (Subtype.val j)) (fun j => cupEndpoint i
            (Subtype.val j)) :
      (boundary n).outgoing ⊕ (boundary (n+2)).incoming → _)
    rw [show combineColors (cupEndpoint i) (throughEndpoint n)= f ∘ Equiv.sumComm _ _ from funext (by rintro (_|_) <;>rfl)]
    exact s.comp (Equiv.sumComm _ _).bijective

def cupResolution (i : Position n) :=
  endpointMatching _ _ (bijective_cup_endpoints i) (bijective_cap_endpoints i)

def capResolution (i : Position n) :=
  endpointMatching _ _ (bijective_cap_endpoints i) (bijective_cup_endpoints i)

def turnback (i : Position n) := capResolution i◆cupResolution i

private lemma cupMatrix_pos_iff (i : Position n) (x y) : 0 < cupMatrix i x y ↔
   ∃ f : Fin n ⊕ Unit → Bool, x = f ∘ throughEndpoint n ∧ y = f ∘ cupEndpoint i := by
  obtain ⟨a, b, c⟩ := cupEndpoint_apply i
  rw [show 0 < cupMatrix i x y ↔ ∃a, Position.extendColoring i x a = y from by rw [cupMatrix_apply];split <;> grind, exists_extension_iff]
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨Sum.elim (y∘skipPair i) (fun _ => y (bot i)), rfl, funext fun t => ?_⟩
    obtain rfl|rfl|⟨w,rfl⟩:=cover i t
    all_goals simp [a, b, c, e]
  rintro ⟨f, rfl, rfl⟩
  constructor
  · simp [a, b]
  ext t
  exact congrArg f (c _)

lemma coloring_unique {m n} {x y : CountingMatrix m n} (h : MultiplicityFree x)
    (k : MultiplicityFree y)
   (e : ∀a b, 0 < x a b ↔ 0 < y a b) : x = y := by
  ext a b
  have := e a b; have := h a b; have := k a b; omega

@[simp] lemma counts_cup (i : Position n) : counts (cupResolution i) = cupMatrix i :=
  coloring_unique (multiplicityFree_endpointMatching _ _ _ _) (multiplicityFree_cup _)
   (fun _ _ => (counts_endpointMatching_pos_iff ..).trans (cupMatrix_pos_iff _ _ _).symm)

@[simp] lemma counts_cap (i : Position n) : counts (capResolution i) = capMatrix i :=
  coloring_unique (multiplicityFree_endpointMatching _ _ _ _)
    (fun _ _ => multiplicityFree_cup i _ _) (fun _ _ =>
   (counts_endpointMatching_pos_iff ..).trans ((exists_congr fun _ => and_comm).trans (cupMatrix_pos_iff _ _ _).symm))

@[simp] lemma counts_turnback (i : Position n) : counts (turnback i) = turnbackMatrix i := by
  rw [turnback, counts_comp, counts_cup, counts_cap]; rfl

lemma multiplicityFree_identity (n) : MultiplicityFree (1 : CountingMatrix n n) := by
  intro x y; simp [Matrix.one_apply]; split<;>simp

abbrev identityResolution (n) := trivialResolution (boundary n)

@[simp] lemma counts_identity (n) : counts (identityResolution n) = 1 := by
  apply coloring_unique (multiplicityFree_counts (Components.throughComponents ..))
    (multiplicityFree_identity _)
  intro x y
  simp only [Matrix.one_apply]
  split_ifs with h
  · subst y
    refine iff_of_true (counts_pos_iff.mpr ?_) (by decide)
    refine ⟨⟨identityColoring _ ((colorVector _).symm x), ?_⟩⟩
    unfold Diagram.sourceColors Diagram.targetColors
    rw [← identity_coloring_colors, source_identityColoring, (colorVector n).apply_symm_apply]
    simp
  simp [counts_pos_iff]
  intro v e g
  exact h (e.symm.trans ((congrArg (colorVector n) (identity_coloring_colors _)).trans g))

end

end OAI.Geometry.Skein.Lee.Diagram

namespace OAI.Geometry.Skein.Lee.Diagram

noncomputable section

open Tangle Tangle.Boundary Complexes Complexes.Matching
open scoped Matrix Classical
variable {n : ℕ}

open Position
variable (i : Position n) {m : ℕ}

abbrev SaddleColoring (i : Position n) := CompatiblePair (identityResolution (n+2)) (turnback i)

namespace SaddleColoring

lemma ends_eq (d : SaddleColoring i Bool) :
    Diagram.sourceColors d.source (top i) = Diagram.sourceColors d.source (bot i) := by
  rw [((aligned_iff _ _).mp ⟨d.left_eq, d.right_eq⟩).1]
  have := counts_pos_of_state d.target
  rw [counts_turnback] at this
  exact ((turnbackMatrix_pos_iff ..).mp this).1

lemma coloring_unique {a b : SaddleColoring i Bool} (h : Diagram.sourceColors a.source =
      Diagram.sourceColors b.source) :
    a = b := by
  obtain ⟨π, ⟨u⟩⟩ := exists_throughMatching (show MultiplicityFree (counts (turnback i)) by rw [counts_turnback]; exact multiplicityFree_turnback _)
  have l : a.source = b.source := by
    exact coloring_ext ((colorVector _).injective h)
  exact CompatiblePair.ext_of_eq l (u.unique (by rw [←a.left_eq, ←b.left_eq, l]))

lemma exists_coloring {x : Orientations (n+2)} (h : x (top i) = x (bot i)) :
     ∃ d : SaddleColoring i Bool, Diagram.sourceColors d.source = x := by
  obtain ⟨⟨v, a⟩⟩ := counts_pos_iff.mp
   (show 0 < counts (identityResolution (n+2)) x x from by simp)
  obtain ⟨⟨w, b⟩⟩ := counts_pos_iff.mp
   (show 0 < counts (turnback i) x x from by rw [counts_turnback, turnbackMatrix_pos_iff];simp [h])
  obtain ⟨e, c⟩ := (aligned_iff _ _).mpr ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  exact ⟨⟨_, _, e, c⟩, a.1⟩

abbrev coordinates (V : Type) (d : SaddleColoring i V) :=
   Sum.elim (Boundary.sourceColors d.source ∘ (endpointEquiv _).symm ∘ skipPair i)
    (fun _ : Unit => Boundary.sourceColors d.source ((endpointEquiv _).symm (top i)))

lemma bijective_coordinates : Function.Bijective (coordinates i Bool) := by
  refine ⟨fun a b e => SaddleColoring.coloring_unique i ?_, fun f => ?_⟩
  · rw [exists_add i (SaddleColoring.ends_eq i a)]
    refine (eq_add ?_ ?_ ?_).symm
    · exact congrFun e.symm (.inr ())
    · exact (SaddleColoring.ends_eq i b).symm.trans (congrFun e.symm (.inr ()))
    intro j
    exact congrFun e.symm (.inl j)
  let x := Position.extendColoring i (f∘Sum.inl) (f (.inr ()))
  obtain ⟨d, g⟩ := exists_coloring i (x := x) (by simp [x])
  refine ⟨d, funext ?_⟩
  rintro (j|⟨⟩)
  · exact (congrFun g (skipPair i j)).trans (add_go ..)
  exact (congrFun g (top i)).trans (add_top ..)

variable {V : Type} (P : ((identityResolution (n+2)).pairSystem (turnback i)).Coordinates V)

lemma coordinates_recolor (x : V→Bool) :
    x∘coordinates i V (P.equiv V id) = coordinates i Bool (P.equiv Bool x) := by
  have h :
      x ∘ Boundary.sourceColors (P.equiv V id).source = Boundary.sourceColors
        (P.equiv Bool x).source := by
    erw [show P.equiv Bool x = _ from ColoringSystem.NaturalEquiv.natural P x id]
    funext j; cases j<;>rfl
  ext (a|b)
  · exact congrFun h _
  exact congrFun h _

def coordinateEquiv : Fin n ⊕ Unit ≃ V := by
  let f := coordinates i V (P.equiv V id)
  have := (bijective_coordinates i).comp (P.equiv Bool).bijective
  have y : Function.Bijective (fun r : V→Bool => r∘f) := by
    rw [show (fun r : V→Bool => r∘f) = coordinates i Bool ∘ P.equiv Bool from funext
        (coordinates_recolor i P)]
    exact this
  exact Equiv.ofBijective f ⟨Function.surjective_comp_right_iff_injective.mp y.2,
      Function.injective_comp_right_iff_surjective.mp y.1⟩

include P in
lemma minimalDegree_eq_one [Fintype V] : 1 = minimalDegree (boundary (n+2)).Points V := by
  rw [minimalDegree, Fintype.card_congr (endpointEquiv _), Fintype.card_congr
      (coordinateEquiv i P).symm]
  simp

variable [Fintype V]

lemma minimalMap_apply (d : SaddleColoring i Bool) :
   minimalMap P d.target d.source = leeRoot (Diagram.sourceColors d.source (top i)) := by
  obtain ⟨x, rfl⟩ := (P.equiv Bool).surjective d
  let t : SaddleColoring i Bool := P.equiv Bool x
  have L : minimalMap P t.target t.source/boundaryFactor t.source.L = monomial (undotted V) x :=
    congrFun (normalize_minimalMap P) x
  have p := coordinates_recolor i P x
  let a := Diagram.sourceColors t.source
  have g : t.source.L = a ∘ endpointEquiv (n+2) := by
    ext1 y
    change _ = ((Boundary.sourceColors t.source) ∘ (endpointEquiv (n+2)).symm ∘
        endpointEquiv (n+2)) y
    simp [Function.comp_apply]
    cases y
    · rfl
    rename_i b
    exact congrFun (show t.source.L = t.source.R from (Components.throughComponents _
          Empty).right_eq _ |>.symm) _
  have m (k : Fin n⊕Unit) : x (coordinateEquiv i P k) = coordinates _ _ t k := congrFun p k
  rw [div_eq_iff (boundaryFactor_ne_zero _)] at L
  unfold monomial boundaryFactor at L
  erw [g,
    ← Equiv.prod_comp (coordinateEquiv i P)] at L
  simp_rw [Function.comp_apply] at L
  erw [Equiv.prod_comp (endpointEquiv _)
       (fun j => leeRoot (a j)), ← Equiv.prod_comp (insertPairEquiv i)] at L
  simp [Fintype.prod_sum_type, undotted, m] at L

  refine L.trans ?_
  change (leeRoot (a (top i)))⁻¹ * (∏j, leeRoot (a (skipPair i j)))⁻¹ *
   ((∏j, leeRoot (a (skipPair i j))) * (leeRoot (a (top i)) *
    leeRoot (a (bot i)))) = leeRoot (a (top i))
  rw [← (show a _ = a _ from SaddleColoring.ends_eq i t)]
  have : (∏j, leeRoot (a (skipPair i j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by simp)
  field_simp

end SaddleColoring

end

end OAI.Geometry.Skein.Lee.Diagram
