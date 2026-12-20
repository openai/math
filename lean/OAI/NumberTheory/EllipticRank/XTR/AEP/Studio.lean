module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Bundle

@[expose] public section
noncomputable section

set_option backward.inferInstanceAs.wrap.reuseSubInstances false

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv Leaf Finset
open scoped Classical

variable {S I J A C : Type} [Finite S] [Nonempty S] [Finite I] {B : ℕ} {q : ℝ}

/-- Fit with rate near entropy. -/
def Match (B : ℕ) (q : ℝ) (X : S → A) (c : Code I) : Prop :=
  Fits B q X c ∧ H X ≤ weight B c + 4/q

lemma Match.same {X : S → A} {Y : S → C} {c : Code I}
    (m : Match B q X c) (e : Same X Y) : Match B q Y c :=
  ⟨m.1.mono e.1,e.2.H_le.trans m.2⟩

/-- Equivalent reading into a finite alphabet. -/
def row (X : S → A) (x y : S) : Prop := X x = X y

omit [Finite S] [Nonempty S] in
lemma row_same (X : S → A) : Same (row X) X := by
  constructor
  · intro x y e; unfold row; rw [e]
  · intro x y e; exact (congrFun e y).mpr rfl

lemma Ready.both_any (r : Ready S I B q) {X : S → A} {c d : Code I}
    (h : Fits B q X c) (k : Fits B q X d) :
    Both B q (H X) c d := by
  rw [← (row_same X).H_eq]
  exact r.both_fits _ c d (h.mono (row_same X).2) (k.mono (row_same X).2)

section

variable (X : S → J → A) (Y : S → C)

private def family : Option J → S → S → Prop
| none => row Y
| some j => row fun x => X x j

private lemma mutual_family (m : Mutual (fun j x => X x j)) (f : Indep X Y) :
    Mutual (family X Y) := by
  obtain ⟨e,xx,yy⟩ := f.shunt
  have go (s : Set (Option J)) (ns : none ∉ s) :
      Indep (Leaf.join (family X Y) s) (Leaf.join (family X Y) sᶜ) := by
    refine Indep.descend ?_ ((Uniform.equiv e).comp Uniform.fst)
    apply (m (some ⁻¹' s)).reveal.of
    · intro a b h
      funext ⟨i,w⟩
      cases i with
      | none => exact (ns w).elim
      | some j =>
        apply (row_same (fun x => X x j)).1
        dsimp only; rw [xx,xx]; exact congrFun h ⟨j,w⟩
    · intro a b h
      funext ⟨i,w⟩
      cases i with
      | none =>
        apply (row_same Y).1
        rw [yy,yy,(Prod.mk.inj h).2]
      | some j =>
        apply (row_same (fun x => X x j)).1
        dsimp only; rw [xx,xx]; exact congrFun (Prod.mk.inj h).1 ⟨j,w⟩
  intro s
  by_cases k : none ∉ s
  · exact go s k
  · have := (go sᶜ k).symm
    rw [compl_compl] at this
    exact this

end

def stack [Finite J] (s : J → Finset I) (P : J → Prop) : Finset I :=
  (Set.toFinite (Set.ofPred P)).toFinset.biUnion s

/-- Single frame with disjoint masks for X-coordinates and Y,
matching all faces of X. -/
structure Slots [Finite J] (B : ℕ) (q : ℝ)
    (X : S → J → A) (Y : S → C)
    (s : J → Finset I) (t : Finset I) (g : Perm (Bits I)) : Prop where
  d : Pairwise (Function.onFun Disjoint s)
  dj j : Disjoint (s j) t
  hit j : Match B q (fun x => X x j) (g,s j)
  endpt : Match B q Y (g,t)
  face (P : J → Prop) : Match B q (fun x (j : Subtype P) => X x j.val) (g,stack s P)

omit [Finite S] [Nonempty S] [Finite I] in
lemma Ready.margin (r : Ready S I B q) : 4/q^2 ≤ 4/q :=
  div_le_div_of_nonneg_left (by norm_num) (by linarith [r.big])
    (by nlinarith [r.big])

/-- Frame jointly via `bundle`, adding rate discrepancies across a face. -/
lemma Ready.slots [Finite J] (r : Ready S I B q)
    (X : S → J → A) (Y : S → C)
    (m : Mutual (fun j x => X x j)) (f : Indep X Y) (n : Nat.card J + 1 ≤ q) :
    ∃ s t g, Slots (I:=I) B q X Y s t g := by
  let := Fintype.ofFinite J
  have F := mutual_family X Y m f
  have k : (Nat.card (Option J) : ℝ) ≤ q := by simpa [Nat.card_eq_fintype_card] using n
  obtain ⟨u,g,d,h,masks⟩ := r.bundle (family X Y) F k
  have one j : Match B q (family X Y j) (g,u j) :=
    ⟨(h j).1, (h j).2.trans (add_le_add le_rfl r.margin)⟩
  refine ⟨fun j => u (some j),u none,g,⟨fun _ _ ne => d (ne ∘ Option.some.inj),
    fun _ => d (by simp), fun j => (one (some j)).same (row_same _),
    (one none).same (row_same _),fun P => ?_⟩⟩
  let T := (Set.toFinite (Set.ofPred P)).toFinset.image some
  have z : T.biUnion u = stack (fun j => u (some j)) P := by
    ext
    simp [T,stack]
  rw [← z]
  have face : Match B q (Leaf.join (family X Y) T) (g,T.biUnion u) := by
    refine ⟨masks T, ?_⟩
    rw [F.H_join]
    apply (sum_le_sum (fun j _ => (h j).2)).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add
    · have pd : (T : Set _).PairwiseDisjoint u := fun _ _ _ _ ne => d ne
      simp only [weight,card_biUnion pd,Nat.cast_sum,div_eq_mul_inv,sum_mul]
      exact le_rfl
    · have count : (T.card : ℝ) ≤ q := le_trans (by
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast T.card_le_univ) k
      have : 0 < q := r.pos
      apply (mul_le_mul_of_nonneg_right count (by positivity)).trans
      apply le_of_eq; field_simp
  apply face.same
  constructor
  · intro x y e
    funext ⟨i,w⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp w
    exact (row_same (fun x => X x j)).1 (congrFun e ⟨j, by simpa using hj⟩)
  · intro x y e
    funext j
    exact (row_same (fun x => X x j.val)).2 (congrFun e ⟨some j, by simp [T, j.property]⟩)

lemma Ready.duo (r : Ready S I B q) {X : S → A} {Y : S → C} (f : Indep X Y) :
    ∃ (s t : Finset I) (g : Perm (Bits I)), Disjoint s t ∧ Match B q X (g,s) ∧ Match B q Y (g,t) := by
  have m : Mutual (fun _ : Unit => X) := by
    let e := (Equiv.funUnique Unit S).symm
    have k : Mutual (fun (_ : Unit) (p : S) => p) :=
      Mutual.pi.pull (Uniform.equiv e)
    exact k.of (fun _ _ _ => congrArg X)
  obtain ⟨s,t,g,k⟩ := r.slots (fun x (_ : Unit) => X x) Y m
    (f.of (fun _ _ e => funext fun _ => e) (.refl _)) (by simp; linarith [r.big])
  exact ⟨_,_,_,k.dj (),k.hit (),k.endpt⟩

variable [Finite J]

/-- Temperature assignment (intended on disjoint masks). -/
def drive (s : J → Finset I) (a : J → ℝ) (i : I) :=
  ∑' j, if i ∈ s j then a j else (0:ℝ)

namespace Slots

variable {X : S → J → A} {Y : S → C} {s : J → Finset I} {t : Finset I}
  {g : Perm (Bits I)} (k : Slots B q X Y s t g)

include k

lemma routed (a : J → ℝ) {i : I} {j : J} (x : i ∈ s j) :
    drive s a i = a j := by
  unfold drive
  rw [tsum_eq_single j _, ite_eq_left x]
  exact fun _ ne => ite_eq_right (Finset.disjoint_left.mp (k.d (Ne.symm ne)) x)

lemma bounded {a : J → ℝ} {u : ℝ} (ua : ∀ j, |a j| ≤ u) (hu : 0 ≤ u) (i) :
    |drive s a i| ≤ u := by
  by_cases e : ∃ j, i ∈ s j
  · obtain ⟨j,x⟩ := e
    rw [k.routed a x]
    exact ua _
  push Not at e
  simpa [drive,e] using hu

lemma separate (P : J → Prop) : Disjoint (stack s P) t := by
  apply Finset.disjoint_left.mpr
  intro i x
  obtain ⟨j,_,x⟩ := Finset.mem_biUnion.mp x
  exact Finset.disjoint_left.mp (k.dj j) x

lemma light (P : J → Prop) :
    drive s (fun j => if P j then 1 else 0) =
      fun i => if i ∈ stack s P then 1 else 0 := by
  funext i
  split
  next x =>
    obtain ⟨j,h,x⟩ := Finset.mem_biUnion.mp x
    rw [k.routed _ x,ite_eq_left (show P j from (Set.Finite.mem_toFinset _).mp h)]
  next x =>
    simp [stack] at x
    unfold drive
    simp_rw [show ∀ j, (if i ∈ s j then if P j then (1:ℝ) else 0 else 0) = 0
      from fun j => by
        by_cases hi : i ∈ s j
        · have hj : ¬ P j := fun hp => x j (show j ∈ Set.ofPred P from hp) hi
          simp [hi, hj]
        · simp [hi], tsum_zero]

lemma pair (a b : J → ℝ) :
    Real.log 2 / B * (∑' i, drive s a i * drive s b i) =
      ∑' j, a j * b j * weight B (g,s j) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp_rw [tsum_fintype]
  conv_lhs =>
    arg 2
    arg 2; ext
    rw [drive,tsum_fintype,sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_congr rfl (g:=fun _ => a j * b j)
    (fun i x => by rw [k.routed b x]),sum_const,nsmul_eq_mul]
  simp only [weight]; ring

/-- Dot product in terms of entropies within rate tolerance. -/
lemma cross {a b : J → ℝ} {u : ℝ}
    (ma : ∀ j, |a j| ≤ u) (mb : ∀ j, |b j| ≤ u) :
    |Real.log 2 / B * (∑' i, drive s a i * drive s b i) -
        ∑' j, a j * b j * H (fun x => X x j)| ≤
      Nat.card J * (u*u*(4/q)) := by
  let := Fintype.ofFinite J
  rw [k.pair, tsum_fintype,tsum_fintype,← sum_sub_distrib,
    Nat.card_eq_fintype_card,← card_univ,← nsmul_eq_mul,← sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub,abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr (k.hit j).1.1)]
  have u0 := (abs_nonneg _).trans (ma j)
  exact mul_le_mul (mul_le_mul (ma j) (mb j) (abs_nonneg _) u0)
    (by linarith [(k.hit j).2]) (by linarith [(k.hit j).1.1]) (mul_nonneg u0 u0)
