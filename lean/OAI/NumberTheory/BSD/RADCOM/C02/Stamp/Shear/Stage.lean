module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear
public import OAI.NumberTheory.HeckeWeil.T.Score.Slot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Shear
open OAI.NumberTheory.HeckeWeil.T OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K : Type} [Field K] {C : Tariff K} (P : Price Site C)
variable {R X Z S : Type}

abbrev Far (R : Type) := Bool × R × R
abbrev Center (R Z : Type) := Bool × R × Z
abbrev All (R X Z : Type) := (Far R × X) × Center R Z

def far (p q : S) : View S (Far R) :=
  (View.atom q Bool).prod ((View.atom p R).prod (View.atom q R))

def room (V : View S X) (p q c : S) : View S (All R X Z) :=
  ((far p q).prod V).prod (View.atom c _)

def half (u : ℝ) (b : Bool) : ℝ := if b then -u else u

def central (t : Z → ℝ) (u : ℝ) (z : Center R Z) := t z.2.2 + half u z.1

def fee (s : X → ℝ) (t : Z → ℝ) (u : ℝ) (z : All R X Z) := s z.1.2 + central t u z.2

def bill [Finite R] [Finite X] [Finite Z]
    (V : View Site X) (s : X → ℝ) (t : Z → ℝ)
    (p q : Site) (u : ℝ) (W : All R X Z → K) : WithBot ℝ :=
  P.score (room V p q 0) (fee s t u) W

section
variable (T : R × X × Z → K)

/-- Diagonal wire with the tensor T. -/
def dia (i j : R) (x : X) (v : R × Z) : K :=
  if j = v.1 then T (i,x,v.2) else 0

def start : All R X Z → K
| (((a,i,j),x),b,v) => if a = b then dia T i j x v else 0

def cross : All R X Z → K
| (((a,i,j),x),b,v) =>
  if a = b then dia T i j x v else if a then 0 else dia T j i x v

def turn : All R X Z → K
| (((a,i,j),x),b,v) =>
  if a = b then (if a then dia T i j x v else 0) else dia T j i x v

def finish : All R X Z → K
| (((a,i,j),x),b,v) => if a = b then 0 else dia T j i x v

end


lemma atom_fee (p : S) (t : X → ℝ) : (View.atom p X).Score t :=
  .site p (fun _ _ e => congrArg t (e rfl))

lemma snd_fee {V : View S X} {s} (hs : V.Score s) (W : View S Z) :
    (W.prod V).Score (s ∘ Prod.snd) :=
  hs.comap _ fun _ _ _ e => e.2

lemma fee_ok {V : View S X} {s} (hs : V.Score s) (t : Z → ℝ) (u : ℝ) (p q c : S) :
    (room V p q c).Score (fee (R := R) s t u) :=
  (snd_fee hs _).prod (atom_fee c (central t u))

lemma far_sep (p q : S) : (far (R := R) p q).Separates :=
  (View.separates_atom ..).prod ((View.separates_atom ..).prod (View.separates_atom ..))

/-- Free action on a single site. -/
lemma free (na : ¬C.arch) [Finite X] [Finite Z] {V : View Site X} (hV : V.Separates)
    {s} (hs : V.Score s) (c : Site) (t : Z → ℝ)
    {T U : X × Z → K} (A : Matrix Z Z K)
    (h : ∀ i j, C.scalar (A i j) + ↑(t i) ≤ ↑(t j))
    (eqn : ∀ x z, U (x,z) = mv A (fun y => T (x,y)) z) :
    P.score (V.prod (View.atom c Z)) (pairScore s t) U ≤
    P.score (V.prod (View.atom c Z)) (pairScore s t) T := by
  refine (P.sc_slot hV hs (T := T) (U := U) (L := .atom c Z) (M := .atom c Z)
    (atom_fee c t) (atom_fee c t) (.atom c A) eqn).trans ?_
  exact add_le_of_nonpos_right (C.toll_le_of_nonarch na A t t (c := 0) (by simpa))

/-- Center action inducing swap on the far pair. -/
lemma center_swap [Fintype R] [Fintype Z] {t : Z → ℝ} {T : R × X × Z → K}
    {B : ℝ} (mob : Mobile C t T B) :
    ∃ M : Matrix (R × Z) (R × Z) K,
      (∀ v w, C.scalar (M v w) ≤ ↑(B - t v.2 + t w.2)) ∧
      ∀ i j x v, ∑ w, M v w * dia T i j x w = dia T j i x v := by
  choose m h eqn using mob
  refine ⟨Matrix.of (fun v w => m w.1 v.1 v.2 w.2), fun v w => h .., ?_⟩
  rintro i j x ⟨k, z⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simpa [dia, finsum_eq_sum_of_fintype] using eqn j k i x z
  · intro l _ hlj
    simp [dia, Ne.symm hlj]
  · simp

lemma scalar_sign : C.scalar (-1) = 0 := by
  simp [Tariff.scalar]

variable [Finite R] [Finite X] [Finite Z]
variable (na : ¬C.arch) {V : View Site X} (hV : V.Separates) {s} (hs : V.Score s)
  {t : Z → ℝ} {T : R × X × Z → K} {B : ℝ} (mob : Mobile C t T (2*B))

include na hV hs mob in
lemma cross_center (p q : Site) :
    bill P V s t p q B (cross T) ≤ bill P V s t p q B (start T) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite Z
  obtain ⟨M,h,e⟩ := center_swap mob
  let A : Matrix (Center R Z) (Center R Z) K := Matrix.of fun
    | (true,v), (false,w) => M v w
    | i, j => if i = j then 1 else 0
  refine free P na ((far_sep p q).prod hV) (snd_fee hs _) 0 (central t B)
    (T := start T) (U := cross T) A ?_ ?_
  · rintro ⟨_ | _, v⟩ ⟨_ | _, w⟩ <;> simp [A]
    · split
      · subst v; simp
      · simp
    · refine (add_le_add (h v w) le_rfl).trans ?_
      rw [← WithBot.coe_add]
      exact le_of_eq (congrArg _ (by simp [central, half]; ring))
    · split
      · subst v; simp
      · simp
  · rintro ⟨⟨a,i,j⟩,x⟩ ⟨b,v⟩
    rw [mv_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> simp [A, cross, start, e]

include na hV hs mob in
lemma turn_center (p q : Site) :
    bill P V s t p q (-B) (turn T) ≤ bill P V s t p q (-B) (cross T) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite Z
  obtain ⟨M,h,e⟩ := center_swap mob
  let A : Matrix (Center R Z) (Center R Z) K := Matrix.of fun
    | (false,v), (false,w) => if v = w then -1 else 0
    | (false,v), (true,w) => M v w
    | i, j => if i = j then 1 else 0
  refine free P na ((far_sep p q).prod hV) (snd_fee hs _) 0 (central t (-B))
    (T := cross T) (U := turn T) A ?_ ?_
  · rintro ⟨_ | _, v⟩ ⟨_ | _, w⟩ <;> simp [A]
    · split
      · subst v; simp [scalar_sign]
      · simp
    · refine (add_le_add (h v w) le_rfl).trans ?_
      rw [← WithBot.coe_add]
      exact le_of_eq (congrArg _ (by simp [central, half]; ring))
    · split
      · subst v; simp
      · simp
  · rintro ⟨⟨a,i,j⟩,x⟩ ⟨b,v⟩
    rw [mv_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> simp [A, turn, cross, e]

lemma rotate (s : X → ℝ) (t : Z → ℝ) (p : Site) (u : ℝ) (W : All R X Z → K) :
    bill P V s t p p u W =
      P.score ((V.prod (View.atom 0 (Center R Z))).prod (View.atom p (Far R)))
        (pairScore (pairScore s (central t u)) 0)
        (fun ((x,z),f) => W ((f,x),z)) := by
  unfold bill
  refine P.sc_iso ((Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _)) ?_ ?_ (fun _ => rfl)
  · rintro r ⟨⟨⟨a,i,j⟩,x⟩,z⟩ ⟨⟨⟨b,k,l⟩,y⟩,w⟩
    simp [room, far, imp_and]
    tauto
  · simp [pairScore, fee]

include na hV hs in
lemma cross_far (p : Site) (u : ℝ) :
    bill P V s t p p u (cross T) ≤ bill P V s t p p u (start T) := by
  let := Fintype.ofFinite R
  let A : Matrix (Far R) (Far R) K := Matrix.of fun
    | (false,v), (true,w) => if v.swap = w then 1 else 0
    | i, j => if i = j then 1 else 0
  rw [rotate, rotate]
  refine free P na (hV.prod (View.separates_atom ..)) (hs.prod (atom_fee ..)) p 0 A ?_ ?_
  · rintro ⟨_ | _, v⟩ ⟨_ | _, w⟩ <;> simp [A] <;> split <;> simp
  · rintro ⟨x,b,v⟩ ⟨a,i,j⟩
    rw [mv_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases a <;> cases b <;> simp [A, cross, start]

include hs in
lemma finish_face (p q : Site) (u : ℝ) :
    bill P V s t p q u (finish T) ≤ bill P V s t p q u (turn T) := by
  have hw : (room V p q 0).Score
      (fun i : All R X Z => half (-1) i.1.1.1 + half (-1) i.2.1) :=
    .add (.site q (fun _ _ e => congrArg _ (e.1.1.1 rfl)))
      (.site 0 (fun _ _ e => congrArg _ (congrArg Prod.fst (e.2 rfl))))
  refine P.sc_face (fee_ok hs t u p q 0) (T := turn T) hw ?_ ?_
  all_goals rintro ⟨⟨⟨_ | _,i,j⟩,x⟩,_ | _,v⟩
  all_goals norm_num [turn, half, finish]

end OAI.NumberTheory.BSD.RADCOM.Stamp.Shear
