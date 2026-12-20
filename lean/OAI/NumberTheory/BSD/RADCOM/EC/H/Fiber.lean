module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Contract
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Serre
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Naturality

/-!
# Cohomology and base change from fiber vanishing

For bundles on projective spaces (in our LR sense):

* If cohomology in degree `n` vanishes on fibers, it vanishes universally.
* If cohomology on fibers concentrates in degree `n`, it is finite projective
  and commutes with arbitrary base change.

Here fibers means all field-valued points of the base ring.
Uses acyclic resolutions and the fiber exactness criterion for finite
projective modules. We isolate the algebra around degrees zero and one,
then shift.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open Function
variable {A B : Type} [CommRing A] [CommRing B]

namespace Web

def ZeroFields (U : Web A) : Prop :=
  ∀ {F : Type} [Field F] (φ : A →+* F), Subsingleton (U.fiber φ)

lemma ZeroAll.fields {U : Web A} (h : U.ZeroAll) : U.ZeroFields := fun φ => h φ

/-- Universal exact sequence with good second term. -/
structure Row (V P Q D : Web A) where
  i : Hom V P
  p : Hom P Q
  δ : Hom Q D
  inj : ∀ {B} [CommRing B] (φ : A →+* B), Injective (i.app φ)
  exact₁ : ExactAll i p
  exact₂ : ExactAll p δ
  surj : ∀ {B} [CommRing B] (φ : A →+* B), Surjective (δ.app φ)
  good : P.Good

namespace Row

variable {V P Q D P' Q' D' P'' Q'' D'' : Web A}
variable (s : Row V P Q D) (t : Row Q P' Q' D') (u : Row Q' P'' Q'' D'')

/-- Differential in the resolution. -/
def next : Hom P P' := t.i.comp s.p

lemma exact_next : ExactAll s.i (next s t) := by
  intro B _ φ x
  rw [← s.exact₁ φ x, ← (t.inj φ).eq_iff, map_zero]
  rfl

include s t in
lemma left (h : V.ZeroFields) : V.ZeroAll := by
  obtain ⟨inj,-⟩ := injective_of_fibers s.good t.good (next s t)
    (fun φ => Ex.inj (exact_next s t φ) (h φ))
  intro B _ φ
  have z (x) : (next s t).app φ (s.i.app φ x) = 0 := (exact_next s t φ _).mpr ⟨x,rfl⟩
  exact ⟨fun x y => s.inj φ (inj φ ((z x).trans (z y).symm))⟩

lemma next_next_zero (φ : A →+* B) (x) :
    (next t u).app φ ((next s t).app φ x) = 0 :=
  (exact_next t u φ _).mpr ⟨_,rfl⟩

lemma exact_iff (φ : A →+* B) :
    Exact ((next s t).app φ) ((next t u).app φ) ↔ Subsingleton (D.fiber φ) := by
  constructor
  · intro ex
    have z (d : D.fiber φ) : d = 0 := by
      obtain ⟨y,rfl⟩ := s.surj φ d
      obtain ⟨x,hx⟩ := (ex (t.i.app φ y)).mp ((exact_next t u φ _).mpr ⟨y,rfl⟩)
      exact (s.exact₂ φ _).mpr ⟨x,t.inj φ hx⟩
    exact ⟨fun x y => (z x).trans (z y).symm⟩
  · intro h y
    refine ⟨fun e => ?_, by rintro ⟨x,rfl⟩; exact next_next_zero ..⟩
    obtain ⟨q,rfl⟩ := (exact_next t u φ _).mp e
    obtain ⟨x,rfl⟩ := Ex.surj (s.exact₂ φ) h q
    exact ⟨x,rfl⟩

include s t u in
lemma right (h : D.ZeroFields) : D.ZeroAll ∧ V.Good := by
  obtain ⟨ex,r,-⟩ := contract s.good t.good u.good _ _ (next_next_zero s t u)
    (fun φ => (exact_iff s t u φ).mpr (h φ))
  exact ⟨fun φ => (exact_iff s t u φ).mp (ex φ), r.good_ker s.good _ s.inj (exact_next s t)⟩

include s in
lemma good_q (v : V.Good) (d : D.ZeroAll) : Q.Good :=
  (injective_of_fibers v s.good s.i (fun φ => s.inj φ)).2.good_coker s.good _
    (fun φ => Ex.surj (s.exact₂ φ) (d φ)) s.exact₁

include s in
lemma good_d (v : V.Good) (q : Q.Good) : D.Good :=
  (contract v s.good q s.i s.p
    (fun φ x => (s.exact₁ φ _).mpr ⟨x,rfl⟩) (fun φ => s.exact₁ φ)).2.2.good_coker q _ s.surj s.exact₂

end Row
end Web

open CategoryTheory Space
variable {X : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

namespace Bundle

namespace Step

variable [X.Admissible] {V : Bundle X m} {P : Bundle X p} {Q : Bundle X q}
variable (s : Step V P Q)

def webDelta (n : ℕ) : Web.Hom (Q.Hweb n) (V.Hweb (n+1)) where
  app φ := delta (extend_mem φ s.hi) (extend_mem φ s.hj) n
  comm φ x := (Hbase_delta s.hi s.hj s.split φ x).symm

def webRow : Web.Row (V.Hweb 0) (P.Hweb 0) (Q.Hweb 0) (V.Hweb 1) where
  i := HwebMap s.hi 0
  p := HwebMap s.hj 0
  δ := s.webDelta 0
  inj φ := (s.base φ).les.inj_zero
  exact₁ φ := (s.base φ).les.exact_b 0
  exact₂ φ := (s.base φ).les.exact_c 0
  surj φ := (s.base φ).surj 0
  good := s.good.good 0

include s

lemma shift_good (n : ℕ) :
    (V.Hweb (n+2)).Good ↔ (Q.Hweb (n+1)).Good :=
  (Web.good_iff (s.webDelta (n+1)) (fun φ => (s.base φ).bij n)).symm

lemma shift_zero (n : ℕ) (φ : A →+* B) :
    Subsingleton ((V.Hweb (n+2)).fiber φ) ↔ Subsingleton ((Q.Hweb (n+1)).fiber φ) :=
  (Ex.subsing_bij ((s.base φ).bij n)).symm

lemma shift_zero_all (n : ℕ) :
    (V.Hweb (n+2)).ZeroAll ↔ (Q.Hweb (n+1)).ZeroAll :=
  ⟨fun h => fun φ => (s.shift_zero n φ).mp (h φ),fun h => fun φ => (s.shift_zero n φ).mpr (h φ)⟩

end Step

variable [X.Projective] (V : Bundle X m)

lemma fibers_one (h : (V.Hweb 1).ZeroFields) : (V.Hweb 1).ZeroAll ∧ (V.Hweb 0).Good := by
  obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
  obtain ⟨_,_,_,Q',⟨t⟩⟩ := Q.exists_step
  obtain ⟨_,_,_,_,⟨u⟩⟩ := Q'.exists_step
  exact s.webRow.right t.webRow u.webRow h

lemma zeroAll_of_fields (n : ℕ) (h : (V.Hweb n).ZeroFields) : (V.Hweb n).ZeroAll := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    obtain ⟨_,_,_,_,⟨t⟩⟩ := Q.exists_step
    exact s.webRow.left t.webRow h
  | succ n ih =>
    cases n with
    | zero => exact (V.fibers_one h).1
    | succ n =>
      obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
      exact (s.shift_zero_all n).mpr (ih Q (fun φ => (s.shift_zero n φ).mp (h φ)))

lemma good_middle (n : ℕ) (g : (V.Hweb 0).Good)
    (lo : ∀ i < n, (V.Hweb (i+1)).ZeroAll)
    (hi : (V.Hweb (n+2)).ZeroAll) :
    (V.Hweb (n+1)).Good := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    exact s.webRow.good_d g (Q.fibers_one (Web.ZeroAll.fields ((s.shift_zero_all 0).mp hi))).2
  | succ n ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    exact (s.shift_good n).mpr (ih Q
      (s.webRow.good_q g (lo 0 (Nat.zero_lt_succ _)))
      (fun i h => (s.shift_zero_all i).mp (lo (i+1) (Nat.succ_lt_succ h)))
      ((s.shift_zero_all (n+1)).mp hi))

lemma subsingleton_of_fields (n : ℕ)
    (h : ∀ {F : Type} [Field F] (φ : A →+* F), Subsingleton ((V.base φ).H n)) :
    Subsingleton (V.H n) :=
  zeroAll_subsingleton (V.zeroAll_of_fields n h)

lemma concentration_of_fields (n : ℕ)
    (h : ∀ {F : Type} [Field F] (φ : A →+* F), (V.base φ).Concentrated n) :
    V.Concentrated n ∧ V.GoodBaseChange := by
  have van (i : ℕ) (hi : i ≠ n) : (V.Hweb i).ZeroAll :=
    V.zeroAll_of_fields i (fun φ => h φ i hi)
  refine ⟨fun i hi => zeroAll_subsingleton (van i hi), goodBaseChange_iff.mpr ?_⟩
  intro i
  obtain rfl | hi := eq_or_ne n i
  · cases n with
    | zero => exact (V.fibers_one (Web.ZeroAll.fields (van 1 (by decide)))).2
    | succ n =>
      exact V.good_middle n (Web.ZeroAll.good (van 0 (by omega))) (fun _ _ => van _ (by omega))
        (van _ (by omega))
  · exact Web.ZeroAll.good (van i hi.symm)

end Bundle
end OAI.NumberTheory.BSD.RADCOM.AG
