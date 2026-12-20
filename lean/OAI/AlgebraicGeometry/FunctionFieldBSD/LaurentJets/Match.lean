module

public import Mathlib.Algebra.Module.BigOperators
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Complete
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Marks

/-!
# Matching a finite rectangle

For two elements X,T in a k-algebra A, X^n=0, we consider the
correspondence

* polynomial in x,t, modulo x^n and t^m;
* same polynomial in X,T, modulo T^m.

`Matches` tests this on a pair (one-point Laurent jet, element of A),
using the rectangular partial sum.

This will handle the multiplicativity and functoriality of expansions
at a single mark.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf


namespace Jet

variable {k : Type} [Field k] {n : ℕ}
variable {A : Type*} [CommRing A] [Algebra k A]

/-- Polynomial on the rectangle evaluated at X,T. -/
def rectEval (X T : A) {m : ℕ} :
    (Fin n → Fin m → k) →ₗ[k] A :=
    { toFun := fun c ↦ ∑ i, ∑ j, c i j • (X ^ i.val * T ^ j.val)
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [mul_smul, Finset.smul_sum] }

lemma rectEval_apply {m} (X T : A) (c : Fin n → Fin m → k) :
    rectEval X T c = ∑ i, ∑ j, c i j • (X ^ i.val * T ^ j.val) := rfl

/-- Rectangular coefficient table. -/
def rect (m : ℕ) : Jet k Unit n →ₗ[k] Fin n → Fin m → k where
  toFun z i j := cf i.val j.val z ()
  map_add' z w := by ext; simp
  map_smul' r z := by ext; simp

variable {m : ℕ} {X T : A}

lemma rect_eq (z : Jet k Unit n) (i : Fin n) (j : Fin m) :
    rect m z i j = cf i.val j.val z () := rfl

lemma rect_zero_iff {z : Jet k Unit n} (hz : z.Vert 0) :
    rect m z = 0 ↔ z.Vert m := by
  constructor
  · intro h i j he
    change (m : ℤ) ≤ j
    by_contra! hj
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (cf_box he).1
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (hz he)
    have hi : i < n := by exact_mod_cast (cf_box he).2.1
    apply he
    funext ⟨⟩
    exact congrFun (congrFun h ⟨i,hi⟩) ⟨j,by omega⟩
  · intro h
    funext i j
    rw [rect_eq, h.cf_zero (by simp)]
    rfl


lemma xT (i j : ℕ) : (x ^ i * t 1 ^ j : Jet k Unit n) = mono i j := by
  rw [x_pow, t_pow_one, t, mono_mul (by simp [Pos]) (by simp [Pos]), add_zero, zero_add]
lemma rect_eval (c : Fin n → Fin m → k) :
    rect m (rectEval x (t 1) c : Jet k Unit n) = c := by
  funext i j
  rw [rect_eq, rectEval_apply]
  simp [xT, cf_mono, ← Fin.ext_iff, apply_ite (fun f : Unit → k ↦ f ()), ite_and, Finset.sum_ite_irrel]

lemma vert_rectEval (c : Fin n → Fin m → k) :
    Vert 0 (rectEval x (t 1) c : Jet k Unit n) := by
  rw [rectEval_apply]
  exact Bound.sum fun _ _ ↦ Bound.sum fun _ _ ↦ ((vert_x.pow_zero _).mul_right
    ((vert_t.mono zero_le_one).pow_zero _)).smul _

variable {z w : Jet k Unit n} {a b : A}

/-- Matching to vertical precision m. -/
structure Matches (X T : A) (m : ℕ) (z : Jet k Unit n) (a : A) : Prop where
  vert : z.Vert 0
  dvd : T ^ m ∣ a - rectEval X T (rect m z)

namespace Matches

lemma of_vert (hz : z.Vert m) (ha : T^m ∣ a) : Matches X T m z a := by
  have hv := hz.mono (Int.natCast_nonneg _)
  exact ⟨hv, by rw [(rect_zero_iff hv).mpr hz, map_zero, sub_zero]; exact ha⟩

lemma dvd_of_vert (h : Matches X T m z a) (hz : z.Vert m) : T^m ∣ a := by
  simpa [(rect_zero_iff h.vert).mpr hz] using h.dvd

lemma zero : Matches X T m (0 : Jet k Unit n) 0 :=
  of_vert Bound.zero (dvd_zero _)

lemma add (h : Matches X T m z a) (h' : Matches X T m w b) :
    Matches X T m (z+w) (a+b) :=
  ⟨h.vert.add h'.vert, by
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add h.dvd h'.dvd⟩

lemma smul (h : Matches X T m z a) (r : k) :
    Matches X T m (r • z) (r • a) :=
  ⟨h.vert.smul r, by
    rw [map_smul, map_smul, ← smul_sub, Algebra.smul_def]
    exact dvd_mul_of_dvd_right h.dvd _⟩

lemma sub (h : Matches X T m z a) (h' : Matches X T m w b) :
    Matches X T m (z-w) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

lemma rectEval_match (c : Fin n → Fin m → k) :
    Matches X T m (rectEval x (t 1) c : Jet k Unit n) (rectEval X T c) :=
  ⟨vert_rectEval c, by rw [rect_eval, sub_self]; exact dvd_zero _⟩

lemma monomial (hX : X ^ n = 0) (i j : ℕ) :
    Matches X T m (x^i * t 1^j : Jet k Unit n) (X^i * T^j) := by
  rcases le_or_gt n i with h|h
  · rw [pow_eq_zero_of_le h x_pow_zero, pow_eq_zero_of_le h hX, zero_mul, zero_mul]
    exact zero
  rcases le_or_gt m j with g|g
  · rw [t_pow_one]
    exact of_vert ((vert_t.mul_left (vert_x.pow_zero _)).mono (by omega))
      (dvd_mul_of_dvd_right (pow_dvd_pow _ g) _)
  lift i to Fin n using h
  lift j to Fin m using g
  have := rectEval_match (X := X) (T := T) (fun i' j' ↦ if i'=i ∧ j'=j then 1 else (0 : k))
  simpa [rectEval_apply, ite_and, ite_smul, Finset.sum_ite_irrel] using this

lemma span (h : Matches X T m z a) {p : Jet k Unit n → A → Prop}
    (high : ∀ z a, z.Vert m → T ^ m ∣ a → p z a)
    (mon : ∀ i j : ℕ, p (x ^ i * t 1 ^ j) (X ^ i * T ^ j))
    (add : ∀ z w a b, p z a → p w b → p (z+w) (a+b))
    (smul : ∀ (r : k) z a, p z a → p (r • z) (r • a)) : p z a := by
  have sum {I : Type} (s : Finset I) {z : I → Jet k Unit n} {a : I → A}
      (h : ∀ i, p (z i) (a i)) : p (∑ i ∈ s, z i) (∑ i ∈ s, a i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using high _ _ Bound.zero (dvd_zero _)
    | insert i _ hi ih => simpa [hi] using add _ _ _ _ (h i) ih
  let Z : Jet k Unit n := rectEval x (t 1) (rect m z)
  let b := rectEval X T (rect m z)
  have hpoly : p Z b := by
    rw [show Z = _ from rectEval_apply .., show b = _ from rectEval_apply ..]
    exact sum _ (fun i ↦ sum _ fun j ↦ smul _ _ _ (mon ..))
  have hv : (z-Z).Vert m := (rect_zero_iff (h.vert.sub (vert_rectEval _))).mp
    (by rw [map_sub, rect_eval, sub_self])
  simpa using add _ _ _ _ (high _ (a-b) hv h.dvd) hpoly

lemma mul (h : Matches X T m z a) (h' : Matches X T m w b) (hX : X ^ n = 0) :
    Matches X T m (z*w) (a*b) := by
  refine h.span (p := fun z a ↦ Matches X T m (z*w) (a*b)) ?_ ?_ ?_ ?_
  · exact fun _ _ hv hd ↦ of_vert (hv.mul_right h'.vert) (dvd_mul_of_dvd_left hd _)
  · intro i j
    let Z : Jet k Unit n := x ^ i * t 1 ^ j
    refine h'.span (p := fun w b ↦ Matches X T m (Z*w) (X^i * T^j * b)) ?_ ?_ ?_ ?_
    · exact fun _ _ hv hd ↦ of_vert
        (hv.mul_left (monomial (k := k) (T := T) (m := m) hX i j).vert)
        (dvd_mul_of_dvd_right hd _)
    · intro i' j'
      unfold Z
      rw [mul_mul_mul_comm, mul_mul_mul_comm (X^_), ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact monomial hX ..
    · intros; rw [mul_add, mul_add]; exact add ‹_› ‹_›
    · intros; rw [mul_smul_comm, mul_smul_comm]; exact smul ‹_› _
  · intros; rw [add_mul, add_mul]; exact add ‹_› ‹_›
  · intros; rw [smul_mul_assoc, smul_mul_assoc]; exact smul ‹_› _

lemma mono (h : Matches X T m z a) (hX : X ^ n = 0) {m'} (le : m' ≤ m) :
    Matches X T m' z a :=
  h.span (fun _ _ hv hd ↦ of_vert (hv.mono (by omega)) ((pow_dvd_pow _ le).trans hd))
    (monomial hX) (fun _ _ _ _ ↦ add) (fun _ _ _ g ↦ smul g _)

lemma inflate_map (h : Matches X T m z a)
    {B : Type*} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (q : ℕ) [NeZero q]
    {n'} (hn : n' ≤ q*n) {X' T' : B}
    (fx : f X = X' ^ q) (ft : f T = T' ^ q) (hx : X' ^ n' = 0) :
    Matches X' T' (q*m) (inflate q hn z) (f a) := by
  refine h.span (p := fun z a ↦ Matches X' T' (q*m) (inflate q hn z) (f a)) ?_ ?_ ?_ ?_
  · intro z a hv hd
    apply of_vert
    · rw [Nat.cast_mul]; exact hv.inflate ..
    · simpa [ft, ← pow_mul] using map_dvd f hd
  · intro i j
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, fx, ft, inflate_x, inflate_t,
      mul_one, ← t_pow_one, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    exact monomial hx ..
  · intros; rw [map_add, map_add]; exact add ‹_› ‹_›
  · intros; rw [map_smul, map_smul]; exact smul ‹_› _

lemma one (hx : X ^ n = 0) : Matches X T m (1 : Jet k Unit n) 1 := by
  simpa using monomial (k := k) (T := T) (m := m) hx 0 0

lemma matches_x (hx : X ^ n = 0) : Matches X T m (x : Jet k Unit n) X := by
  simpa using monomial (k := k) (T := T) (m := m) hx 1 0

lemma matches_t (hx : X ^ n = 0) : Matches X T m (t 1 : Jet k Unit n) T := by
  simpa using monomial (k := k) (T := T) (m := m) hx 0 1

lemma algebraMap (hx : X ^ n = 0) (c : k) :
    Matches X T m (algebraMap k (Jet k Unit n) c) (algebraMap k A c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul (one hx) _

end Matches

variable (k) in
/-- X,T give bases modulo T^m. -/
structure RectBases (n : ℕ) (X T : A) : Prop where
  nil : X ^ n = 0
  span (m : ℕ) (a : A) : ∃ c : Fin n → Fin m → k, T ^ m ∣ a - rectEval X T c
  ind {m : ℕ} (c : Fin n → Fin m → k) : T ^ m ∣ rectEval X T c → c = 0

namespace RectBases

lemma vert_iff (h : RectBases k n X T) (g : Matches X T m z a) :
    z.Vert m ↔ T ^ m ∣ a := by
  refine ⟨g.dvd_of_vert, fun hd ↦ (rect_zero_iff g.vert).mp (h.ind _ ?_)⟩
  simpa using dvd_sub hd g.dvd

lemma vert_diff (h : RectBases k n X T) (g : Matches X T m z a) (g' : Matches X T m w a) :
    (z-w).Vert m :=
  (h.vert_iff (g.sub g')).mpr (by simp)

lemma unique (h : RectBases k n X T)
    (g : ∀ m, Matches X T m z a) (g' : ∀ m, Matches X T m w a) : z = w :=
  sub_eq_zero.mp (eq_zero_of_vert fun m ↦ h.vert_diff (g m) (g' m))

lemma exists_match (h : RectBases k n X T) (a : A) :
    ∃ z : Jet k Unit n, ∀ m, Matches X T m z a := by
  have hf (m : ℕ) : ∃ z : Jet k Unit n, Matches X T m z a := by
    obtain ⟨c,hc⟩ := h.span m a
    exact ⟨_, vert_rectEval c, by rwa [rect_eval]⟩
  choose v hv using hf
  obtain ⟨z,hz⟩ := complete v fun m ↦ h.vert_diff
    ((hv _).mono h.nil (Nat.le_succ _)) (hv m)
  refine ⟨z, fun m ↦ ?_⟩
  simpa using (Matches.of_vert (hz m) (dvd_zero _)).add (hv m)


lemma rectEval_map {B : Type*} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (c : Fin n → Fin m → k) :
    f (rectEval X T c) = rectEval (f X) (f T) c := by simp [rectEval_apply]

lemma transfer (h : RectBases k n X T) {B : Type*} [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B)
    (dvd : ∀ a b : A, f a ∣ f b → a ∣ b)
    (approx : ∀ (b : B) (m : ℕ), ∃ a, f T ^ m ∣ b - f a) :
    RectBases k n (f X) (f T) where
  nil := by rw [← map_pow, h.nil, map_zero]
  span m b := by
    obtain ⟨a,ha⟩ := approx b m
    obtain ⟨c,hc⟩ := h.span m a
    have := map_dvd f hc
    rw [map_pow, map_sub, rectEval_map] at this
    exact ⟨c, by simpa using dvd_add ha this⟩
  ind c hc := h.ind c (dvd _ _ (by rw [map_pow, rectEval_map]; exact hc))

end RectBases

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
