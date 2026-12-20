module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Reach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

section
variable {R : Type*} [CommMonoid R] {M : Type*} [AddCommGroup M]
  [DistribMulAction R M] {p q s t z : R} {x y : M}


def Hit (s t : R) (x : M) : Prop := ∃ a b, x = s • a + t • b

def HitZ (z s t : R) (x : M) : Prop := ∃ n : ℕ, Hit s t (z ^ n • x)

theorem Hit.right (s t : R) (x : M) : Hit s t (t • x) := ⟨0, x, by simp⟩

theorem Hit.add (hx : Hit s t x) (hy : Hit s t y) : Hit s t (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by rw [smul_add, smul_add, add_add_add_comm]⟩

theorem Hit.smul (h : Hit s t x) (z : R) : Hit s t (z • x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨z • a, z • b, by rw [smul_add, smul_comm z s, smul_comm z t]⟩

theorem Hit.extend (h : Hit s t x) (p : R) : Hit (p*s) t (p • x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,p • b,by rw [smul_add, mul_smul, smul_comm p t]⟩

theorem Hit.sat (h : Hit s t x) (z : R) : HitZ z s t x := ⟨0,by simpa⟩

theorem HitZ.of_pow {n : ℕ} (h : HitZ z s t (z ^ n • x)) : HitZ z s t x := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+n, by rwa [pow_add, mul_smul]⟩

theorem HitZ.one (h : HitZ 1 s t x) : Hit s t x := by
  obtain ⟨n,hn⟩ := h
  simpa using hn

theorem HitZ.smul (h : HitZ z s t x) (p : R) : HitZ z s t (p • x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [smul_comm]; exact hn.smul p⟩

theorem HitZ.both (hx : HitZ z s t x) (hy : HitZ z s t y) :
    ∃ n : ℕ, Hit s t (z ^ n • x) ∧ Hit s t (z ^ n • y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_,?_⟩
  · rw [add_comm, pow_add, mul_smul]
    exact hm.smul _
  · rw [pow_add, mul_smul]
    exact hn.smul _

theorem HitZ.add (hx : HitZ z s t x) (hy : HitZ z s t y) : HitZ z s t (x+y) := by
  obtain ⟨n,hn,hn'⟩ := hx.both hy
  exact ⟨n,by rw [smul_add]; exact hn.add hn'⟩

theorem HitZ.extend (h : HitZ z s t x) (p : R) : HitZ z (p*s) t (p • x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [smul_comm]; exact hn.extend p⟩

theorem HitZ.split_mul (h : HitZ (z*p) s t x) : ∃ n : ℕ, HitZ z s t (p ^ n • x) := by
  obtain ⟨n,hn⟩ := h
  rw [mul_pow, mul_smul] at hn
  exact ⟨n,n,hn⟩

/-- Pencil kernel rule on a pair of operators. -/
structure RegPair (M : Type*) [AddCommGroup M] [DistribMulAction R M] (s t : R) : Prop where
  cancel {x y : M} : s • x = s • y → t • x = t • y → x = y
  solve {x y : M} : t • x = s • y → ∃ e, x = s • e ∧ y = t • e

/-- On a regular pair s,t, we can cancel s modulo t. -/
theorem RegPair.reduce (h : RegPair M s t) (hx : Hit (s*p) t (s • x)) : Hit p t x := by
  obtain ⟨a,b,he⟩ := hx
  have rel : t • b = s • (x - p • a) := by
    rw [smul_sub, he, mul_smul]; abel
  obtain ⟨e,-,he⟩ := h.solve rel
  exact ⟨a,e,sub_eq_iff_eq_add'.mp he⟩

theorem RegPair.reduce_pow (h : RegPair M s t) (n : ℕ)
    (hx : Hit (s ^ (n+1)) t (s ^ n • x)) : Hit s t x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    apply h.reduce
    rwa [← pow_succ', ← mul_smul, ← pow_succ']

theorem RegPair.reduce_sat (h : RegPair M s t) (n : ℕ)
    (hx : HitZ z (s ^ (n+1)) t (s ^ n • x)) : HitZ z s t x := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m,h.reduce_pow n (by rwa [smul_comm])⟩

/-! ## Double chase

For two regular pairs s,t (vertical) and p,q (horizontal),
there is an obstruction e to lifting divisibility by the horizontal
pair from s • x, t • x to x. If e is divisible by the vertical
pair, explicit adjustment gives horizontal divisibility of x. -/

variable {a b c d e : M}

/-- Input equations for the chase. -/
structure Problem (s t p q : R) (x a b c d : M) : Prop where
  fst : s • x = p • a + q • b
  snd : t • x = p • c + q • d

/-- The obstruction; sign convention avoids negations. -/
structure Obstructs (s t p q : R) (a b c d e : M) : Prop where
  fst : s • d - t • b = p • e
  snd : t • a - s • c = q • e

theorem Problem.smul (h : Problem s t p q x a b c d) (r : R) :
    Problem s t p q (r • x) (r • a) (r • b) (r • c) (r • d) where
  fst := by rw [smul_comm, h.fst, smul_add, smul_comm r p, smul_comm r q]
  snd := by rw [smul_comm, h.snd, smul_add, smul_comm r p, smul_comm r q]

theorem Obstructs.smul (h : Obstructs s t p q a b c d e) (r : R) :
    Obstructs s t p q (r • a) (r • b) (r • c) (r • d) (r • e) where
  fst := by rw [smul_comm s, smul_comm t, ← smul_sub, h.fst, smul_comm]
  snd := by rw [smul_comm t, smul_comm s, ← smul_sub, h.snd, smul_comm]

theorem Problem.obstruction (horiz : RegPair M p q)
    (h : Problem s t p q x a b c d) : ∃ e, Obstructs s t p q a b c d e := by
  have he : t • (s • x) = s • (t • x) := smul_comm ..
  rw [h.fst, h.snd, smul_add, smul_add] at he
  have eq : q • (s • d - t • b) = p • (t • a - s • c) := by
    rw [smul_sub, smul_sub, smul_comm q s, smul_comm q t, smul_comm p t, smul_comm p s,
      sub_eq_sub_iff_add_eq_add, add_comm]
    exact he.symm
  obtain ⟨e,h₁,h₂⟩ := horiz.solve eq
  exact ⟨e,h₁,h₂⟩

theorem Problem.solve_clean (vert : RegPair M s t)
    (h : Problem s t p q x a b c d)
    (hac : t • a = s • c) (hbd : t • b = s • d) :
    Hit p q x := by
  obtain ⟨g,rfl,rfl⟩ := vert.solve hac
  obtain ⟨k,rfl,rfl⟩ := vert.solve hbd
  refine ⟨g,k,vert.cancel ?_ ?_⟩
  · rw [h.fst, smul_add, smul_comm s p, smul_comm s q]
  · rw [h.snd, smul_add, smul_comm t p, smul_comm t q]

theorem Problem.solve (vert : RegPair M s t)
    (h : Problem s t p q x a b c d) (ho : Obstructs s t p q a b c d e)
    (hit : Hit s t e) : Hit p q x := by
  obtain ⟨k,g,rfl⟩ := hit
  have h' : Problem s t p q x (a - q • g) (b + p • g) (c + q • k) (d - p • k) :=
    ⟨by rw [h.fst, smul_sub, smul_add, smul_comm]; abel,
     by rw [h.snd, smul_sub, smul_add, smul_comm]; abel⟩
  apply h'.solve_clean vert
  · rw [smul_sub, smul_add, sub_eq_iff_eq_add.mp ho.snd,
      smul_add, smul_comm q s, smul_comm q t]
    abel
  · rw [smul_add, smul_sub, sub_eq_iff_eq_add.mp ho.fst,
      smul_add, smul_comm p s, smul_comm p t]
    abel

theorem Problem.solve_sat (vert : RegPair M s t)
    (h : Problem s t p q x a b c d) (ho : Obstructs s t p q a b c d e)
    (hit : HitZ z s t e) : HitZ z p q x := by
  obtain ⟨n,hn⟩ := hit
  exact ⟨n,(h.smul _).solve vert (ho.smul _) hn⟩

/-- Iterate a single-step cancellation rule. P is typically:
homogeneous of a width in some stable set. -/
theorem cancel_pow (P : M → Prop)
    (closed : ∀ y, P y → P (s • y) ∧ P (t • y))
    (step : ∀ y, P y → HitZ z p q (s • y) → HitZ z p q (t • y) → HitZ z p q y)
    (m n : ℕ) (hx : P x)
    (hs : HitZ z p q (s ^ m • x)) (ht : HitZ z p q (t ^ n • x)) :
    HitZ z p q x := by
  induction m generalizing n x with
  | zero => simpa using hs
  | succ m ih =>
    induction n generalizing x with
    | zero => simpa using ht
    | succ n jh =>
      refine step x hx (ih (n+1) (closed _ hx).1 ?_ ?_) (jh (closed _ hx).2 ?_ ?_)
      · rwa [← mul_smul, ← pow_succ]
      · rw [smul_comm]; exact ht.smul s
      · rw [smul_comm]; exact hs.smul t
      · rwa [← mul_smul, ← pow_succ]

end

/-! ## Homogeneous section operators -/

@[ext] structure Op (T : Tower) (S : Finset ℕ) where
  deg : HMat ℕ
  val : T.A
  width : deg.Width S
  mem : val ∈ T.H deg

variable {T : Tower} {S : Finset ℕ}

namespace Op
variable [T.Laws]

instance : Mul (Op T S) :=
  ⟨fun p q => ⟨_,_,p.width.add q.width,T.mul_mem p.mem q.mem⟩⟩

instance : One (Op T S) := ⟨⟨0,1,.zero,T.one_mem⟩⟩

@[simp] theorem deg_one : (1 : Op T S).deg = 0 := rfl
@[simp] theorem val_one : (1 : Op T S).val = 1 := rfl
@[simp] theorem deg_mul (p q : Op T S) : (p*q).deg = p.deg + q.deg := rfl
@[simp] theorem val_mul (p q : Op T S) : (p*q).val = p.val * q.val := rfl

instance : CommMonoid (Op T S) where
  mul_assoc _ _ _ := Op.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Op.ext (zero_add _) (one_mul _)
  mul_one _ := Op.ext (add_zero _) (mul_one _)
  mul_comm _ _ := Op.ext (add_comm ..) (mul_comm ..)

@[simp] theorem deg_pow (p : Op T S) (n : ℕ) : (p^n).deg = n • p.deg := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, deg_mul, ih, succ_nsmul]

end Op

/-- A pencil pair. -/
structure Pair (d : HMat ℕ) (s t : Op T S) : Prop where
  fst : s.deg = d
  snd : t.deg = d
  step : d.Step
  pencil : T.Pencil d s.val t.val

variable {a d u v : HMat ℕ} {s t p q z : Op T S}

theorem Pair.width (h : Pair d s t) : d.Width S := h.fst ▸ s.width

theorem pair {f g : T.A} (hon : d.On S) (hs : d.Step) (p : T.Pencil d f g) :
    Pair d (⟨d,f,hs.width hon,p.left⟩ : Op T S) ⟨d,g,hs.width hon,p.right⟩ :=
  ⟨rfl,rfl,hs,p⟩

variable [T.Laws]

theorem exists_pair (T : Tower) [T.Laws] (hon : d.On S) (hs : d.Step) :
    ∃ s t : Op T S, Pair d s t := by
  obtain ⟨f,g,p⟩ := T.exists_pencil hs
  exact ⟨_,_,pair hon hs p⟩

/-- A full Lex module modeled via its total section module. We use
idempotent projections onto each grade to extract homogeneous
witnesses. -/
structure Grading (T : Tower) [T.Laws] (S : Finset ℕ)
    (M : Type*) [AddCommGroup M] [DistribMulAction (Op T S) M] where
  pr : HMat ℕ → M →+ M
  idem (u : HMat ℕ) (x) : pr u (pr u x) = pr u x
  shift (u : HMat ℕ) (s : Op T S) (x) : pr (u+s.deg) (s • x) = s • pr u x
  reg {d : HMat ℕ} {s t : Op T S} : Pair d s t → RegPair M s t
  add {p q r : Op T S} : p.deg = r.deg → q.deg = r.deg → r.val = p.val + q.val →
    ∀ x : M, r • x = p • x + q • x

variable {M : Type*} [AddCommGroup M] [DistribMulAction (Op T S) M]

namespace Grading

variable (G : Grading T S M)

/-- Homogeneous of a given width. -/
def Here (u : HMat ℕ) (x : M) : Prop := G.pr u x = x

include G in
theorem high (P : Pair d s t) (hz : d+d+d ≤ z.deg) (x : M) :
    Hit s t (z • x) := by
  have hv : 0+d+d+d ≤ z.deg := by simpa using hz
  have m : z.val ∈ T.H (z.deg-0) := by simpa using z.mem
  obtain ⟨f,hf,g,hg,e⟩ := high_lift P.pencil P.step hv m
  rw [zero_add] at hf hg
  let a : Op T S := ⟨_,_,z.width.sub P.width,hf⟩
  let b : Op T S := ⟨_,_,z.width.sub P.width,hg⟩
  have a' : (a*s).deg = z.deg := by rw [Op.deg_mul, P.fst]; exact sub_add_cancel ..
  have b' : (b*t).deg = z.deg := by rw [Op.deg_mul, P.snd]; exact sub_add_cancel ..
  rw [G.add a' b' e, mul_comm a, mul_comm b, mul_smul, mul_smul]
  exact ⟨_,_,rfl⟩

theorem shift' (u : HMat ℕ) (es : s.deg = d) (x : M) :
    G.pr (u+d) (s • x) = s • G.pr u x := es ▸ G.shift u s x

variable {G} {x y : M}

theorem Here.congr (h : G.Here u x) (e : u = v) : G.Here v x := e ▸ h

theorem Here.sub (hx : G.Here u x) (hy : G.Here u y) : G.Here u (x-y) := by
  unfold Here; rw [map_sub, hx, hy]

theorem Here.smul (h : G.Here u x) (s : Op T S) : G.Here (u+s.deg) (s • x) := by
  unfold Here; rw [G.shift, h]

theorem Here.smul' (h : G.Here u x) (es : s.deg = d) : G.Here (u+d) (s • x) :=
  es ▸ h.smul s

theorem Here.split (h : G.Here (u+d) x) (P : Pair d s t) (hit : Hit s t x) :
    ∃ a b, G.Here u a ∧ G.Here u b ∧ x = s • a + t • b := by
  obtain ⟨a,b,rfl⟩ := hit
  unfold Here at h
  rw [map_add, G.shift' u P.fst, G.shift' u P.snd] at h
  exact ⟨_,_,G.idem u a,G.idem u b,h.symm⟩

theorem here_of_pair (P : Pair d s t)
    (hs : G.Here (u+d) (s • x)) (ht : G.Here (u+d) (t • x)) : G.Here u x := by
  unfold Here at *
  rw [G.shift' u P.fst] at hs
  rw [G.shift' u P.snd] at ht
  exact (G.reg P).cancel hs ht

/-- The double chase with width control. If the vertical pair is
surjective (up to z-powers) starting at u, so is the horizontal one
on elements whose vertical images already lie in (p,q). -/
theorem chase (V : Pair a s t) (H : Pair d p q)
    (good : ∀ e, G.Here (u+a+a) e → HitZ z s t e)
    (hx : G.Here (u+d+d) x)
    (hs : Hit p q (s • x)) (ht : Hit p q (t • x)) :
    HitZ z p q x := by
  have e₁ : u+d+d+a = u+a+d+d := by abel
  obtain ⟨A,B,hA,hB,e⟩ := ((hx.smul' V.fst).congr e₁).split H hs
  obtain ⟨C,D,hC,hD,e'⟩ := ((hx.smul' V.snd).congr e₁).split H ht
  have prob : Problem s t p q x A B C D := ⟨e,e'⟩
  obtain ⟨r,ho⟩ := prob.obstruction (G.reg H)
  refine prob.solve_sat (G.reg V) ho (good r (here_of_pair H ?_ ?_))
  · rw [← ho.fst, add_right_comm (u+a)]
    exact (hD.smul' V.fst).sub (hB.smul' V.snd)
  · rw [← ho.snd, add_right_comm (u+a)]
    exact (hA.smul' V.snd).sub (hC.smul' V.fst)

end Grading

end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
