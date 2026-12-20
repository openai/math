module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Hit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen.Proof

open HMat Sheet

variable {T : Tower} [T.Laws] {S : Finset ℕ}
  {M : Type*} [AddCommGroup M] [DistribMulAction (Op T S) M]
  {B D : Set (HMat ℕ)} {u a d : HMat ℕ}
  {x : M} {s t p q z : Op T S}

namespace Grading
variable (G : Grading T S M)

/-- Good at `u`: surjectivity (up to z) for pair s,t. -/
def Good (z : Op T S) (a : HMat ℕ) (s t : Op T S) (u : HMat ℕ) : Prop :=
  ∀ x, G.Here (u+a+a) x → HitZ z s t x

/-- Full surjectivity up to powers of z. -/
def ExactUpTo (D : Set (HMat ℕ)) (z : Op T S) : Prop :=
  ∀ ⦃d : HMat ℕ⦄ ⦃p q : Op T S⦄, Pair d p q → ∀ u ∈ D, G.Good z d p q u

/-- The high case: a high enough power of z lies in any pencil ideal. -/
theorem exactUpTo_high (hz : diagId S ≤ z.deg) : G.ExactUpTo D z := by
  intro d p q P _ _ x _
  have hd := P.width.on
  obtain ⟨r,-,hr⟩ := bound_diag ((hd.add hd).add hd)
  obtain ⟨n,hn⟩ := exists_nat_gt r
  refine ⟨n,G.high P (hr.trans ?_) x⟩
  rw [Op.deg_pow]
  apply le_trans _ (nsmul_le_nsmul_right hz n)
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_le_smul_of_nonneg_right hn.le (diagId_nonneg S)

variable {G}

/-- Apply the double chase, with clearing of powers of z. -/
theorem chase_sat (dom : Domain S D) (hz : 0 ≤ z.deg)
    (V : Pair a s t) (good : ∀ u ∈ D, G.Good z a s t u)
    (H : Pair d p q) (hu : u ∈ D) (hx : G.Here (u+d+d) x)
    (hs : HitZ z p q (s • x)) (ht : HitZ z p q (t • x)) : HitZ z p q x := by
  obtain ⟨n,hs',ht'⟩ := hs.both ht
  rw [smul_comm] at hs' ht'
  have hw : u + (z^n).deg ∈ D := dom.add hu (z^n).width (by rw [Op.deg_pow]; exact nsmul_nonneg hz n)
  exact HitZ.of_pow (chase V H (good _ hw) ((hx.smul _).congr (by abel)) hs' ht')

theorem exactUpTo_of_good (dom : Domain S D) (hz : 0 ≤ z.deg)
    (V : Pair a s t) (good : ∀ u ∈ D, G.Good z a s t u)
    (hs : G.ExactUpTo D (z*s)) (ht : G.ExactUpTo D (z*t)) :
    G.ExactUpTo D z := by
  intro d p q H u hu x hx
  obtain ⟨m,hm⟩ := (hs H u hu x hx).split_mul
  obtain ⟨n,hn⟩ := (ht H u hu x hx).split_mul
  refine cancel_pow (fun y => ∃ v ∈ D, G.Here (v+d+d) y)
    ?_ ?_ m n ⟨u,hu,hx⟩ hm hn
  · rintro y ⟨v,hv,hy⟩
    have hva := dom.add hv V.width V.step.nonneg
    exact ⟨⟨_,hva,(hy.smul' V.fst).congr (by abel)⟩,
           ⟨_,hva,(hy.smul' V.snd).congr (by abel)⟩⟩
  · rintro y ⟨v,hv,hy⟩
    exact chase_sat dom hz V good H hv hy

/-! ## Vertical surjectivity -/

/-- Increments preserving a set of widths. -/
structure Shift (S : Finset ℕ) (B : Set (HMat ℕ)) (d : HMat ℕ) : Prop where
  width : d.Width S
  nonneg : 0 ≤ d
  mem {u : HMat ℕ} : u ∈ B → u+d ∈ B

theorem Shift.zero : Shift S B 0 := ⟨.zero,le_rfl,fun hu => by simpa⟩

theorem Shift.add (ha : Shift S B a) (hd : Shift S B d) :
    Shift S B (a+d) where
  width := ha.width.add hd.width
  nonneg := add_nonneg ha.nonneg hd.nonneg
  mem hu := by rw [← add_assoc]; exact hd.mem (ha.mem hu)

theorem Shift.nsmul (ha : Shift S B a) (n : ℕ) : Shift S B (n • a) := by
  induction n with
  | zero => simpa using (Shift.zero (S := S) (B := B))
  | succ n ih => rw [succ_nsmul]; exact ih.add ha

/-- Good at all shifts. -/
def Strong (G : Grading T S M) (B : Set (HMat ℕ)) (z : Op T S)
    (a : HMat ℕ) (s t : Op T S) (u : HMat ℕ) : Prop :=
  ∀ ⦃d⦄, Shift S B d → G.Good z a s t (u+d)

theorem Strong.good (h : G.Strong B z a s t u) : G.Good z a s t u := by
  simpa using h .zero

theorem Strong.add (h : G.Strong B z a s t u) (hd : Shift S B d) :
    G.Strong B z a s t (u+d) := by
  intro e he; rw [add_assoc]; exact h (hd.add he)

/-- Iterate division by s modulo t at shifted widths. -/
theorem Strong.iterate (V : Pair a s t) (ha : Shift S B a) (hz : Shift S B z.deg)
    (h : G.Strong B z a s t u) (n : ℕ)
    (hx : G.Here (u + n • a + a + a) x) :
    HitZ z (s^(n+1)) t x := by
  induction n generalizing u x with
  | zero =>
    rw [zero_smul, add_zero] at hx
    simpa using h.good x hx
  | succ n ih =>
    obtain ⟨k,hk⟩ := h (ha.nsmul (n+1)) x hx
    have shift : Shift S B (z^k).deg := by rw [Op.deg_pow]; exact hz.nsmul k
    have hx' : G.Here ((u + (z^k).deg + n • a + a + a) + a) (z^k • x) :=
      (hx.smul _).congr (by rw [succ_nsmul]; abel)
    obtain ⟨y,w,hy,-,e⟩ := hx'.split V hk
    apply HitZ.of_pow (n := k)
    rw [e, pow_succ']
    exact ((ih (h.add shift) hy).extend s).add ((Hit.right _ _ w).sat z)

/-- Key propagation of vertical surjectivity through a horizontal
step. Needs the width `u` reflected from the target across
the previous one still in D. -/
theorem Strong.step (V : Pair a s t) (ha : Shift S B a) (hz : Shift S B z.deg)
    (dom : Domain S D) (ex : G.ExactUpTo D (z*s))
    (hu : u ∈ D) (H : Pair d p q)
    (h : G.Strong B z a s t (u+d)) :
    G.Good z a s t (u+d+d) := by
  intro x hx
  -- Horizontal surjectivity up to z*s.
  have hu' : u+a+a ∈ D := dom.add (dom.add hu ha.width ha.nonneg) ha.width ha.nonneg
  obtain ⟨n,hn⟩ := ex H _ hu' x (hx.congr (by abel))
  rw [mul_pow, mul_smul] at hn
  have hx' : G.Here ((u+d+(z^n).deg) + n • a + a + a + d) (z^n • s^n • x) :=
    ((hx.smul _).smul _).congr (by rw [Op.deg_pow (p := s), V.fst]; abel)
  obtain ⟨y,w,hy,hw,e⟩ := hx'.split H hn
  -- The lifts are vertically divisible enough to cancel the power of s.
  have h' := h.add (d := (z^n).deg) (by rw [Op.deg_pow]; exact hz.nsmul n)
  apply (G.reg V).reduce_sat n
  apply HitZ.of_pow (n := n)
  rw [e]
  exact ((h'.iterate V ha hz n hy).smul p).add ((h'.iterate V ha hz n hw).smul q)

theorem vertical [Steps] (grid : Grid S B)
    (V : Pair a s t) (ha : Shift S B a) (hz : Shift S B z.deg)
    (ex : G.ExactUpTo (hull S B) (z*s))
    (base : ∀ u ∈ B, G.Good z a s t u) :
    ∀ u ∈ hull S B, G.Good z a s t u := by
  suffices ∀ u ∈ hull S B, G.Strong B z a s t u from fun u hu => (this u hu).good
  refine grid.propagate_hull ?_ ?_
  · intro u hu r hr
    exact base _ (hr.mem hu)
  · intro u hu d hon hs ih r hr
    obtain ⟨p,q,H⟩ := exists_pair T hon hs
    rw [show u+d+d+r = u+r+d+d by abel]
    apply Strong.step V ha hz grid.hull ex (grid.hull.add hu hr.width hr.nonneg) H
    rw [add_right_comm]
    exact ih.add hr

/-! ## Axis descent -/

/-- Basic exact pair on the grid. -/
structure Basic (G : Grading T S M) (B : Set (HMat ℕ))
    (a : HMat ℕ) (s t : Op T S) : Prop extends Pair a s t where
  shift : Shift S B a
  surj (u : HMat ℕ) : u ∈ B → ∀ x : M, G.Here (u+a+a) x → Hit s t x

variable [Steps]

theorem Basic.descend (h : G.Basic B a s t) (grid : Grid S B) (hz : Shift S B z.deg)
    (hs : G.ExactUpTo (hull S B) (z*s)) (ht : G.ExactUpTo (hull S B) (z*t)) :
    G.ExactUpTo (hull S B) z := by
  have good := vertical grid h.toPair h.shift hz hs
    (fun u hu x hx => (h.surj u hu x hx).sat z)
  exact exactUpTo_of_good grid.hull hz.nonneg h.toPair good hs ht

def Axes (G : Grading T S M) (B : Set (HMat ℕ)) : Prop :=
  ∀ i ∈ S, ∃ q : ℚ, ∃ s t, 0 < q ∧ G.Basic B (q • diagId {i}) s t

/-- The surjectivity theorem on the total graded module. -/
theorem surj (grid : Grid S B) (axes : G.Axes B)
    (P : Pair d p q) (hu : u ∈ hull S B) (hx : G.Here (u+d+d) x) :
    Hit p q x := by
  suffices key : G.ExactUpTo (hull S B) 1 from (key P u hu x hx).one
  let Q := fun d => Shift S B d → ∀ z : Op T S, z.deg = d → G.ExactUpTo (hull S B) z
  refine axis_descent (P := Q) (on_diagId S) ?_ ?_ 0 (on_zero _) Shift.zero 1 rfl
  · rintro _ hi _ z rfl
    exact G.exactUpTo_high hi
  · intro i hi
    obtain ⟨r,s,t,hr,H⟩ := axes i hi
    refine ⟨r,hr,?_⟩
    rintro _ ih hz z rfl
    exact H.descend grid hz
      (ih (hz.add H.shift) _ (by rw [Op.deg_mul, H.fst]))
      (ih (hz.add H.shift) _ (by rw [Op.deg_mul, H.snd]))

end Grading
end OAI.NumberTheory.BSD.RADCOM.Pen.Proof
