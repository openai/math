module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Orbit.Orbit

/-!
Piecewise-polynomial interpolation of Tile paint weights for short
symbols, reducing to one-dimensional affine-orbit interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Tile

open Matrix

open Auto Polynomial Orbit

variable {p : Nat.Primes} {K : Level} (z : Spray K p)

private def op : AddMonoid.End (Raw (PMod p)) :=
  DistribMulAction.toAddMonoidEnd _ _ (hereK p (z.fn 1)) - 1

private def ShortAt (X : Raw (PMod p)) (d : ℕ) : Prop :=
  ∀ i j : ℕ, d ≤ i+j →
    (p.val:ℤ_[p])^i • (op z ^ j) X = 0

variable {X : Raw (PMod p)} {d r c : ℕ}

private theorem short (hr : p.val^r • X = 0) (hc : (op z ^ c) X = 0)
    (hd : r+c ≤ d) : ShortAt z X d := by
  intro i j h
  by_cases u : c ≤ j
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le u
    rw [add_comm c, pow_add, end_mul_apply, hc,map_zero,smul_zero]
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ i)
    rw [add_comm r,pow_add,mul_smul, ← Nat.cast_pow _ r,Nat.cast_smul_eq_nsmul, ← map_nsmul,
        hr,map_zero,smul_zero]


private theorem op_apply (X) : op z X = hereK p (z.fn 1) • X - X := rfl

private theorem op_smul (j) (a : ℤ_[p]) (X) :
    (op z ^ j) (a • X) = a • (op z ^ j) X := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ',end_mul_apply,ih,end_mul_apply,op_apply,op_apply,smul_comm _ a,smul_sub]

private theorem decrease (h : ShortAt z X (d+1)) :
    ShortAt z (hereK p (z.fn 1) • X - z.b^d • X) d := by
  rw [show hereK p (z.fn 1) • X - z.b^d • X = op z X - (z.b^d - 1) • X by
    rw [op_apply, sub_smul, one_smul]; abel]
  have deep : Deep z.b := z.deep
  have dvd : (p.val:ℤ_[p]) ∣ z.b^d - 1 :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (deep.pow d)
  obtain ⟨a,e⟩ := dvd
  intro i j hij
  rw [map_sub, ← end_mul_apply, ← pow_succ, op_smul, smul_sub,
    h i (j+1) (by omega),e,mul_comm _ a,mul_smul,smul_comm _ a,← mul_smul ((p.val:ℤ_[p])^i),
    ← pow_succ, h (i+1) j (by omega), smul_zero,sub_zero]

private def path (g : Auto.G) (X : Raw (PMod p)) (t : ℤ_[p]) :=
  (hereK p (z.fn t) • X) g (1:ℚ) (-1:ℚ)

private theorem depth_path (g : Auto.G) (h : ShortAt z X d) :
    Depth z.b d (path z g X) := by
  induction d generalizing X with
  | zero =>
    have : X = 0 := by
      have e := h 0 0 le_rfl
      rw [pow_zero,pow_zero,one_smul] at e
      exact e
    simp [Depth,path,this]
  | succ d ih =>
    rw [Depth]
    convert ih (decrease z h) using 1
    funext t
    rw [peel,path,path,path,z.shift,map_mul,mul_smul,smul_sub,smul_comm _ (z.b^d),
      Raw.sub_apply,Raw.smul_apply]

private theorem lc_path (g : Auto.G) (X : Raw (PMod p)) : LC (path z g X) := by
  intro t
  filter_upwards [z.eventually_eq X t] with u e
  rw [path,path,e]

variable {s : Spec}

private theorem grid' (f : ℤ → PMod p) (P : ℚ_[p][X]) (hP : P.natDegree ≤ d)
    (h : ∀ n : ℕ, n ≤ d → f n = PMod.proj p (P.eval (n:ℚ_[p])))
    (ext : ∃ (b : ℤ_[p]) (g : ℤ_[p] → PMod p), Deep b ∧ Depth b (d+1) g ∧ LC g ∧ ∀ n : ℤ, f n = g n) :
    ∀ n : ℤ, f n = PMod.proj p (P.eval (n:ℚ_[p])) := by
  obtain ⟨b,g,hb,hg,l,e⟩ := ext
  have eq := grid hb hg l P hP (fun n hn => by simpa [e] using h n hn)
  intro n
  rw [e,eq,sample]
  simp

theorem paint_poly (hX : Tuned s X) (hp : p ∈ s.S)
    (fixed : ∀ q ∈ s.S, q ≠ p → FixedAt q (K q) X)
    (hr : p.val^r • X = 0)
    (hc : ∀ u ∈ (K p).sub,
      ((DistribMulAction.toAddMonoidEnd _ (Raw (PMod p)) (hereK p u) - 1)^c) X = 0)
    (k : Khat) :
    ∃ w ∈ Piece ℚ_[p] (stride s K) (r+c), ∀ M, paint s X k M = PMod.proj p (w M) := by
  refine Piece.interpolate (fun M a => paint s X k M = PMod.proj p a) (fun M => ?_) ?_
  · obtain ⟨a,e⟩ := PMod.proj_surjective (paint s X k M)
    exact ⟨_,e.symm⟩
  intro M i P hP h
  refine grid' (fun n => paint s X k (Piece.line _ M i n)) P hP h ?_
  rcases paint_line hX hp fixed k M i with t|⟨y,g,e⟩
  · exact ⟨1,0,deep_one,depth_zero,by simp [LC],t⟩
  · exact ⟨y.b,path y g X,y.deep,
      depth_path y g (short y hr (hc _ (y.mem 1)) (by omega)), lc_path y g X,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile
