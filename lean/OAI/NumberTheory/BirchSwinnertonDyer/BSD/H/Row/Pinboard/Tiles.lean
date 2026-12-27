module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Supply

/-!
# Blocks with prescribed histograms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

open Strip

/-- Multiplicative extension, still to be shown additive on block diagonals. -/
structure Score (r : Pulse m) (I : Type) where
  val : Strip r I → ℝ
  mono : Monotone val
  nn x : 0 ≤ val x
  add {x y z} : Stair x y z → val z ≤ val x + val y
  mul x y : val (x*y) = val x * val y
  old {x p} : Priced x p → val x = p

instance : CoeFun (Score r I) (fun _ => Strip r I → ℝ) := ⟨Score.val⟩

@[simp] theorem Score.one (q : Score r I) : q 1 = 1 := q.old price_unit

@[simp] theorem Score.pow (q : Score r I) (x) (n : ℕ) : q (x^n) = q x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,q.mul,ih,pow_succ]

/-- Block from k y-letters and n-k z-letters times a multiplicity
factor from the *old* world. Balanced form permits out-of-range k
for the zero blocks. -/
def Mark (y z x : Strip r I) (n : ℕ) (k : ℤ) :=
  ∀ i j p t : ℕ, k+i=p → n-k+j=t →
    ∃ a c, Priced a c ∧ x * (y^i*z^j) = a * (y^p*z^t)

namespace Mark

variable {y z x x' d : Strip r I} {n : ℕ} {k : ℤ}

theorem unit : Mark y z 1 0 0 := by
  simp only [Mark,Nat.cast_zero,sub_self,zero_add,Nat.cast_inj]
  rintro i j p t rfl rfl; exact ⟨_,_,price_unit,rfl⟩

theorem blank (e : y.degree = z.degree) (b : Blank x) (h : x.degree = 0) :
    Mark y z x 0 k := by
  obtain ⟨a,c,w⟩ := price_blank (r:=r) (I:=I)
  intro i j p t hi hj
  refine ⟨_,_,c,(b.mul _).eq (w.mul _) ?_⟩
  simp only [degree_mul,degree_pow,h,c.old,e,← add_mul,show i+j=p+t by omega]

theorem left (h : Mark y z x n (k-1)) : Mark y z (x*y) (n+1) k := by
  intro i j p t hi hj
  rw [mul_assoc, ← mul_assoc y, ← pow_succ']
  exact h _ _ _ _ (by omega) (by omega)

theorem right (h : Mark y z x n k) : Mark y z (x*z) (n+1) k := by
  intro i j p t hi hj
  rw [mul_assoc,mul_left_comm z, ← pow_succ']
  exact h _ _ _ _ (by omega) (by omega)

theorem pair (h : Mark y z x n k) (h' : Mark y z x' n k)
    (s : Stair x x' d) (q : Score r I) (hy : 0 < q y) (hz : 0 < q z) :
    Mark y z d n k ∧ q d = q x + q x' := by
  have step (i j p t : ℕ) (hi : k+i=p) (hj : n-k+j=t) :
      (∃ a c, Priced a c ∧ d * (y^i*z^j) = a * (y^p*z^t)) ∧ q d = q x + q x' := by
    obtain ⟨a,c,w,e⟩ := h i j p t hi hj
    obtain ⟨a',c',w',e'⟩ := h' i j p t hi hj
    obtain ⟨b,v,r⟩ := w.add w'
    have u := s.times (y^i*z^j)
    rw [e,e'] at u
    have f := u.unique (r.times _)
    refine ⟨⟨_,_,v,f⟩,?_⟩
    have pos : 0 < q (y^i*z^j) := by rw [q.mul,q.pow,q.pow]; positivity
    apply mul_right_cancel₀ pos.ne'
    rw [add_mul, ← q.mul, ← q.mul, ← q.mul, e,e',f,q.mul,q.old v,
      q.mul a,q.old w,q.mul a',q.old w',add_mul]
  exact ⟨fun _ _ _ _ hi hj => (step _ _ _ _ hi hj).1,
    (step (-k).toNat (k-n).toNat k.toNat (n-k).toNat (by omega) (by omega)).2⟩

end Mark

/-- A rectangular selection by local maps. -/
structure Tile (x : Sheet r I P) where
  {a : Shape J}
  {b : Shape J}
  F : Col m a
  G : Col m b
  row : Mat a x.a K
  col : Mat x.b b K
  rl : F.Free x.F row
  rc : x.G.Free G col

namespace Tile

variable {x : Sheet r I P} {w : Sheet r I Q} {t t' : Tile x} {u u' : Tile w}

abbrev sheet (t : Tile x) : Sheet r I P :=
  ⟨_,_,fun s => t.row ◆ x s ◆ t.col,(x.sound.right t.rc).left t.rl⟩

abbrev read (t : Tile x) := t.sheet.cl

theorem le (t : Tile x) : t.read ≤ x.cl :=
  cut.mpr (.plain t.rl t.rc (fun _ => rfl))

def gap (t u : Tile x) := ∀ s, t.row ◆ x s ◆ u.col = 0

abbrev pair (t u : Tile x) : Tile x :=
  ⟨_,_,_,_,t.rl.rows u.rl,t.rc.cols u.rc⟩

abbrev join (t : Tile x) (u : Tile w) : Tile (x.join w) :=
  ⟨_,_,_,_,t.rl.kron u.rl,t.rc.kron u.rc⟩

theorem stair (a : gap t t') (b : gap t' t) : Stair t.read t'.read (t.pair t').read := by
  convert Stair.of t.sheet t'.sheet using 1
  refine Sheet.align _ _ (.refl _) (.refl _) (Col.free_one _) (Col.free_one _)
    (by simp) (by simp) ?_
  intro s
  apply ext_rows <;> apply ext_cols <;> simp [a s,b s]

theorem pair_gap {v v' : Tile x} (a : gap t t') (b : gap t v') (c : gap v t') (d : gap v v') :
    gap (t.pair v) (t'.pair v') := by
  intro s
  apply ext_rows <;> apply ext_cols <;> simp [a s,b s,c s,d s]

theorem join_gap (a : gap t t' ∨ gap u u') : gap (t.join u) (t'.join u') := by
  intro s
  by_cases h : ∃ b c, Stitch.cat b c = s
  · obtain ⟨b,c,rfl⟩ := h; rcases a with a|a
    · simp [kron_mm,a b]
    · simp [kron_mm,a c]
  rw [Sheet.join_zero _ _ h,zero_mm,mm_zero]

theorem read_join (t : Tile x) (u : Tile w) : (t.join u).read = t.read * u.read := by
  unfold read
  rw [← Sheet.cl_join]
  refine Sheet.align _ _ (.refl _) (.refl _) (Col.free_one _) (Col.free_one _)
    (by simp) (by simp) ?_
  intro s; rw [one_mm,tr_one,mm_one,Stitch.via_refl]
  change _ = _ ◆ x.join w s ◆ _
  by_cases h : ∃ b c, Stitch.cat b c = s
  · obtain ⟨b,c,rfl⟩ := h; simp [kron_mm]
  rw [Sheet.join_zero _ _ h,Sheet.join_zero _ _ h,zero_mm,mm_zero]

abbrev all (x : Sheet r I P) : Tile x := ⟨_,_,_,_,x.F.free_one,x.G.free_one⟩

theorem read_all (x : Sheet r I P) : (all x).read = x.cl :=
  Sheet.align _ _ (.refl _) (.refl _) (Col.free_one _) (Col.free_one _)
    (by simp) (by simp) (by simp)

abbrev empty (x : Sheet r I P) : Tile x :=
  ⟨x.F,x.G,_,_,Col.free_zero ..,Col.free_zero ..⟩

theorem empty_gap (t : Tile x) : gap (empty x) t := by intro; simp

theorem gap_empty (t : Tile x) : gap t (empty x) := by intro; simp

theorem blank_empty (x : Sheet r I P) : Blank (empty x).read := .of _ (by simp)

end Tile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
