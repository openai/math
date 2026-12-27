module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift.Layout

/-!
# Coarse-fine spatial mesh

For the boosted comparison in `Layout`. Many repetitions let us
work with integer multiplicities throughout; the grid telescopes
exactly in each coordinate. Compare H's grid in the flat cost
placement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift

open _root_.Filter Filter


namespace Mesh

variable {U : Type} [DecidableEq U] [Fintype U] {L J : ℕ}

abbrev Slot (L J : ℕ) := Fin L × Fin J
abbrev Box (U : Type) (L J : ℕ) := U → Slot L J

def coarse (s : Slot L J) : ℝ := s.1
def fine (s : Slot L J) : ℝ := coarse s + s.2 * (J:ℝ)⁻¹

/-! ### Column telescopes -/

lemma stride (f : ℝ → ℝ) (x d : ℝ) (n : ℕ) :
    ∑ k : Fin n, (f (x + k * d + d) - f (x + k * d)) =
    f (x + n * d) - f x := by
  have h := Finset.sum_range_sub (fun i ↦ f (x + i * d)) n
  rw [Finset.sum_range] at h
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
    Nat.cast_zero, zero_mul, add_zero] using h

lemma run (f : ℝ → ℝ) (n : ℕ) :
    ∑ k : Fin n, (f (k+1) - f k) = f n - f 0 := by
  simpa using stride f 0 1 n

lemma coarse_sum (f : ℝ → ℝ) :
    ∑ s : Slot L J, (f (coarse s + 1) - f (coarse s)) =
      J * (f L - f 0) := by
  simp only [Fintype.sum_prod_type, coarse, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, run]

lemma fine_sum (j : 0 < J) (f : ℝ → ℝ) :
    ∑ s : Slot L J, (f (fine s + (J:ℝ)⁻¹) - f (fine s)) =
      f L - f 0 := by
  simp only [Fintype.sum_prod_type, fine, coarse, stride,
    mul_inv_cancel₀ (show (J:ℝ) ≠ 0 by positivity), run]

def face (v : Slot L J → ℝ) (b : Box U L J) (u : U) (hi : Bool) : Coord U :=
  Function.update (v ∘ b) u (if hi then L else 0)

def peg (v : Slot L J → ℝ) (d : ℝ) (b : Box U L J) (u : U) : Coord U :=
  (v ∘ b) + Pi.single u d

lemma column (v : Slot L J → ℝ) (d : ℝ) (m : ℕ) (r : ℝ) (r0 : r ≠ 0)
    (card : r * m = Fintype.card (Slot L J))
    (tel : ∀ f : ℝ → ℝ, ∑ s, (f (v s + d) - f (v s)) = r * (f L - f 0))
    (f : Coord U → ℝ) (u : U) :
    ∑ i : Box U L J × Fin m, (f (peg v d i.1 u) - f (v ∘ i.1)) =
      ∑ b, (f (face v b u true) - f (face v b u false)) := by
  apply mul_left_cancel₀ r0
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, card]
  rw [← resample_sum _ u]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Eq.trans ?_ (tel (fun t ↦ f (Function.update (v ∘ b) u t)))
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2 <;> funext k <;>
    by_cases e : k = u <;> simp [e,peg]

abbrev Tiles (U : Type) (L J : ℕ) := Box U L J × Fin (L * J)
abbrev Shifts (U : Type) (L J : ℕ) := Box U L J × Fin L
abbrev Rows (U : Type) (L J : ℕ) := Box U L J × U × Bool

section Align

variable {Q : Type} (c f : Coord U → Q)

/-- Default entry of the repair row: fine at the far end,
coarse at the near end. -/
def base (r : Rows U L J) : Q :=
  if r.2.2 then f (face fine r.1 r.2.1 true) else c (face coarse r.1 r.2.1 false)

/-- End repair; cross for just the designated coordinate. -/
def rep (r : Rows U L J) (u : U) : Q :=
  if r.2.1 = u then
    if r.2.2 then c (face coarse r.1 u true) else f (face fine r.1 u false)
  else base c f r

lemma rep_sum (φ : Q → ℝ) (u : U) :
    ∑ r : Rows U L J, (φ (rep c f r u) - φ (base c f r)) =
    ∑ b : Box U L J,
      ( (φ (c (face coarse b u true)) - φ (c (face coarse b u false))) -
        (φ (f (face fine b u true)) - φ (f (face fine b u false))) ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [rep,base]; ring
  · intro k _ h
    simp [rep,h]

lemma align (j : 0 < J) :
    Aligned
      (drops (fun i : Tiles U L J ↦ f ∘ peg fine (J:ℝ)⁻¹ i.1) +
       drops (rep c f : Rows U L J → U → Q))
      (drops (fun i : Shifts U L J ↦ c ∘ peg coarse 1 i.1)) := by
  refine ⟨drops (fun i : Tiles U L J ↦ f (fine ∘ i.1)) +
    drops (base c f : Rows U L J → Q) -
    drops (fun i : Shifts U L J ↦ c (coarse ∘ i.1)), fun u ↦ ?_⟩
  refine LinearMap.ext fun φ ↦ ?_
  have a := column (L := L) (J := J) coarse 1 L J (by positivity)
    (by simp [Slot,mul_comm]) coarse_sum (φ ∘ c) u
  have b := column (L := L) (J := J) fine (J:ℝ)⁻¹ (L * J) 1 one_ne_zero
    (by simp [Slot]) (fun _ ↦ by rw [one_mul]; exact fine_sum j _) (φ ∘ f) u
  have d := rep_sum (L := L) (J := J) c f φ u
  simp only [Function.comp_apply,Finset.sum_sub_distrib] at a b d
  simp only [marginal,channel_apply,LinearMap.add_apply,LinearMap.sub_apply,
    drops_apply,Function.comp_apply]
  linear_combination b + d - a

end Align

/-! ### Bounds and marks -/

def width (U : Type) [Fintype U] (L : ℕ) : ℝ := Fintype.card U * L + 1

def marks (U : Type) [DecidableEq U] [Fintype U] (L : ℕ) : Finset (Coord U) :=
  Finset.univ.image fun v : U → Fin (L+1) ↦ fun u ↦ (v u : ℝ)

lemma coarse_mark (b : Box U L J) : coarse ∘ b ∈ marks U L :=
  Finset.mem_image.mpr ⟨fun u ↦ (b u).1.castSucc, Finset.mem_univ _, rfl⟩

lemma face_mark (b : Box U L J) (k : U) (i : Bool) :
    face coarse b k i ∈ marks U L := by
  refine Finset.mem_image.mpr ⟨Function.update (fun u ↦ (b u).1.castSucc) k
    (if i then Fin.last L else 0), Finset.mem_univ _, funext fun u ↦ ?_⟩
  simp only [face]
  by_cases e : u = k
  · cases i <;> simp [e]
  · simp [e,coarse]

lemma bounds (s : Slot L J) :
    0 ≤ coarse s ∧ coarse s ≤ fine s ∧ fine s ≤ coarse s + 1 ∧ fine s ≤ L := by
  have a : (s.1:ℝ) + 1 ≤ L := by exact_mod_cast s.1.isLt
  have b : (s.2:ℝ) < J := by exact_mod_cast s.2.isLt
  have e : fine s ≤ coarse s + 1 := by
    rw [fine, ← div_eq_mul_inv]
    gcongr
    exact div_le_one_of_le₀ b.le (by positivity)
  exact ⟨by unfold coarse; positivity, by unfold fine; simp; positivity, e,e.trans a⟩

omit [DecidableEq U] in
lemma fits {x : Coord U} {a : ℝ}
    (h : ∀ u, 0 ≤ x u ∧ x u ≤ L)
    (l : Fintype.card U * (L:ℝ) ≤ a) :
    Fits a x := by
  refine ⟨fun u ↦ (h u).1, (Finset.sum_le_sum (fun i _ ↦ (h i).2)).trans ?_⟩
  simpa using l

omit [DecidableEq U] in
lemma fine_fits (j : 0 < J) (b : Box U L J) :
    Fits (width U L - (J:ℝ)⁻¹) (fine ∘ b) := by
  refine fits (L := L) (fun u ↦ ?_) ?_
  · obtain ⟨a,d,_,g⟩ := bounds (b u)
    exact ⟨a.trans d, g⟩
  · rw [width, le_sub_iff_add_le]
    gcongr
    exact inv_le_one_of_one_le₀ (by exact_mod_cast j)

omit [Fintype U] in
lemma face_bounds (b : Box U L J) (k : U) (i : Bool) (u : U) :
    0 ≤ face coarse b k i u ∧ face coarse b k i u ≤ face fine b k i u ∧
    face fine b k i u ≤ face coarse b k i u + 1 ∧ face fine b k i u ≤ L := by
  by_cases e : u = k
  · cases i <;> simp [e,face]
  · simpa [face,e] using bounds (b u)

/-! ### Assembly -/

lemma hasLayout [Nonempty U] (j : 0 < J) (l : 0 < L) {C : ℝ}
    (small : Fintype.card U * 2 * C ≤ (L:ℝ)) {P : Type} (lab : Coord U → P) :
    HasLayout (width U L) C (marks U L) lab J := by
  have : NeZero J := ⟨j.ne'⟩
  have : NeZero L := ⟨l.ne'⟩
  let V := (Box U L J × U) ⊕ Rows U L J
  let pos : V → Coord U := Sum.elim
    (fun z ↦ peg fine (J:ℝ)⁻¹ z.1 z.2)
    (fun z ↦ face fine z.1 z.2.1 z.2.2)
  let slot := Function.invFun pos
  refine ⟨V,Tiles U L J,Rows U L J,Shifts U L J,
    inferInstance,inferInstance,inferInstance,inferInstance,pos,
    (fun i ↦ slot ∘ peg fine (J:ℝ)⁻¹ i.1),
    rep (Sum.inl ∘ lab) (Sum.inr ∘ slot),
    fun i ↦ ⟨_,coarse_mark i.1⟩, ?_⟩
  refine ⟨Fintype.card_pos, ?_,?_,align (L := L) (Sum.inl ∘ lab) (Sum.inr ∘ slot) j,?_,?_⟩
  · simp [Tiles,Shifts,mul_assoc]
  · simp only [Rows,Shifts,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    gcongr
    simpa [mul_assoc] using small
  · intro i
    exact ⟨_,fine_fits j i.1,fun u ↦ Function.invFun_eq ⟨.inl (i.1,u), rfl⟩⟩
  · rintro ⟨b,k,i⟩
    refine ⟨_,face_mark b k i, slot (face fine b k i), ?_⟩
    have w : Fintype.card U * (L:ℝ) ≤ width U L := le_add_of_nonneg_right zero_le_one
    have h := face_bounds b k i
    rw [show pos (slot (face fine b k i)) = face fine b k i from
      Function.invFun_eq ⟨.inr (b,k,i),rfl⟩]
    refine ⟨fits (fun u ↦ ⟨(h u).1, (h u).2.1.trans (h u).2.2.2⟩) w,
      fits (fun u ↦ ⟨(h u).1.trans (h u).2.1,(h u).2.2.2⟩) w,
      (fun u ↦ ⟨(h u).2.1,(h u).2.2.1⟩), fun u ↦ ?_⟩
    by_cases e : k = u <;> cases i <;> simp [rep,base,e]

end Mesh

lemma meshes (U : Type) [Fintype U] [Nonempty U] [DecidableEq U] : Meshes U := by
  intro C h
  obtain ⟨L,l⟩ := exists_nat_gt (Fintype.card U * 2 * C)
  have c : 0 ≤ C := zero_le_one.trans h
  have p : 0 < L := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) l)
  exact ⟨Mesh.width U L, by unfold Mesh.width; positivity, _, fun _ lab _ j ↦
    Mesh.hasLayout j p l.le lab⟩

/-! ## Conclusion given the dimension theorem -/

theorem flat_global
    (dim : ∀ n, HasFlat (EuclideanSpace ℝ (Fin n)) ℚ) (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧
        (∀ z, F.Invariant (fun x ↦ x + z)) ∧ F.Homogeneous (fun r x ↦ r • x) ∧ F.GlobalCondition := by
  have aux (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] :
      ∃ F : TF E K, F.Triv ∧ F.Realizes ∧
        (∀ z, F.Invariant (fun x ↦ x + z)) ∧ F.Homogeneous (fun r x ↦ r • x) ∧ F.GlobalCondition := by
    let i := (stdOrthonormalBasis ℝ E).repr
    obtain ⟨F,h⟩ := exists_minFlat (flat_extend K ((dim _).pull i i.dist_map))
    refine ⟨F,h.mod.triv,h.dist,fun z t ↦ ?_,fun hr ↦ h.dilate hr,height_of_meshes meshes h⟩
    by_cases tn : t.NZ
    · rw [← F.coe_real (by simpa), ← F.coe_real tn, h.translate]
    · rw [(F.eq_bot_iff _).mpr tn]
      exact (F.eq_bot_iff _).mpr tn
  rcases subsingleton_or_nontrivial E with _|_
  case inr => exact aux E
  obtain ⟨F,tr,_,_,_,h⟩ := aux ℝ
  let o : E → ℝ := fun _ ↦ 0
  refine ⟨F.pull o, tr, (fun x y ↦ by rw [Subsingleton.elim x y]; simp),
    fun z t ↦ ?_,fun {r} _ t ↦ ?_,?_⟩
  · rw [show (fun x ↦ x + z) = id from Subsingleton.elim .., Ten.push_id]
  · rw [TF.pull_real,TF.pull_real,price_const tr,price_const tr,mul_zero]
  intro t ht hi s a ha δ hδ hw
  apply h (t.push o) ht hi s a ha δ hδ
  intro N
  obtain ⟨n,hn,he⟩ := hw N
  exact ⟨n,hn,by rw [← Ten.push_pow]; exact he.1, by rw [← Ten.push_pow]; exact he.2⟩

open H

theorem flat_height
    (dim : ∀ n, HasFlat (EuclideanSpace ℝ (Fin n)) ℚ) (E K : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Field K] [NumberField K] [Places K] :
    ∃ F : TF E K, F.Triv ∧ F.Realizes ∧ F.HeightCondition := by
  obtain ⟨F,tr,d,_,_,h⟩ := flat_global dim E K
  refine ⟨F,tr,d,?_⟩
  intro t tn ti s a _ δ hδ split
  let b (v : IPlace K) := Real.log (archNorm v t.val)
  change _ ≤ arch b
  rw [← sub_nonpos,sub_eq_add_neg,← map_neg]
  apply h t tn ti s a (-b) δ hδ
  intro N
  obtain ⟨n,en,f⟩ := split N
  refine ⟨n,en,f,fun v ↦ ⟨0,_,(zero_add _).symm,?_,?_⟩⟩
  · rw [(F.eq_bot_iff _).mpr (not_not.mpr rfl)]
    exact bot_le
  · unfold b
    rw [archNorm_pow,Pi.neg_apply,mul_neg,neg_neg,Real.exp_nat_mul,
      Real.exp_log (archNorm_pos v tn)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Lift
