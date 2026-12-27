module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Stock.Bowl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Depth

/-!
# One geometric step

The finite-mode transport, its description by germs, and its
meromorphic certificate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide
open Laurent Filter _root_.Topology Topology Matrix RS Common.TruncPath

variable {B : Latch} {t : Tip B.U} {S : Stock B t}
    {Z : Type} {π : S.G →* Equiv.Perm Z}

def glaze (F : Matrix Z Z S.X.S) (m : ℕ) (x : Univ t.base) : Dance Z m m :=
  block m fun i j z => S.eval (road x z) (F i j)

section
variable [Fintype Z] [DecidableEq Z] (P : S.Paint π)
variable (m q : ℕ) (x y : Univ t.base)

lemma glaze_cancel : glaze P.F m x * glaze P.H m x = 1 := by
  refine block_cancel m (fun _ _ => S.analytic_road ..) (fun _ _ => S.analytic_road ..) ?_
  intro i k z
  have := congrArg (S.eval (road x z)) (congrArg (fun M => M i k) P.cancel)
  simpa [mul_apply, one_apply] using this

/-- Change mode center and glaze. -/
def body : Dance Z m q :=
  glaze P.F m y * (inflate Z (lane m q (spanY x y)) * glaze P.H q x)

/-- Also translate back. -/
def step : Dance Z q q :=
  inflate Z (lane q m (spanY y x)) * body P m q x y

lemma body_self : body P q q x x = 1 := by
  simp [body,spanY,lane_zero,inflate_one,glaze_cancel]

lemma body_cancel : body P q q x y * body P q q y x = 1 := by
  have h : glaze P.H q x * glaze P.F q x = 1 := mul_eq_one_comm.mp (glaze_cancel ..)
  have e : spanY y x + spanY x y = 0 := by unfold spanY; abel
  rw [body,body,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (glaze P.H q x),h,Matrix.one_mul,
    ← Matrix.mul_assoc (inflate Z (lane q q (spanY x y))),inflate_mul,
    lane_mul _ le_rfl,e,lane_zero,inflate_one,Matrix.one_mul,glaze_cancel]

def undo : Dance Z q q :=
  body P q q y x * inflate Z (lane q q (spanY x y))

lemma undo_right : step P q q x y * undo P q x y = 1 := by
  have e : spanY x y + spanY y x = 0 := by unfold spanY; abel
  rw [step,undo,Matrix.mul_assoc,← Matrix.mul_assoc (body P q q x y),body_cancel,
    Matrix.one_mul,inflate_mul,lane_mul _ le_rfl,e,lane_zero,inflate_one]

/-- Remittance uses mode adjustments and doesn't translate outputs back. -/
def mid (s : ℂ) : Dance Z m q :=
  inflate Z (leanIn m q s (spanY x y)) *
    (body P m q x y * inflate Z (wheel q q s⁻¹))

def post (s : ℂ) : Duo q m :=
  lane q m (spanY y x) * leanOut m q s (spanY x y)

lemma step_factor {s : ℂ} (hs : s ≠ 0) (hd : spanY x y ≠ 0) :
    step P m q x y =
      inflate Z (post m q x y s) * (mid P m q x y s * inflate Z (wheel q q s)) := by
  rw [mid,Matrix.mul_assoc _ _ (inflate Z (wheel q q s)),
    Matrix.mul_assoc _ _ (inflate Z (wheel q q s)),inflate_mul,wheel_cancel _ _ hs,
    inflate_one,Matrix.mul_one,← Matrix.mul_assoc,inflate_mul,post,Matrix.mul_assoc,
    lean_cancel _ _ hs hd,Matrix.mul_one,step]

variable {q}

/-- Transport the deglazed source, evaluate on the y disk (germ). -/
def glint (v : Chorus Z q) (a : Z) (z : ℂ) : ℂ :=
  ∑ b, S.eval (road y z) (P.F a b) *
    play (part b (glaze P.H q x *ᵥ v)) (spanY x y + z)

lemma analytic_glint (v : Chorus Z q) (a) : AnalyticAt ℂ (glint P x y v a) 0 := by
  unfold glint
  refine Finset.analyticAt_fun_sum _ fun _ _ => (S.analytic_road ..).mul ?_
  exact (analytic_play ..).comp (analyticAt_const.add analyticAt_id)

lemma parse_glint (v : Chorus Z q) (a) :
    parse m (glint P x y v a) = part a (body P m q x y *ᵥ v) := by
  rw [body,← mulVec_mulVec,← mulVec_mulVec]
  unfold glint
  symm
  apply block_mulVec _ _ (fun _ _ => S.analytic_road ..)
  · exact fun _ => (analytic_play ..).comp (analyticAt_const.add analyticAt_id)
  · intro i
    rw [inflate_mulVec,lane_mulVec]

lemma parse_glint_self (v : Chorus Z q) (a) :
    parse q (glint P x x v a) = part a v := by
  rw [parse_glint,body_self,one_mulVec]

private def parcel (v : Solo q) (z : ℂ) : ℂ := z ^ (-(q:ℤ)) * play v z

private lemma parcel_eq (v : Solo q) (z) :
    parcel v z = ∑ i, z⁻¹ ^ (q - i.val) * v i := by
  rw [parcel,play_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  by_cases hz : z = 0
  · have hq : q ≠ 0 := (Nat.zero_le _ |>.trans_lt i.isLt).ne'
    simp [hz,hq,show q-i.val ≠ 0 by omega]
  rw [← zpow_natCast,← zpow_add₀ hz,inv_pow,← zpow_natCast,← zpow_neg]
  congr 1
  omega

private lemma parcel_depth {p : S.bowl.X} (v : Solo q)
    (hp : ∀ i : S.Row, S.bowl.proj (i.out • x) ≠ p) :
    Depth p 0 (fun z => parcel v (S.y z - Line.z x)) := by
  simp only [parcel_eq]
  refine depth_fun_sum fun i _ => ?_
  have h := (S.depth_reciprocal x hp).pow (q-i.val)
  rw [mul_zero] at h
  exact h.mul_reg (depth_const _)

private def spark (v : Chorus Z q) (a : Z) (z : S.bowl.X) : ℂ :=
  ∑ b, S.serve z (P.F a b) *
    parcel (part b (glaze P.H q x *ᵥ v)) (S.y z - Line.z x)

private lemma spark_sheet (v : Chorus Z q) (a) {f : ℂ → S.bowl.X}
    (s : ℂ) (γ : Loop t.base)
    (h : f =ᶠ[𝓝 0] fun z => S.bowl.proj (γ • road y (s*z))) :
    (fun z => spark P x v a (f z)) =ᶠ[𝓝 0]
      fun z => (spanY x y + s*z) ^ (-(q:ℤ)) *
        glint P x y v ((π (S.mon γ)).symm a) (s*z) := by
  have ht : Tendsto (s * ·) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x:=(0:ℂ))).tendsto.const_mul s
  filter_upwards [h,ht.eventually (road_motion y)] with z hz he
  rw [hz,spark,glint,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [parcel,S.serve_proj,S.eval_smul,P.left,map_inv,S.y_proj,Line.z_smul,he.2,
    show Line.z y + s*z - Line.z x = spanY x y + s*z by unfold spanY; abel]
  rw [mul_left_comm]
  rfl

variable (q)

/-- Sheet criterion for meromorphic transport. -/
theorem remits
    (hP : P.Clean S.dyes)
    {s : ℂ} (hs : s ≠ 0) (hd : spanY x y ≠ 0)
    {d : S.bowl.X → ℕ}
    (hp : ∀ p, ∀ c ∈ S.dyes, Depth p (-(d p : ℤ)) (fun z => S.serve z c))
    {H : Config S.bowl.X (S.Row ⊕ S.Row)} {δ : S.Row ⊕ S.Row → ℂ}
    (hx : ∀ i : S.Row,
      (fun z => (H.hole (.inl i)).map (δ (.inl i)+z)) =ᶠ[𝓝 0]
        fun z => S.bowl.proj (i.out • road x (s*z)))
    (hy : ∀ i : S.Row,
      (fun z => (H.hole (.inr i)).map (δ (.inr i)+z)) =ᶠ[𝓝 0]
        fun z => S.bowl.proj (i.out • road y (s*z))) :
    Remits H d δ (fun i => π (S.mon (Sum.elim id id i).out))
      (mid P m q x y s) := by
  intro u a
  let v := inflate Z (wheel q q s⁻¹) *ᵥ u
  refine ⟨spark P x v a, ?_, fun i => ?_, fun i => ?_⟩
  · intro p h
    have hn (i : S.Row) : S.bowl.proj (i.out • x) ≠ p := by
      have e := (hx i).eq_of_nhds
      simp only [add_zero,mul_zero,road_zero] at e
      exact e ▸ h _
    exact depth_fun_sum fun _ _ =>
      (hp p _ (hP.F_mem ..)).mul_reg (parcel_depth x _ hn)
  · let b := (π (S.mon i.out)).symm a
    refine source q hs (analytic_glint P x x v b) ?_ (v:=part b u) ?_
    · simpa only [spanY,sub_self,zero_add] using spark_sheet P x x v a s i.out (hx i)
    · unfold v
      rw [parse_glint_self,inflate_mulVec,mulVec_mulVec,
        mul_eq_one_comm.mp (wheel_cancel q q hs),one_mulVec]
  · let b := (π (S.mon i.out)).symm a
    refine target m q hs hd (analytic_glint P x y v b) (spark_sheet P x y v a s i.out (hy i))
      (v:=part b (mid P m q x y s *ᵥ u)) ?_
    rw [parse_glint,mid,← mulVec_mulVec,inflate_mulVec,← mulVec_mulVec]

end

/-! ### Sparsity -/

section
variable {G : Type} [Group G] (ρ : G →* Equiv.Perm Z)
    {m l n : ℕ}

def Kin (a b : Z) : Prop := ∃ g, ρ g a = b

lemma kin_self (a) : Kin ρ a a := ⟨1, by simp⟩

def Sparse (M : Dance Z m n) : Prop :=
  ∀ i j, ¬Kin ρ i.2 j.2 → M i j = 0

lemma sparse_inflate [DecidableEq Z] (A : Duo m n) :
    Sparse ρ (inflate Z A) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have ne : a ≠ b := by rintro rfl; exact h (kin_self ..)
  simp [inflate,one_apply,ne]

lemma sparse_one [DecidableEq Z] (n : ℕ) :
    Sparse ρ (1 : Dance Z n n) := by
  rw [← inflate_one]
  apply sparse_inflate

variable {ρ}

lemma Kin.trans {a b c} : Kin ρ a b → Kin ρ b c → Kin ρ a c := by
  rintro ⟨g,rfl⟩ ⟨h,rfl⟩
  exact ⟨h*g,by simp⟩

lemma Sparse.sub {M N : Dance Z m n} (h : Sparse ρ M) (g : Sparse ρ N) :
    Sparse ρ (M-N) := by
  intro i j hj
  rw [Matrix.sub_apply,h _ _ hj,g _ _ hj,sub_self]

lemma Sparse.mul [Fintype Z] {M : Dance Z m l} {N : Dance Z l n}
    (h : Sparse ρ M) (g : Sparse ρ N) : Sparse ρ (M*N) := by
  intro i j hj
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : Kin ρ i.2 k.2
  · rw [g _ _ (fun t => hj (e.trans t)),mul_zero]
  rw [h _ _ e,zero_mul]

lemma sum_kin [Fintype Z] [Fintype G] (a : Z) {f : Z → ℝ}
    (h : ∀ b, 0 ≤ f b) (hs : ∀ b, ¬Kin ρ a b → f b = 0) :
    ∑ b, f b ≤ ∑ g, f (ρ g a) := by
  classical
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image (fun g => ρ g a)))]
  · apply Finset.sum_image_le_of_nonneg
    intros
    exact h _
  · intro b _ hb
    apply hs
    rintro ⟨g,rfl⟩
    exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ g))

end

variable {F : Matrix Z Z S.X.S}
    {m : ℕ} {x : Univ t.base} {i j : Fin m × Z}

structure Tint (π : S.G →* Equiv.Perm Z) (F : Matrix Z Z S.X.S) : Prop where
  mem (a b) : F a b ∈ S.dyes
  zero (a b) : ¬Kin π a b → F a b = 0

lemma glaze_zero (h : F i.2 j.2 = 0) : glaze F m x i j = 0 := by
  rw [glaze,block,of_apply,toe,of_apply,h]
  simp [coeff_const]

lemma glaze_apply : glaze F m x i j =
    if j.1.val ≤ i.1.val then S.jet x (F i.2 j.2) (i.1.val - j.1.val) else 0 := by
  rw [glaze,block,of_apply,toe,of_apply,exponent,exponent]
  split
  · rename_i h
    rw [← S.coeff_road, Nat.cast_sub h]
  exact coeff_negative (S.analytic_road ..) (by omega)

lemma Tint.sparse (h : Tint π F) (m) (x) : Sparse π (glaze F m x) :=
  fun _ _ e => glaze_zero (h.zero _ _ e)

variable [Fintype Z] [DecidableEq Z] {P : S.Paint π}

lemma tintF (h : P.Clean S.dyes) : Tint π P.F :=
  ⟨h.F_mem,fun i j e => (h.supported i j e).1⟩

lemma tintH (h : P.Clean S.dyes) : Tint π P.H :=
  ⟨h.H_mem,fun i j e => (h.supported i j e).2⟩

lemma sparse_step (h : P.Clean S.dyes) (m q x y) : Sparse π (step P m q x y) :=
  (sparse_inflate π _).mul (((tintF h).sparse m y).mul
    ((sparse_inflate π _).mul ((tintH h).sparse q x)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Glide
