module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Switch

/-! Two-ended probe for thermal swap. Write W₀ for W probed at the long end.
For W₁, probe W at the short end and tensor with the short-to-long wire
scaled by 1/√M.
Here p short, q long. Sparse outputs A live at q; outputs B live at p
and have an extra normalized pair of size M between p and q. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

namespace Drum

variable {lam : ℝ} (P : Price Base lam) (M : Type) [Fintype M]
variable (p q : Base)
variable {A B I J : Type} {s : Finset Base}
variable [Fintype A] [Fintype B]

def factor : ℂ := (Real.sqrt (Nat.card M))⁻¹

@[instance_reducible]
def drum (A B : Type) [Fintype A] [Fintype B] : Rack (A ⊕ B × M) where
  box := (Box.leg q (A ⊕ M)).prod (Box.leg p (Unit ⊕ B × M))
  code := ⟨Sum.elim (fun a => (.inl a,.inl ())) (fun v => (.inr v.2,.inr v)),by
    rintro (_|⟨_,_⟩) (_|⟨_,_⟩) h <;> cases h <;> rfl⟩

@[simp] theorem same_ll (x a a') :
    (drum M p q A B).same x (.inl a) (.inl a') ↔ (q = x → a = a') := by
  simp [Rack.same,drum, Box.prod,Box.leg,Box.of]

@[simp] theorem same_rr (x v v') :
    (drum M p q A B).same x (.inr v) (.inr v') ↔
      (q = x → v.2 = v'.2) ∧ (p = x → v = v') := by
  simp [Rack.same,drum, Box.prod,Box.leg,Box.of]

@[simp] theorem same_lr (x a v) :
    (drum M p q A B).same x (.inl a) (.inr v) ↔ q ≠ x ∧ p ≠ x := by
  simp [Rack.same,drum, Box.prod,Box.leg,Box.of]

@[simp] theorem same_rl (x v a) :
    (drum M p q A B).same x (.inr v) (.inl a) ↔ q ≠ x ∧ p ≠ x := by
  rw [Rack.same_comm,same_lr]

theorem drum_on (hp : p ∈ s) (hq : q ∈ s) : (drum M p q A B).On s :=
  (Format.leg_on hq _).prod (Format.leg_on hp _)

def data (X : Matrix A I ℂ) (Y : Matrix B I ℂ) : Matrix (A ⊕ B × M) I ℂ :=
  pile X (Matrix.of fun v i => Y v.1 i * factor M)

omit [Fintype M] [Fintype A] [Fintype B] in
@[simp] theorem data_l (X : Matrix A I ℂ) (Y : Matrix B I ℂ) (a i) :
    data M X Y (.inl a) i = X a i := rfl
omit [Fintype M] [Fintype A] [Fintype B] in
@[simp] theorem data_r (X : Matrix A I ℂ) (Y : Matrix B I ℂ) (v i) :
    data M X Y (.inr v) i = Y v.1 i * factor M := rfl

def cost (R : Rack I) (X : Matrix A I ℂ) (Y : Matrix B I ℂ) :=
  P ((drum M p q A B).scene R (data M X Y))

theorem travel (R : Rack I) (X : Matrix A I ℂ) (Y : Matrix B I ℂ) :
    cost P M p q R X Y ≤ cost P M p p R X Y +
      ↑(dist p q * Real.log (Nat.card (A ⊕ M))) :=
  P.travel (((Travel.leg p q (A ⊕ M)).prodRight
    (Format.leg p (Unit ⊕ B × M))).prodRight R.box.fmt)
    (((drum M p p A B).prod R).pack (fun z => data M X Y z.1 z.2))

theorem add {R : Rack I} (hp : p ∈ s) (hq : q ∈ s) (hr : R.On s)
    (X X' : Matrix A I ℂ) (Y Y' : Matrix B I ℂ) :
    cost P M p q R (X+X') (Y+Y') ≤ lseTwo (P.slope s)
      (cost P M p q R X Y) (cost P M p q R X' Y') := by
  rw [cost,show data M (X+X') (Y+Y') = data M X Y + data M X' Y' by
    ext (_|_) i <;> simp [add_mul]]
  exact P.add_plot ((drum_on M p q hp hq).prod hr)
    (fun z => data M X Y z.1 z.2) (fun z => data M X' Y' z.1 z.2)

theorem solo (R : Rack I) (X : Matrix A I ℂ) :
    cost P M p q R X (0 : Matrix B I ℂ) = P (R.tensor X q) := by
  rw [Rack.tensor_eq_plot,cost,Rack.scene]
  refine P.recode (fun z => (.inl z.1,z.2)) ⟨fun _ _ _ => by simp,fun _ => rfl,?_⟩
  rintro ⟨a|v,i⟩ h
  · exact ⟨(a,i),rfl⟩
  · simp at h

theorem pad {D : Type} [Fintype D] (R : Rack I)
    (X : Matrix A I ℂ) (Y : Matrix B I ℂ) :
    cost P M p q R (pile X (0 : Matrix D I ℂ)) Y = cost P M p q R X Y := by
  unfold cost Rack.scene
  refine P.recode (fun z => (z.1.map .inl id,z.2)) ⟨?_,?_,?_⟩
  · rintro _ ⟨_|_,_⟩ ⟨_|_,_⟩ <;> simp
  · rintro ⟨_|_,_⟩ <;> rfl
  · rintro ⟨(a|b)|v,i⟩ h
    · exact ⟨(.inl a,i),rfl⟩
    · exact (h rfl).elim
    · exact ⟨(.inr v,i),rfl⟩

theorem twoFee {x : ℝ} (hx : x ≤ 2) (hp : 0 < lam) : fee lam x ≤ ↑lam :=
  (fee_mono hp.le hx).trans ((fee_le_log ..).trans (WithBot.coe_le_coe.mpr
    (mul_le_of_le_one_right hp.le (by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))))

theorem sign_twice (R : Rack I) (X : Matrix A I ℂ) :
    P (R.tensor (pile (-X) X) q) ≤ P (R.tensor X q) + lam := by
  let D : Matrix (A ⊕ A) A ℂ := pile (-1) 1
  have norm : D.opNorm ≤ 2 := by
    rw [Matrix.opNorm_le_iff _ (by norm_num)]
    intro x
    rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg (by norm_num) (l2_nonneg _)), mul_pow]
    have e : l2 (D *ᵥ x) ^ 2 = l2 x ^ 2 + l2 x ^ 2 := by
      simp [l2_sq,D,Matrix.mulVec,dotProduct,Matrix.one_apply,Finset.sum_neg_distrib]
    rw [e]
    linarith [sq_nonneg (l2 x)]
  rw [show pile (-X) X = D * X by
    ext (_|_) i <;> simp [D,Matrix.mul_apply,Matrix.one_apply,Finset.sum_neg_distrib]]
  exact (P.matrix_tensor ..).trans (add_le_add le_rfl (twoFee norm P.pos))

variable [Nonempty M]

omit [Fintype M] in
private theorem norm_factor (M : Type) :
    ‖factor M‖ = (Real.sqrt (Nat.card M))⁻¹ := by simp [factor]

theorem echo (R : Rack I) (X : Matrix A I ℂ) :
    cost P M p p R X X ≤ P (R.tensor X p) + lam := by
  let D : Matrix (A ⊕ A × M) A ℂ := data M 1 1
  have norm : D.opNorm ≤ 2 := by
    rw [Matrix.opNorm_le_iff _ (by norm_num)]
    intro x
    rw [← sq_le_sq₀ (l2_nonneg _) (mul_nonneg (by norm_num) (l2_nonneg _)), mul_pow]
    have e : l2 (D *ᵥ x) ^ 2 = l2 x ^ 2 + l2 x ^ 2 := by
      simp [l2_sq,D,Fintype.sum_prod_type,Matrix.mulVec,dotProduct,Matrix.one_apply,
        ite_mul,norm_factor,mul_pow,Nat.card_eq_fintype_card]
    rw [e]
    linarith [sq_nonneg (l2 x)]
  rw [cost,Rack.tensor_scene,show data M X X = D * X by
    ext (_|_) i <;> simp [D,Matrix.mul_apply,Matrix.one_apply,ite_mul]
    ring]
  refine (P.left_pass R (.at_point (p:=p)
    (Rack.leg_on _ (by simp)) (drum_on M p p (by simp) (by simp)) Dᵀ) X).trans
      (add_le_add le_rfl (twoFee ?_ P.pos))
  rwa [Matrix.opNorm_transpose]

/-- Normalized wire as sparse rack. -/
@[instance_reducible] def tie : Rack M where
  box := (Box.leg q M).prod (Box.leg p M)
  code := ⟨fun m => (m,m),fun _ _ e => congrArg Prod.fst e⟩

omit [Nonempty M] in
@[simp] theorem same_tie (x i j) : (tie M p q).same x i j ↔
    (q = x → i = j) ∧ (p = x → i = j) := Iff.rfl

omit [Nonempty M] in
theorem tie_on (hp : p ∈ s) (hq : q ∈ s) :
    (tie M p q).On s :=
  (Format.leg_on hq _).prod (Format.leg_on hp _)

variable {P}

theorem tie_price (h : P.Sharp) :
    P ((tie M p q).plot (fun _ => factor M)) =
      ↑(dist p q * Real.log (Nat.card M)) := by
  have a : P ((tie M p q).plot (fun _ => (1 : ℂ))) =
      P ((Rack.leg p M).tensor (1 : Matrix M M ℂ) q) := by
    symm
    rw [Rack.tensor_eq_plot]
    apply P.recode (fun m => (m,m))
    exact ⟨fun _ _ _ => Iff.rfl, fun _ => by simp,
      by rintro ⟨i,j⟩ h; simp [Matrix.one_apply] at h; exact ⟨i,by rw [h]⟩⟩
  have m : 0 < (Nat.card M : ℝ) := by exact_mod_cast Nat.card_pos
  rw [show (fun _ : M => factor M) = factor M • (fun _ => (1 : ℂ)) by ext; simp,
    Rack.plot_smul,P.apply_smul,a,Rack.wire,h.wire,norm_factor,
    fee_of_pos _ (by positivity),Real.log_inv,Real.log_sqrt m.le,dist_comm q,
    ← WithBot.coe_add]
  congr 1; ring

theorem stack (h : P.Sharp) {R : Rack I} {S : Rack J} (hs : s.Nonempty)
    (hr : R.On s) (hs' : S.On s) (X : Matrix A I ℂ) (Y : Matrix B J ℂ) :
    cost P M p q (Rack.tagged hs hr hs') (cat X 0) (cat 0 Y) =
      lseTwo (P.width (insert q (insert p s)))
        (P (R.tensor X q)) (P (S.tensor Y p) + ↑(dist p q * Real.log (Nat.card M))) := by
  rw [← tie_price M p q h, ← P.mul,Rack.tensor_eq_plot,Rack.tensor_eq_plot,
    ← Rack.plot_prod]
  unfold cost Rack.scene
  apply P.pair_plot (fun z => (.inl z.1,.inl z.2))
    (fun z => (.inr (z.1.1,z.2),.inr z.1.2))
  have sub : s ⊆ insert q (insert p s) :=
    (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  refine ⟨hs.mono sub, (Rack.leg_on _ (by simp)).prod (hr.mono sub),
    ((Rack.leg_on _ (by simp)).prod (hs'.mono sub)).prod
      (tie_on M p q (by simp) (by simp)), ?_,?_,?_,fun _ => rfl, fun _ => rfl,?_⟩
  · intro x i j; simp
  · intro x i j; simp only [Rack.same_prod,Rack.same_leg,Rack.same_tagged_rr,same_rr,
      same_tie,Prod.mk.injEq,imp_and]; tauto
  · intro x i j; simp [eq_comm (a:=x),and_assoc]
  · rintro ⟨a|⟨b,m⟩,i|j⟩ hn
    · exact .inl ⟨(a,i),rfl⟩
    · exact (hn rfl).elim
    · simp at hn
    · exact .inr ⟨((b,j),m),rfl⟩

variable (P)

theorem stack_long {R : Rack I} {S : Rack J} (hs : s.Nonempty)
    (hr : R.On s) (hs' : S.On s) (X : Matrix A I ℂ) (Y : Matrix B J ℂ) :
    P ((Rack.tagged hs hr hs').tensor (pile (cat X 0) (cat 0 Y)) q) =
      lseTwo (P.width (insert q s)) (P (R.tensor X q)) (P (S.tensor Y q)) := by
  simp only [Rack.tensor_eq_plot]
  apply P.pair_plot (fun z => (.inl z.1,.inl z.2))
    (fun z => (.inr z.1,.inr z.2))
  have sub := Finset.subset_insert q s
  refine ⟨hs.mono sub,(Rack.leg_on _ (by simp)).prod (hr.mono sub),
    (Rack.leg_on _ (by simp)).prod (hs'.mono sub),fun _ _ _ => by simp,
    fun _ _ _ => by simp,fun x _ _ => by simp [eq_comm (a:=x)],
    fun _ => rfl,fun _ => rfl,?_⟩
  rintro ⟨a|b,i|j⟩ h
  · exact .inl ⟨(a,i),rfl⟩
  · exact (h rfl).elim
  · exact (h rfl).elim
  · exact .inr ⟨(b,j),rfl⟩

end Drum

variable {lam : ℝ} {A I J L : Type} {s : Finset Base}

/-- Obtain a row via a column contraction. -/
def Pull [Fintype I] (R : Rack I) (X : Matrix A I ℂ) (S : Rack J) (Y : Matrix A J ℂ) : Prop :=
  ∃ m, R.Pass S m 1 ∧ X * m = Y

namespace Pull

variable [Fintype I] {R : Rack I} {S : Rack J}
variable {X : Matrix A I ℂ} {Y : Matrix A J ℂ}

theorem ofGets {Y} (h : Gets R Y X) : Pull R X R Y := by
  obtain ⟨m,hm,e⟩ := h
  exact ⟨m,hm,e.symm⟩

theorem refl : Pull R X R X := ⟨1,.one _,Matrix.mul_one _⟩

theorem trans [Fintype J] (h : Pull R X S Y)
    {T : Rack L} {Z} (g : Pull S Y T Z) : Pull R X T Z := by
  obtain ⟨m,hm,rfl⟩ := h
  obtain ⟨n,hn,rfl⟩ := g
  exact ⟨_,(hm.mul hn).mono (by norm_num),(Matrix.mul_assoc ..).symm⟩

theorem left [Fintype J] {T : Rack L} (h : Pull R X S Y)
    {hs : s.Nonempty} {hg : S.On s} {ht : T.On s} :
    Pull R X (Rack.tagged hs hg ht) (cat Y 0) := by
  refine h.trans ⟨cat 1 0,.of_sub (f:=Sum.inl) (fun _ _ _ => by simp) ?_,?_⟩
  · rintro i (_|_) <;> simp [Matrix.one_apply]
  · ext a (_|_) <;> simp [Matrix.mul_apply,Matrix.one_apply]

theorem right [Fintype J] {T : Rack L} (h : Pull R X S Y)
    {hs : s.Nonempty} {hg : S.On s} {ht : T.On s} :
    Pull R X (Rack.tagged hs ht hg) (cat 0 Y) := by
  refine h.trans ⟨cat 0 1,.of_sub (f:=Sum.inr) (fun _ _ _ => by simp) ?_,?_⟩
  · rintro i (_|_) <;> simp [Matrix.one_apply]
  · ext a (_|_) <;> simp [Matrix.mul_apply,Matrix.one_apply]

theorem le [Finite A] (h : Pull R X S Y) (P : Price Base lam) (p) :
    P (S.tensor Y p) ≤ P (R.tensor X p) := by
  obtain ⟨m,hm,rfl⟩ := h
  rw [Rack.tensor_scene,Rack.tensor_scene]
  simpa using P.right_pass (.leg p A) hm X

end Pull

/-- Cheap cloud branching. -/
def Branch (P : Price Base lam) (s : Finset Base) (δ : ℝ) : Prop :=
  ∀ {A I J : Type} [Finite A] [Fintype I] {R : Rack I} {S : Rack J}
  {X : Matrix A I ℂ} {Y Z : Matrix A J ℂ}, R.On s → S.On s →
  Pull R X S Y → Pull R X S Z → ∀ p,
    P (S.tensor (Y+Z) p) ≤ P (R.tensor X p) + δ

theorem Branch.of_inherits {K : Type} [Field K] {H : TF Base K} {σ : K →+* ℂ}
    (ht : H.Triv) (hr : H.Realizes) (hd : DenseRange σ) {P : Price Base lam}
    (h : P.Inherits H σ) {ρ : ℝ} (hrho : 0 ≤ ρ) (hs : Long.Thin ρ s) :
    Branch P s (2*ρ + lam) := by
  intro A I J _ _ R S X Y Z hR hS f g p
  obtain ⟨m,hm,rfl⟩ := f
  obtain ⟨n,hn,rfl⟩ := g
  have := h.right_sum ht hd (.leg p A) hR hS (m:=fun b => cond b m n)
    (r:=fun _ => 1) (by rintro (_|_); exacts [hn,hm]) X
  rw [Rack.tensor_scene,Rack.tensor_scene,← Matrix.mul_add,
    WithBot.coe_add,← add_assoc]
  norm_num [Fintype.sum_bool,Nat.card_eq_fintype_card] at this
  refine this.trans (add_le_add (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
    (Drum.twoFee le_rfl P.pos))
  apply le_trans (mul_le_of_le_one_right (H.width_nonneg _) (by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]))
  simpa using (width_tf hr).vertical hrho hs

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
