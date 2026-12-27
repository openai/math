module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Probe


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical


open Long
open scoped _root_.Matrix Kronecker
namespace Tele

variable {A B C K : Type} {lam : ℝ} {p q : Base}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

section layouts
variable (C) (R : Rack A)

def spots := R.tags (.leg 0 C)
def inlet := R.sum (.leg 0 C)

/-- Cloud letters output: no content in sector one; C plus resource label
in sector two; sectors fully tagged. -/
def outlet : Rack (Unit ⊕ (C × A)) :=
  Rack.tagged (R.tags_ne (.leg 0 C))
    (Rack.leg_on Unit (R.zero_mem_tags _))
    ((R.right_on _).prod (R.left_on _))

def side : Rack (Unit ⊕ C) :=
  Rack.tagged (R.tags_ne (.leg 0 C))
    (Rack.leg_on Unit (R.zero_mem_tags _))
    (R.right_on _)

def out (q : Base) : Rack (A × (Unit ⊕ (C × A))) :=
  (Rack.leg q A).prod (outlet C R)

end layouts

/-- The teleport map. -/
def shuttle [Zero K] [One K] (z : K) :
    Matrix (A ⊕ C) (A × (Unit ⊕ (C × A))) K :=
  Matrix.of fun s (a,o) => Sum.elim
    (fun i => Sum.elim (fun _ => if a=i then 1 else 0) (fun _ => 0) o)
    (fun c => Sum.elim (fun _ => 0) (fun j => if (c,a)=j then z else 0) o)
    s

def signal [One K] (z : K) : Unit ⊕ C → K :=
  Sum.elim (fun _ => 1) (fun _ => z)

variable [Field K]

omit [Fintype A] [Fintype C] in
theorem map_shuttle (σ : K →+* ℂ) (z : K) :
    (shuttle (A:=A) (C:=C) z).map σ = shuttle (σ z) := by
  ext (i|c) ⟨a,_|j⟩ <;> simp [shuttle,apply_ite σ]

theorem opNorm_shuttle {z : ℂ} (hz : Nat.card A * ‖z‖ ^ 2 ≤ 1) :
    (shuttle (A:=A) (C:=C) z).opNorm ≤ 1 := by
  apply Matrix.opNorm_le_of_unique_row
  · rintro (i|c) (i'|c') ⟨a,_|⟨b,j⟩⟩ <;> simp [shuttle] <;> grind
  · rintro (i|c)
    · simp [Fintype.sum_prod_type,Fintype.sum_sum_type,shuttle, apply_ite norm, ite_pow]
    · rw [Fintype.sum_prod_type]
      simpa only [shuttle,Matrix.of_apply,Fintype.sum_sum_type,Sum.elim_inr,Sum.elim_inl,
        norm_zero,OfNat.ofNat_ne_zero,not_false_eq_true,ne_eq,zero_pow,
        Finset.sum_const_zero,zero_add,apply_ite norm,ite_pow,Finset.sum_ite_eq,
        Finset.mem_univ,_root_.ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Nat.card_eq_fintype_card] using hz

def merge (x : (A × A) × (Unit ⊕ C)) : (A ⊕ C) × (A × (Unit ⊕ C × A)) :=
  Sum.elim
    (fun _ => (.inl x.1.2,x.1.1,.inl ()))
    (fun c => (.inr c,x.1.1,.inr (c,x.1.2))) x.2

theorem shuttle_factor (R : Rack A) (q) (z : K) :
    (((Rack.leg q A).prod R).prod (side C R)).Recode
      ((inlet C R).prod (out C R q))
      merge
      (fun x => (1 : Matrix A A K) x.1.1 x.1.2 * signal z x.2)
      (fun x => shuttle z x.1 x.2) where
  sub := by
    rintro p ⟨⟨a,i⟩,_|c⟩ ⟨⟨b,j⟩,_|d⟩ <;>
      simp [merge,inlet,out,outlet,side] <;>
      have : p ∉ R.tags (.leg 0 C) → R.same p i j := fun hp => (R.left_on _).same hp i j
    all_goals tauto
  entry := by
    rintro ⟨⟨a,i⟩,_|c⟩ <;>
      simp [merge,shuttle,Matrix.one_apply,signal]
  cover := by
    rintro ⟨i|c,a,_|⟨d,j⟩⟩ h <;> simp [shuttle] at h
    · exact ⟨((a,i),.inl ()),rfl⟩
    · obtain ⟨rfl,rfl,-⟩ := h
      exact ⟨((a,a),.inr c),rfl⟩

variable {P : Price Base lam} {H : TF Base K} {σ : K →+* ℂ}

theorem leg_nonpos {D : Type} [Finite D] (ht : H.Triv) (x : D → K) :
    H ((Rack.leg 0 D).plot x) ≤ 0 := by
  simpa using H.entry_bound ((Rack.leg 0 D).plot x)
    (Rack.leg_on D (Finset.mem_singleton_self 0))
    (x := 0) (fun i => by rw [ht]; exact LogVal.trivial_le _)

omit [Fintype A] [DecidableEq A] [DecidableEq C] in
theorem side_bound (ht : H.Triv) (R : Rack A) (z : K) :
    H ((side C R).plot (signal z)) ≤ ↑(H.width (spots C R)) := by
  unfold side signal
  rw [H.stack ((Rack.taggedFull ..).isStack _ _)]
  apply (lse_le (x:=0) (H.width_nonneg _) ?_).trans
  · rw [zero_add,WithBot.coe_le_coe]
    apply mul_le_of_le_one_right (H.width_nonneg _)
    norm_num [Nat.card_eq_fintype_card]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · rintro (_|_) <;> exact leg_nonpos ht _

theorem shuttle_bound (ht : H.Triv) (R : Rack A) (q) (z : K) :
    H ((inlet C R).scene (out C R q) (shuttle z)) ≤
      H (R.tensor (1 : Matrix A A K) q) + H.width (spots C R) := by
  rw [Rack.scene,H.recode _ (shuttle_factor ..),Rack.tensor_eq_plot]
  apply le_trans _ (add_le_add le_rfl (side_bound ht R z))
  rw [← H.mul,← Rack.plot_prod]

def start (X : Matrix B A ℂ) : Matrix (B ⊕ C) (A ⊕ C) ℂ :=
  Matrix.fromBlocks X 0 0 1

omit [DecidableEq B] in
theorem top_bound (hp : P.Fits H σ) (ht : H.Triv)
    {z : K} (hz : Nat.card A * ‖σ z‖ ^ 2 ≤ 1)
    (R : Rack A) (p q) (X : Matrix B A ℂ) :
    P ((out C R q).tensor (start X * shuttle (σ z)) p) ≤
      P ((inlet C R).tensor (start X) p) +
        (H (R.tensor (1 : Matrix A A K) q) + H.width (spots C R)) := by
  have h := hp.inherits.right_sparse ht (.leg p _) (inlet C R)
    (out C R q) (shuttle z) (start X)
  rw [map_shuttle] at h
  rw [Rack.tensor_scene,Rack.tensor_scene]
  apply h.trans ((add_le_of_nonpos_right ?_).trans (add_le_add le_rfl (shuttle_bound ht R q z)))
  exact fee_nonpos P.pos.le (opNorm_shuttle hz)

/-! Rotate the left hub. -/

/-- Orthogonal complementary rows (second family conjugated!). -/
structure Linked (X : Matrix B A ℂ) (Y : Matrix C A ℂ) : Prop where
  xx : X * Xᴴ = 1
  yy : Y * Yᴴ = 1
  xy : X * Yᵀ = 0
  size : Nat.card B + Nat.card C = Nat.card A

variable {X : Matrix B A ℂ} {Y : Matrix C A ℂ}

def rotor (X : Matrix B A ℂ) (Y : Matrix C A ℂ) :
    Matrix (B ⊕ C) A ℂ :=
  Matrix.of fun j a => Sum.elim (fun b => star (X b a)) (fun c => Y c a) j

section
omit [Fintype B] [Fintype C] [DecidableEq A]

theorem Linked.symm (h : Linked X Y) : Linked Y X :=
  ⟨h.yy,h.xx,by simpa using congrArg Matrix.transpose h.xy,
    by rw [add_comm,h.size]⟩

theorem Linked.full (h : Linked X Y) : Full X :=
  Full.iff.mpr ⟨_,h.xx⟩

theorem Linked.iso (h : Linked X Y) : rotor X Y * (rotor X Y)ᴴ = 1 := by
  ext (i|i) (j|j)
  · simpa [Matrix.mul_apply,rotor,Matrix.one_apply] using
      congrArg star (congrFun (congrFun h.xx i) j)
  · simpa [Matrix.mul_apply,rotor,Matrix.one_apply] using
      congrArg star (congrFun (congrFun h.xy i) j)
  · simpa [Matrix.mul_apply,rotor,Matrix.one_apply] using congrFun (congrFun h.symm.xy i) j
  · simpa [Matrix.mul_apply,rotor,Matrix.one_apply] using congrFun (congrFun h.yy i) j

theorem Linked.inl (h : Linked X Y) (j) (b) :
    ∑ a, rotor X Y j a * X b a = if j = .inl b then 1 else 0 := by
  cases j with
  | inl i =>
    simpa [rotor, mul_comm, eq_comm (a:=i), Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun h.xx b) i
  | inr i =>
    simpa [rotor, Matrix.mul_apply] using congrFun (congrFun h.symm.xy i) b

end

def seat (B C : Type) [Finite B] [Fintype C] (R : Rack A) (p : Base) :=
  (Rack.leg p (B ⊕ C)).prod (outlet C R)

def turn (X : Matrix B A ℂ) (z : ℂ) :
    Matrix A ((B ⊕ C) × (Unit ⊕ C × A)) ℂ :=
  Matrix.of fun a j => (start (C:=C) X * shuttle (A:=A) (C:=C) z) j.1 (a,j.2)

def spun (X : Matrix B A ℂ) (Y : Matrix C A ℂ) (z : ℂ) :=
  rotor X Y * turn (C:=C) X z

theorem spun_bound (P : Price Base lam) (h : Linked X Y)
    (R : Rack A) (p q) (z : ℂ) :
    P ((seat B C R p).tensor (spun X Y z) q) ≤
    P ((out C R q).tensor (start X * shuttle z) p) := by
  apply (P.matrix_tensor ..).trans
  apply (add_le_of_nonpos_right (fee_nonpos P.pos.le
    (Matrix.opNorm_le_one_of_coiso h.iso))).trans_eq
  rw [Rack.tensor_eq_plot,Rack.tensor_eq_plot]
  refine P.recode (fun x => (x.2.1,x.1,x.2.2)) ?_
  exact ⟨fun _ _ _ => and_left_comm,fun _ => rfl,fun x _ => ⟨(x.2.1,x.1,x.2.2),rfl⟩⟩

def glyph (Z : Matrix (B ⊕ C) A ℂ) (z : ℂ) :
    Matrix (B ⊕ C) ((B ⊕ C) × (Unit ⊕ C × A)) ℂ :=
  Matrix.of fun j (k,o) => Sum.elim
    (fun b => Sum.elim (fun _ => if j = .inl b then 1 else 0) (fun _ => 0) o)
    (fun c => Sum.elim (fun _ => 0) (fun w => if c=w.1 then z * Z j w.2 else 0) o)
    k

omit [Fintype B] in
theorem spun_eq (h : Linked X Y) (z) :
    spun X Y z = glyph (rotor X Y) z := by
  ext j ⟨b|c,_|⟨d,i⟩⟩ <;>
    simp [spun,turn,start,shuttle,glyph,Matrix.mul_apply,Matrix.one_apply,
      Fintype.sum_sum_type,h.inl]
  simp [ite_and,mul_comm]

def window (Y : Matrix C A ℂ) (z : ℂ) :
    Matrix (B ⊕ C) ((B ⊕ C) × (Unit ⊕ C × A)) ℂ :=
  glyph (rotor 0 Y) z

theorem window_bound (P : Price Base lam) (h : Linked X Y)
    (R : Rack A) (p q) (z : ℂ) :
    P ((seat B C R p).tensor (window Y z) q) ≤
    P ((seat B C R p).tensor (spun X Y z) q) := by
  let T := (Rack.leg q (B ⊕ C)).prod (seat B C R p)
  let f : B ⊕ C → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hf : T.Reads (fun x => f x.1) :=
    .of_local q fun _ _ e => congrArg f (e.1 rfl)
  have hg : T.Reads (fun x => -f x.2.1) :=
    .of_local p fun _ _ e => congrArg (fun j => -f j) (e.2.1 rfl)
  rw [spun_eq h,Rack.tensor_eq_plot,Rack.tensor_eq_plot]
  apply P.face_plot (hf.add hg)
  · rintro ⟨i|i,j|j,_|_⟩ <;> norm_num [f,glyph]
  · rintro ⟨i|i,j|j,_|_⟩ <;> norm_num [window,f,glyph,rotor]

omit [Fintype A] [DecidableEq A] in
theorem window_eq (P : Price Base lam) (R : Rack A) (p q) (Y : Matrix C A ℂ) (z) :
    P ((seat B C R p).tensor (window Y z) q) =
    lseTwo (P.width (insert q (insert p (spots C R))))
      (P ((Rack.leg p B).tensor (1 : Matrix B B ℂ) q))
      (fee lam ‖z‖ + (P (R.tensor Y q) +
        P ((Rack.leg 0 C).tensor (1 : Matrix C C ℂ) p))) := by
  let s := insert q (insert p (spots C R))
  have hs : spots C R ⊆ s :=
    (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have hp : p ∈ s := by simp [s]
  have hq : q ∈ s := by simp [s]
  simp only [Rack.tensor_eq_plot]
  rw [← P.mul,← P.apply_smul,← Rack.plot_prod,← Rack.plot_smul]
  apply P.pair_plot
    (fun x => (.inl x.1,.inl x.2,.inl ()))
    (fun x => (.inr x.1.1,.inr x.2.1,.inr (x.2.2,x.1.2)))
  exact {
    ne := ⟨q,hq⟩
    onL := (Rack.leg_on _ hq).prod (Rack.leg_on _ hp)
    onR := ((Rack.leg_on _ hq).prod ((R.left_on _).mono hs)).prod
      ((Rack.leg_on _ hp).prod ((R.right_on _).mono hs))
    subL := by intro t x y; simp [seat,outlet]
    subR := by intro t x y; simp [seat,outlet]; tauto
    tags := by intro t x y; simp [seat,outlet,spots,eq_comm (a:=t)]
    left := by intro x; simp [window,glyph,Matrix.one_apply]
    right := by intro x; simp [window,glyph,rotor,Matrix.one_apply]
    cover := by
      rintro ⟨i|i,j|j,_|⟨k,a⟩⟩ h <;> simp [window,glyph,rotor] at h
      · exact .inl ⟨(i,j),rfl⟩
      · exact .inr ⟨((i,a),j,k),rfl⟩
  }

end Tele
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
