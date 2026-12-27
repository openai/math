module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Comparison.Comparison

/-! Catalyst theorem: use the preordered semiring of tensors
modulo reversible exact restriction; see `Comparison` for the
algebraic spectrum argument. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace DualityImpl

variable [Field K]

def reversible (P K : Type) [Field K] : Setoid (Ten P K) where
  r x y := x ≤ y ∧ y ≤ x
  iseqv := ⟨fun _ => ⟨le_rfl,le_rfl⟩, And.symm,
    fun h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

def Stock (P K : Type) [Field K] := Quotient (reversible P K)

def cl : Ten P K → Stock P K := Quotient.mk _

@[elab_as_elim] theorem Stock.ind {D : Stock P K → Prop} (h : ∀ x, D (cl x)) (s) : D s :=
  Quotient.ind h s

instance : One (Stock P K) := ⟨cl 1⟩
instance : Zero (Stock P K) := ⟨cl 0⟩

@[simp] theorem cl_one : cl 1 = (1 : Stock P K) := rfl
@[simp] theorem cl_zero : cl 0 = (0 : Stock P K) := rfl

theorem cl_eq (x y : Ten P K) : cl x = cl y ↔ x ≤ y ∧ y ≤ x :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

@[simp] theorem cl_eq_zero (x : Ten P K) : cl x = 0 ↔ ¬ x.NZ :=
  (cl_eq x 0).trans ⟨fun h hx => Ten.not_zero_nz (hx.of_le h.1),
    fun hn => ⟨Ten.le_of_not_nz hn 0, Ten.zero_le x⟩⟩

instance : Mul (Stock P K) := ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ k =>
  ⟨Ten.mul_le h.1 k.1, Ten.mul_le h.2 k.2⟩⟩

@[simp] theorem cl_mul (x y : Ten P K) : cl (x*y) = cl x * cl y := rfl

theorem cl_iso {x y : Ten P K} (e : Ten.Iso x y) : cl x = cl y :=
  (cl_eq ..).mpr ⟨e.le,e.ge⟩

theorem cl_stack [Finite L] {s : Finset P} {t t' : L → Ten P K} {x y : Ten P K}
    (hx : Ten.IsStack s t x) (hy : Ten.IsStack s t' y) (h : ∀ l, t l = t' l) :
    cl x = cl y := by
  cases funext h
  exact (cl_eq ..).mpr ⟨hx.le hy,hy.le hx⟩

instance : CommMonoidWithZero (Stock P K) where
  mul_assoc := Stock.ind fun x => Stock.ind fun y => Stock.ind fun z =>
    cl_iso (.mulAssoc x y z)
  one_mul := Stock.ind fun x => cl_iso (.oneMul x)
  mul_one := Stock.ind fun x => cl_iso (.mulOne x)
  mul_comm := Stock.ind fun x => Stock.ind fun y => cl_iso (.mulComm x y)
  zero_mul := Stock.ind fun x => (cl_eq_zero (0*x)).mpr (by simp)
  mul_zero := Stock.ind fun x => (cl_eq_zero (x*0)).mpr (by simp)

variable [Finite P] [np : Nonempty P]

instance : Add (Stock P K) := ⟨Quotient.map₂ (· + ·) fun _ _ h _ _ k =>
  ⟨Ten.add_le h.1 k.1, Ten.add_le h.2 k.2⟩⟩

@[simp] theorem cl_add (x y : Ten P K) : cl (x+y) = cl x + cl y := rfl

theorem addcomm : ∀ a b : Stock P K, a+b = b+a :=
  Stock.ind fun x => Stock.ind fun y => cl_stack (Ten.isStack_add x y)
    ((Ten.isStack_add y x).equiv (Equiv.swap true false)) (by rintro (_|_) <;> rfl)

theorem addzero : ∀ a : Stock P K, a+0 = a :=
  Stock.ind fun x => cl_stack
    ((Ten.isStack_add x 0).reindex (fun _ : Unit => true) (fun _ _ _ => rfl) (by
      rintro (_|_) h
      · exact (Ten.not_zero_nz h).elim
      · exact ⟨(),rfl⟩))
    (.unit (full_nonempty P) x.on_full) (fun _ => rfl)

theorem grid (a b c d : Ten P K) : Ten.IsStack (full P)
    (fun z : Bool × Bool => cond z.1 (cond z.2 a b) (cond z.2 c d))
    ((a+b)+(c+d)) :=
  ((Ten.isStack_add ..).transSigma
    (v := fun i j => cond i (cond j a b) (cond j c d))
    (by rintro (_|_) <;> exact Ten.isStack_add ..)).equiv
      (Equiv.sigmaEquivProd Bool Bool).symm

theorem medial : ∀ a b c d : Stock P K, a+b+(c+d) = a+c+(b+d) :=
  Stock.ind fun a => Stock.ind fun b => Stock.ind fun c => Stock.ind fun d =>
    cl_stack (grid a b c d) ((grid a c b d).equiv (Equiv.prodComm ..))
      (by rintro ⟨_|_,_|_⟩ <;> rfl)

instance : CommSemiring (Stock P K) where
  nsmul := nsmulRec
  add_comm := addcomm
  add_zero := addzero
  zero_add _ := by rw [addcomm,addzero]
  add_assoc a b c := by
    simpa only [addcomm 0 c,addzero] using medial a b 0 c
  left_distrib := Stock.ind fun x => Stock.ind fun y => Stock.ind fun z =>
    cl_stack ((Ten.isStack_add y z).mul_left x.on_full)
      (Ten.isStack_add (x*y) (x*z)) (by rintro (_|_) <;> rfl)
  right_distrib := Stock.ind fun x => Stock.ind fun y => Stock.ind fun z =>
    cl_stack ((Ten.isStack_add x y).mul_right z.on_full)
      (Ten.isStack_add (x*z) (y*z)) (by rintro (_|_) <;> rfl)

theorem cl_diag : cl (Ten.diag K (full P) Bool) = 2 := by
  rw [← one_add_one_eq_two]
  exact cl_stack (Ten.isStack_diag K (full_nonempty P) _)
    (Ten.isStack_add 1 1) (by rintro (_|_) <;> rfl)

theorem ordinary (b : Box P) (u v : b.I → K) :
    b.tensor (u+v) ≤ b.tensor u + b.tensor v := by
  have hs : Ten.IsStack (full P) (fun i : Bool => b.tensor (cond i u v)) (b.tensor u + b.tensor v) := by
    convert Ten.isStack_add (b.tensor u) (b.tensor v) using 1
    funext i; cases i <;> rfl
  obtain ⟨k,_,hk⟩ := hs.collapse b.on_full ⊤
  rw [finsum_eq_sum_of_fintype,Fintype.sum_bool] at hk
  exact ⟨k,hk⟩

theorem upper (x : Ten P K) :
    ∃ (y : Ten P K) (n : ℕ), x ≤ y ∧ cl y = n := by
  let s := full P
  let D := Ten.diag K s Bool
  let m := Nat.card x.I
  refine ⟨D^m,2^m,?_,?_⟩
  · obtain ⟨i⟩ := embedding_of_card_le (show Nat.card x.I ≤ Nat.card (Fin m → Bool) by
      simpa [Nat.card_fun,show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] using Nat.lt_two_pow_self (n := m) |>.le)
    have hs := full_nonempty P
    apply (x.le_diag hs x.on_full).trans
    exact (Ten.isStack_diag K hs x.I).mono_of_injection
      (((Ten.isStack_diag K hs Bool).pow m).ofIso fun _ => .piOne ..)
      i i.injective (fun _ => le_rfl)
  · induction m with
    | zero => simpa using cl_iso (.powZero D)
    | succ n ih =>
      rw [cl_iso (.powSucc D n),cl_mul,ih,cl_diag,pow_succ,Nat.cast_mul,Nat.cast_ofNat]

/-- A monotone character gives a normalized functional. -/
theorem read_character (f : Stock P K →+* ℝ)
    (hf : ∀ x y, x ≤ y → f (cl x) ≤ f (cl y)) :
    ∃ F : TF P K, F.Normalized ∧ ∀ x, ↑(wbExp (F x)) = f (cl x) := by
  have nn (x : Ten P K) : 0 ≤ f (cl x) := by simpa using hf _ _ (Ten.zero_le x)
  let r (x : Ten P K) := wbExp.symm ⟨f (cl x),nn x⟩
  have hr (x) : ↑(wbExp (r x)) = f (cl x) := by simp [r]; rfl
  let F : TF P K := {
    toFun := r
    logVal := LogVal.trivial K
    ne_bot_iff := by
      intro x
      rw [ne_eq, ← wbExp_eq_zero, ← NNReal.coe_eq_zero,hr]
      constructor
      · intro h
        by_contra hn
        exact h (by rw [(cl_eq_zero x).mpr hn, map_zero])
      · intro h
        exact (lt_of_lt_of_le (by simp) (hf _ _ h.one_le)).ne'
    scalar := by
      intro a
      apply wbExp.injective
      apply NNReal.eq
      rw [hr]
      by_cases ha : a = 0
      · subst a
        rw [show (Ten.scalar 0 : Ten P K) = 0 from rfl]
        simp
      · have hcl : cl (Ten.scalar a) = (1 : Stock P K) :=
          (cl_eq _ 1).mpr ⟨by
            simpa only [show a • (1 : Ten P K) = Ten.scalar a by
              exact congrArg Ten.scalar (mul_one a)] using Ten.smul_le a (1 : Ten P K),
            ((Ten.scalar_nz a).mpr ha).one_le⟩
        simp [hcl,LogVal.trivial_of_ne ha]
    mul := by
      intro x y
      apply wbExp.injective
      apply NNReal.eq
      simp [hr]
    act_le := by
      intro b c k _ u
      rw [← wbExp.le_iff_le, ← NNReal.coe_le_coe,hr,hr]
      exact hf _ _ ⟨k,rfl⟩
    add_bound := by
      intro s
      refine ⟨Real.log 2,fun b _ u v => ?_⟩
      rw [← wbExp.le_iff_le, ← NNReal.coe_le_coe,hr,wbExp_add,NNReal.coe_mul,
        wbExp_log (by norm_num),wbExp.monotone.map_max,NNReal.coe_max,hr,hr,mul_two]
      apply (hf _ _ (ordinary b u v)).trans
      rw [cl_add,map_add]
      exact add_le_add (le_max_left ..) (le_max_right ..)
  }
  refine ⟨F,⟨rfl,?_⟩, hr⟩
  rw [TF.width,div_eq_one_iff_eq log_two_pos.ne',
    ← WithBot.coe_eq_coe,F.coe_real (Ten.diag_nz _ _)]
  apply wbExp.injective
  apply NNReal.eq
  rw [wbExp_log (by norm_num)]
  exact (hr _).trans (by rw [cl_diag,map_ofNat])

include np

/-- A strict comparison on the spectrum admits an exact catalyst. -/
theorem strict_catalyst (R : Ten P K → Ten P K → Prop)
    (hres : ∀ {x y}, x ≤ y → R x y)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hadd : ∀ {x y}, R x y → ∀ z, R (x + z) (y + z))
    (hmul : ∀ {x y}, R x y → ∀ z, R (x * z) (y * z))
    (x y : Ten P K) (hy : y.NZ)
    (h : ∀ F : TF P K, F.Normalized → (∀ a b, R a b → F a ≤ F b) → F x < F y) :
    ∃ c, Ten.NZ c ∧ R (x*c) (y*c) := by
  let S : Stock P K → Stock P K → Prop :=
    Quotient.lift₂ R fun _ _ _ _ e g => propext
      ⟨fun p => htrans (hres e.2) (htrans p (hres g.1)),
       fun p => htrans (hres e.1) (htrans p (hres g.2))⟩
  have hS : Comparison.Positive S := {
    refl := Stock.ind fun _ => hres le_rfl
    trans := by
      intro a b c
      induction a using Stock.ind
      induction b using Stock.ind
      induction c using Stock.ind
      exact fun p q => htrans p q
    plus := by
      intro a b
      induction a using Stock.ind
      induction b using Stock.ind
      exact fun p => Stock.ind fun c => hadd p c
    times := by
      intro a b
      induction a using Stock.ind
      induction b using Stock.ind
      exact fun p => Stock.ind fun c => hmul p c
    zero := Stock.ind fun a => hres (Ten.zero_le a)
    lower := by
      intro a
      induction a using Stock.ind
      rw [ne_eq,cl_eq_zero,not_not]
      exact fun p => hres p.one_le
    upper := Stock.ind fun a => by
      obtain ⟨b,n,p,q⟩ := upper a
      exact ⟨n, by rw [← q]; exact hres p⟩
  }
  have strict (f : Stock P K →+* ℝ) (hf : ∀ a b, S a b → f a ≤ f b) :
      f (cl x) < f (cl y) := by
    obtain ⟨F,norm,e⟩ := read_character f (fun _ _ p => hf _ _ (hres p))
    rw [← e,← e,NNReal.coe_lt_coe,wbExp.lt_iff_lt]
    apply h F norm
    intro a b p
    rw [← wbExp.le_iff_le, ← NNReal.coe_le_coe,e,e]
    exact hf _ _ p
  obtain ⟨w,hw⟩ := Comparison.catalyst hS (cl x) (cl y) (by simpa using hy) strict
  induction w using Stock.ind
  rename_i c
  exact ⟨1+c, by simp, hw⟩

end DualityImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
