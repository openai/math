module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Diptych.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Jump
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Floor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Repack

/-!
# Paired bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open ArithmeticGeometry.Langlands

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

structure Duet where
  P : Palette
  o : Pole
  C : Cone
  A : Band
  B : Band
  m : ℕ
  n : ℕ
  q : Nat.Primes
  S : Finset Nat.Primes
  j : Nat.Primes → ℕ
  N : ℕ
  one : P.d = 1
  sep : B.b ≤ A.a
  short : B.b ≤ 2*B.a
  shell : A.b ≤ q.val * B.a
  nm : n ≤ m
  pos : 0 < N
  div : q.val^m ∣ N
  divides : ∀ p ∈ S, p.val^n ∣ N

namespace Duet
variable (D : Duet)

def r (p : Nat.Primes) := (p.val:ℝ)^(D.j p)
def δ (p : Nat.Primes) := ((D.m:ℝ)-D.n)*log p.val / D.r p
def lo p := max D.B.a (D.A.a / D.r p)
def hi p := min D.B.b (D.A.b / D.r p)

def fee p := D.n * D.δ p * max 0 (1/D.lo p - 1/D.hi p)
def tax p := D.δ p / D.B.a
def W := log D.N
def μ := D.m * D.A.toll + D.n * D.B.toll
def ν := D.m * D.A.breadth + D.n * D.B.breadth


lemma ν_nonneg : 0 ≤ D.ν :=
  add_nonneg (mul_nonneg (by positivity) D.A.breadth_pos.le)
    (mul_nonneg (by positivity) D.B.breadth_pos.le)

lemma r_le (p) : 1 ≤ D.r p := one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le)
lemma δ_nonneg (p) : 0 ≤ D.δ p :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast D.nm))
    (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))) (zero_le_one.trans (D.r_le _))
lemma tax_nonneg (p) : 0 ≤ D.tax p := div_nonneg (D.δ_nonneg _) D.B.ha.le

lemma boxlog : D.P.d * log (D.N+D.N) = log 2 + D.W := by
  rw [D.one, Nat.cast_one, one_mul, ← two_mul]
  exact Real.log_mul (by norm_num) (by exact_mod_cast D.pos.ne')

def left : Leaf := ⟨D.P,D.o,D.C,D.m,D.A.a,D.A.b,D.N⟩
def right : Leaf := ⟨D.P,D.o,D.C,D.n,D.B.a,D.B.b,D.N⟩

variable [VerticalSystem] [SaveAPI] [BoxBranchAPI] [DigitLaws]
  {V : Venue} {T : Teller V} {L : Type} [Finite L] [Nonempty L]
  {U : Stack V L} {d : Clock}

/-- The p-jump carries a finite-depth discount to the overlap. -/
lemma touch {x y : L → 𝓞 D.P.F} {s : Raster V L} {w : View V} (g : Clear D.P.F w.p)
    (a : D.left.Writes s x) (b : D.right.Writes s y) :
    ∀ z ∈ inside D.o (D.lo w.p) (D.hi w.p),
      w.Deep s (w.beam D.P D.n) z (D.δ w.p) (x+y) := by
  intro z hz
  refine View.Deep.add ?_ ((b.tag w).deep (inside_weaken (le_max_left ..)
    (min_le_left ..) hz) _)
  have za : z ∈ inside D.o (D.A.a / D.r w.p) (D.A.b / D.r w.p) :=
    inside_weaken (le_max_right ..) (min_le_right ..) hz
  have h := contact_tag (a.tag w) g (-(D.j w.p : ℤ))
    (n := D.n) (t := D.m-D.n) (by dsimp [left]; have := D.nm; omega) (q := z)
  dsimp [left] at h
  rw [zpow_neg,zpow_natCast,← r, Nat.cast_sub D.nm, min_eq_right
    (inv_le_one_of_one_le₀ (D.r_le _)), ← div_eq_inv_mul, ← div_eq_inv_mul] at h
  rw [δ, div_eq_mul_inv, mul_right_comm]
  exact h za

variable {N : ℕ} {x y : L → Fin N → 𝓞 D.P.F}

def rebate (N : ℕ) p (e : ℝ) :=
  (N * D.C.arch) * D.fee p - D.tax p * (N * (D.C.arch * (log 2 + D.W)) - e)

lemma offers (g : ∀ p, Clear D.P.F p)
    (hx : D.left.Written (focus U d) x) (hy : D.right.Written (focus U d) y) (p) (hp : p ∈ D.S) :
    Rebate U ⟨d,D.o⟩ (info (x+y)) p (D.rebate N p (energy U ⟨d,D.o⟩ (info (x+y)))) := by
  refine ⟨D.tax p, D.tax_nonneg p, N * (D.tax p * (D.C.arch * (log 2 + D.W)) -
    D.C.arch * D.fee p), (by unfold rebate; exact le_of_eq (by ring)), fun i => .join (fun l => ?_)⟩

  have a := hx.lane l
  have b := hy.lane l
  let xt := col x l
  let yt := col y l
  rw [show col (x+y) l = xt+yt from rfl]
  let w := View.mk p i
  have typed : w.Typed (focus U d) D.o D.C (info (xt+yt)) :=
    ((a.typed w).sup (b.typed w)).mono (info_add_le ..)
  have box : D.P.Box (xt+yt) (D.N+D.N) := a.box.add b.box
  have dn := Nat.add_pos_left D.pos D.N
  have lo : D.B.a ≤ D.lo p := le_max_left ..
  by_cases h : D.lo p < D.hi p
  · let I : Band := ⟨_,_,D.B.ha.trans_le lo,h⟩
    have shell : I.b ≤ p.val * I.a :=
      (min_le_left ..).trans (D.short.trans
        (mul_le_mul (by exact_mod_cast p.prop.two_le) lo D.B.ha.le (by positivity)))
    have δ : D.δ p ≤ D.tax p * I.a :=
      le_trans (div_mul_cancel₀ _ D.B.ha.ne').symm.le
        (mul_le_mul_of_nonneg_left lo (D.tax_nonneg p))
    have dvd := dvd_add (D.divides p hp) (D.divides p hp)
    have k := View.save_plateau (P := D.P) (m := D.n) typed box dn dvd I shell (D.tax_nonneg _) (D.δ_nonneg _) δ
      (D.touch (w := w) (x := xt) (y := yt) (g _) a b)
    rw [Nat.cast_add,D.boxlog] at k
    convert! k using 1
    rw [fee,max_eq_right (show 0 ≤ 1/D.lo p - 1/D.hi p from I.breadth_pos.le)]
    unfold Band.breadth; dsimp [I]; ring

  · have hi : 0 < D.hi p :=
      lt_min D.B.hb (div_pos D.A.hb (zero_lt_one.trans_le (D.r_le _)))
    rw [fee,max_eq_left (sub_nonpos.mpr (one_div_le_one_div_of_le hi (not_lt.mp h))),
      mul_zero,mul_zero,sub_zero]
    have k := typed.box (m := 0) (D.tax_nonneg p) one_pos le_rfl (by simpa using w.p_gt.le)
      dn (by simp) box ⟨typed.home,fun _ h => (lt_asymm h.2.1 h.2.2).elim⟩
    simpa [D.boxlog,mul_assoc] using k

lemma residual (land : D.P.F ∈ V.fields) (rain : Rain D.P.F)
    (a : D.left.Written (focus U d) x) (b : D.right.Written (focus U d) x)
    {z c} (p : Till T U ⟨d,D.o⟩ z c) (le : info x ≤ z) :
    let e := energy U ⟨d,D.o⟩ (info x)
    e ≤ N * (D.C.arch * (D.W - D.μ)) ∧ D.ν * e ≤ c := by
  obtain ⟨R,s,k,v⟩ := p.sub le
  have typed := k.typed le_rfl a.typed
  have ta (l) := k.tag (col_le _ l) (fun w => a.tag w l)
  have tb (l) := k.tag (col_le _ l) (fun w => b.tag w l)
  constructor
  · obtain ⟨i,r⟩ := v.budget.choose_spec.warm D.q
    let w := (DView.mk D.q i).view
    have save := View.Covers.join (y := x) fun l => View.save_two (w := w) D.A D.B D.nm D.sep D.shell
      ((typed w).mono (col_le _ l)) (a.box l) D.pos D.div (ta l w) (tb l w)
    change w.Covers _ _ (N * (D.C.arch * (D.P.d * log D.N - D.μ))) at save
    rw [D.one,Nat.cast_one,one_mul] at save
    have h := Ready.bill (R := 0) (a := ⟨⟨s,D.o⟩,info x,energy U ⟨d,D.o⟩ (info x)⟩)
      v.ready r save
    rw [one_mul] at h
    exact h
  · let f : FieldList Bool := ⟨fun i => if i then D.A else D.B,
      fun i => if i then D.m else D.n, by
        rintro (_|_) (_|_) h
        · exact (h rfl).elim
        · exact Or.inl D.sep
        · exact Or.inr D.sep
        · exact (h rfl).elim⟩

    have eq : f.rate D.P.F = D.ν := by
      have he := D.one
      unfold Grid.d at he
      simp [ν,f,FieldList.rate,he]
    have h := f.harvest D.P D.o x T land rain verticalContact (by
      rintro (_|_)
      · exact tb
      · exact ta) v.till
    rw [v.singleton_energy,eq] at h
    exact h

lemma bound (land : D.P.F ∈ V.fields) (rain : Rain D.P.F) (g : ∀ p, Clear D.P.F p)
    (a : D.left.Written (focus U d) x) (b : D.right.Written (focus U d) y)
    {c} (p : Till T U ⟨d,D.o⟩ (info x ⊔ info y) c) :
    (N * D.C.arch) * ∑ q ∈ D.S, D.fee q ≤
      c - D.ν * (N * (D.C.arch * (D.W - D.μ))) +
        (D.ν + ∑ q ∈ D.S, D.tax q) * (N * (D.C.arch * (log 2 + 2 * D.W - D.μ)) -
          energy U ⟨d,D.o⟩ (info x ⊔ info y)) := by
  obtain ⟨R,t,v⟩ := collect_rebate p (info_add_le x y) D.S _ (D.offers g a b)
  have ceiling : energy U ⟨d,D.o⟩ (info (x+y)) ≤ N * (D.C.arch * (log 2 + D.W)) := by
    rw [← D.boxlog, ← Nat.cast_add]
    exact p.box (info_add_le x y) (fun l => (a.box l).add (b.box l)) (Nat.add_pos_left D.pos _)
      (fun w => ((a.typed w).sup (b.typed w)).mono (info_add_le ..))
  have both : D.right.Written (focus R d) x := by
    refine ⟨a.box,(a.more t.focus).typed,fun w l => ?_⟩
    have tag := View.Face.tag (P := D.P) (a := D.B.a) (b := D.B.b) (m := D.n) ((t.spent w).mono (col_le _ l))
    rw [show col (x+y) l = col x l + col y l from rfl] at tag
    change w.Tag (focus R d) D.P D.o D.B.a D.B.b D.n (col x l)
    rw [← add_sub_cancel_right (col x l) (col y l)]
    exact tag.sub ((b.more t.focus).tag w l)

  obtain ⟨h,j⟩ := D.residual land rain (a.more t.focus) both v le_sup_left
  simp only [rebate,Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at j
  have nn : 0 ≤ ∑ q ∈ D.S, D.tax q := Finset.sum_nonneg (fun _ _ => D.tax_nonneg _)
  rw [← v.completes t le_sup_left (sup_le le_sup_right
    (by simpa using info_sub_le (x+y) x))]
  linear_combination j + mul_le_mul_of_nonneg_left ceiling D.ν_nonneg +
    mul_le_mul_of_nonneg_left h nn

theorem pair (land : D.P.F ∈ V.fields) (rain : Rain D.P.F) (g : ∀ p, Clear D.P.F p)
    {X Y} (a : D.left.Has T X) (b : D.right.Has T Y) :
    ∑ q ∈ D.S, D.fee q ≤ X.height + Y.height - D.ν * D.W + D.ν * D.μ +
        (D.ν + ∑ q ∈ D.S, D.tax q) *
          (log 2 + 2 * D.W - D.μ - X.entropy - Y.entropy) := by
  apply le_of_mul_le_mul_left _ D.C.arch_pos
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨N,pos,_,_,_,_,_,_,_,u,v,p,e⟩ := a.pair b rfl he
  have k := D.bound land rain g u v p
  erw [e] at k
  dsimp only [left,right] at k
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  linear_combination k

end Duet

open Diptych

theorem Teller.lyre [VerticalSystem] [SaveAPI] [BoxBranchAPI] [DigitLaws]
    {V : Venue} (T : Teller V) (P : Palette) (o : Pole) (one : P.d = 1)
    (land : P.F ∈ V.fields) (rain : Rain P.F) (g : ∀ p, Clear P.F p) :
    Lyre (T.pack P o) := by
  intro a b c d m n N X Y q S j hc hd sep hab hs hw _ nm hp hq hS hx hy
  have h12 : (1:ℝ) < 2 := by norm_num
  let D : Duet := ⟨P,o,⟨1,2,h12⟩,⟨a,b,(hc.trans hd).trans_le sep,hab⟩,
    ⟨c,d,hc,hd⟩,m,n,q,S,j,N,one,sep,hs,hw,nm,hp,hq,hS⟩
  exact D.pair land rain g (hx h12) (hy h12)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
