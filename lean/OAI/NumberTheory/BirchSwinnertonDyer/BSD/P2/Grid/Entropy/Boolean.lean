module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Algebra.Unitization


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy

variable {R S : Type} [NonUnitalCommRing R] [NonUnitalCommRing S]

/-- Power in positive degree. -/
def power (x : R) : ℕ → R
  | 0 => 0
  | 1 => x
  | n+2 => x * power x (n+1)

variable {a b x y : R} {d n : ℕ}

@[simp] lemma power_one (x : R) : power x 1 = x := by rw [power]

lemma power_succ (x : R) (h : 1 ≤ n) : power x (n+1) = x * power x n := by
  cases n
  · omega
  · rw [power]

lemma power_add (x : R) (h : 1 ≤ d) (k : 1 ≤ n) :
    power x (d+n) = power x d * power x n := by
  induction d, h using Nat.le_induction with
  | base => rw [Nat.add_comm,power_succ _ k,power_one]
  | succ d hd ih =>
    rw [show d+1+n=d+n+1 by omega,power_succ _ (by omega),ih,power_succ _ hd,mul_assoc]

lemma map_power (φ : R →ₙ+* S) (x : R) (n : ℕ) :
    φ (power x n) = power (φ x) n := by
  cases n with
  | zero => simp [power]
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih => rw [power,map_mul,ih,power_succ _ (Nat.succ_pos n)]

lemma mul_drop (sq : ∀ z : R, z*z = 0 → z = 0)
    (h : x*(x*y) = 0) : x*y = 0 :=
  sq _ (by rw [show x*y*(x*y)=y*(x*(x*y)) by ac_rfl,h,mul_zero])

lemma power_mul_eq_zero (sq : ∀ z : R, z*z = 0 → z = 0)
    (n1 : 1 ≤ n) (h : power x n * y = 0) : x*y = 0 := by
  induction n, n1 using Nat.le_induction generalizing y with
  | base => simpa using h
  | succ n hn ih =>
    rw [power_succ _ hn,mul_comm x,mul_assoc] at h
    exact mul_drop sq (ih h)

lemma power_eq_zero (sq : ∀ z : R, z*z = 0 → z = 0)
    (n1 : 1 ≤ n) (h : power x n = 0) : x = 0 :=
  sq _ (power_mul_eq_zero sq n1 (by rw [h,zero_mul]))

/-- Admissible computations. -/
structure Gate (m : R) where
  ok : ℕ → R → Prop
  unit : ok 1 m
  add ⦃d : ℕ⦄ ⦃x y : R⦄ : ok d x → ok d y → ok d (x+y)
  sub ⦃d : ℕ⦄ ⦃x y : R⦄ : ok d x → ok d y → ok d (x-y)
  mul ⦃d n : ℕ⦄ ⦃x y : R⦄ : ok d x → ok n y → ok (d+n) (x*y)

lemma Gate.powers {m : R} (G : Gate m) (h : 1 ≤ n) : G.ok n (power m n) := by
  induction n, h using Nat.le_induction with
  | base => simpa using G.unit
  | succ n hn ih => rw [power_succ _ hn,mul_comm]; exact G.mul ih G.unit

structure Cube (I R : Type) [NonUnitalCommRing R] where
  m : R
  x : I → R
  bit (i) : x i * x i = m * x i

namespace Cube

variable {I : Type}

abbrev Fn (I : Type) := (I → Bool) → Bool

variable (c : Cube I R)

open Finset
open scoped Classical

def lit (α : Finset I) (i : I) := decide (i ∈ α)

def val (f : Fn I) (α : Finset I) : ℤ := if f (lit α) then 1 else 0

section

variable {T : Type} [CommRing T]

def term (m : T) (x : I → T) (d : ℕ) (u : Finset I) :=
  m ^ (d-u.card) * ∏ i ∈ u, x i

def truth (u α : Finset I) : ℤ := if u ⊆ α then 1 else 0

/-- Integral combination of degree d squarefree monomials,
paired evaluation on the Boolean cube and in T. -/
inductive Form (m : T) (x : I → T) (d : ℕ) : (Finset I → ℤ) → T → Prop
| mono (u : Finset I) (h : u.card ≤ d) :
    Form m x d (truth u) (term m x d u)
| sub {f g z w} : Form m x d f z → Form m x d g w →
    Form m x d (f - g) (z - w)

variable {m : T} {x : I → T} {f g : Finset I → ℤ} {z w : T}

lemma Form.add (a : Form m x d f z) (b : Form m x d g w) :
    Form m x d (f + g) (z + w) := by
  simpa using a.sub ((a.sub a).sub b)

lemma prod_bit (sq : ∀ i, x i * x i = m * x i) {u v : Finset I} (h : v ⊆ u) :
    (∏ i ∈ u, x i) * ∏ i ∈ v, x i = m ^ v.card * ∏ i ∈ u, x i := by
  rw [← prod_sdiff h,mul_assoc,← prod_mul_distrib]
  simp_rw [sq,prod_mul_distrib,prod_const]
  ac_rfl

lemma Form.mul (sq : ∀ i, x i * x i = m * x i)
    (a : Form m x d f z) (b : Form m x n g w) :
    Form m x (d+n) (f*g) (z*w) := by
  induction a with
  | sub _ _ ih jh => rw [sub_mul,sub_mul]; exact ih.sub jh
  | mono u hu =>
    induction b with
    | sub _ _ ih jh => rw [mul_sub,mul_sub]; exact ih.sub jh
    | mono v hv =>
      have eq := card_union_add_card_inter u v
      have val : truth u * truth v = truth (u ∪ v) := by
        funext α
        by_cases h : v ⊆ α <;> simp [truth,union_subset_iff,h]
      have val' : term m x d u * term m x n v = term m x (d+n) (u ∪ v) := by
        unfold term
        rw [mul_mul_mul_comm,← prod_union_inter,
          prod_bit sq (inter_subset_left.trans subset_union_left),← mul_assoc,← pow_add,← pow_add]
        exact congrArg (fun k ↦ m^k * _) (by omega)
      rw [val, val']
      exact Form.mono _ (by omega)

variable [Fintype I]

lemma Form.coeff (a : Form m x d f z) :
    ∃ h : Finset I → ℤ, (∀ s, f s = ∑ u ∈ s.powerset, h u) ∧
      z = ∑ u, h u • term m x d u := by
  induction a with
  | mono u =>
    refine ⟨fun v ↦ if v = u then 1 else 0,fun s ↦ ?_,?_⟩
    · simp [truth]
    · simp
  | sub _ _ ih jh =>
    obtain ⟨h,v,rfl⟩ := ih
    obtain ⟨k,w,rfl⟩ := jh
    exact ⟨h-k,by simp [v,w,sum_sub_distrib],by simp [sub_smul,sum_sub_distrib]⟩

lemma Form.unique (a : Form m x d f z) (b : Form m x d f w) : z = w := by
  obtain ⟨h,p,e⟩ := (a.sub b).coeff
  have zero (s) : h s = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have t := p s
      rw [sum_eq_single s] at t
      · exact t.symm.trans (by simp)
      · exact fun t ht ne ↦ ih t (lt_of_le_of_ne (mem_powerset.mp ht) ne)
      · simp
  exact sub_eq_zero.mp (e.trans (by simp [zero]))

end

/-- A homogeneous evaluation, in unital rings to streamline monomials.
Take a unitization to recover identities in R. -/
def Acts (d : ℕ) (f : Fn I) (z : R) : Prop :=
  ∀ ⦃T : Type⦄ [CommRing T] (φ : R →ₙ+* T),
    Form (φ c.m) (φ ∘ c.x) d (val f) (φ z)

lemma input (i) : c.Acts 1 (fun α ↦ α i) (c.x i) := by
  intro T _ φ
  rw [show val (fun α ↦ α i) = truth {i} by funext; simp [val,lit,truth]]
  simpa [term] using
    (Form.mono (m := φ c.m) (x := φ ∘ c.x) (d := 1) {i} (by simp))

lemma unit (h : 1 ≤ d) : c.Acts d (fun _ ↦ true) (power c.m d) := by
  intro T _ φ
  have e : φ (power c.m d) = φ c.m ^ d := by
    induction d,h using Nat.le_induction with
    | base => simp
    | succ _ h ih => rw [power_succ _ h,map_mul,ih,pow_succ']
  rw [show val (fun _ : I → Bool ↦ true) = truth ∅ by funext; simp [val,truth],e]
  simpa [term] using
    (Form.mono (m := φ c.m) (x := φ ∘ c.x) (d := d) ∅ (by simp))

variable {c} {f g h : Fn I} {z w : R}

lemma Acts.not (hz : c.Acts d f z) (hd : 1 ≤ d) :
    c.Acts d (fun α ↦ !(f α)) (power c.m d - z) := by
  intro T _ φ
  rw [map_sub, show val (fun α ↦ !(f α)) = val (fun _ ↦ true) - val f by
    funext u; cases k : f (lit u) <;> simp [val,k]]
  exact (c.unit hd φ).sub (hz φ)

lemma Acts.mul (hz : c.Acts d f z) (hw : c.Acts n g w) :
    c.Acts (d+n) (fun α ↦ f α && g α) (z*w) := by
  intro T _ φ
  rw [map_mul, show val (fun α ↦ f α && g α) = val f * val g by
    funext u; cases k : f (lit u) <;> simp [val,k]]
  exact Form.mul (fun i ↦ by simp only [Function.comp_apply, ← map_mul,c.bit])
    (hz φ) (hw φ)

lemma Acts.pad (h : c.Acts d f z) (hn : 1 ≤ n) :
    c.Acts (n+d) f (power c.m n * z) := by simpa using (c.unit hn).mul h

lemma Acts.branch {y : R} (hy : c.Acts d f y) (hz : c.Acts n g z) (hw : c.Acts n h w)
    (hd : 1 ≤ d) :
    c.Acts (d+n) (fun α ↦ if f α then g α else h α)
      (y*z + (power c.m d - y)*w) := by
  intro T _ φ
  rw [map_add]
  convert (hy.mul hz φ).add ((hy.not hd).mul hw φ) using 1
  funext u; cases k : f (lit u) <;> simp [val,k]

variable (c)

def Can (G : Gate c.m) (d : ℕ) (f : Fn I) :=
  1 ≤ d ∧ ∃ z, c.Acts d f z ∧ G.ok d z

variable {c} {G : Gate c.m}

lemma Can.resize (h : c.Can G d f) (l : d ≤ n) : c.Can G n f := by
  obtain rfl|l := Nat.eq_or_lt_of_le l
  · exact h
  rcases h with ⟨hd,z,hz,ok⟩
  have hn : 1 ≤ n-d := by omega
  have t : (n-d)+d=n := by omega
  rw [← t]
  exact ⟨by omega,_,hz.pad hn,G.mul (G.powers hn) ok⟩

lemma Can.branch (hy : c.Can G d f) (hz : c.Can G n g) (hw : c.Can G n h) :
    c.Can G (d+n) (fun α ↦ if f α then g α else h α) := by
  rcases hy with ⟨hd,y,hy,oy⟩
  rcases hz with ⟨hn,z,hz,oz⟩
  rcases hw with ⟨_,w,hw,ow⟩
  exact ⟨by omega,_,hy.branch hz hw hd,
    G.add (G.mul oy oz) (G.mul (G.sub (G.powers hd) oy) ow)⟩

lemma Can.const (q : Bool) : c.Can G 1 (fun _ ↦ q) := by
  have h := G.powers (le_refl 1)
  cases q
  · exact ⟨le_rfl,_,(c.unit (le_refl 1)).not le_rfl,G.sub h h⟩
  · exact ⟨le_rfl,_,c.unit (le_refl 1),h⟩

def Separates (c : Cube I R) (G : Gate c.m) (d : ℕ) (f : Fn I) :=
  ∀ α β, f α ≠ f β → ∃ g, c.Can G (d+1) g ∧ g α ≠ g β

lemma table_aux (hs : c.Separates G d f)
    (s : Finset (I → Bool)) (n : ℕ) (l : s.card ≤ n) :
    ∃ g : Fn I, c.Can G ((d+1)*n+1) g ∧ ∀ α ∈ s, g α = f α := by
  induction n generalizing s with
  | zero =>
    have e : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨_, (Can.const false).resize (by omega), by simp [e]⟩
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with e | ⟨α,a⟩
    · exact ⟨_, (Can.const false).resize (by omega), by simp [e]⟩
    by_cases h : ∀ β ∈ s, f α = f β
    · exact ⟨_, (Can.const _).resize (by omega), h⟩
    push Not at h
    obtain ⟨β,b,h⟩ := h
    obtain ⟨g,hg,h⟩ := hs α β h
    have lt (q : Bool) : (s.filter (fun γ ↦ g γ = q)).card ≤ n := by
      have k : s.filter (fun γ ↦ g γ = q) ⊂ s :=
        ⟨Finset.filter_subset ..,fun e ↦
          h ((Finset.mem_filter.mp (e a)).2.trans (Finset.mem_filter.mp (e b)).2.symm)⟩
      have := Finset.card_lt_card k
      omega
    obtain ⟨y,hy,ey⟩ := ih _ (lt true)
    obtain ⟨z,hz,ez⟩ := ih _ (lt false)
    rw [Nat.mul_succ]
    refine ⟨_,(hg.branch hy hz).resize (by omega),fun γ k ↦ ?_⟩
    split
    · exact ey _ (Finset.mem_filter.mpr ⟨k,by assumption⟩)
    · exact ez _ (Finset.mem_filter.mpr ⟨k,by simp_all only [Bool.not_eq_true]⟩)

variable [Fintype I]

def stage (I : Type) [Fintype I] (d : ℕ) :=
  (d+1)*Fintype.card (I → Bool) + 2

lemma table (hs : c.Separates G d f) : c.Can G (stage I d) f := by
  obtain ⟨g,hg,h⟩ := table_aux hs Finset.univ (Fintype.card (I → Bool)) (by simp)
  have e : g = f := funext fun α ↦ h _ (Finset.mem_univ α)
  rw [← e]; exact hg.resize (by unfold stage; omega)

omit [Fintype I] in
lemma separates_literals (d : ℕ) (f : Fn I) (input : ∀ i, G.ok 1 (c.x i)) :
    c.Separates G d f := by
  intro α β h
  have ne : ¬ ∀ i, α i = β i := fun e ↦ h (congrArg f (funext e))
  push Not at ne
  obtain ⟨i,hi⟩ := ne
  have use : c.Can G 1 (fun α ↦ α i) := ⟨le_rfl,_,c.input _,input i⟩
  exact ⟨_,use.resize (by omega),hi⟩

variable (c)

lemma witness (d : ℕ) (f : Fn I) :
    ∃ z, c.Acts (stage I d) f z := by
  let G : Gate c.m := ⟨fun _ _ ↦ True,trivial, by simp, by simp, by simp⟩
  obtain ⟨_,z,hz,_⟩ := table (separates_literals (G := G) d f (fun _ ↦ trivial))
  exact ⟨z,hz⟩

def output (d : ℕ) (f : Fn I) := (c.witness d f).choose

lemma stage_big (I : Type) [Fintype I] (d : ℕ) :
    2 ≤ stage I d ∧ d < stage I d := by
  have h : d+1 ≤ (d+1)*Fintype.card (I → Bool) :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  unfold stage
  omega

lemma sends (d) (f) : c.Acts (stage I d) f (c.output d f) :=
  (c.witness d f).choose_spec

variable {c}

lemma Acts.unique (hz : c.Acts d f z) (hw : c.Acts d f w) : z = w := by
  have : IsScalarTower ℤ R R := ⟨fun n x y ↦ map_zsmul (AddMonoidHom.mulRight y) n x⟩
  have : SMulCommClass ℤ R R := ⟨fun n x y ↦ (map_zsmul (AddMonoidHom.mulLeft x) n y).symm⟩
  let φ : R →ₙ+* Unitization ℤ R := { Unitization.inrNonUnitalAlgHom ℤ R with }
  exact Unitization.inr_injective (R := ℤ) ((hz φ).unique (hw φ))

lemma predicts (h : c.Separates G d f) :
    G.ok (stage I d) (c.output d f) := by
  obtain ⟨_,z,hz,zok⟩ := table h
  rwa [(c.sends _ _).unique hz]

lemma natural (c : Cube I R) (b : Cube I S) (φ : R →ₙ+* S)
    (hm : φ c.m = b.m) (hx : ∀ i, φ (c.x i) = b.x i) (d) (f) :
    φ (c.output d f) = b.output d f := by
  refine ((b.sends _ _).unique ?_).symm
  intro T _ ψ
  simpa [Function.comp_def,hm,hx] using c.sends d f (ψ.comp φ)

variable (c)

lemma boolean (d) (f) : c.output d f * c.output d f =
    power c.m (stage I d) * c.output d f := by
  have h := c.sends d f
  apply ((h.pad (le_trans (by decide) (stage_big I d).1)).unique _).symm
  simpa using h.mul h

lemma literal (d i) :
    c.output d (fun α ↦ α i) = power c.m (stage I d - 1) * c.x i :=
  (c.sends _ _).unique ((c.input i).pad (Nat.succ_pos _))

end Cube
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy
