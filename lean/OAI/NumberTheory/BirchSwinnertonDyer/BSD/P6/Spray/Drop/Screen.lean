module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Whorl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Mists

/-!
# Screen: compare jets with vertical differentiation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop

open Filter BSD.Common Hodge

variable {p : Nat.Primes}

open UpperHalfPlane Topology

lemma Mists.intCast {Φ : Sea p ≃+* ℂ} {D : ℕ} (z : ℤ) : Mists Φ D (fun _ => ↑z) z := by
  simpa using (Mists.C (Φ:=Φ) (D:=D) (z : Cp p))

namespace Filterglass

open Rift

variable (Φ : Sea p ≃+* ℂ) (D : ℕ) (x : Rift p)

abbrev Film := ℍ → ℂ → ℂ

/-- The jet (in the complex fiber variable, at zero) expands to
the pair (a,d). -/
structure Screen (F : Film) (a d : Rift p) : Prop where
  diff : ∀ τ, DifferentiableAt ℂ (F τ) 0
  value : Mists Φ D (fun τ => F τ 0) a
  gradient : Mists Φ D (fun τ => deriv (F τ) 0) d

def Take (F : Film) (a : Rift p) : Prop :=
  ∃ d, Screen Φ D F a d ∧ Whorl D x a d

def Runs (F : Film) : Prop := ∃ a, Take Φ D x F a ∧ ‖a‖ = 1

/-- Representable, after clearing unit-norm denominators. -/
def Plays (F : Film) : Prop :=
  ∃ P Q, Runs Φ D x P ∧ Runs Φ D x Q ∧ ∀ τ, F τ =ᶠ[𝓝 0] (P/Q) τ

variable {Φ D x} {F G : Film} {a b d e : Rift p}

lemma Screen.make {u : ℍ → ℂ} (h : Mists Φ D (fun τ => F τ 0) a)
    (k : Mists Φ D u d) (hu : ∀ τ, HasDerivAt (F τ) (u τ) 0) :
    Screen Φ D F a d :=
  ⟨fun τ => (hu τ).differentiableAt,h, (funext fun τ => (hu τ).deriv).symm ▸ k⟩

lemma Screen.add (h : Screen Φ D F a d) (k : Screen Φ D G b e) :
    Screen Φ D (F+G) (a+b) (d+e) :=
  .make (h.value.add k.value) (h.gradient.add k.gradient)
    fun τ => (h.diff τ).hasDerivAt.add (k.diff τ).hasDerivAt

lemma Screen.mul (h : Screen Φ D F a d) (k : Screen Φ D G b e) :
    Screen Φ D (F*G) (a*b) (d*b+a*e) :=
  .make (h.value.mul k.value)
    ((h.gradient.mul k.value).add (h.value.mul k.gradient))
    fun τ => (h.diff τ).hasDerivAt.mul (k.diff τ).hasDerivAt

lemma Take.add : Take Φ D x F a → Take Φ D x G b → Take Φ D x (F+G) (a+b)
  | ⟨_,h,i⟩,⟨_,k,j⟩ => ⟨_,h.add k,i.add j⟩

lemma Take.mul : Take Φ D x F a → Take Φ D x G b → Take Φ D x (F*G) (a*b)
  | ⟨_,h,i⟩,⟨_,k,j⟩ => ⟨_,h.mul k,i.mul j⟩

lemma Runs.mul : Runs Φ D x F → Runs Φ D x G → Runs Φ D x (F*G)
  | ⟨_,h,i⟩,⟨_,k,j⟩ => ⟨_,h.mul k,by rw [norm_mul,i,j,mul_one]⟩

lemma Plays.mul (h : Plays Φ D x F) (k : Plays Φ D x G) : Plays Φ D x (F*G) := by
  obtain ⟨_,_,p,q,h⟩ := h
  obtain ⟨_,_,r,s,k⟩ := k
  refine ⟨_,_,p.mul r,q.mul s,fun τ => ?_⟩
  filter_upwards [h τ,k τ] with z hz kz
  rw [Pi.mul_apply,Pi.mul_apply,hz,kz]
  exact div_mul_div_comm ..

lemma Plays.inv (h : Plays Φ D x F) : Plays Φ D x F⁻¹ := by
  obtain ⟨_,_,p,q,h⟩ := h
  refine ⟨_,_,q,p,fun τ => ?_⟩
  filter_upwards [h τ] with z hz
  simp [hz]

lemma Plays.div (h : Plays Φ D x F) (k : Plays Φ D x G) : Plays Φ D x (F/G) := by
  rw [div_eq_mul_inv]; exact h.mul k.inv

lemma Plays.congr (h : Plays Φ D x F) (k : ∀ τ, F τ =ᶠ[𝓝 0] G τ) : Plays Φ D x G :=
  let ⟨_,_,p,q,l⟩ := h
  ⟨_,_,p,q,fun τ => (k τ).symm.trans (l τ)⟩

variable [NeZero D]

lemma Screen.agree (h : Screen Φ D F a d) (k : Screen Φ D G b e)
    (fg : ∀ τ, F τ =ᶠ[𝓝 0] G τ) : a = b ∧ d = e := by
  refine ⟨h.value.unique ?_,h.gradient.unique ?_⟩
  · exact (funext fun τ => (fg τ).eq_of_nhds).symm ▸ k.value
  · exact (funext fun τ => (fg τ).deriv_eq).symm ▸ k.gradient

/-- Read the representability result back on actual jets.
Denominators can be cancelled, by the unit norm condition. -/
lemma Plays.read (h : Plays Φ D x F) (s : Screen Φ D F a d) :
    Whorl D x a d ∧ ‖a‖ = 1 := by
  obtain ⟨P,Q,⟨p₀,⟨_,sp,wp⟩,np⟩,⟨q,⟨_,sq,wq⟩,nq⟩,k⟩ := h
  have b (τ) : (F*(Q*Q)) τ =ᶠ[𝓝 0] (P*Q) τ := by
    filter_upwards [k τ] with z hz
    simp only [Pi.mul_apply,hz,Pi.div_apply]
    by_cases h : Q τ z = 0
    · simp [h]
    · field_simp

  obtain ⟨i,j⟩ := (s.mul (sq.mul sq)).agree (sp.mul sq) b
  refine ⟨(wq.mul wq).cancel (by simp [norm_mul,nq]) ?_,?_⟩
  · rw [i,j]
    exact wp.mul wq
  · simpa [norm_mul,nq,np] using congrArg norm i

lemma whorl_int (z : ℤ) : Whorl D x z 0 := by
  simpa using (Whorl.quiet (x := x) (NeZero.pos D)
    (intCast_mem (calm p) z) (zero_mem _))

lemma Take.int (z : ℤ) : Take Φ D x z z := by
  have m0 : Mists Φ D (fun _ => 0) 0 := by
    simpa using (Mists.intCast (Φ := Φ) (D := D) 0)
  rw [show (z:Film) = fun _ _ => (z : ℂ) by ext; simp]
  exact ⟨0,.make (Mists.intCast z) m0 (fun _ => hasDerivAt_const ..),whorl_int z⟩

lemma Take.one : Take Φ D x 1 1 := by simpa using (Take.int (Φ := Φ) (D := D) (x := x) 1)

lemma Take.sum {ι : Type*} (s : Finset ι) {F : ι → Film} {a : ι → Rift p}
    (h : ∀ i, Take Φ D x (F i) (a i)) :
    Take Φ D x (∑ i ∈ s, F i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Take.int (Φ := Φ) (D := D) (x := x) 0)
  | insert _ _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h _).add ih

lemma Take.neg (h : Take Φ D x F a) : Take Φ D x (-F) (-a) := by
  simpa using (Take.int (-1)).mul h

lemma Take.pow (h : Take Φ D x F a) (n : ℕ) : Take Φ D x (F^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Runs.one : Runs Φ D x 1 := ⟨_,.one,norm_one⟩

lemma Runs.plays (h : Runs Φ D x F) : Plays Φ D x F :=
  ⟨_,_,h,.one, fun τ => by rw [div_one]⟩

lemma Take.plays (h : Take Φ D x F a) (n : ‖a‖ = 1) : Plays Φ D x F :=
  Runs.plays ⟨_,h,n⟩

lemma Plays.one : Plays Φ D x 1 := Runs.one.plays

lemma Plays.neg (h : Plays Φ D x F) : Plays Φ D x (-F) := by
  simpa using (Take.one.neg.plays (by simp)).mul h

lemma Plays.pow (h : Plays Φ D x F) (n : ℕ) : Plays Φ D x (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-! ## Atoms -/

variable (Φ D x)

structure Atom (F : Film) : Prop where
  nz : ∀ τ z, F τ z ≠ 0
  plays : Plays Φ D x F
  deriv : ∃ n : ℤ, ∀ τ, HasDerivAt (F τ) (n * F τ 0) 0
  value : ∃ a, Mists Φ D (fun τ => F τ 0) a
  reciprocal : ∃ b, Mists Φ D (fun τ => (F τ 0)⁻¹) b

variable {Φ D x}

lemma Atom.one : Atom Φ D x 1 := by
  have m : Mists Φ D (fun _ => 1) 1 := by simpa using (Mists.intCast (Φ := Φ) (D := D) 1)
  exact ⟨by simp,.one,⟨0,fun τ => by rw [Int.cast_zero,zero_mul]; exact hasDerivAt_const (0:ℂ) (1:ℂ)⟩,
    ⟨_,m⟩,⟨1,by simpa⟩⟩

omit [NeZero D] in
lemma Atom.mul (h : Atom Φ D x F) (k : Atom Φ D x G) : Atom Φ D x (F*G) := by
  obtain ⟨n,i⟩ := h.deriv
  obtain ⟨m,j⟩ := k.deriv
  refine ⟨fun τ z => mul_ne_zero (h.nz τ z) (k.nz τ z),h.plays.mul k.plays,
    ⟨n+m,fun τ => ?_⟩,⟨_,h.value.choose_spec.mul k.value.choose_spec⟩,?_⟩
  · convert! (i τ).mul (j τ) using 1
    dsimp; push_cast; ring
  · simp_rw [Pi.mul_apply, mul_inv]
    exact ⟨_,h.reciprocal.choose_spec.mul k.reciprocal.choose_spec⟩

omit [NeZero D] in
lemma Atom.inv (h : Atom Φ D x F) : Atom Φ D x F⁻¹ := by
  obtain ⟨n,i⟩ := h.deriv
  refine ⟨fun τ z => inv_ne_zero (h.nz τ z),h.plays.inv,⟨-n,fun τ => ?_⟩,h.reciprocal,
    by simpa using h.value⟩
  convert! (i τ).inv (h.nz τ _) using 1
  dsimp
  push_cast
  field_simp [h.nz]

omit [NeZero D] in
lemma Atom.div (h : Atom Φ D x F) (k : Atom Φ D x G) : Atom Φ D x (F/G) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

lemma Atom.pow (h : Atom Φ D x F) (n : ℕ) : Atom Φ D x (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Atom.runs (h : Atom Φ D x F) : Runs Φ D x F := by
  obtain ⟨a,va⟩ := h.value
  obtain ⟨n,i⟩ := h.deriv
  have s : Screen Φ D F a (n*a) := .make va ((Mists.intCast n).mul va) i
  obtain ⟨w,no⟩ := h.plays.read s
  exact ⟨_,⟨_,s,w⟩,no⟩

/-! ## Constant heads -/

lemma Take.coenable (h : Take Φ D x F a) (hx : ‖x‖ ≤ 1)
    (k : Take Φ D x G b) {m : ℕ} (hm : p.val.Coprime m)
    (v : ∀ τ, F τ 0 * G τ 0 = m) : Plays Φ D x F := by
  refine h.plays ?_
  obtain ⟨_,s,w⟩ := h
  obtain ⟨_,t,u⟩ := k
  refine le_antisymm (w.bounds hx).1 ?_
  calc 1 = ‖(m:Rift p)‖ := by
          rw [← map_natCast (algebraMap ℚ_[p] (Rift p)),norm_algebraMap',
            Padic.norm_natCast_eq_one_iff.mpr hm]
       _ = ‖a*b‖ := by
          have z := s.value.mul t.value
          rw [funext v] at z
          rw [z.unique (show Mists Φ D (fun _ => (m:ℂ)) m by
            simpa using (Mists.intCast (Φ := Φ) (D := D) (m:ℤ)))]
       _ ≤ ‖a‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (u.bounds hx).1

open Finset

lemma Atom.lip (h : Atom Φ D x F) (hx : ‖x‖ ≤ 1)
    (v : ∀ τ, F τ 0 ^ D = 1) (n : ∀ τ (j : ℕ), F τ 0 ^ (p.val ^ j) ≠ 1) :
    Plays Φ D x (1-F) := by
  obtain ⟨a,s,-⟩ := h.runs
  obtain ⟨j,m,pm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne D) p p.2.ne_one

  rw [sub_eq_add_neg]
  refine (Take.one.add s.neg).coenable hx
    (Take.sum (range m) (fun i => Take.sum (range (p.val ^ j * i)) s.pow))
    (p.2.coprime_iff_not_dvd.mpr pm) (fun τ => ?_)
  simp only [Pi.add_apply,Pi.one_apply,Pi.neg_apply, Finset.sum_apply,Pi.pow_apply]
  rw [mul_sum, ← sub_eq_add_neg]
  simp_rw [mul_neg_geom_sum,pow_mul]
  rw [sum_sub_distrib,geom_sum_eq (n τ j),← pow_mul,← eq,v]
  simp

lemma Atom.lip_ratio (h : Atom Φ D x F) (hx : ‖x‖ ≤ 1)
    (v : ∀ τ, F τ 0 ^ D = 1) (n : ∀ τ, F τ 0 ≠ 1)
    {l : ℕ} (hl : l.Coprime D) : Plays Φ D x ((1-F^l)/(1-F)) := by
  obtain ⟨a,s,-⟩ := h.runs
  let m := ((l : ZMod D)⁻¹).val
  have hm : l*m % D = 1 % D :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact ZMod.mul_val_inv hl)
  have z : Plays Φ D x (∑ i ∈ range l, F^i) := by
    refine (Take.sum _ s.pow).coenable hx (Take.sum (range m) (s.pow l).pow)
      (Nat.coprime_one_right _) (fun τ => ?_)
    simp only [Finset.sum_apply,Pi.pow_apply,Nat.cast_one]
    apply mul_left_cancel₀ (sub_ne_zero.mpr (n τ).symm)
    rw [← mul_assoc,mul_neg_geom_sum,mul_neg_geom_sum,← pow_mul,
      pow_eq_pow_mod _ (v τ),hm,← pow_eq_pow_mod _ (v τ),pow_one,mul_one]
  refine z.congr (fun τ => ?_)
  filter_upwards [(h.deriv.choose_spec τ).continuousAt.eventually_ne (n τ)] with y hy
  simp only [Finset.sum_apply,Pi.pow_apply,Pi.div_apply,Pi.sub_apply,Pi.one_apply]
  exact (eq_div_iff (sub_ne_zero.mpr hy.symm)).mpr (geom_sum_mul_neg ..)

end Filterglass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop
