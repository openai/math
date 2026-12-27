module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.GaussKummer
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Solvable groups acting on families of disk series
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open PowerSeries

namespace BSD.P4.Slicing

namespace Gauss

open DiskSeries

variable {K : Type} [NormedField K] {ι : Type}


lemma hasse_smul (n : ℕ) (x : K) (f : K⟦X⟧) :
    hasse n (x • f) = x • hasse n f := by
  ext
  rw [coeff_hasse,coeff_smul, coeff_smul, coeff_hasse,mul_smul_comm]

def Differential (S : Subalgebra K (ι → K⟦X⟧)) : Prop :=
  ∀ f ∈ S, (fun i => derivative (f i)) ∈ S

lemma Differential.hasse_mem [CharZero K] {S : Subalgebra K (ι → K⟦X⟧)} (h : Differential S)
    (n : ℕ) {f} (hf : f ∈ S) : (fun i => hasse n (f i)) ∈ S := by
  induction n generalizing f with
  | zero => simpa
  | succ n ih =>
    have e : (fun i => hasse n (derivative (f i))) =
        ((n+1 : ℕ) : K) • (fun i => hasse (n+1) (f i)) := by
      funext i
      rw [hasse_deriv,Pi.smul_apply,Algebra.smul_def,map_natCast,mul_comm, Nat.cast_add_one]
    have hn : ((n+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    have he := ih (h f hf)
    change (fun i => hasse n (derivative (f i))) ∈ S at he
    rw [e] at he
    simpa only [inv_smul_smul₀ hn] using S.smul_mem he (((n+1 : ℕ) : K)⁻¹)


def Descends (S : Subalgebra K (ι → K⟦X⟧)) (G : Type) [Group G] [MulAction G ι]
    (R : ℝ) : Prop :=
  ∀ f ∈ S, (∀ (g : G) i, f (g • i) = f i) → ∀ i, Converges (f i) R

def Stable (S : Subalgebra K (ι → K⟦X⟧)) (G : Type) [Group G] [MulAction G ι] : Prop :=
  ∀ f ∈ S, ∀ g : G, (fun i => f (g • i)) ∈ S

variable {G : Type} [Group G] [MulAction G ι]
variable {S : Subalgebra K (ι → K⟦X⟧)} {R : ℝ}

lemma Descends.eigen [CharZero K] [IsUltrametricDist K]
    (d : Descends S G R) (h : Differential S) {q : ℕ} (hq : 0 < q)
    {f} (hf : f ∈ S) (χ : G → K) (hqχ : ∀ g, χ g ^ q = 1)
    (hx : ∀ g i, f (g • i) = χ g • f i) (i) :
    Converges (f i) (R * ‖(q : K)‖^2) := by
  apply converges_kummer hq
  · intro n
    refine d _ (S.pow_mem (h.hasse_mem n hf) q) ?_ i
    intro g j
    dsimp
    rw [hx,hasse_smul,smul_pow,hqχ,one_smul]

  · intro n
    refine d _ (S.mul_mem (S.pow_mem hf (q-1)) (h.hasse_mem n hf)) ?_ i
    intro g j
    dsimp
    rw [hx,hasse_smul,smul_pow,smul_mul_smul_comm,
      ← pow_succ,Nat.sub_add_cancel hq,hqχ,one_smul]

/-- Unnormalized eigensummand. -/
def eig [Fintype G] (χ : G →* Kˣ) (f : ι → K⟦X⟧) (i : ι) : K⟦X⟧ :=
  ∑ g : G, (χ (g⁻¹) : K) • f (g • i)

lemma eig_mem [Fintype G] (h : Stable S G) (χ : G →* Kˣ) {f} (hf : f ∈ S) :
    eig χ f ∈ S := by
  rw [show eig χ f = ∑ g : G, (χ g⁻¹ : K) • (fun i => f (g • i)) from
    funext fun i => by simp [eig]]
  exact S.sum_mem fun g _ => S.smul_mem (h _ hf g) _

lemma eig_smul [Fintype G] (χ : G →* Kˣ) (f : ι → K⟦X⟧) (g i) :
    eig χ f (g • i) = (χ g : K) • eig χ f i := by
  rw [eig,eig,← Equiv.sum_comp (Equiv.mulRight (g⁻¹)),Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Equiv.coe_mulRight,mul_inv_rev,inv_inv,map_mul,Units.val_mul,mul_smul,
    ← mul_smul (k * g⁻¹),inv_mul_cancel_right]


variable [IsAlgClosed K] [CharZero K]

lemma char_sum_zero {Q : Type} [CommGroup Q] [Finite Q] [Fintype (Q →* Kˣ)]
    {x : Q} (hx : x ≠ 1) :
    ∑ χ : Q →* Kˣ, (χ x : K) = 0 := by
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q K hx
  have e := Equiv.sum_comp (Equiv.mulLeft φ) (fun χ => (χ x : K))
  simp only [Equiv.coe_mulLeft,MonoidHom.mul_apply,Units.val_mul, ← Finset.mul_sum] at e
  by_contra hn
  exact hφ (Units.ext (mul_right_cancel₀ hn (e.trans (one_mul _).symm)))

lemma sum_eig [Fintype G] {Q : Type} [CommGroup Q] [Finite Q] [Fintype (Q →* Kˣ)]
    (π : G →* Q) (f : ι → K⟦X⟧) (hf : ∀ g, π g = 1 → ∀ i, f (g • i) = f i) :
    ∃ c : K, c ≠ 0 ∧ ∀ i, ∑ χ : Q →* Kˣ, eig (χ.comp π) f i = c • f i := by
  classical
  let s := Finset.univ.filter fun g => π g = 1
  let a : K := Fintype.card (Q →* Kˣ)
  have hs : s.Nonempty := ⟨1,by simp [s]⟩
  refine ⟨s.card * a, mul_ne_zero (Nat.cast_ne_zero.mpr hs.card_pos.ne')
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),fun i => ?_⟩
  simp only [eig,MonoidHom.comp_apply]

  rw [Finset.sum_comm]
  trans ∑ _g ∈ Finset.univ.filter (fun g => π g = 1), a • f i
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.sum_smul,map_inv]
    split
    · rename_i hg
      simp [hg,hf _ hg,a]
    · rename_i hg
      rw [char_sum_zero (by simpa),zero_smul]
  · simp only [Finset.sum_const,mul_smul,Nat.cast_smul_eq_nsmul,s]


variable [IsUltrametricDist K]

lemma Descends.through [Finite G] (d : Descends S G R) (h : Differential S)
    (st : Stable S G) {Q : Type} [CommGroup Q] [Finite Q] (π : G →* Q)
    {f} (hf : f ∈ S) (hi : ∀ g, π g = 1 → ∀ i, f (g • i) = f i) (i) :
    Converges (f i) (R * ‖(Nat.card Q : K)‖^2) := by
  have : Finite (Q →* Kˣ) := Finite.of_equiv Q
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q K).some.symm.toEquiv
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Q →* Kˣ)
  obtain ⟨c,hc,eq⟩ := sum_eig π f hi
  rw [← inv_smul_smul₀ hc (f i), ← eq]
  change _ ∈ algebra K _
  apply Subalgebra.smul_mem
  refine Subalgebra.sum_mem _ (fun χ _ => ?_)
  refine d.eigen h Nat.card_pos (eig_mem st (χ.comp π) hf)
    (fun g => ((χ.comp π) g : K)) ?_ (eig_smul _ f) i
  intro g
  rw [MonoidHom.comp_apply,← Units.val_pow_eq_pow_val, ← map_pow,
    pow_card_eq_one',map_one,Units.val_one]


/-- Solvable descent of convergence. -/
theorem Descends.converges [Finite G] [_root_.Group.IsSolvable G]
    (d : Descends S G R) (h : Differential S) (st : Stable S G)
    {f} (hf : f ∈ S) (i) :
    Converges (f i) (R * ‖(Nat.card G : K)‖^2) := by
  induction ht : Nat.card G using Nat.strong_induction_on generalizing G R with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial G
    · simpa using d f hf (fun g j => by rw [Subsingleton.elim g 1,one_smul]) i
    let N := commutator G
    have dne : N ≠ ⊤ := (_root_.Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    have lt : Nat.card N < Nat.card G := by
      rw [← N.card_mul_index]
      exact lt_mul_of_one_lt_right Nat.card_pos (Subgroup.one_lt_index_of_ne_top dne)
    have d' : Descends S N (R * ‖(N.index : K)‖^2) := by
      intro v hv hfix
      have : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ N))
      refine d.through h st Abelianization.of hv ?_
      intro g hg
      have : g ∈ N := (Abelianization.ker_of G).le hg
      exact hfix ⟨g,this⟩
    have st' : Stable S N := fun v hv g => st v hv g.1
    rw [← N.card_mul_index,mul_comm _ N.index,Nat.cast_mul,norm_mul,mul_pow,← mul_assoc]
    exact ih _ lt d' st' rfl


end Gauss

namespace Gauss

private lemma differential_clear {A B P : Type} [CommRing A] [CommRing B] [CommRing P]
    (f : A →+* B) (y : B →+* P) (hf : f.FormallyUnramified)
    (D : P →+ P) (hD : ∀ u v, D (u*v) = u * D v + v * D u)
    (S : Subring P) (hy : ∀ b, y b ∈ S)
    (h : ∀ a, D (y (f a)) ∈ S) (b : B) : D (y b) ∈ S := by
  let := f.toAlgebra
  let := y.toAlgebra
  let := (y.comp f).toAlgebra
  have : IsScalarTower A B P := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified A B := hf
  let M : Submodule B P :=
    { S.toAddSubmonoid with smul_mem' := fun c _ hx => S.mul_mem (hy c) hx }
  let d := fun t : B => M.mkQ (D (y t))
  have dl (t u : B) : d (t*u) = t • d u + u • d t := by
    unfold d
    rw [map_mul,hD,map_add]
    rfl
  have dz (a : A) : d (f a) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (h _)
  let δ : Derivation A B (P ⧸ M) :=
    { toFun := d
      map_add' := by intros; simp [d]
      map_smul' := by
        intro a t
        change d (f a * t) = _
        rw [dl,dz,smul_zero,add_zero]; rfl
      map_one_eq_zero' := by rw [← map_one f]; exact dz _
      leibniz' := dl }
  have z : δ b = 0 := by
    rw [← δ.liftKaehlerDifferential_comp_D]
    rw [Subsingleton.elim (KaehlerDifferential.D A B b) 0,map_zero]
  exact (Submodule.Quotient.mk_eq_zero M).mp z


open DiskSeries
variable {K : Type} [NormedField K] {A B G : Type} [CommRing A] [CommRing B]

inductive FinComb (R : ℝ) (y : B →+* G → K⟦X⟧) : (G → K⟦X⟧) → Prop
  | atom (x : DiskSeries K R) (b : B) : FinComb R y (fun g => x.val * y b g)
  | add {w v} : FinComb R y w → FinComb R y v → FinComb R y (w+v)

namespace FinComb

variable {R : ℝ} {y : B →+* G → K⟦X⟧} {w v : G → K⟦X⟧}

lemma mul (h : FinComb R y w) (k : FinComb R y v) : FinComb R y (w*v) := by
  induction h with
  | add _ _ iw iv => rw [add_mul]; exact iw.add iv
  | atom x b =>
    induction k with
    | add _ _ iw iv => rw [mul_add]; exact iw.add iv
    | atom x' b' =>
      convert atom (y := y) (x*x') (b*b') using 1
      funext g
      simp only [Pi.mul_apply, map_mul]
      apply mul_mul_mul_comm

lemma const (x : DiskSeries K R) : FinComb R y (fun _ => x.val) := by
  simpa using atom (y := y) x 1

lemma image (b : B) : FinComb R y (y b) := by
  simpa using (atom (y := y) (1 : DiskSeries K R) b)


def ring (R : ℝ) (y : B →+* G → K⟦X⟧) : Subalgebra K (G → K⟦X⟧) where
  carrier := {w | FinComb R y w}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' x := const (algebraMap _ _ x)

lemma differential [IsUltrametricDist K] (f : A →+* B) (hf : f.FormallyUnramified)
    (h : ∀ a, ∃ x : DiskSeries K R, y (f a) = fun _ => x.val) :
    Differential (ring R y) := by
  let D : (G → K⟦X⟧) →+ (G → K⟦X⟧) :=
    { toFun := fun z i => derivative (z i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }
  have hD (u v) : D (u*v) = u * D v + v * D u :=
    funext fun i => (derivative (R := K)).leibniz (u i) (v i)
  have hc (x : DiskSeries K R) : FinComb R y (D (fun _ => x.val)) := by
    change FinComb R y (fun _ => derivative x.val)
    rw [derivative_eq_hasse]
    exact const (diskHasse 1 x)
  have hb (b) : FinComb R y (D (y b)) := by
    apply differential_clear f y hf D hD (ring R y).toSubring image _ b
    intro a
    obtain ⟨x,e⟩ := h a
    rw [e]
    exact hc x

  intro z hz
  change FinComb R y (D z)
  change FinComb _ _ _ at hz
  induction hz with
  | add _ _ h k => rw [map_add]; exact h.add k
  | atom x b =>
    change FinComb R y (D ((fun _ => x.val)*y b))
    rw [hD]
    exact ((const x).mul (hb b)).add ((image _).mul (hc x))

variable [Group G]

lemma stable (h : ∀ g b, ∃ c, ∀ i, y b (g*i) = y c i) :
    Stable (ring R y) G := by
  intro z hz g
  change FinComb R y (fun i => z (g*i))
  change FinComb _ _ _ at hz
  induction hz with
  | add _ _ h k => exact h.add k
  | atom x b =>
    obtain ⟨c,e⟩ := h g b
    simp only [e]
    exact atom x c

variable [Fintype G]

omit [Group G] in
lemma sum (h : ∀ b, Converges (∑ g, y b g) R)
    (hw : FinComb R y w) : Converges (∑ g, w g) R := by
  induction hw with
  | add _ _ h k =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]; exact h.add k
  | atom x b => rw [← Finset.mul_sum]; exact x.converges.mul (h _)


lemma descends [CharZero K] (h : ∀ b, Converges (∑ g, y b g) R) :
    Descends (ring R y) G R := by
  intro w hw hi i
  have e (g : G) : w g = w i := by simpa [smul_eq_mul] using hi (g*i⁻¹) i
  have he := sum h hw
  rw [Finset.sum_congr rfl (fun g _ => e g), Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul K] at he
  have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← inv_smul_smul₀ hn (w i)]
  exact (algebra K R).smul_mem he _

end FinComb

lemma affine_converges [Group G] [Fintype G] [_root_.Group.IsSolvable G]
    [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] {R : ℝ}
    (f : A →+* B) (hf : f.FormallyUnramified) (y : B →+* G → K⟦X⟧)
    (base : ∀ a, ∃ x : DiskSeries K R, y (f a) = fun _ => x.val)
    (shift : ∀ g b, ∃ c, ∀ i, y b (g*i) = y c i)
    (sum : ∀ b, Converges (∑ g, y b g) R)
    (b i) :
    Converges (y b i) (R * ‖(Nat.card G : K)‖^2) :=
  (FinComb.descends sum).converges (FinComb.differential f hf base)
    (FinComb.stable shift) (FinComb.image b) i

end Gauss
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
