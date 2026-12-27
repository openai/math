module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Camp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.ModTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FiniteType.AdicFit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Fleet

/-!
# Value of a twist

The reduced supertrace of the twist operator does not depend on the
station or sheet. The reason is that over ℤ/ℓⁿ we can test after
precomposing with restriction from X, which is surjective. This gives
a value in W = ℚ_ℓ / ℓⁿℤ_ℓ (more generally use an arbitrary
ℤ_ℓ-linear map r to W that kills ℓⁿ).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
open Plate Common CategoryTheory Function
open scoped Analytic

@[expose] public noncomputable section


open Sing

section

variable (X : QP K) (ℓ : ℕ) [Fact ℓ.Prime]

private abbrev up :=
  bCoeff (X.pt cx) (algebraMap ℤ_[ℓ] ℚ_[ℓ]).toAddMonoidHom

private lemma adic_fit : (Dia.of (X.pt cx)).AdicFit ℓ :=
  (Et.ft (Dia.of X) cx).adic ℓ

private lemma up_linear : (up X ℓ).Linear ℤ_[ℓ] :=
  bCoeff_linear _ _ _ (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).map_smul

private lemma span_up :
    Submodule.span ℚ_[ℓ] (Set.range (up X ℓ)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  obtain ⟨m,y,hy⟩ := (adic_fit X ℓ).rat_span x
  apply (Submodule.smul_mem_iff _ (show (↑(ℓ^m):ℚ_[ℓ]) ≠ 0 by
    exact_mod_cast pow_ne_zero m (NeZero.ne ℓ))).mp
  rw [Nat.cast_smul_eq_nsmul]
  exact Submodule.subset_span ⟨y,hy⟩

private lemma tower : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (X.B cx ℚ_[ℓ]) where
  smul_assoc a b x := by
    rw [← bCoeff_scale,← bCoeff_scale,← bCoeff_scale,bCoeff_bCoeff]
    exact congrArg (fun f ↦ bCoeff _ f x) (AddMonoidHom.ext fun z ↦ smul_assoc a b z)


/-- A family of endomorphisms in Galois coefficients. -/
abbrev Operators := ∀ (A : Type) [CommRing A] [GalTag A], (X.B cx A).Hom (X.B cx A)

def Operators.Natural {X : QP K} (f : Operators X) : Prop :=
  ∀ ⦃A R : Type⦄ [CommRing A] [CommRing R] [GalTag A] [GalTag R] (v : A →+* R) x,
    bCoeff _ v.toAddMonoidHom (f A x) = f R (bCoeff _ v.toAddMonoidHom x)

end


variable {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ)
  {W : Type} [AddCommGroup W] [Module ℤ_[ℓ] W]
  (r : ℚ_[ℓ] →ₗ[ℤ_[ℓ]] W) (hr : r ↑(ℓ^n) = 0)

include hr

lemma str_reduce (X : QP K) (f g : Operators X)
    (lf : (f ℚ_[ℓ]).Linear ℚ_[ℓ]) (lg : (g ℚ_[ℓ]).Linear ℚ_[ℓ])
    (hf : f.Natural) (hg : g.Natural)
    (h : ∀ x, f (ZMod (ℓ^n)) x = g (ZMod (ℓ^n)) x) :
    r (str ℚ_[ℓ] (f ℚ_[ℓ])) = r (str ℚ_[ℓ] (g ℚ_[ℓ])) := by
  have : Module.Finite ℤ_[ℓ] (X.B cx ℤ_[ℓ]) := (adic_fit X ℓ).finite
  have := tower X ℓ
  refine str_congr (up X ℓ) (up_linear X ℓ) (span_up ..) r _ hr lf lg (fun x ↦ ?_)

  obtain ⟨y,hy⟩ : ∃ y : X.B cx ℤ_[ℓ], ℓ^n • y = f _ x - g _ x :=
    ((adic_fit X ℓ).red_ker n _).mp (by
      change bCoeff (X.pt cx) (PadicInt.toZModPow n).toAddMonoidHom (f _ x - g _ x) = 0
      rw [map_sub,hf,hg,h,sub_self])
  refine ⟨y,?_⟩
  rw [← map_nsmul,hy,map_sub,up,hf,hg]


lemma str_reduce_homeo (X Y : QP K) (f : Operators X) (g : Operators Y)
    (lf : (f ℚ_[ℓ]).Linear ℚ_[ℓ]) (lg : (g ℚ_[ℓ]).Linear ℚ_[ℓ])
    (hf : f.Natural) (hg : g.Natural)
    (e : Y.pt cx ≃ₜ X.pt cx)
    (h : ∀ x, bPull e.continuous _ (f (ZMod (ℓ^n)) x) = g (ZMod (ℓ^n)) (bPull e.continuous _ x)) :
    r (str ℚ_[ℓ] (f ℚ_[ℓ])) = r (str ℚ_[ℓ] (g ℚ_[ℓ])) := by
  let z : Operators Y := fun A _ _ ↦
    (bPull e.continuous A).comp ((f A).comp (bPull e.symm.continuous A))
  have lz : (z ℚ_[ℓ]).Linear ℚ_[ℓ] :=
    (bPull_linear _ _ _).comp (lf.comp (bPull_linear _ _ _))
  have left {A : Type} [AddCommGroup A] x :
      bPull e.symm.continuous A (bPull e.continuous A x) = x := by
    rw [bPull_bPull,bPull_congr (e.continuous.comp e.symm.continuous) continuous_id A e.apply_symm_apply,
      bPull_id]
    rfl
  rw [str_iso lf lz (bPull_linear _ _ _) (bPull_homeo e _) (by
    intro x; dsimp only [z,DG.Hom.comp_apply]; rw [left])]
  apply str_reduce n r hr Y z g lz lg _ hg
  · intro y
    obtain ⟨x,rfl⟩ := (bPull_homeo e _).surjective y
    dsimp only [z,DG.Hom.comp_apply]
    rw [left,h]
  · intro _ _ _ _ _ _ _ _
    dsimp only [z,DG.Hom.comp_apply]
    rw [bPull_bCoeff,← bPull_bCoeff (hf := e.continuous),hf]


variable {C : Camp} {S S' : Station C}

/-- Value computed at sheet e, via a map r killing ℓⁿ. -/
def value (t : Twist C) (e : S.sh) : W :=
  r (str ℚ_[ℓ] (t.operator e ℚ_[ℓ]))

variable {n} {base : Station C} (h : base.Kernel ℓ n)
include h

/-- Independent of station and sheet. -/
lemma value_eq (t : Twist C) (e : S.sh) (e' : S'.sh) :
    value r t e = value r t e' := by
  refine str_reduce_homeo n r hr S.F S'.F (t.operator e) (t.operator e')
    (t.operator_linear _ _) (t.operator_linear _ _)
    (fun _ _ ↦ t.coeff_operator _)
    (fun _ _ ↦ t.coeff_operator _) (carry e e') ?_
  intro y
  obtain ⟨x,rfl⟩ := h.res_surjective e y
  rw [t.operator_res,carry_res,carry_res,t.operator_res]


lemma value_fixed {t : Twist C} {e : S.sh} (he : t.atSh S e = e) :
    value r t e = r (χ ℓ S.F S.s) := by
  refine str_reduce n r hr S.F (t.operator e) (fun A _ _ ↦ act A S.F S.s)
    (t.operator_linear _ _) (act_linear _ _ _)
    (fun _ _ ↦ t.coeff_operator _)
    (fun _ _ ↦ bCoeff_act _ _) ?_
  intro y
  obtain ⟨x,rfl⟩ := h.res_surjective e y
  rw [t.operator_res,act_square _ _ _ (t.res_above e),he]

lemma value_deck {t t' : Twist C} {e : S.sh} {d : Deck C}
    (eq : t'.atSh S (d.atSh S e) = d.atSh S (t.atSh S e)) :
    value r t e = value r t' (d.atSh S e) := by
  refine str_reduce n r hr S.F (t.operator e) (t'.operator (d.atSh S e))
    (t.operator_linear _ _) (t'.operator_linear _ _)
    (fun _ _ ↦ t.coeff_operator _)
    (fun _ _ ↦ t'.coeff_operator _) ?_
  intro y
  obtain ⟨x,rfl⟩ := h.res_surjective (d.atSh S e) y
  rw [t.operator_res_deck _ _ eq,t'.operator_res]


omit h

/-- Compute a reduced trace by expressing the operator with finite
coefficients as a combination of twist operators. -/
lemma value_sum [Fintype (Twist C)] (e : S.sh) (f : Operators S.F)
    (lf : (f ℚ_[ℓ]).Linear ℚ_[ℓ]) (hf : f.Natural)
    (c : ∀ (A : Type) [CommRing A] [GalTag A], Twist C → A)
    (hc : ∀ ⦃A R : Type⦄ [CommRing A] [CommRing R] [GalTag A] [GalTag R]
      (v : A →+* R) t, v (c A t) = c R t)
    (eq : ∀ x, f (ZMod (ℓ^n)) x = ∑ t, c (ZMod (ℓ^n)) t • t.operator e (ZMod (ℓ^n)) x) :
    r (str ℚ_[ℓ] (f ℚ_[ℓ])) = ∑ t, c ℤ_[ℓ] t • value r t e := by
  let g : Operators S.F := fun A _ _ ↦ ∑ t, c A t • t.operator e A
  have lg : (g ℚ_[ℓ]).Linear ℚ_[ℓ] :=
    .sum (fun t _ ↦ (t.operator_linear _ _).smul _)
  have eval {A : Type} [CommRing A] [GalTag A] (x) :
      g A x = ∑ t, c A t • t.operator e A x := by
    exact DG.Hom.sum_apply ..
  have hg : g.Natural := by
    intro A R _ _ _ _ v x
    rw [eval,eval,map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [(bCoeff_semilinear _ _ v (map_mul v)).map_smul,hc,t.coeff_operator]

  rw [str_reduce n r hr S.F f g lf lg hf hg (fun x ↦ (eq x).trans (eval x).symm)]
  dsimp only [g]
  rw [str_sum _ (fun t _ ↦ (t.operator_linear _ _).smul _),map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [str_smul _ (t.operator_linear _ _), ← hc (algebraMap ℤ_[ℓ] ℚ_[ℓ]),
    ← Algebra.smul_def,map_smul]
  rfl


/-- Fixed sheets at S. -/
def fixedCount (S : Station C) (t : Twist C) : ℕ :=
  Nat.card {e // t.atSh S e = e}

abbrev Station.count (S : Station C) (ℓ : ℕ) [Fact ℓ.Prime] := χ ℓ S.F S.s

lemma assembly [Fintype (Twist C)] (surj : Surjective r)
    (q : ℕ) {I : Type} [Fintype I] (i₀ : I) (M : I → Station C)
    (hk : (M i₀).Kernel ℓ n)
    (scalar : ∀ t : Twist C, q * χ ℓ C.E t.t = ∑ i, (fixedCount (M i) t : ℚ_[ℓ]))
    (c : Twist C → (M i₀).sh → ℤ_[ℓ])
    (traceE : ∀ t : Twist C, χ ℓ C.E t.t = (fixedCount (M i₀) t : ℚ_[ℓ]) -
      ∑ e, algebraMap _ _ (c t e))
    (deck : ∀ (d : Deck C) (t t' : Twist C) e,
      t'.atSh _ (d.atSh _ e) = d.atSh _ (t.atSh _ e) → c t' (d.atSh _ e) = c t e)
    (traceY : ∀ e, r (χ ℓ C.Y C.sY) = r ((M i₀).count ℓ) - ∑ t, c t e • value r t e) :
    r (q * χ ℓ C.Y C.sY) = r (∑ i, (M i).count ℓ) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (M i₀).sh)
  rw [← nsmul_eq_mul,map_nsmul,traceY e]

  refine scalar_sum i₀ (fun i ↦ (M i).sh) (fun i t ↦ t.atSh (M i))
    (fun _ ↦ hk.twist_bijective) r surj q (fun i ↦ (M i).count ℓ)
    (fun t ↦ value r t e) c ?_ ?_ ?_ e
  · intro i t s hs
    exact (value_eq r hr hk t e s).trans (value_fixed r hr hk hs)
  · intro s s'
    obtain ⟨d,rfl⟩ := hk.deck s s'
    refine ⟨d.atSh _, fun t t' eq ↦ ⟨deck d t t' s eq,?_⟩⟩
    rw [value_eq r hr hk t e s,value_deck r hr hk eq]
    exact value_eq r hr hk ..
  · intro t
    have := scalar t
    rw [traceE] at this
    exact this

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
