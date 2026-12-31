module

public import OAI.NumberTheory.Langlands.ED.Code.Reconnect

/-!
# Coupling one-variable evaluations

Multiplicative evaluation to a fixed commutative algebra on sections at
all integer diagonal widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

section

variable {K R X : Type} [Field K] [CommRing R] [Algebra K R]

/-- Extend one evaluation to functions valued in the same algebra. -/
lemma eval_extend (L : (X → K) →ₗ[K] R) :
    ∃ J : (X → R) →ₗ[K] R, ∀ (f : X → K) (r : R), J (fun x => f x • r) = L f * r := by
  classical
  let I := Module.Free.ChooseBasisIndex K R
  let b : Module.Basis I K R := Module.Free.chooseBasis K R
  let coeff : (X → R) →ₗ[K] I → X → K := {
    toFun g i x := b.coord i (g x)
    map_add' _ _ := funext fun _ => funext fun _ => map_add ..
    map_smul' _ _ := funext fun _ => funext fun _ => map_smul ..
  }
  let z : (I →₀ X → K) →ₗ[K] I → X → K := Finsupp.lcoeFun
  obtain ⟨p,hp⟩ := z.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  let t := Finsupp.lsum K (fun i => (LinearMap.mulRight K (b i)).comp L)
  let J := t.comp (p.comp coeff)
  refine ⟨J,fun f r => ?_⟩
  let g : R →ₗ[K] X → R := {
    toFun r x := f x • r
    map_add' _ _ := funext fun _ => smul_add ..
    map_smul' _ _ := funext fun _ => smul_comm ..
  }
  suffices J.comp g = LinearMap.mulLeft K (L f) from LinearMap.congr_fun this r
  apply b.ext
  intro i
  have hi : coeff (g (b i)) = z (Finsupp.single i f) := by
    funext j x
    change b.coord j (f x • b i) = Finsupp.single i f j x
    by_cases h : i = j <;> simp [h]
  change t (p (coeff (g (b i)))) = _
  rw [hi, ← LinearMap.comp_apply p, hp, LinearMap.id_apply]
  exact Finsupp.lsum_single ..

lemma eval_prod [Nonempty X] {ι : Type} (s : Finset ι) (L : ι → (X → K) →ₗ[K] R) :
    ∃ J : ((ι → X) → K) →ₗ[K] R, ∀ f : ι → X → K,
      J (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, L i (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ : Nonempty (ι → X) := inferInstance
    exact ⟨(Algebra.linearMap K R).comp (LinearMap.proj x), fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨J,hJ⟩ := ih
    obtain ⟨B,hB⟩ := eval_extend (L i)
    let row : ((ι → X) → K) →ₗ[K] X → R := {
      toFun f y := J (fun x => f (Function.update x i y))
      map_add' f g := funext fun y => map_add J (fun x => f (Function.update x i y)) _
      map_smul' a f := funext fun y => map_smul J a (fun x => f (Function.update x i y))
    }
    refine ⟨B.comp row,fun f => ?_⟩
    simp only [Finset.prod_insert hi, LinearMap.comp_apply]
    rw [← hB, ← hJ]
    congr 1
    funext y
    rw [← map_smul]
    apply congrArg J
    funext x
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])

end

variable {n : Type} [Fintype n]

def slots : (n → ℤ) →+ Width n where
  toFun d := Width.diag (fun i => d i)
  map_zero' := by
    simp only [Pi.zero_apply, Int.cast_zero]
    exact Width.diag_zero
  map_add' _ _ := by simp only [Pi.add_apply, Int.cast_add]; exact Width.diag_add ..

lemma slots_int (d : n → ℤ) : slots d ∈ integerDiag n := ⟨d,rfl⟩

lemma int_sub {W V : Width n} (hw : W ∈ integerDiag n) (hv : V ∈ integerDiag n) :
    W - V ∈ integerDiag n := by
  obtain ⟨d,rfl⟩ : ∃ d, W = slots d := hw
  obtain ⟨e,rfl⟩ : ∃ d, V = slots d := hv
  rw [← map_sub]
  exact slots_int _

lemma int_add {W V : Width n} (hw : W ∈ integerDiag n) (hv : V ∈ integerDiag n) :
    W + V ∈ integerDiag n := by
  obtain ⟨d,rfl⟩ : ∃ d, W = slots d := hw
  obtain ⟨e,rfl⟩ : ∃ d, V = slots d := hv
  rw [← map_add]
  exact slots_int _

variable [DecidableEq n]

omit [Fintype n] in
lemma slots_inj : Function.Injective (slots (n := n)) := by
  intro d e h
  funext i
  have := congrArg (fun W : Width n => W.val i i) h
  simpa [slots,Width.diag_val] using this

omit [Fintype n] in
lemma slots_single (i : n) : slots (Pi.single i 1) = Width.sq (axes i) := by
  rw [axes, Width.sq_single_one]
  change Width.diag _ = _
  congr 1
  funext j
  simp [Pi.single_apply]

lemma axes_int (i : n) : Width.sq (axes i) ∈ integerDiag n :=
  slots_single i ▸ slots_int _

variable [Division] [TorsionData] [Phases]

abbrev Coupling (n : Type) (R : Type) [Ring R] [Algebra K0 R] :=
  Width n → ((n → P) → K0) →ₗ[K0] R

structure Couples {R : Type} [Ring R] [Algebra K0 R]
    (F : n → P → R) (E : Coupling n R) : Prop where
  one : E 0 1 = 1
  theta (i t) : E (Width.sq (axes i)) (thetaAlong (axes i) t) = F i t
  mul {W V} (hw : W ∈ integerDiag n) (hv : V ∈ integerDiag n)
      {f g} (hf : f ∈ gamma W) (hg : g ∈ gamma V) :
    E (W+V) (f*g) = E W f * E V g

variable [Division.Laws] [TorsionLaws] [InfiniteLaws]

lemma couples_comm {R : Type} [CommRing R] [Algebra K0 R]
    {F : n → P → R} (hf : ∀ i, IsPair (F i)) :
    ∃ E, Couples F E := by
  choose L hL using fun i => pair_iff.mp (hf i)
  choose e he using fun d : n → ℤ => eval_prod Finset.univ (fun i => L i (d i))
  let E (W) := e (Function.invFun slots W)
  have hE d (f : n → P → K0) : E (slots d) (fun x => ∏ i, f i (x i)) = ∏ i, L i (d i) (f i) := by
    rw [show E (slots d) = e d by unfold E; rw [Function.leftInverse_invFun slots_inj d]]
    exact he d f
  refine ⟨E, ?_, ?_, ?_⟩
  · have h := hE 0 (fun _ => 1)
    simp only [map_zero, Pi.one_apply, Finset.prod_const_one, Pi.zero_apply,
      (hL _).one] at h
    exact h
  · intro i t
    let f : n → P → K0 := fun j => if j = i then thetaBar t else 1
    have e₁ : thetaAlong (axes i) t = fun x => ∏ j, f j (x j) := by
      funext x
      rw [Finset.prod_eq_single i]
      · simp [f, thetaAlong, axes, dotProduct, Pi.single_apply]
      · intro j _ hj
        simp [f,hj]
      · simp
    rw [e₁, ← slots_single, hE, Finset.prod_eq_single i]
    · simpa [f] using (hL i).theta t
    · intro j _ hj
      simpa [hj, f] using (hL j).one
    · simp
  · intro W V hw hv f g hf' hg'
    obtain ⟨d,rfl⟩ : ∃ d, W = slots d := hw
    obtain ⟨k,rfl⟩ : ∃ k, V = slots k := hv
    let Q f g := E (slots d+slots k) (f*g) = E (slots d) f * E (slots k) g
    change Q f g
    refine gamma_diagonal _ hf' (motive := (Q · g)) ?_ ?_
    · intro u hu c
      let u₀ (x : n → P) := ∏ i, u i (x i)
      change Q (c • u₀) g
      refine gamma_diagonal _ hg' (motive := Q (c • u₀)) ?_ ?_
      · intro v hv' b
        let v₀ (x : n → P) := ∏ i, v i (x i)
        have mul : u₀ * v₀ = (fun x => ∏ i, (u i * v i) (x i)) := by
          ext
          simp [u₀,v₀,Finset.prod_mul_distrib]
        have e₂ : Q u₀ v₀ := by
          unfold Q
          rw [mul, ← map_add, hE, hE, hE, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun i _ => (hL i).mul (hu i) (hv' i))
        unfold Q at e₂
        change _ = E _ (c • u₀) * E _ (b • v₀)
        change E _ ((c • u₀) * (b • v₀)) = _
        rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, e₂, map_smul, map_smul,
          smul_mul_assoc, mul_smul_comm]
      · unfold Q
        intro _ _ ha hb
        rw [mul_add, map_add, ha, hb, map_add, mul_add]
    · unfold Q
      intro _ _ ha hb
      rw [add_mul, map_add, ha, hb, map_add, add_mul]

abbrev axZ (i : n) := (Pi.single i 1 : n → ℤ)

omit [Fintype n] [Division] [TorsionData] [Phases] [Division.Laws] [TorsionLaws] [InfiniteLaws] in
lemma axZ_ne (i : n) : axZ i ≠ 0 := by
  intro h
  simpa [axZ] using congrFun h i

variable {R : Type} [Ring R] [Algebra K0 R]

structure Joint (F : (n → ℤ) → P → R) (E : Coupling n R) : Prop
    extends Couples (F ∘ axZ) E where
  commute (W f V g) : Commute (E W f) (E V g)
  cross {p} (hp : p ≠ 0) (t W f) : Commute (F p t) (E W f)

open scoped IsMulCommutative in
lemma joint {F : (n → ℤ) → P → R} (h : Coordinates F) : ∃ E, Joint F E := by
  let s : Set R := {r | ∃ p, p ≠ 0 ∧ ∃ t, F p t = r}
  let S := Algebra.adjoin K0 s
  have hm {p} (hp : p ≠ 0) (t) : F p t ∈ S :=
    Algebra.subset_adjoin ⟨_, hp, t, rfl⟩
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin K0 (by
    rintro _ ⟨p,hp,t,rfl⟩ _ ⟨q,hq,u,rfl⟩ _
    exact (h.commute hp hq t u).eq)
  let G (i : n) (t : P) : S := ⟨F (axZ i) t, hm (axZ_ne i) t⟩
  let φ := S.val.toLinearMap
  obtain ⟨L,hL⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have pair (i) : IsPair (G i) := {
    commute := fun x y => mul_comm (G i x) (G i y)
    deck := fun x _ hl => Subtype.ext ((h.pair (axZ_ne i)).deck x hl)
    relation := fun u M => by
      have e (x y) : (M.comp L) (F (axZ i) x * F (axZ i) y) = M (G i x * G i y) :=
        congrArg M (LinearMap.congr_fun hL (G i x * G i y))
      simpa only [e] using (h.pair (axZ_ne i)).relation u (M.comp L)
  }
  obtain ⟨E,hE⟩ := couples_comm (F := G) pair
  use (fun W => φ.comp (E W))
  exact {
    one := congrArg φ hE.one
    theta := fun i t => congrArg φ (hE.theta i t)
    mul := fun hw hv _ _ hf hg => congrArg φ (hE.mul hw hv hf hg)
    commute := fun W f V g => congrArg φ (mul_comm (E W f) (E V g))
    cross := fun hp t W f => congrArg φ (mul_comm (⟨_,hm hp t⟩ : S) (E W f))
  }

end OAI.NumberTheory.Langlands.ED.Code
