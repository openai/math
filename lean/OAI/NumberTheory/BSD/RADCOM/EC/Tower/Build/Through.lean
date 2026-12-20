module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Framed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.DivFilter
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Compatible points through any point at any level

Two uses of extension into divisible groups:
1. building compatible ordinary points,
2. extending the multiplicative trivialization.

For the second, we build a character on families of lines. On families with
rigid sections evaluating to a fixed scalar eventually, we require the
character to be this scalar. This is a character on a subgroup, by uniqueness
of rigid sections. The extension to all families respects eventual equality.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

open CategoryTheory AG AG.Space Filter

variable {G : Type*} [AddCommGroup G] {D n : ℕ}

private lemma baer (h : ∀ n : ℕ, 0 < n → Function.Surjective ((n • ·) : G → G)) :
    Module.Baer ℤ G := by
  let := divisibleByOfSMulRightSurj G ℕ (fun hn => h _ (Nat.pos_of_ne_zero hn))
  let := AddGroup.divisibleByIntOfDivisibleByNat G
  exact Module.Baer.of_divisible G

private lemma through (h : Module.Baer ℤ G) (hD : 0 < D) (x : G) :
    ∃ q : ℕ → G, q D = x ∧ ∀ d n : ℕ, 0 < d → 0 < n → n • q (d*n) = q d := by
  let f : ℤ →+ G := .mk' (· • x) (fun _ _ => add_smul _ _ _)
  obtain ⟨g,hg⟩ := h.extension_property_addMonoidHom (Int.castAddHom ℚ)
    Int.cast_injective f
  refine ⟨fun d => g ((D:ℚ) / d), ?_, ?_⟩
  · have : g (↑(1:ℤ)) = (1:ℤ) • x := DFunLike.congr_fun hg 1
    rwa [Int.cast_one, one_smul, ← div_self (Nat.cast_ne_zero.mpr hD.ne' : (D:ℚ) ≠ 0)] at this
  · intro d n _ hn
    rw [← map_nsmul, Nat.cast_mul, nsmul_eq_mul, ← div_div]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private lemma extend {H : Type*} [AddCommGroup H] (h : Module.Baer ℤ G)
    (R : H → G → Prop) (zero : R 0 0)
    (add : ∀ a b x y, R a x → R b y → R (a+b) (x+y))
    (neg : ∀ a x, R a x → R (-a) (-x))
    (uniq : ∀ a x y, R a x → R a y → x = y) :
    ∃ f : H →+ G, ∀ a x, R a x → f a = x := by
  let S : AddSubgroup (H × G) :=
    { carrier := {p | R p.1 p.2}
      zero_mem' := zero
      add_mem' := add _ _ _ _
      neg_mem' := neg _ _ }
  let i : S →+ H := (AddMonoidHom.fst _ _).comp S.subtype
  have hi : Function.Injective i := by
    rintro ⟨⟨a,x⟩,ha⟩ ⟨⟨b,y⟩,hb⟩ (rfl : a = b)
    cases uniq a x y ha hb
    rfl
  obtain ⟨f,hf⟩ := h.extension_property_addMonoidHom i hi
    ((AddMonoidHom.snd _ _).comp S.subtype)
  exact ⟨f,fun a x hax => DFunLike.congr_fun hf ⟨(a,x),hax⟩⟩

variable {K : Type} [Field K] {X : Space K} [X.Group]

private lemma units_baer (K : Type) [Field K] [IsAlgClosed K] :
    Module.Baer ℤ (Additive Kˣ) := by
  apply baer
  intro n hn u
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : K) hn
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact u.toMul.ne_zero (hx.symm.trans (zero_pow hn.ne'))
  refine ⟨Additive.ofMul (Units.mk0 x hx0), Additive.toMul.injective (Units.ext ?_)⟩
  change (↑((Units.mk0 x hx0) ^ n) : K) = _
  rw [Units.val_pow_eq_pow_val]
  exact hx

private def Test (q : ℕ → X (.self K)) (L : ℕ → Line X) (x : K) : Prop :=
  ∀ᶠ d in divFilter, ∃ s, (L d).Rigid 0 s ∧ s (q d) = x

private lemma exists_character [X.ProperConnected] [IsAlgClosed K] (q : ℕ → X (.self K)) :
    ∃ f : (ℕ → Line X) →+ Additive Kˣ,
      ∀ L x, Test q L x → ((f L).toMul : K) = x := by
  suffices ∃ f : (ℕ → Line X) →+ Additive Kˣ, ∀ L (u : Additive Kˣ), Test q L (u.toMul : K) → f L = u by
    obtain ⟨f,hf⟩ := this
    refine ⟨f, fun L x hx => ?_⟩
    obtain ⟨d,s,hs,e⟩ := Eventually.exists hx
    have hu : IsUnit x := e ▸ hs.isUnit.map (Fn.eval (q d))
    rw [hf L (Additive.ofMul hu.unit) hx]
    rfl
  refine extend (units_baer K) (fun L u => Test q L (u.toMul : K)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => ⟨1,.one,rfl⟩
  · intro L M u v hx hy
    refine (Eventually.and hx hy).mono ?_
    rintro d ⟨⟨s,hs,e⟩,⟨t,ht,e'⟩⟩
    refine ⟨_,hs.mul ht, ?_⟩
    change s (q d) * t (q d) = _
    rw [e,e']
    rfl
  · intro L u hx
    refine Eventually.mono hx ?_
    rintro d ⟨s,hs,e⟩
    let v := hs.isUnit.unit
    refine ⟨_, Line.Rigid.inv (u := v) hs, ?_⟩
    apply u.toMul.isUnit.mul_left_cancel
    rw [show (-u).toMul = u.toMul⁻¹ from rfl, Units.mul_inv, ← e]
    exact congrArg (Fn.eval (q d)) (Units.mul_inv v)
  · intro L u v hx hy
    obtain ⟨d,⟨s,hs,e⟩,t,ht,e'⟩ := (Eventually.and hx hy).exists
    cases hs.unique ht
    exact Additive.toMul.injective (Units.ext (e.symm.trans e'))

private lemma character_congr {q : ℕ → X (.self K)}
    {f : (ℕ → Line X) →+ Additive Kˣ}
    (hf : ∀ L x, Test q L x → ((f L).toMul : K) = x)
    {L M} (e : L =ᶠ[divFilter] M) : f L = f M := by
  rw [← sub_eq_zero, ← map_sub]
  apply Additive.toMul.injective
  apply Units.ext
  change _ = 1
  apply hf
  refine e.mono fun d hd => ?_
  rw [Pi.sub_apply, hd, sub_self]
  exact ⟨1,.one,rfl⟩

/-- Through an arbitrary ordinary point at an arbitrary positive level. -/
public lemma compatible_through [X.ProperConnected] [IsAlgClosed K]
    (h : ∀ n : ℕ, 0 < n → Function.Surjective ((n • ·) : X (.self K) → X (.self K)))
    (hD : 0 < D) (x : X (.self K)) :
    ∃ p : Compatible X, (p.get D hD).val = x := by
  obtain ⟨q,hq,hcompat⟩ := through (baer h) hD x
  obtain ⟨f,hf⟩ := exists_character q
  let trans (d : ℕ) (L : Line X) (m : ℕ) := L.pull ((m / d) • 𝟙 X)
  let get (d : ℕ) (hd : 0 < d) : Framed X :=
    { val := q d
      basis L := (f (trans d L)).toMul
      basis_add := by
        intro L M
        have e : trans d (L + M) = trans d L + trans d M := funext fun _ => Line.pull_add ..
        rw [e, map_add]
        rfl
      basis_rigid := by
        intro L s hs
        apply hf
        refine ((divFilter.eventually_dvd hd).and divFilter.eventually_pos).mono ?_
        rintro _ ⟨⟨n,rfl⟩,hpos⟩
        unfold trans
        rw [Nat.mul_div_cancel_left _ hd]
        refine ⟨_, hs.comap _ ((Hom.Additive.id.nsmul n).zero_comp), ?_⟩
        exact congrArg (fun z => s z) (hcompat d n hd (Nat.pos_of_mul_pos_left hpos)) }
  refine ⟨⟨get, ?_⟩,hq⟩

  intro d n hd hn
  refine Framed.ext (hcompat d n hd hn).symm ?_
  intro L
  suffices f (trans d L) = f (trans (d*n) (L.pull (n • 𝟙 X))) from
    congrArg (fun v : Additive Kˣ => (v.toMul : K)) this
  apply character_congr hf
  refine (divFilter.eventually_dvd (Nat.mul_pos hd hn)).mono ?_
  rintro _ ⟨m,rfl⟩
  change L.pull _ = L.pull ((((d*n*m)/(d*n)) • 𝟙 X) ≫ (n • 𝟙 X))
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hd hn), mul_assoc, Nat.mul_div_cancel_left _ hd,
    Hom.comp_nsmul, Category.comp_id, mul_smul]

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
