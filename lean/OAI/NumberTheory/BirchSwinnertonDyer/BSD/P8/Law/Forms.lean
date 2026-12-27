module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Format
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Profile

/-!
# Forms on relation spaces
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set


/-- Symmetric forms. -/
@[expose] def symmetricForms (p : Nat.Primes) (M : Type*) [AddCommGroup M] [Module (ZMod p.val) M] :
    Submodule (ZMod p.val) (M →ₗ[ZMod p.val] M →ₗ[ZMod p.val] ZMod p.val) where
  carrier := {b | ∀ x y, b x y = b y x}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb x y := congrArg₂ (· + ·) (ha x y) (hb x y)
  smul_mem' k _ ha x y := congrArg (k • ·) (ha x y)

namespace symmetricForms

variable {p : Nat.Primes} {M : Type*} [AddCommGroup M] [Module (ZMod p.val) M]

theorem exists_extension {K : Submodule (ZMod p.val) M} (b : symmetricForms p K) :
    ∃ c : symmetricForms p M, ∀ x y : K, c.val x y = b.val x y := by
  obtain ⟨g,h⟩ := LinearMap.exists_extend (LinearMap.id : K →ₗ[ZMod p.val] K)
  have h' (x : K) : g x = x := DFunLike.congr_fun h x
  refine ⟨⟨b.val.compl₁₂ g g, fun x y => b.property (g x) (g y)⟩, fun x y => ?_⟩
  change b.val (g x) (g y) = _
  rw [h', h']

end symmetricForms

namespace Forms

variable {p : Nat.Primes} {A : AV ℚ}
    {K : Submodule (ZMod p.val) (A.ShortMW p.val)}
    {R : A.spec.rational → Prop} (h : ∀ x, R x ↔ Modn.mk p.val x ∈ K)

open Classical in
def pad (b : symmetricForms p K) : Form A.spec p R where
  value x y := if hx : Modn.mk p.val x ∈ K then
      if hy : Modn.mk p.val y ∈ K then b.val ⟨_, hx⟩ ⟨_, hy⟩ else 0
    else 0
  symm x y := by
    split_ifs <;> first | rfl | exact b.property _ _
  add x y z hx hy := by
    have hx := (h x).mp hx
    have hy := (h y).mp hy
    simp only [map_add, hx, hy, K.add_mem hx hy, dite_true]
    split
    · rename_i hz
      exact DFunLike.congr_fun (map_add b.val ⟨_, hx⟩ ⟨_, hy⟩) ⟨_, hz⟩
    · simp
  kills x y := by
    simp [Modn.nsmul_eq_zero]
    exact fun hy => DFunLike.congr_fun (map_zero b.val) ⟨_, hy⟩
  pad x y hx := _root_.dite_eq_right (mt (h x).mpr hx)

theorem pad_eq (b : symmetricForms p K) (x y)
    (hx : Modn.mk p.val x ∈ K) (hy : Modn.mk p.val y ∈ K) :
    (pad h b).value x y = b.val ⟨_, hx⟩ ⟨_, hy⟩ := by
  dsimp only [pad]
  erw [_root_.dite_eq_left hx, _root_.dite_eq_left hy]
  rfl

theorem pad_injective : Injective (pad h) := by
  intro b c e
  refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  obtain ⟨x,rfl⟩ := Modn.mk_surjective p.val x
  obtain ⟨y,rfl⟩ := Modn.mk_surjective p.val y
  rw [←pad_eq h, ←pad_eq h, e]

theorem ext {E : Points ℚ} {S} {b c : Form E p S}
    (h : ∀ x y, S x → S y → b.value x y = c.value x y) :
    b = c := by
  have v : b.value = c.value := by
    funext x y
    by_cases hx : S x
    · by_cases hy : S y
      · exact h x y hx hy
      · rw [b.symm, c.symm, b.pad _ _ hy, c.pad _ _ hy]
    · rw [b.pad _ _ hx, c.pad _ _ hx]
  cases b; cases c; congr

theorem pad_surjective : Surjective (pad h) := by
  intro b
  have resp (x y z : A.spec.rational) (hy : R y) (e : Modn.mk p.val x = Modn.mk p.val y) :
      b.value x z = b.value y z := by
    obtain ⟨u, hu⟩ := (Modn.mk_eq_mk ..).mp e
    have hu' : R (p.val • u) := (h _).mpr <| by simp [Modn.nsmul_eq_zero]
    rw [← sub_add_cancel x y, ←hu, b.add _ _ _ hu' hy, b.kills, zero_add]
  choose a ha using fun x : K => Modn.mk_surjective p.val x.val
  have hr (x : K) : R (a x) := (h _).mpr <| by erw [ha x]; exact x.property
  let B (x y : K) := b.value (a x) (a y)
  have sym (x y : K) : B x y = B y x := b.symm _ _
  have add (x y z : K) : B (x+y) z = B x z + B y z := by
    unfold B
    rw [←b.add _ _ _ (hr _) (hr _)]
    refine (resp _ _ _ (hr _) ?_).symm
    rw [map_add]
    exact (congrArg₂ (· + ·) (ha x) (ha y)).trans (ha (x+y)).symm
  let row (x : K) :=
    (AddMonoidHom.mk' (B x) fun y z => by rw [sym, add, sym y, sym z]).toZModLinearMap p.val
  let c := (AddMonoidHom.mk' row fun x y => LinearMap.ext (add x y)).toZModLinearMap p.val
  refine ⟨⟨c, sym⟩, ext (fun x y hx hy => ?_)⟩
  rw [pad_eq h _ _ _ ((h _).mp hx) ((h _).mp hy)]
  let X : K := ⟨_, (h x).mp hx⟩
  let Y : K := ⟨_, (h y).mp hy⟩
  change b.value (a X) (a Y) = b.value x y
  rw [resp _ _ _ hx (ha X), b.symm x (a Y), resp _ _ _ hy (ha Y), b.symm y x]

include h in
theorem card : Nat.card (Form A.spec p R) = Nat.card (symmetricForms p K) :=
  (Nat.card_congr <| Equiv.ofBijective _ ⟨pad_injective h, pad_surjective h⟩).symm

end Forms

open Classical in
/-- Profile form at f on an identified relation space K. Zero fallback. -/
def profile {p : Nat.Primes} {A : AV ℚ} {P : Biext A.toGS A.toGS}
    (t : A.LiftProfile P p.val)
    (K : Submodule (ZMod p.val) (A.ShortMW p.val)) (f : GalAbs ℚ) :
    symmetricForms p K :=
  if h : A.relators p.val f = K then h ▸ (⟨t.form f, fun _ _ => t.symm ..⟩ :
    symmetricForms p (A.relators p.val f)) else 0

variable {p : Nat.Primes} {A : AV ℚ} {P : Biext A.toGS A.toGS}
    (t : A.LiftProfile P p.val)
    (K : Submodule (ZMod p.val) (A.ShortMW p.val)) (f : GalAbs ℚ)

theorem profile_val (h : A.relators p.val f = K) (x y : K) :
    (profile t K f).val x y = t.c f x y := by
  subst K
  rw [profile, _root_.dite_eq_left rfl]
  rfl

theorem nondegenerate_iff (h : A.relators p.val f = K) :
    t.Nondegenerate f ↔ LinearMap.Nondegenerate (profile t K f).val := by
  subst K
  rw [profile, _root_.dite_eq_left rfl]
  exact t.nondegenerate_iff

theorem profile_conj (σ : GalAbs ℚ) :
    profile t K (σ*f*σ⁻¹) = (cycMod ℚ p.val σ).val • profile t K f := by
  by_cases h : A.relators p.val f = K
  · refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    change _ = (cycMod ℚ p.val σ).val * (profile t K f).val x y
    rw [profile_val t K f h, profile_val _ _ _ ((A.relators_conj ..).trans h), t.conj]
  · rw [profile, _root_.dite_eq_right (by simpa [A.relators_conj] using h), profile, _root_.dite_eq_right h, smul_zero]

theorem lc_profile : IsLocallyConstant (profile t K) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro f
  filter_upwards [(A.lc_relators p.val).eventually_eq f, t.locallyConstant.eventually_eq f]
    with g hk he
  by_cases h : A.relators p.val f = K
  · refine Subtype.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    rw [profile_val _ _ _ (hk.trans h), profile_val _ _ _ h, he]
  · rw [profile, _root_.dite_eq_right (by rwa [hk]), profile, _root_.dite_eq_right h]

variable {K} {R : A.spec.rational → Prop}

theorem pad_profile_iff (h : ∀ x, R x ↔ Modn.mk p.val x ∈ K)
    (hf : A.relators p.val f = K) (b : Form A.spec p R) (k : ZMod p.val) :
    Forms.pad h (k • profile t K f) = b ↔
      ∀ x y, R x → R y → b.value x y = k * t.c f (Modn.mk p.val x) (Modn.mk p.val y) := by
  have e (x y) (hx : R x) (hy : R y) :
      (Forms.pad h (k • profile t K f)).value x y =
        k * t.c f (Modn.mk p.val x) (Modn.mk p.val y) := by
    rw [Forms.pad_eq _ _ _ _ ((h x).mp hx) ((h y).mp hy)]
    exact congrArg (k * ·) (profile_val t K f hf _ _)
  exact ⟨by rintro rfl; exact e, fun a => Forms.ext
    (fun x y hx hy => (e x y hx hy).trans (a x y hx hy).symm)⟩

theorem nonsingular_profile (h : ∀ x, R x ↔ Modn.mk p.val x ∈ K)
    (hf : A.relators p.val f = K) (k : ZMod p.val) (hk : k ≠ 0) :
    (Forms.pad h (k • profile t K f)).Nonsingular ↔ t.Nondegenerate f := by
  subst K
  have e := (pad_profile_iff t f h rfl _ k).mp rfl
  constructor
  · intro ns x hx he
    obtain ⟨x,rfl⟩ := Modn.mk_surjective p.val x
    rw [Modn.mk_eq_zero]
    have hr := (h x).mpr hx
    refine ns x hr (fun y hy => ?_)
    erw [e x y hr hy, he _ ((h y).mp hy), mul_zero]
  · intro nd x hx he
    rw [← Modn.mk_eq_zero]
    refine nd _ ((h x).mp hx) (fun y hy => ?_)
    obtain ⟨y,rfl⟩ := Modn.mk_surjective p.val y
    have hr := (h y).mpr hy
    exact (mul_eq_zero.mp ((e x y hx hr).symm.trans (he y hr))).resolve_left hk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
