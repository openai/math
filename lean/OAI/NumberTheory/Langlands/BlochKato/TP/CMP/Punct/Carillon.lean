module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Chime.Bell.Overtone
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Color beats and arithmetic inputs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Function Chime

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

def Rings (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K] (ℓ : ℕ) :=
  ∃ (b : Finset (Place ℚ)) (v : Place ℚ), v ∈ b ∧
    ∀ {M : Coef} {a : Dye M}, a.Tate ℓ 1 →
      ∃ H : Hue a ℓ, (∀ w, w ∉ b → ∃ O : Octave K w, O.Sings H.χ) ∧
        (∃ (O : Octave K v) (s : ProfileInk H), O.Sings H.χ ∧ O.Tick s.pulse ∧ O.Trill s.κ)

namespace Chime

variable {ℓ : ℕ} [Fact ℓ.Prime] {v : FinPlace ℚ}

/-- Local arithmetic at good places. -/
def Tuned (ℓ : ℕ) [Fact ℓ.Prime] (v : FinPlace ℚ) :=
  (∃ φ : (pale ℓ).range, φ.val.val = v.p.val ∧
    ∀ (f : ClosureHom ℚ v.Comp) (w : LocalWeil v.Comp),
      pale ℓ (f.galMap (LocalWeil.toGalois _ w)) =
        φ.val ^ (LocalWeil.degree _ w).toAdd) ∧
  (∀ (p : ℕ), p = v.p.val → ∀ B : Bell ℓ p,
    ∃ g, pale ℓ g = 1 ∧ g B.α ≠ B.α)

variable [StabProjection K] (res : Bell.Residues)

abbrev shade (ℓ : ℕ) [Fact ℓ.Prime] := (pale ℓ).rangeRestrict

include res in
theorem beat {φ : (pale ℓ).range}
    (hp : ∀ (f : ClosureHom ℚ v.Comp) (w : LocalWeil v.Comp),
      pale ℓ (f.galMap (LocalWeil.toGalois _ w)) = φ.val ^ (LocalWeil.degree _ w).toAdd)
    (x : PlacePt K) (h : x.rational = v) (a b : TimeGroup K) (e : a • x = b • x) :
    ∃ n : ℤ, b.1.toAdd = a.1.toAdd + n * v.toPlace.period ∧
      shade ℓ (GalCompact.gal K b.2) = shade ℓ (GalCompact.gal K a.2) * φ ^ n := by
  obtain ⟨P,rfl⟩ := Prolong.exists_pt (.id ℚ) v x h
  let z : P.D := ⟨(ZF.rational K (.id ℚ)).symm (a⁻¹ * b), by
    change (a⁻¹ * b) • P.pt = P.pt
    rw [mul_smul,← e,inv_smul_smul]⟩
  refine ⟨(LocalWeil.degree _ (P.toWeil z)).toAdd, ?_, ?_⟩
  · rw [Place.finite_period,← res v,← LocalWeil.ntime_apply_na,P.ntime_toWeil]
    change _ = _ + (a.1⁻¹ * b.1).toAdd
    simp
  rw [← inv_mul_eq_iff_eq_mul,← map_inv,← map_inv,← map_mul,← map_mul]
  apply Subtype.ext
  change pale ℓ ((TimeGroup.gal K) ((ZF.subtype _ _) z.val)) = φ.val ^ _
  rw [← ZF.galMap_gal, ClosureHom.id_galMap_apply,← P.galMap_toGal,
    ← P.toGalois_toWeil z]
  exact hp _ _

include res in
private theorem octave
    (two : v.p.val ≠ 2) (ne : v.p.val ≠ ℓ) (t : Tuned ℓ v) :
    ∃ O : Octave K v, O.Sings (χ ℓ) ∧
      (∀ p, p = v.p.val → ∀ f : Pulse ℓ p, O.Tick fun g => f.f (pale ℓ g)) ∧
      (∀ p, p = v.p.val → ∀ B : Bell ℓ p, O.Trill B.κ) := by
  classical
  obtain ⟨⟨φ,hp,h⟩,j⟩ := t
  have pr := v.p.prop
  let O : Octave K v := {
    G := (pale ℓ).range
    finite := Fintype.ofFinite _
    color := shade ℓ
    lc := by
      rw [IsLocallyConstant.iff_exists_open]
      intro g
      obtain ⟨S,o,m,c⟩ := (IsLocallyConstant.iff_exists_open _).mp (pale_lc ℓ) g
      exact ⟨S,o,m,fun g' h' => Subtype.ext (c g' h')⟩
    onto := MonoidHom.rangeRestrict_surjective _
    φ := φ
    beat := beat res h
    pos := Place.finite_period_pos _
    p := v.p.val
    freq := by rw [Place.finite_period,v.q_rat,Real.exp_log (Nat.cast_pos.mpr pr.pos)]
    odd := pr.odd_of_ne_two two }
  refine ⟨O,⟨(Nat.coprime_primes pr Fact.out).mpr ne,
    (fade ℓ).comp (pale ℓ).range.subtype, fun _ => rfl⟩, ?_, ?_⟩
  · rintro p rfl f
    exact ⟨fun (a : (pale ℓ).range) => f.f a.val, fun _ _ => f.mul _ _,
      f.one _ hp, fun _ => rfl⟩
  rintro p rfl B
  have key : ∀ a, O.color a = 1 → pale ℓ a = 1 := fun a h => congrArg Subtype.val h
  refine ⟨B.κ_lc, fun a b e _ => B.adds (key a e) b, ?_, ?_⟩
  · obtain ⟨g,t,r⟩ := j _ rfl B
    intro c
    obtain ⟨m,i,k⟩ := B.all t r c
    exact ⟨m,Subtype.ext i,k⟩
  · obtain ⟨E,i,r⟩ := B.sharpen (K := K) v res rfl
    exact ⟨E,fun _ _ h h' => i _ _ (key _ h) (key _ h'),r⟩

set_option backward.isDefEq.respectTransparency.types false in
include res in
theorem rings (tune : ∀ v : FinPlace ℚ, v.p.val ≠ ℓ → Tuned ℓ v) : Rings K ℓ := by
  classical
  obtain ⟨p,lt,pr,⟨f⟩⟩ := pick ℓ
  obtain ⟨B⟩ := ring_bell ℓ pr.pos
  have lp := (Fact.out (p := ℓ.Prime))
  let v := FinPlace.ratEquiv.symm ⟨p,pr⟩
  let two : Nat.Primes := ⟨2,Nat.prime_two⟩
  let l : Nat.Primes := ⟨ℓ,lp⟩
  let bad : Finset (Place ℚ) := insert v.toPlace
    ((({two,l} : Finset Nat.Primes).image fun x => (FinPlace.ratEquiv.symm x).toPlace) ∪
      Finset.univ.image Place.infinite)
  refine ⟨bad,v,Finset.mem_insert_self .., fun t => ⟨hue ℓ t, ?_, ?_⟩⟩
  · intro w hw
    cases w with
    | infinite w => exact (hw (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)))).elim
    | finite w =>
      have n : w.p ∉ ({two,l} : Finset Nat.Primes) := fun h => hw (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w.p,h,congrArg Place.finite
          (FinPlace.ratEquiv.symm_apply_apply w)⟩)))
      have e : w.p.val ≠ 2 := fun g => n (Finset.mem_insert.mpr (.inl (Subtype.ext g)))
      have i : w.p.val ≠ ℓ := fun g =>
        n (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext g)))
      obtain ⟨O,h,-⟩ := octave (K := K) res e i (tune w i)
      exact ⟨O,h⟩
  · have z : v.p.val = p := by simp [v]
    have e : ℓ < v.p.val := z ▸ lt
    obtain ⟨O,h,i,j⟩ := octave (K := K) res
      (lp.two_le.trans_lt e).ne' e.ne' (tune v e.ne')
    exact ⟨O,profile B f t,h,i _ z.symm f,j _ z.symm B⟩

end Chime
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
