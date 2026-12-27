module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ExtQ.Flare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeoTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Project

/-!
# Twin extensions

Start with a short exact sequence of Cords and pull-push data:
$$
 D→C→Z, \qquad a : 𝟙 → Z, \qquad d : D → V.
$$
Under honesty hypotheses produce a twin (extension with the two
readouts). It represents the push of the pullback. We track lifts
of one through the sequence, both at the Hodge filtration and at
each finite prime, with formulas for imaginary parts / Galois
discrepancies. We don't yet try to upgrade to full realizations;
this can be done later for appropriate twins coming from paths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open Plate ExtQ Cord Function
open scoped TensorProduct

/-- One and the same extension, for two readouts. -/
structure Twin (V : Cord meshQ) where
  U : Cord meshQ
  i : V.space →ₗ[ℚ] U.space
  p : U.space →ₗ[ℚ] ℚ
  seq : V.SeqQ U (unit meshQ) i p
  honest : U.Honest

/-- Twins extending the unit by $H^1(Y)(m)$. -/
abbrev OneTwin (Y : QP ℚ) (m : ℕ) :=
  Twin (Y.cordOne.twist m)

namespace Twin

variable {V : Cord meshQ} (T : Twin V)

/-- Its filtered lift has imaginary row value $w$. -/
def Glows (l : V.space →ₗ[ℚ] ℚ) (w : ℂ) : Prop :=
  ∃ u ∈ T.U.hodge.F 0, T.p.baseChange ℂ u = emb ℂ 1 ∧
    ∃ b, imag u = T.i.baseChange ℂ b ∧ BC.row l b = w

/-- There is a lift at ℓ with discrepancy $z$. -/
def HasLift (ℓ : Nat.Primes) (z : GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] V.space) : Prop :=
  ∃ u, T.p.baseChange _ u = emb _ 1 ∧ ∀ g, T.U.gal ℓ g u - u = T.i.baseChange _ (z g)

/-- Recipe transferring lifts on a sequence through pull-push. -/
structure Recipe (D C Z : Cord meshQ)
    (i : D.space →ₗ[ℚ] C.space) (q : C.space →ₗ[ℚ] Z.space)
    (a : ℚ →ₗ[ℚ] Z.space) (d : D.space →ₗ[ℚ] V.space) : Prop where
  arch {x b} : x ∈ C.hodge.F 0 →
    q.baseChange ℂ x = emb ℂ (a 1) →
    imag x = i.baseChange ℂ b →
    ∃ u ∈ T.U.hodge.F 0, T.p.baseChange ℂ u = emb ℂ 1 ∧
      imag u = T.i.baseChange ℂ (d.baseChange ℂ b)
  gal (ℓ : Nat.Primes) {x} {b : GalAbs ℚ → ℚ_[ℓ.val] ⊗[ℚ] D.space} :
    q.baseChange ℚ_[ℓ.val] x = emb _ (a 1) →
    (∀ g, C.gal ℓ g x - x = i.baseChange _ (b g)) →
    T.HasLift ℓ (fun g ↦ d.baseChange _ (b g))

private lemma exists_seq {D : Cord meshQ} (ξ : (unit meshQ).Ext D) :
    ∃ (P : Cord meshQ) (j : D.space →ₗ[ℚ] P.space) (p : P.space →ₗ[ℚ] ℚ)
      (s : D.SeqQ P (unit meshQ) j p), ξ = s.cls := by
  obtain ⟨P, j, p, s, h⟩ := ξ.exists_seq
  exact ⟨P, j (), p (), s, h⟩

variable {D C Z P : Cord meshQ}
    {i : D.space →ₗ[ℚ] C.space} {q : C.space →ₗ[ℚ] Z.space}
    {a : ℚ →ₗ[ℚ] Z.space}

section Pull

variable {m : P.space →ₗ[ℚ] C.space}
    {j : D.space →ₗ[ℚ] P.space} {p : P.space →ₗ[ℚ] ℚ}

private lemma pull_F
    (hm : P.HomQ C m) (hp : P.HomQ (unit meshQ) p)
    (hc : C.Honest) (hu : P.Honest) (hi : Injective (m.prod p))
    {u} (hf : m.baseChange ℂ u ∈ C.hodge.F 0) :
    u ∈ P.hodge.F 0 := by
  have hz := hc.prod honest_unit
  have h := ((hm.prod hp).filteredQ hu hz).reflects
    hu.mh.good hz.mh.good ((BC.injective_bc ℂ).mpr hi)
  apply (h.f _ _).mp
  have e : m.prod p = LinearMap.inl .. ∘ₗ m + LinearMap.inr .. ∘ₗ p := by
    ext x <;> simp
  rw [e, LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
  refine add_mem (((C.hom_inl (unit meshQ)).filteredQ hc hz).f _ hf)
    (((C.hom_inr (unit meshQ)).filteredQ honest_unit hz).f _ ?_)
  rw [(mh_unit placeQ ()).eq]
  simp [Hodge.tate, Hodge.spot]

variable (s : D.SeqQ C Z i q) (t : D.SeqQ P (unit meshQ) j p)
include s t

private lemma pull_inj (hj : ∀ x, m (j x) = i x) :
    Injective (m.prod p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  obtain ⟨x, rfl⟩ := (t.ex () u).mp (congrArg Prod.snd h)
  have : x = 0 := s.inj () (by rw [map_zero, ← hj]; exact congrArg Prod.fst h)
  rw [this, map_zero]

variable {K : Type} [Field K] [CharZero K]

private lemma pull_lift (hj : ∀ x, m (j x) = i x) (hq : ∀ u, q (m u) = a (p u))
    {x} (hx : q.baseChange K x = emb K (a 1)) :
    ∃ u, m.baseChange K u = x ∧ p.baseChange K u = emb K 1 := by
  obtain ⟨u, hu⟩ := t.bc_surj K () (emb K (1 : ℚ))
  have e : q.baseChange K (m.baseChange K u) = emb K (a 1) := by
    erw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show q ∘ₗ m = a ∘ₗ p from LinearMap.ext hq,
      LinearMap.baseChange_comp, LinearMap.comp_apply, hu, baseChange_emb]
  obtain ⟨d, hd⟩ := (s.bc_ex K () (x - m.baseChange K u)).mp (by rw [map_sub, hx, e, sub_self])
  refine ⟨j.baseChange K d + u, ?_, ?_⟩
  · rw [map_add, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show m ∘ₗ j = i from LinearMap.ext hj, hd, sub_add_cancel]
  · erw [map_add, t.bc_zero K (), zero_add, hu]
    rfl

private lemma pull_discrepancy (hj : ∀ x, m (j x) = i x) {u b}
    (hm : m.baseChange K u = i.baseChange K b) (hp : p.baseChange K u = 0) :
    u = j.baseChange K b := by
  obtain ⟨x, rfl⟩ := (t.bc_ex K () u).mp hp
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show m ∘ₗ j = i from LinearMap.ext hj] at hm
  exact congrArg _ (s.bc_inj K () hm)

end Pull

private lemma pull (s : D.SeqQ C Z i q) (ha : (unit meshQ).HomQ Z a) (hc : C.Honest) :
    ∃ T : Twin D, T.seq.cls = ha.pull s.cls ∧ T.Recipe D C Z i q a LinearMap.id := by
  obtain ⟨P, j, p, t, ht⟩ := exists_seq (ha.pull s.cls)
  obtain ⟨m, hm, hj, hq⟩ := (t.cls_eq_pull_iff s ha).mp ht.symm
  have hi := pull_inj s t (hj ())
  have hu := (hc.prod honest_unit).of_injective (hm.prod t.right) hi
  refine ⟨⟨_, _, _, t, hu⟩, ht.symm, ?_, ?_⟩
  · intro x b hf hx hb
    obtain ⟨u, rfl, h⟩ := pull_lift s t (hj ()) (hq ()) hx
    refine ⟨u, pull_F hm t.right hc hu hi hf, h, ?_⟩
    rw [LinearMap.baseChange_id, LinearMap.id_apply]
    exact pull_discrepancy s t (hj ())
      (by rw [baseChange_imag, hb])
      (by rw [baseChange_imag, h, imag_emb])
  · intro ℓ x b hx hb
    obtain ⟨u, rfl, h⟩ := pull_lift s t (hj ()) (hq ()) hx
    rw [LinearMap.baseChange_id]
    refine ⟨u, h, fun g ↦ pull_discrepancy s t (hj ()) ?_ ?_⟩
    · rw [map_sub, hm.gal hu hc]
      exact hb g
    · erw [map_sub, t.right.gal hu honest_unit, (flight_unit placeQ ℓ g (joinsQ g)).eq,
        LinearMap.id_apply, sub_self]

theorem exists_twin {d : D.space →ₗ[ℚ] V.space}
    (s : D.SeqQ C Z i q) (ha : (unit meshQ).HomQ Z a) (hd : D.HomQ V d)
    (hc : C.Honest) (hv : V.Honest) :
    ∃ T : Twin V, T.seq.cls = hd.push (ha.pull s.cls) ∧ T.Recipe D C Z i q a d := by
  obtain ⟨P, hP, r⟩ := pull s ha hc
  rw [← hP]
  obtain ⟨U, j, p, t, ht⟩ := exists_seq (hd.push P.seq.cls)
  obtain ⟨m, hm, hj, hp⟩ := (P.seq.push_eq_cls_iff t hd).mp ht
  have hu : U.Honest := by
    refine (P.honest.prod hv).of_surjective (f := (m ()).coprod j) (hm.coprod t.left) ?_
    intro u
    obtain ⟨x, hx⟩ := P.seq.surj () (p u)
    obtain ⟨v, hv⟩ := (t.ex () (u - m () x)).mp (by erw [map_sub, hp, hx, sub_self])
    exact ⟨(x, v), by erw [LinearMap.coprod_apply, hv, add_sub_cancel]⟩
  have lift {K : Type} [Field K] [CharZero K] (u) :
      p.baseChange K ((m ()).baseChange K u) = P.p.baseChange K u := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show p ∘ₗ m () = P.p from LinearMap.ext (hp ())]
  have disc {K : Type} [Field K] [CharZero K] (b) :
      (m ()).baseChange K (P.i.baseChange K b) = j.baseChange K (d.baseChange K b) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      show m () ∘ₗ P.i = j ∘ₗ d from LinearMap.ext (hj ()),
      LinearMap.baseChange_comp, LinearMap.comp_apply]
  change P.U.HomQ U (m ()) at hm
  refine ⟨⟨_, _, _, t, hu⟩, ht.symm, ?_, ?_⟩
  · intro x b hf hx hb
    obtain ⟨u, hf, h, hb⟩ := r.arch hf hx hb
    refine ⟨_, (hm.filteredQ P.honest hu).f _ hf, (lift u).trans h, ?_⟩
    rw [← baseChange_imag, hb, LinearMap.baseChange_id]
    exact disc b
  · intro ℓ x b hx hb
    obtain ⟨u, h, hb⟩ := r.gal ℓ hx hb
    refine ⟨_, (lift u).trans h, fun g ↦ ?_⟩
    rw [← hm.gal P.honest hu, ← map_sub, hb, LinearMap.baseChange_id]
    exact disc _

end Twin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
