module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorCompare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Frobenius

/-!
# Coefficient calculation for twisting the regular representation

Functions on a finite group `G` carry left and right translations.
Modify an action by left translations, mixing in some right
translations through `H`. This modification washes out after
cotensoring with functions on `H`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Echo
open Modular.Auto Function

variable {p : Nat.Primes} {A B C G H : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

section

variable (a : A ≃+ (G → PMod p)) (b : B ≃+ (H → PMod p))

def register (i : G) : A →+ PMod p :=
  (Pi.evalAddMonoidHom _ i).comp a.toAddMonoidHom

def score : Cot p A B →+ (G → H → PMod p) :=
  .mk' (fun z i => b (z (register a i))) (fun z w => funext fun i => by
    rw [Cot.add_apply, map_add]; rfl)

theorem score_map (f : A →+ A) (g : B →+ B) (z : Cot p A B) (i i' : G) (j j' : H)
    (h : ∀ x, a (f x) i = a x i') (k : ∀ x, b (g x) j = b x j') :
    score a b (Cot.map p f g z) i j = score a b z i' j' := by
  have e : (register a i).comp f = register a i' := DFunLike.ext _ _ h
  change b (Cot.map p f g z (register a i)) j = _
  rw [Cot.map_apply, e, k]
  rfl

theorem score_injective : Injective (score a b) := by
  intro z w e
  have h : Cot.flip p A B z = Cot.flip p A B w := Cot.ext fun ψ => by
    apply a.injective
    ext i
    change register a i _ = register a i _
    rw [Cot.flip_pair, Cot.flip_pair]
    exact congrArg ψ (b.injective (congrFun e i))
  rw [← Cot.flip_flip z, ← Cot.flip_flip w, h]

theorem score_surjective [Finite H] (pa : primary p A) :
    Surjective (score a b) := by
  intro M
  let x := fun j => a.symm (fun i => M i j)
  let v : (A →+ PMod p) →+ B := b.symm.toAddMonoidHom.comp
    (.mk' (fun χ j => χ (x j)) (fun _ _ => rfl))
  have e (χ) : b (v χ) = fun j => χ (x j) := b.apply_symm_apply _
  obtain ⟨z, hz⟩ := Cot.of_reads v (Set.finite_range x).toFinset (fun _ _ => pa _)
    (fun χ h => b.injective (by
      rw [map_zero, e]
      exact funext fun j => h _ (by simp)))
  refine ⟨z, funext fun i => ?_⟩
  change b (z _) = _
  rw [hz, e]
  exact funext fun j => congrFun (a.apply_symm_apply (fun i => M i j)) i

end

variable {J : Type} [Group J] [Group G] [Group H]

/-- Twist left translations by right translations. -/
def mixed (r : J →* G) (ν : J →* H) (d : H →* G) : J →* Equiv.Perm G where
  toFun σ := {
    toFun := fun x => r σ * x * (d (ν σ))⁻¹
    invFun := fun x => (r σ)⁻¹ * x * d (ν σ)
    left_inv := by intro x; simp [mul_assoc]
    right_inv := by intro x; simp [mul_assoc] }
  map_one' := Equiv.ext (fun x => by simp)
  map_mul' := fun σ τ => Equiv.ext (fun x => by simp [mul_assoc])

theorem mixed_lc [TopologicalSpace J] {r : J →* G} {ν : J →* H}
    (hr : IsLocallyConstant (fun σ => r σ))
    (hv : IsLocallyConstant (fun σ => ν σ)) (d : H →* G) (i : G) :
    IsLocallyConstant (fun σ => mixed r ν d σ i) := by
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro σ
  filter_upwards [hr σ, hv σ] with τ er ev
  change r τ * i * (d (ν τ))⁻¹ = _
  rw [er, ev]
  rfl

theorem mixed_fix {r : J →* G} {ν : J →* H} (d : H →* G) {σ : J}
    (hr : r σ = 1) (hv : ν σ = 1) (i : G) :
    mixed r ν d σ i = i := by
  change r σ * i * (d (ν σ))⁻¹ = _
  simp [hr, hv]

/-- Coordinate change. -/
structure Retune (d : H →* G) (a : A ≃+ (G → PMod p))
    (b : B ≃+ (H → PMod p)) (c : C ≃+ (G → PMod p)) where
  iso : Cot p A B ≃+ Cot p C B
  read (z i j) : score c b (iso z) i j = score a b z (i * d j) j

namespace Retune
variable (d : H →* G) (a : A ≃+ (G → PMod p)) (b : B ≃+ (H → PMod p))
  (c : C ≃+ (G → PMod p))

theorem nonempty [Finite H] (pa : primary p A) (pc : primary p C) :
    Nonempty (Retune d a b c) := by
  let e := AddEquiv.ofBijective _ ⟨score_injective a b, score_surjective a b pa⟩
  let f := AddEquiv.ofBijective _ ⟨score_injective c b, score_surjective c b pc⟩
  let w : (G → H → PMod p) ≃+ (G → H → PMod p) := {
    toFun := fun z i j => z (i * d j) j
    invFun := fun z i j => z (i * (d j)⁻¹) j
    map_add' := fun _ _ => rfl
    left_inv := fun _ => funext fun i => funext fun j => by simp
    right_inv := fun _ => funext fun i => funext fun j => by simp }
  exact ⟨⟨(e.trans w).trans f.symm, fun z i j =>
    congrFun (congrFun (f.apply_symm_apply (w (e z))) i) j⟩⟩

variable {d a b c} (t : Retune d a b c)

theorem gal (r : J →* G) (ν : J →* H) (σ : J) {u : A →+ A} {v : B →+ B} {w : C →+ C}
    (ha : ∀ x i, a (u x) i = a x ((r σ)⁻¹ * i))
    (hb : ∀ x j, b (v x) j = b x ((ν σ)⁻¹ * j))
    (hc : ∀ x i, c (w x) i = c x ((mixed r ν d σ)⁻¹ i))
    (z : Cot p A B) :
    t.iso (Cot.map p u v z) = Cot.map p w v (t.iso z) := by
  apply score_injective c b
  funext i j
  rw [t.read, score_map a b u v z _ _ _ _ (fun x => ha x _) (fun x => hb x _),
    score_map c b w v _ _ _ _ _ (fun x => hc x _) (fun x => hb x _), t.read]
  exact congrArg (fun k => score a b z k ((ν σ)⁻¹ * j)) (by
    change (r σ)⁻¹ * (i * d j) = (r σ)⁻¹ * i * d (ν σ) * d ((ν σ)⁻¹ * j)
    simp [mul_assoc])

theorem step (tick : H) {u : A →+ A} {v : B →+ B}
    (ha : ∀ x i, a (u x) i = a x (i * d tick))
    (hb : ∀ x j, b (v x) j = b x (j * tick))
    (z : Cot p A B) :
    t.iso (Cot.map p u v z) = Cot.map p (.id C) v (t.iso z) := by
  apply score_injective c b
  funext i j
  rw [t.read, score_map a b u v z _ _ _ _ (fun x => ha x _) (fun x => hb x _),
    score_map c b (.id C) v _ i i _ _ (fun _ => rfl) (fun x => hb x _), t.read]
  rw [map_mul, mul_assoc]

end Retune
end BSD.Moon.Echo

namespace BSD.Moon.Echo
open Box Plate CategoryTheory

variable {X : Land} {p : Nat.Primes}

/-- Intertwining by a graded isomorphism. -/
def Tune {A B : Box X} (s : A ⟶ A) (t : B ⟶ B) : Prop :=
  ∃ u : A ⟶ B, Deg 0 u ∧ IsIso u ∧ s ≫ u = u ≫ t

variable {A B C : Box X} {s : A ⟶ A} {t : B ⟶ B} {w : C ⟶ C}

theorem Tune.symm : Tune s t → Tune t s := by
  rintro ⟨u, d, _, e⟩
  exact ⟨inv u, d.inv, inferInstance, by
    rw [← cancel_epi u, IsIso.hom_inv_id_assoc, ← Category.assoc, ← e,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

theorem Tune.trans : Tune s t → Tune t w → Tune s w := by
  rintro ⟨u, d, _, e⟩ ⟨v, d', _, e'⟩
  exact ⟨u ≫ v, d.comp d', inferInstance, by
    rw [← Category.assoc, e, Category.assoc, e', Category.assoc]⟩

theorem tune_tensor (a : RawPrimary p A) (b : IsDivisible B)
    {u : A.raw A} {v : B.raw B} (du : u.Closed 0) (dv : v.Closed 0) :
    Tune (dcl (boxdot.map p u v)) (tensorHom p (dcl u) (dcl v)) :=
  ⟨_, deg_fromRaw .., isIso_fromRaw_of_right p a.divMod b,
    (fromRaw_tensorHom du.cyc dv.cyc).symm⟩

variable {R K : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [IsIntegrallyClosed R] [Field K] [Countable K] [Algebra R K] [IsFractionRing R K]
local notation "η" => germPt R K

theorem tune_generic {A B : Box (spec R)}
    (a : A.RawSingle 0) (la : A.Lives) (b : B.RawSingle 0) (lb : B.Lives)
    {s : A.raw A} {t : B.raw B}
    (q : Pin K) (f : A.stalk (η q.pt) ≃+ B.stalk (η q.pt))
    (gal : ∀ σ x, f ((pull η A).gal q σ x) = (pull η B).gal q σ (f x))
    (e : ∀ x, f (s (η q.pt) x) = t (η q.pt) (f x)) :
    Tune (dcl s) (dcl t) := by
  obtain ⟨u, h⟩ := normal_full q lb
    (DG.iHom.ofDeg f.toAddMonoidHom (single_ofDeg (a _) (b _) _))
    (fun σ x => (gal σ x).symm)
  have d := single_closed a b u
  have iso := (germ_focus R q).bij la lb (u := u) (by rw [h]; exact f.bijective)
  refine ⟨_, d.deg_dcl, (d.qi_of_bij iso).iso, ?_⟩
  rw [← d.dcl_comp (single_closed a a s), ← (single_closed b b t).dcl_comp d]
  exact congrArg dcl ((germ_focus R q).detects lb <| DG.iHom.ext fun x => by
    change u (η q.pt) (s _ _) = t (η q.pt) (u _ x)
    rw [h]
    exact e x)

omit [IsIntegrallyClosed R] [IsFractionRing R K] in
private theorem gal_boxdot (A B : Box (spec R)) (q : Pin K) (σ x) :
    (pull η (boxdot p A B)).gal q σ x =
      Cot.map p ((pull η A).galEnd q σ) ((pull η B).galEnd q σ) x := by
  change (boxdot p (pull η A) (pull η B)).fly (q.jet q σ) x = _
  erw [fly_boxdot, dgCot.map_apply]
  rfl

open Modular.Auto in
/-- The intertwining promised by twisting. -/
theorem tune_mixed {A B C : Box (spec R)} (sa : A.RawSingle 0) (la : A.Lives)
    (pa : RawPrimary p A) (sb : B.RawSingle 0) (lb : B.Lives) (db : IsDivisible B)
    (sc : C.RawSingle 0) (lc : C.Lives) (pc : RawPrimary p C)
    {u : A.raw A} {v : B.raw B}
    {G H : Type} [Group G] [Group H] [Finite H]
    (r : Gabs K →* G) (ν : Gabs K →* H) (d : H →* G) (tick : H) (q : Pin K)
    (a : A.stalk (η q.pt) ≃+ (G → PMod p))
    (b : B.stalk (η q.pt) ≃+ (H → PMod p))
    (c : C.stalk (η q.pt) ≃+ (G → PMod p))
    (ga : ∀ σ x i, a ((pull η A).gal q σ x) i = a x ((r σ)⁻¹ * i))
    (gb : ∀ σ x i, b ((pull η B).gal q σ x) i = b x ((ν σ)⁻¹ * i))
    (gc : ∀ σ x i, c ((pull η C).gal q σ x) i = c x ((mixed r ν d σ)⁻¹ i))
    (ha : ∀ x i, a (u (η q.pt) x) i = a x (i * d tick))
    (hb : ∀ x i, b (v (η q.pt) x) i = b x (i * tick)) :
    Tune (tensorHom p (dcl u) (dcl v)) (tensorHom p (𝟙 C) (dcl v)) := by
  have du := single_closed sa sa u
  have dv := single_closed sb sb v
  rw [← dcl_rid]
  refine (tune_tensor pa db du dv).symm.trans
    (Tune.trans ?_ (tune_tensor pc db (closed_rid C) dv))
  obtain ⟨t⟩ := Retune.nonempty d a b c (pa _) (pc _)
  refine tune_generic (sa.boxdot p sb) (Lives.boxdot p la lb)
    (sc.boxdot p sb) (Lives.boxdot p lc lb) q t.iso ?_ ?_
  · intro σ x
    rw [gal_boxdot, gal_boxdot]
    exact t.gal r ν σ (ga σ) (gb σ) (gc σ) x
  · intro x
    rw [boxdot.map_germ du dv, boxdot.map_germ (closed_rid C) dv,
      dgCot.map_apply, dgCot.map_apply]
    exact t.step tick ha hb x

end BSD.Moon.Echo

end OAI.NumberTheory.BirchSwinnertonDyer
