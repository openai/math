module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Rep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LisseGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A cyclic auxiliary system

Frobenius cycles through a set of coordinates. This will let us
calculate a trace including an extra finite-order endomorphism.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
open CategoryTheory Box Common Modular.Auto

structure Beat (k : Type) [Field k] [Finite k] extends Radio (Inertial k (K := k)) where
  gen (h : H) : h ∈ Subgroup.zpowers (r (fr k))

namespace Beat
variable {k L : Type} [Field k] [Finite k] [Field L] [Finite L]

def tick (b : Beat k) := b.r (fr k)

theorem commute (b : Beat k) (x y : b.H) : x * y = y * x := by
  obtain ⟨m, rfl⟩ := b.gen x
  obtain ⟨n, rfl⟩ := b.gen y
  exact ((Commute.refl b.tick).zpow_zpow m n).eq

open FiniteField in
theorem of_field (k L : Type) [Field k] [Finite k] [Field L] [Finite L] [Algebra k L] :
    ∃ b : Beat k, Nat.card b.H = Module.finrank k L ∧
      ∃ j : AlgebraicClosure k →+* AlgebraicClosure L,
        j.comp (algebraMap _ _) = (algebraMap _ _).comp (algebraMap k L) ∧
        ∀ τ : Gabs L, ∃ σ : Gabs k, (∀ x, τ (j x) = j (σ x)) ∧ b.r σ = 1 := by
  let := Fintype.ofFinite k
  let D := AlgebraicClosure k
  let i : L →ₐ[k] D := IsAlgClosed.lift
  let := i.toRingHom.toAlgebra
  have : IsScalarTower k L D := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)

  let r : Gabs k →* Gal(L/k) := AlgEquiv.restrictNormalHom L
  have eq (σ : Gabs k) (x) : i (r σ x) = σ (i x) := σ.restrictNormal_commutes L x
  have inj : Function.Injective i := i.injective
  have gen (h) : h ∈ Subgroup.zpowers (r (fr k)) := by
    have e : (r (fr k))⁻¹ = frobeniusAlgEquivOfAlgebraic k L :=
      DFunLike.ext _ _ fun x => inj (by
        rw [← map_inv, eq, fr_inv, coe_frobeniusAlgEquivOfAlgebraic,
          map_pow, Fintype.card_eq_nat_card])

    obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective h
    rw [← e]
    exact pow_mem (inv_mem (Subgroup.mem_zpowers _)) _

  let b : Beat k := {
    H := Gal(L/k)
    ft := Fintype.ofFinite _
    r := r
    lc := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro σ
      have t x := (IsLocallyConstant.iff_eventually_eq _).mp (ac_lc (i x)) σ
      filter_upwards [Filter.eventually_all.mpr t] with τ h
      exact DFunLike.ext _ _ fun x => inj (by rw [eq, eq]; exact h x)
    surj := fun h => by
      obtain ⟨n, rfl⟩ := gen h
      exact ⟨_, map_zpow r _ n⟩
    inertia := fun {σ} h => (inertial_field σ h).symm ▸ map_one r
    gen := gen }

  have : Algebra.IsAlgebraic L D := Algebra.IsAlgebraic.tower_top (K := k) _
  let j : D →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  have ji x : j (i x) = algebraMap _ _ x := j.commutes x
  have jk x : j (algebraMap k D x) = algebraMap _ _ (algebraMap k L x) := by
    rw [← ji, i.commutes]
  refine ⟨b, IsGalois.card_aut_eq_finrank k L, j.toRingHom, RingHom.ext jk, fun τ => ?_⟩
  obtain ⟨σ, h⟩ := ac_transitive j.toRingHom (τ.toAlgHom.comp j).toRingHom
    (RingHom.ext fun x => by change j _ = τ (j _); rw [jk, τ.commutes])

  change ∀ x, j (σ x) = τ (j x) at h
  exact ⟨σ, fun x => (h x).symm, DFunLike.ext _ _ fun x =>
    inj (j.injective (by change j (i (r σ x)) = j (i x); rw [eq, h, ji, τ.commutes]))⟩

theorem tick_order (b : Beat k) : orderOf b.tick = Nat.card b.H :=
  orderOf_eq_card_of_forall_mem_zpowers b.gen

open Module in
theorem of_length (k : Type) [Field k] [Finite k] (d : ℕ) (h : 0 < d) :
    ∃ b : Beat k, Nat.card b.H = d := by
  let r := ringChar k
  have : Fact r.Prime := ⟨CharP.char_is_prime k r⟩
  have : NeZero d := ⟨h.ne'⟩
  obtain ⟨b, n, -⟩ := of_field k (FiniteField.Extension k r d)
  exact ⟨b, n.trans (FiniteField.finrank_extension k r d)⟩

theorem hitting (k : Type) [Field k] [Finite k]
    {G : Type} [Group G] [Finite G] (g : G) :
    ∃ (b : Beat k) (h : b.H →* G), h b.tick = g := by
  obtain ⟨b, n⟩ := of_length k (orderOf g) (orderOf_pos g)
  exact ⟨b, _, monoidHomOfForallMemZpowers_apply_gen b.gen (b.tick_order.trans n).symm.dvd⟩

structure Tempo (p : Nat.Primes) (b : Beat k) (w : Pin k) where
  V : Voice p (spec k)
  move : V.Raw V
  c : V.box.stalk w.pt ≃+ (b.H → PMod p)
  gal (σ x h) : c (V.box.gal w σ x) h = c x ((b.r σ)⁻¹ * h)
  step (x h) : c (move w.pt x) h = c x (h * b.tick)

theorem tempo (p : Nat.Primes) (b : Beat k) (w : Pin k) : Nonempty (Tempo p b w) := by
  obtain ⟨a⟩ := Reed.nonempty (w := w) (b.reg p)
  let v := a.raw a (b.rt p b.tick)
  have h : ∃ c : a.v.box.stalk (germPt k k w.pt) ≃+ (b.H → PMod p),
      (∀ σ x h, c ((pull (germPt k k) a.v.box).gal w σ x) h = c x ((b.r σ)⁻¹ * h)) ∧
      (∀ x h, c (v (germPt k k w.pt) x) h = c x (h * b.tick)) :=
    ⟨a.c, fun σ x => congrFun (a.gal σ x), fun x =>
      congrFun (a.raw_chimes a (b.eq_rt p b.tick) x)⟩
  rw [show germPt k k = 𝟙 _ from specMap_id] at h
  obtain ⟨c, g, s⟩ := h
  exact ⟨⟨a.v, v, c, g, s⟩⟩

variable {p : Nat.Primes}

section
variable {R K : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [Field K] [Countable K] [Algebra R K] [IsFractionRing R K]
local notation "η" => germPt R K

/-- Pulled back: a locally constant cyclic character. -/
theorem Tempo.character (f : spec R ⟶ spec k) (w : Pin K) {b : Beat k}
    (u : Tempo p b (Pin.onPt (f (η w.pt)))) :
    ∃ ν : Gabs K →* b.H,
      IsLocallyConstant (fun σ => ν σ) ∧
      (∀ σ, Inertial R σ → ν σ = 1) ∧
      ∀ σ x h, u.c ((pull η (pull f u.V.box)).gal w σ x) h =
        u.c x ((ν σ)⁻¹ * h) := by
  classical
  let A := pull η (pull f u.V.box)
  have : ∀ σ, ∃ g, ∀ x h, u.c (A.gal w σ x) h = u.c x (g⁻¹ * h) := by
    intro σ
    let q := Pin.onPt (f (η w.pt))
    obtain ⟨τ, e⟩ := fly_field q q (((w.jet w σ).map η).map f)
    have eq := e u.V.box
    rw [fly_map, fly_map] at eq
    change A.gal w σ = _ at eq
    exact ⟨b.r τ, fun x h => by rw [eq]; exact u.gal τ x h⟩
  choose v e using this

  let d : PMod p := PMod.gen 1
  have dn : d ≠ 0 := by
    intro z
    exact p.prop.ne_one (by
      simpa [show (PMod.gen 1 : PMod p) = 0 from z] using (PMod.addOrderOf_gen p 1).symm)

  obtain ⟨x, cx⟩ := u.c.surjective (fun h => if h = 1 then d else 0)
  have detect {σ g} (a : ∀ h, u.c (A.gal w σ x) h = u.c x (g⁻¹ * h)) :
      v σ = g := by
    have eq := (e σ x g).symm.trans (a g)
    rw [cx, inv_mul_cancel] at eq
    by_contra n
    exact dn (by simpa [inv_mul_eq_one, n] using eq.symm)
  have one {σ} (a : A.gal w σ x = x) : v σ = 1 :=
    detect (fun h => by rw [a, inv_one, one_mul])
  let ν : Gabs K →* b.H := {
    toFun := v
    map_one' := one (by rw [gal_one]; rfl)
    map_mul' := fun _ _ => detect (fun h => by
      rw [gal_mul_apply, e, e, mul_inv_rev, mul_assoc]) }
  refine ⟨ν, ?_, fun σ i => one ((u.V.lives.pull f).inertial w σ i x), e⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (gal_lc A w x) σ] with τ h
  exact detect (fun g => by rw [h]; exact e ..)

end

/-- For a nontrivial field extension: nontrivial cycle, trivialized upstairs. -/
theorem split (p : Nat.Primes) (f : spec L ⟶ spec k)
    (nf : ¬ Function.Bijective f.ring) (w : Pin L) :
    ∃ (b : Beat k) (_ : b.tick ≠ 1) (q : Pin k) (u : Tempo p b q),
      q.pt = f w.pt ∧ ∀ τ x, (pull f u.V.box).gal w τ x = x := by
  let := f.ring.toAlgebra
  obtain ⟨b, n, j, e, h⟩ := of_field k L
  obtain ⟨u⟩ := tempo p b (w.map f j e)
  refine ⟨b, ?_, _, u, rfl, ?_⟩
  · intro z
    apply nf
    exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (n.symm.trans (b.tick_order.symm.trans (by rw [z, orderOf_one])))
  · intro τ x
    obtain ⟨σ, t, r⟩ := h τ
    rw [gal_pull _ f j e w σ τ t]
    exact u.c.injective (funext fun g => (u.gal σ x g).trans (by rw [r, inv_one, one_mul]))

end Beat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Echo
