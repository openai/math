module

public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Embeds
import OAI.NumberTheory.Langlands.BlochKato.Price.Ultra.Limit.SiteMap
import OAI.NumberTheory.Langlands.BlochKato.Price.Hom

/-!
# Lifting an embedding to the ultralimit
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
    {r s : Set I} {U : Ultrafilter J} {C : J → Room k s} {D : Room k s}
    {R : Room k r}

namespace Ultra.Limit

variable {p : Prop}

private def link (p : Prop) (R : Room k r) (D : Room k s) := ∃ E : R.Hom D, p → E.Faithful

private theorem lift_embedding (L : Limit U C D) (h : r ⊆ s)
    (f : ∀ j, R.V →ₗ[k] (C j).V)
    (g : ∀ j (i : r), (R.S i).R → ((C j).S (Set.inclusion h i)).R)
    (ok : ∀ᶠ j in U, ∃ E : Room.Hom R (C j),
      f j = E.map ∧ (∀ i a, g j i a = E.site i a) ∧ (p → E.Faithful)) :
    link p R D := by
  -- lift sites
  choose σ hσ using fun i : r => L.siteMap _ (fun j => g j i) (ok.mono fun j hj => by
    obtain ⟨E, _, e, _⟩ := hj
    exact ⟨E.site i, e i⟩)
  -- lift coupons
  have lives {p x} (hx : R.Lives p x) : ∀ᶠ j in U, (C j).Lives p (f j x) :=
    ok.mono fun j ⟨E, e, _⟩ => by rw [e]; exact E.lives hx
  have price x : ∀ᶠ j in U, (C j).h (f j x) = R.h x :=
    ok.mono fun j ⟨E, e, _⟩ => by rw [e]; exact E.preserves x
  have lift x : ∃ v, L.rep (fun j => f j x) v := by
    obtain ⟨p, _, hx⟩ := R.lives x
    exact L.lift p (lives hx) ⟨_, (price x).mono fun _ e => e.le⟩
  choose m rep using lift
  -- assemble
  let M : R.V →ₗ[k] D.V :=
    { toFun := m
      map_add' := fun _ _ =>
        (L.eq (rep _) (L.add (rep _) (rep _))).mpr (Eventually.of_forall fun j =>
          map_add (f j) _ _)
      map_smul' := fun _ _ =>
        (L.eq (rep _) (L.smul (rep _) _)).mpr (Eventually.of_forall fun j =>
          map_smul (f j) _ _) }
  refine ⟨{ incl := h, site := σ, map := M, act := ?_, outside := ?_,
            u := ?_, t := ?_, preserves := ?_ }, ?_⟩
  · intro i a x
    rw [hσ]
    apply (L.eq (rep _) (L.act (rep x) _ _)).mpr
    filter_upwards [ok] with j hj
    obtain ⟨E, e, e', _⟩ := hj
    rw [e, e']
    exact E.act i a x
  · intro i hi x
    exact (L.lives (rep x) r).mpr (lives (R.lives_full x)) i hi
  · exact (L.eq (rep _) L.unit).mpr (ok.mono fun j ⟨E, e, _⟩ => by rw [e]; exact E.u)
  · intro x y
    exact (L.eq (rep _) (L.tensor (rep x) (rep y))).mpr (ok.mono fun j ⟨E, e, _⟩ =>
      by rw [e]; exact E.t x y)
  · intro x
    exact tendsto_nhds_unique (L.price (rep x))
      (tendsto_const_nhds.congr' (EventuallyEq.symm (price x)))
  · intro hp
    constructor
    · intro i a b hab
      change σ i a = σ i b at hab
      rw [hσ, hσ, L.site_eq] at hab
      obtain ⟨j, ⟨E, _, e, faith⟩, eq⟩ := (ok.and hab).exists
      rw [e, e] at eq
      exact (faith hp).site i eq
    · intro x y hxy
      obtain ⟨j, ⟨E, e, _, faith⟩, eq⟩ := (ok.and ((L.eq (rep x) (rep y)).mp hxy)).exists
      rw [e] at eq
      exact (faith hp).map eq

private theorem link_limit (L : Limit U C D)
    (ae : ∀ᶠ j in U, link p R (C j)) : link p R D := by
  classical
  have h : r ⊆ s := by
    obtain ⟨_, E, _⟩ := ae.exists
    exact E.incl
  refine L.lift_embedding h
    (fun j => if hj : link p R (C j) then hj.choose.map else 0)
    (fun j i a => if hj : link p R (C j) then hj.choose.site i a else 0) ?_
  exact ae.mono fun _ hj => ⟨_, dite_eq_left hj, fun _ _ => dite_eq_left hj, hj.choose_spec⟩

theorem embeds (L : Limit U C D)
    (ae : ∀ᶠ j in U, R.Embeds (C j)) : R.Embeds D := by
  obtain ⟨E, h⟩ := L.link_limit (p := True) (ae.mono fun _ ⟨F, g⟩ => ⟨F, fun _ => g⟩)
  exact ⟨E, h trivial⟩

theorem hom (L : Limit U C D)
    (ae : ∀ᶠ j in U, Nonempty (R.Hom (C j))) : Nonempty (R.Hom D) := by
  obtain ⟨E, _⟩ := L.link_limit (p := False) (ae.mono fun _ ⟨F⟩ => ⟨F, False.elim⟩)
  exact ⟨E⟩

end Ultra.Limit

end OAI.NumberTheory.Langlands.BlochKato.Price
