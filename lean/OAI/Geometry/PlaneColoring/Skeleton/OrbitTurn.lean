module

public import OAI.Geometry.PlaneColoring.Skeleton.OrbitCenter

/-!
# Periods under turning

Each turn permutes the port values (globally, not just on valid ports).
After a pentagon circuit, a nonzero value must go to another port of the
same block.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Skeleton

open Function Voices Voices.Side
open scoped Classical

variable (S : Skeleton)

variable {t : ℚ} {x y : Signal S.Port} {p : S.Port}

lemma iterate_g (n : ℕ) (x : Signal S.Port) :
    (S.board.R^[n] x).g = Gate.R^[n] x.g :=
  (show Semiconj Signal.g S.board.R Gate.R from fun _ => rfl).iterate_right n x

lemma iterate_clear (hx : S.board.Clear t x) (n) : S.board.Clear t (S.board.R^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact ih.right

/-- All signals at a given gate turn by the same permutation of ports. -/
lemma iterate_perm (n : ℕ) (g : Gate) :
    ∃ σ : Equiv.Perm S.Port, (∀ p, (σ p).base = p.base) ∧
      ∀ x : Signal S.Port, x.g = g → ∀ p, (S.board.R^[n] x).f (σ p) = x.f p := by
  induction n with
  | zero => exact ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨σ,hb,hσ⟩ := ih
    refine ⟨σ.trans (S.rot (Gate.R^[n] g)), hb, ?_⟩
    rintro x rfl p
    rw [iterate_succ_apply', ← S.iterate_g]
    exact (S.board.R_rot _ _).trans (hσ x rfl p)

private lemma signal_eq (σ : Equiv.Perm S.Port) (hx : S.board.Clear t x)
    (hg : y.g = x.g) (hσ : ∀ p, y.f (σ p) = x.f p)
    (h : ∀ p, x.f p ≠ 0 → x.f (σ p) = x.f p) :
    y = x := by
  have : Finite (support x.f) := hx.finite
  let e (p : support x.f) : support x.f :=
    ⟨σ p, show x.f (σ p) ≠ 0 from (h p p.property).symm ▸ p.property⟩
  have hi : Injective e :=
    fun _ _ he => Subtype.ext (σ.injective (congrArg Subtype.val he))
  refine Signal.ext hg (funext fun p => ?_)
  by_cases hp : x.f p ≠ 0
  · obtain ⟨q,hq⟩ := Finite.surjective_of_injective hi ⟨p,hp⟩
    rw [← show σ q = p from congrArg Subtype.val hq, hσ, h q q.property]
  · obtain ⟨q,rfl⟩ := σ.surjective p
    rw [hσ, not_not.mp hp]
    exact by_contra fun hn => hp (by rwa [h q hn])

private lemma center_of_ne {q : S.Port} (he : q.base = p.base) (hn : q ≠ p) :
    S.Center p.base := by
  by_contra hc
  exact hn (Port.ext he (by rw [q.self (he.symm ▸ hc), p.self hc, he]))

lemma turn_moved (hx : S.board.Clear t x) (h : S.board.R^[5] x ≠ x) :
    ∃ p, S.Center p.base ∧ x.f p ≠ 0 ∧
      ∃ q ∈ S.block x.g p.base, x.f q ≠ x.f p := by
  obtain ⟨σ,hb,hσ⟩ := S.iterate_perm 5 x.g
  have hg := (S.iterate_g 5 x).trans x.g.R_five
  by_contra! hn
  apply h
  refine signal_eq S σ hx hg (hσ x rfl) fun p hp => ?_
  by_cases he : σ p = p
  · rw [he]
  have ha := S.active_mem (S.iterate_clear hx 5)
    (p:=σ p) (by rwa [hσ x rfl])
  rw [hg,hb] at ha
  exact hn p (center_of_ne S (hb p) he) hp _ ha

lemma turn_high (ht : t ^ 2 ≠ 1) (hx : S.board.Clear t x) : S.board.R^[5] x = x := by
  by_contra hn
  obtain ⟨p,hc,hp,q,hq,he⟩ := S.turn_moved hx hn
  exact he (S.const_high ht hx hc (S.active_coherent hx hp) hq (S.active_mem hx hp))

lemma turn_small (hs : S.Small) (hx : S.board.Clear t x) : S.board.R^[10] x = x := by
  obtain ⟨σ,hb,hσ⟩ := S.iterate_perm 5 x.g
  let y := S.board.R^[5] x
  let z := S.board.R^[5] y
  have hg : y.g = x.g := (S.iterate_g 5 x).trans x.g.R_five
  have hg' : z.g = x.g := (S.iterate_g 5 y).trans (y.g.R_five.trans hg)
  have hz (p) : z.f (σ (σ p)) = x.f p := (hσ y hg _).trans (hσ x rfl p)
  rw [show 10 = 5+5 from rfl, iterate_add_apply]
  refine signal_eq S (σ.trans σ) hx hg' hz fun p hp => ?_
  refine congrArg x.f (show σ (σ p) = p from ?_)
  by_cases he : σ p = p
  · rw [he,he]
  have hc := center_of_ne S (hb p) he
  have hpair := S.block_pair hs hc (S.active_coherent hx hp) (S.active_mem hx hp)
  have hyc : S.board.Clear t y := S.iterate_clear hx 5
  have hzc : S.board.Clear t z := S.iterate_clear hyc 5
  have hy : y.f (σ p) = x.f p := hσ x rfl p
  have ha := S.active_mem hyc (p:=σ p) (by rwa [hy])
  have hb' := S.active_mem hzc (p:=σ (σ p)) (by rwa [hz])
  simp only [hg,hg',hb,hpair,Finset.mem_insert,Finset.mem_singleton] at ha hb'
  exact hb'.resolve_right fun h => he (σ.injective (h.trans (ha.resolve_left he).symm))

end OAI.Geometry.PlaneColoring.Skeleton
