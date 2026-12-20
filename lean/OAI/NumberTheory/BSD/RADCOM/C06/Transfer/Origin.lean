module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Movie
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Offset
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector

/-!
# Propagation: natural identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet


section
open Sheet.Arr
variable {C D : Sheet} {F : C.Map D} [F.Total] [F.PP]
  {base : C.Ob → Prop} (gen : Generates base)
  {p q : C.Ob → D.Arr}
include gen

theorem Generates.proj (h : Natural F F p) (hp : ∀ S, base S → (p S).Proj (F.ob S))
    (S) : (p S).Proj (F.ob S) :=
  ⟨h.on S,gen.ext (h.comp h) h (fun _ x => (hp _ x).idem) S⟩

theorem Generates.ker_im (h : Natural F F p) (k : Natural F F q)
    (hp : ∀ S, base S → (p S).Proj (F.ob S))
    (hq : ∀ S, base S → (q S).Proj (F.ob S))
    (e : ∀ S, base S → (p S).ker = (q S).im) (S) : (p S).ker = (q S).im := by
  have a := gen.proj h hp
  have b := gen.proj k hq
  have r : Natural F F (fun S => (p S).rest) := by
    simpa only [Arr.rest, fun S => (h.on S).src] using (Natural.id F).sub h
  apply le_antisymm
  · rw [← (a S).im_rest, ← (b S).comp_eq_iff (r.on S).tgt]
    exact gen.ext (k.comp r) r (fun T hx =>
      (b T).on_im.absorb (a T).rest_ker (e T hx).le) S
  · rw [← (a S).im_rest, ← (a S).rest.comp_eq_iff (k.on S).tgt]
    exact gen.ext (r.comp k) k (fun T hx =>
      (a T).rest_ker.absorb (b T).on_im (e T hx).ge) S

end

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Movie
variable {C : Sheet} {d : Deck C W P} {S T : C.Ob}
  {A : HMat ℕ} {p : Wall ℤ} {v : QRow ℕ}

variable (x : Movie d E)

theorem perm_nat (hA : Width A) (σ : FPerm) :
    Natural (d.pad A) (d.pad (A.ren σ)) (fun S => (x.frame S).perm σ A) :=
  x.step_nat (u := .perm σ) trivial hA

theorem wall_nat (hp : Allowed p) (hA : Width A) :
    Natural (d.pad A) (d.pad (A+p.wt)) (fun S => (x.frame S).packets.d p A) :=
  x.step_nat (u := .wall p) hp hA

variable [C.Length] {M : Meter W} {cash : Cash E M.Q}

/-- Propagation hypotheses. -/
structure Origin (x : Movie d E) (M : Meter W) (cash : Cash E M.Q) : Prop where
  good : ∀ p : Nat.Primes, p ∈ P → E.Good p
  extreme : Optimization.Extreme (attainable W P E M) cash
  ranks : d.Ranks
  gen : Generates (x.Star M cash)

namespace Origin
variable {x : Movie d E} (h : x.Origin M cash)
include h

theorem one (S) (hA : Width A) :
    (x.frame S).perm 1 A = ((x.frame S).ob A).id := by
  have n := x.perm_nat hA 1
  rw [FPerm.coe_one,HMat.ren_id] at n
  exact h.gen.ext n (.id _) (fun _ star => star.valid.one hA) S

theorem mul (S) (hA : Width A) (σ τ : FPerm) :
    (x.frame S).perm σ (A.ren τ) ⊚ (x.frame S).perm τ A = (x.frame S).perm (σ*τ) A := by
  have n := (x.perm_nat (hA.ren τ) σ).comp (x.perm_nat hA τ)
  rw [HMat.ren_ren, ← FPerm.coe_mul] at n
  exact h.gen.ext n (x.perm_nat hA _) (fun _ star =>
    star.valid.mul hA (Set.mem_univ _) (Set.mem_univ _)) S

theorem equiv (S) (σ : FPerm) (hA : Width A) (hv : Row v) (B w g b) :
    let k := (W.gv P (.slot B w)).arr ((x.frame S).perm σ A)
    k ⊚ x.view A B w v g b S =
      x.view (A.ren σ) B w (v.renR σ) g b S ⊚ k :=
  let n := (x.perm_nat hA σ).map (W.gv P (.slot B w))
  h.gen.ext (n.comp (x.view_nat hA hv B w g b))
    ((x.view_nat (hA.ren σ) (hv.ren σ.val.injective) B w g b).comp n)
    (fun _ star => star.equiv σ hA hv B w g b) S

theorem respects (S) (σ) : (x.frame S).Respects σ where
  on hA := (x.perm_nat hA σ).on S
  cut hA hv B w g b := by
    change Arr.map _ (x.view _ B w _ g b S).im ≤ _
    rw [← Arr.im_comp,h.equiv S σ hA hv]
    exact Arr.im_comp_le_im ..
  wall hp hA := by
    have n := (x.perm_nat (hA.add hp.wt) σ).comp (x.wall_nat hp hA)
    rw [HMat.ren_add, ← Wall.wt_ren] at n
    exact h.gen.ext n
      ((x.wall_nat (hp.ren σ.val.injective) (hA.ren σ)).comp (x.perm_nat hA σ))
      (fun _ star => (star.valid.respects (Set.mem_univ σ)).wall hp hA) S

theorem correct (S s) : (x.projections S s).Correct ((x.frame S).window s) s where
  proj hA hv B w g b :=
    (h.gen.proj (x.view_nat (offset_width hA) ⟨_,hv⟩ B w g b)
      (fun _ star => ((star.correct s).proj hA hv B w g b).toProj) S).on_im
  ker hA hv B w g b :=
    let n := x.view_nat (offset_width hA) ⟨_,hv⟩ B w
    h.gen.ker_im (n g b) (n _ _)
      (fun _ star => ((star.correct s).proj hA hv B w g b).toProj)
      (fun _ star => ((star.correct s).proj hA hv B w _ _).toProj)
      (fun _ star => (star.correct s).ker hA hv B w g b) S

theorem valid (windows : (x.frame S).Windows S.rk) : (x.frame S).Valid S.rk :=
  ⟨windows,fun _ => h.respects S _,h.one S,fun {_} hA {_ _} _ _ => h.mul S hA _ _⟩

theorem star (v : (x.frame S).Valid S.rk) (c : (x.frame S).cash M = S.rk • cash) :
    x.Star M cash S :=
  ⟨v,h.correct S,c,fun σ => h.equiv S σ⟩

end Origin
end Movie
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
