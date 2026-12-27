module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Rotation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Raw

/-!
# Comparing films

A natural transformation (possibly after time translation on the refined
poles) in rank ultralimit. The experiments will be run to respect such
comparisons. Thus we can handle a variety of continuity, determination
and covariance checks with the same proofs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory P2 SharedCat

abbrev reel (R : Realization) (u : Ultrafilter ℕ) := Ultra.std (fun _ => Cinema R) u

abbrev uW (u) (R : Realization) (c : Nat.Primes) (n : ℕ) : (reel R u).Raw :=
  ⟨fun _ => W R c n⟩

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n n' : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]

abbrev uObj (u) (A : ℕ → Drama R z c p n) (B : Block z I)
    (s : State p I) : (reel R u).Raw :=
  ⟨fun l => (A l).obj B s⟩

structure Sky (u) (A : ℕ → Drama R z c p n) (A' : ℕ → Drama R z c p n')
    (B : Block z I) (α : ℝ)
    (θ : uW u R c n ⟶ uW u R c n') where
  app {s s' : State p I} : s.rot α = s' → (uObj u A B s ⟶ uObj u A' B s')
  naturality {s s' t t' : State p I}
    (hs : s.rot α = s') (ht : t.rot α = t') (h : s ≤ t) (h' : s' ≤ t') :
    (reel R u).rawArrow (uObj u A B s) (uObj u A B t) (fun l => (A l).arr B h) ≫ app ht =
      app hs ≫
        (reel R u).rawArrow (uObj u A' B s') (uObj u A' B t') (fun l => (A' l).arr B h')
  pass :
    (reel R u).rawArrow (uW u R c n) (uObj u A B (.base ..)) (fun l => ((A l).pass B).hom) ≫
        app (State.base_rot ..) =
      θ ≫
        (reel R u).rawArrow (uW u R c n') (uObj u A' B (.base ..)) (fun l => ((A' l).pass B).hom)

attribute [reassoc] Sky.naturality Sky.pass

namespace Sky

variable (u : Ultrafilter ℕ)
variable {A : Drama R z c p n} {A' : Drama R z c p n'} {B : Block z I}
variable {θ : W R c n ⟶ W R c n'}
variable (f : A.film B ⟶ A'.film B)
variable (e : θ ≫ (A'.pass B).hom = (A.pass B).hom ≫ f.app (.base ..))

def still (f : A.film B ⟶ A'.film B)
    (e : θ ≫ (A'.pass B).hom = (A.pass B).hom ≫ f.app (.base ..)) :
    Sky u (fun _ => A) (fun _ => A') B 0
      ((reel R u).rawArrow (uW u R c n) (uW u R c n') (fun _ => θ)) where
  app {s s'} h :=
    (reel R u).rawArrow _ _ fun _ =>
      f.app s ≫ eqToHom (congrArg (A'.obj B) ((State.rot_zero s).symm.trans h))
  naturality {s s' t t'} hs ht h _ := by
    obtain rfl : s = s' := by simpa using hs
    obtain rfl : t = t' := by simpa using ht
    rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun _ => f.naturality (homOfLE h))
  pass := by
    rw [Ultra.rawArrow_comp_rawArrow, Ultra.rawArrow_comp_rawArrow]
    exact congrArg _ (funext fun _ => e.symm)

theorem still_app (s : State p I) :
    (still u f e).app (State.rot_zero s) = (reel R u).rawArrow _ _ (fun _ => f.app s) := by
  rfl

end Sky

open Filter
open scoped Topology

omit [R.World] in
theorem reel_tendsto {u : Ultrafilter ℕ} {X Y : (reel R u).Raw}
    {f g : ∀ l, X.rep l ⟶ Y.rep l}
    (h : (reel R u).rawArrow X Y f = (reel R u).rawArrow X Y g) :
    Tendsto (fun l => rk (f l - g l)) u (𝓝 0) := by
  have t : Tendsto (fun l => ENNReal.ofReal (rk (f l - g l))) u (𝓝 0) :=
    ((reel R u).rawArrow_eq_iff X Y f g).mp h
  have k := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  simpa only [Function.comp_def, ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (rk_nonneg _)] using k

omit [R.World] in
theorem reel_eq (u) {X Y : Cinema R} {f g : X ⟶ Y}
    (h : (reel R u).rawArrow ⟨fun _ => X⟩ ⟨fun _ => Y⟩ (fun _ => f) =
      (reel R u).rawArrow _ _ (fun _ => g)) :
    f = g := by
  apply sub_eq_zero.mp
  apply (rk_eq_zero _).mp
  have t := reel_tendsto h
  exact tendsto_nhds_unique (f := fun _ => rk (f-g)) tendsto_const_nhds t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
