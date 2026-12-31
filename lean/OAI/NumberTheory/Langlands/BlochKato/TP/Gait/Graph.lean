module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness
import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.Associate
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone

/-!
# Compact graph of a gear test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

open Filter

variable {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y]
  {J : Type}
  (T : TanShift E) (A : ProLattice E X) (B : ProLattice E Y)
  (a : ℕ) (b : ℝ)
  (Q : (J → X) → (J → Y) → Prop)

def Axle :
    Set (((J → A.Fiber T) × (J → B.Fiber T)) ×
      ((J → T.copy X) × (J → T.copy Y))) :=
  {p | (∀ j, Round T A a b (p.1.1 j) (p.2.1 j)) ∧
    (∀ j, Round T B a b (p.1.2 j) (p.2.2 j)) ∧
    ∀ᶠ σ in T.env, Q (fun j => T.rep (p.2.1 j) σ) (fun j => T.rep (p.2.2 j) σ)}

lemma harness_eq : Harness T A B a b Q = Prod.fst '' Axle T A B a b Q := by
  ext p
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨(p,u,v),h,rfl⟩
  · rintro ⟨⟨p,u,v⟩,h,rfl⟩
    exact ⟨u,v,h⟩

structure Runs : Prop where
  x : T.target.Stone (A.Fiber T)
  y : T.target.Stone (B.Fiber T)
  dx : T.target.Compact (A.disk T b)
  dy : T.target.Compact (B.disk T b)
  ground : E.Stable {p : (J → X) × (J → Y) | Q p.1 p.2}

variable [Finite J]

variable {T A B b Q}

open Point

private lemma shadow (h : Runs T A B b Q) :
    T.target.Compact {p : (J → T.copy X) × (J → T.copy Y) |
      ∀ᶠ σ in T.env, Q (fun j => T.rep (p.1 j) σ) (fun j => T.rep (p.2 j) σ)} := by
  have s : E.Stone ((J → X) × (J → Y)) :=
    (Stone.pi fun _ => A.stone).prod (Stone.pi fun _ => B.stone)
  have full := T.full (X:=fun _ => (J → X) × (J → Y))
    (Eventually.of_forall fun _ =>
      (TanShift.Composite.stone_small s).trans (TanShift.le_size _))
  let fx := (T.copyPi J (fun _ => X)).symm.toLinearMap
  let fy := (T.copyPi J (fun _ => Y)).symm.toLinearMap
  let f (p : (J → T.copy X) × (J → T.copy Y)) := T.pair (fx p.1) (fy p.2)
  have eqv : T.target.Equivar f := by
    intro m p
    dsimp only [f, Prod.smul_fst, Prod.smul_snd]
    rw [T.smul_pair,T.target.equivar_linearMap fx,T.target.equivar_linearMap fy]
  have d : T.target.Stone ((J → T.copy X) × (J → T.copy Y)) :=
    (Stone.pi fun _ => T.stone_copy A.stone).prod (Stone.pi fun _ => T.stone_copy B.stone)
  convert d.preimage full.stone eqv (full.compact (Eventually.of_forall fun _ => h.ground))
  ext ⟨u,v⟩
  change (∀ᶠ σ in T.env, Q (fun j => T.rep (u j) σ) (fun j => T.rep (v j) σ)) ↔ ∀ᶠ σ in T.env,
    Q (T.rep (f (u,v)) σ).1 (T.rep (f (u,v)) σ).2
  apply eventually_congr
  filter_upwards [T.rep_pair (fx u) (fy v), T.rep_copyPi_symm u,T.rep_copyPi_symm v]
    with σ pair hx hy
  dsimp only [f] at pair ⊢
  rw [pair]
  rw [← funext hx, ← funext hy]
  rfl

omit [Finite J] in
private lemma circles (s : T.target.Stone (A.Fiber T)) (c : T.target.Compact (A.disk T b))
    {D : Type} [MulAction T.target.M D] (d : T.target.Stone D)
    {x : D → J → A.Fiber T} {u : D → J → T.copy X}
    (fx : T.target.Equivar x) (fu : T.target.Equivar u) :
    T.target.Compact {p | ∀ j, Round T A a b (x p j) (u p j)} := by
  let move : (A.Fiber T × T.copy X) →ₗ[T.target.R] A.Fiber T :=
    a • LinearMap.fst .. - A.lat T ∘ₗ LinearMap.snd ..
  rw [Set.ofPred_forall]
  apply d.iInter
  intro j
  refine d.preimage s (f := fun p => move (x p j,u p j)) ?_ c
  intro m p
  dsimp only
  rw [fx,fu]
  exact T.target.equivar_linearMap move m (x p j,u p j)

lemma Runs.axle (h : Runs T A B b Q) : T.target.Compact (Axle T A B a b Q) := by
  have i : T.target.Stone ((J → A.Fiber T) × (J → B.Fiber T)) :=
    (Stone.pi fun _ => h.x).prod (Stone.pi fun _ => h.y)
  have r : T.target.Stone ((J → T.copy X) × (J → T.copy Y)) :=
    (Stone.pi fun _ => T.stone_copy A.stone).prod (Stone.pi fun _ => T.stone_copy B.stone)
  have d := i.prod r
  rw [Axle, Set.ofPred_and, Set.ofPred_and]
  refine d.inter (circles a h.x h.dx d (fun _ _ => rfl) (fun _ _ => rfl)) ?_
  refine d.inter (circles a h.y h.dy d (fun _ _ => rfl) (fun _ _ => rfl)) ?_
  exact d.preimage (f := Prod.snd) r (fun _ _ => rfl) (shadow h)

lemma Runs.compact (h : Runs T A B b Q) : T.target.Compact (Harness T A B a b Q) := by
  rw [harness_eq]
  exact (h.axle a).image (fun _ _ => rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
