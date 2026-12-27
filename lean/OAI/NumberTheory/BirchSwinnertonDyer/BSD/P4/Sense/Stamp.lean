module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Carry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DayLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Register

/-!
# Registering at all twists simultaneously

Suppose at individual twists the cleared-coordinate square can be
completed by a comparison isomorphism. Then it is independent of
clearance and natural in twists, by detection via larger clearances.
This produces transactions and stacks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {J K : Type} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable (T : Sense R p J) (U : Sense R p K)
variable {x : Wrd I} {y : Wrd J} {z : Wrd K}
variable {B : AxBlock (Refinement.Axis 0) J} {C : AxBlock (Refinement.Axis 0) K}


open Limits Filter

abbrev Pass (x : Wrd I) (d : STw p I) (k : I → ℕ) : Prop :=
  (S.grid x d.leg).Clears k

def price (d : STw p I) (k : I → ℕ) :=
  d.twist + (S.unet.cost k).val

section

variable {d d' : STw p I} {k k' : I → ℕ} {b b' : SBase p I}

def pointer (h : S.Pass x d k) (e : S.price d k = b) (a : x.ι) :
    (Γ (S.X x)).obj d ⟶ (Γ S.mat).obj b :=
  (S.fixed x d.leg).column h e a

theorem pointer_detects (h : S.Pass x d k) (e : S.price d k = b) :
    Detects (S.pointer h e) :=
  (S.fixed x d.leg).column_detects h e

omit [R.World] [LinearOrder I] in
theorem price_mono (l : d ≤ d') (m : k ≤ k') : S.price d k ≤ S.price d' k' :=
  add_le_add l.1 (S.unet.cost_mono m)

set_option backward.isDefEq.respectTransparency false in
theorem pointer_square (h : S.Pass x d k) (e : S.price d k = b)
    (h' : S.Pass x d' k') (e' : S.price d' k' = b')
    (l : d ≤ d') (m : k ≤ k') (a) :
    (Γ (S.X x)).map (homOfLE l) ≫ S.pointer h' e' a =
      S.pointer h e a ≫ (Γ S.mat).map
        (homOfLE (e.ge.trans ((S.price_mono l m).trans e'.le))) := by
  have up : (Γ (S.X x)).map (homOfLE l) =
      (Γmap (LegTwist.promote (S.X x) l.2)).app d.twist ≫
        (Γ (S.slice x d'.leg)).map (homOfLE l.1) :=
    (Γ (S.X x)).map_comp (homOfLE (show d ≤ ⟨d.twist,d'.leg⟩ from ⟨le_rfl,l.2⟩))
      (homOfLE (show (⟨_,_⟩ : STw p I) ≤ d' from ⟨l.1,le_rfl⟩))
  rw [up, Category.assoc]
  dsimp only [pointer, Splice.column]
  rw [Sat.pre, ← Sat.prepend_app, ← Sat.Γ_prepend,
    S.promote_fixed x l.2 k' (S.clears_grid x l.2 h') h',
    ← (S.fixed x d.leg).relax_out m h, Sat.Γ_relax, Sat.relax_app, Sat.post]

end

variable (e : I ↪ K) (f : J ↪ K)

omit [R.World] [Finite I] [LinearOrder I] in
theorem pass_above (x : Wrd I) (d : STw p I) (k : I → ℕ) :
    ∃ k', S.Pass x d k' ∧ k ≤ k' := by
  obtain ⟨l,h⟩ := (S.grid x d.leg).clear
  exact ⟨l ⊔ k,h.mono le_sup_left,le_sup_right⟩

section

variable {F : Obj S.P ⥤ Obj U.P}
variable {τ : TMap (SBase p I) (SBase p K)} {σ : TMap (STw p I) (STw p K)}
variable (θ : x.ι ≃ z.ι) (A : Txn F τ S.mat U.mat)

def Label {d k} (h : S.Pass x d k) {D}
    (δ : F.obj ((Γ (S.X x)).obj d) ≅ (Γ (U.X z)).obj D) : Prop :=
  ∃ hz : U.Pass z D (carry e k),
  ∃ he : U.price D (carry e k) = τ (S.price d k),
  ∀ a, δ.hom ≫ U.pointer hz he (θ a) =
    F.map (S.pointer h rfl a) ≫ (A.app (S.price d k)).hom

/-- Compatibility at every clearance on every twist. -/
def Stamp (A' : Txn F σ (S.X x) (U.X z)) : Prop :=
  ∀ {d k} (h : S.Pass x d k), S.Label U e θ A h (A'.app d)

variable {S U e θ A}

theorem Label.square {d k} {h : S.Pass x d k} {D δ} (r : S.Label U e θ A h (D := D) δ)
    {d' k'} {h' : S.Pass x d' k'} {D' δ'} (r' : S.Label U e θ A h' (D := D') δ')
    (l : d ≤ d') (m : k ≤ k') (L : D ≤ D') :
    F.map ((Γ (S.X x)).map (homOfLE l)) ≫ δ'.hom =
      δ.hom ≫ (Γ (U.X z)).map (homOfLE L) := by
  obtain ⟨hz, he, rel⟩ := r
  obtain ⟨hz', he', rel'⟩ := r'
  refine U.pointer_detects hz' he' fun a => ?_
  obtain ⟨a,rfl⟩ := θ.surjective a
  rw [Category.assoc, Category.assoc, rel', ← F.map_comp_assoc,
    S.pointer_square h rfl h' rfl l m, F.map_comp_assoc, A.naturality,
    U.pointer_square hz he hz' he' L ((carry e).monotone' m), ← Category.assoc δ.hom, rel,
    Category.assoc]

variable (S U e θ A)

theorem exists_stamp [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (rays : σ.Rays S.rays U.rays)
    (conc : ∀ᶠ d in S.rays.high, Concentrated (U.X z) (σ d))
    (step : ∀ {d k} (h : S.Pass x d k), ∃ δ, S.Label U e θ A h (D := σ d) δ) :
    ∃ A' : Txn F σ (S.X x) (U.X z), S.Stamp U e θ A A' := by
  have build d : ∃ δ, ∀ {k} (h : S.Pass x d k), S.Label U e θ A h (D := σ d) δ := by
    obtain ⟨k,h,_⟩ := S.pass_above x d 0
    obtain ⟨δ,r⟩ := step h
    refine ⟨δ, fun {k'} h' => ?_⟩
    obtain ⟨δ',r'⟩ := step h'
    obtain ⟨_,h'',m⟩ := S.pass_above x d (k ⊔ k')
    obtain ⟨δ'',r''⟩ := step h''
    have a := r.square r'' le_rfl (sup_le_iff.mp m).1 le_rfl
    have b := r'.square r'' le_rfl (sup_le_iff.mp m).2 le_rfl
    simp at a b
    rw [Iso.ext (a.symm.trans b)]
    exact r'
  choose g hg using build
  obtain ⟨A',a⟩ := Txn.lift_app rays (S.isPMat x) (U.isPMat z) conc g (fun {d d'} l => by
    obtain ⟨_,h',_⟩ := S.pass_above x d' 0
    exact (hg d (S.clears_grid x l.2 h')).square (hg d' h') l le_rfl _)

  exact ⟨A', fun {d _} h => by rw [a]; exact hg d h⟩

end

variable {σ : TMap₂ (STw p I) (STw p J) (STw p K)}
variable {τ : TMap₂ (SBase p I) (SBase p J) (SBase p K)}
variable (θ : x.ι × y.ι ≃ z.ι)

section

variable {μ : BiAdd (Obj S.P) (Obj T.P) (Obj U.P)}
variable (A : Stack μ τ S.mat T.mat U.mat)

def Label₂ {d d' k k'} (h : S.Pass x d k) (h' : T.Pass y d' k') {D}
    (δ : μ.obj ((Γ (S.X x)).obj d) ((Γ (T.X y)).obj d') ≅ (Γ (U.X z)).obj D) : Prop :=
  ∃ hz : U.Pass z D (carry e k + carry f k'),
  ∃ he : U.price D (carry e k + carry f k') = τ (S.price d k) (T.price d' k'),
  ∀ a b, δ.hom ≫ U.pointer hz he (θ (a,b)) =
    μ.map (S.pointer h rfl a) (T.pointer h' rfl b) ≫
      (A.app (S.price d k) (T.price d' k')).hom

/-- Stack compatibility at every clearance on every twist. -/
def Stamp₂ (A' : Stack μ σ (S.X x) (T.X y) (U.X z)) : Prop :=
  ∀ {d d' k k'} (h : S.Pass x d k) (h' : T.Pass y d' k'),
    S.Label₂ T U e f θ A h h' (A'.app d d')

variable {S T U e f θ A}

theorem Label₂.square {d k g j} {h : S.Pass x d k} {i : T.Pass y g j}
    {D δ} (r : S.Label₂ T U e f θ A h i (D := D) δ)
    {d' k' g' j'} {h' : S.Pass x d' k'} {i' : T.Pass y g' j'}
    {D' δ'} (r' : S.Label₂ T U e f θ A h' i' (D := D') δ')
    (l : d ≤ d') (l' : g ≤ g') (m : k ≤ k') (m' : j ≤ j') (L : D ≤ D') :
    μ.map ((Γ (S.X x)).map (homOfLE l)) ((Γ (T.X y)).map (homOfLE l')) ≫ δ'.hom =
      δ.hom ≫ (Γ (U.X z)).map (homOfLE L) := by
  obtain ⟨hz, he, rel⟩ := r
  obtain ⟨hz', he', rel'⟩ := r'
  refine U.pointer_detects hz' he' fun a => ?_
  obtain ⟨⟨a,b⟩,rfl⟩ := θ.surjective a
  rw [Category.assoc, Category.assoc, rel', μ.comp_map_assoc,
    S.pointer_square h rfl h' rfl l m, T.pointer_square i rfl i' rfl l' m',
    ← μ.comp_map_assoc, A.naturality,
    U.pointer_square hz he hz' he' L
      (add_le_add ((carry e).monotone' m) ((carry f).monotone' m')),
    ← Category.assoc δ.hom, rel, Category.assoc]

theorem Stamp₂.flip {A' : Stack μ σ (S.X x) (T.X y) (U.X z)}
    (r : S.Stamp₂ T U e f θ A A') :
    T.Stamp₂ S U f e ((Equiv.prodComm _ _).trans θ) A.flip A'.flip := by
  intro d d' k k' h h'
  unfold Label₂
  rw [add_comm]
  obtain ⟨hz, he, rel⟩ := r h' h
  exact ⟨hz, he, fun a b => rel b a⟩

end

variable {ν : BiAdd S.P T.P U.P} (A : Stack ν.day τ S.mat T.mat U.mat)

theorem exists_stamp₂
    (rl : ∀ d, (σ.left d).Rays T.rays U.rays)
    (rr : ∀ d', (σ.right d').Rays S.rays U.rays)
    (conc : ∀ᶠ d in S.rays.high, ∀ᶠ d' in T.rays.high, Concentrated (U.X z) (σ d d'))
    (step : ∀ {d d' k k'} (h : S.Pass x d k) (i : T.Pass y d' k'),
      ∃ δ, S.Label₂ T U e f θ A h i (D := σ d d') δ) :
    ∃ A' : Stack ν.day σ (S.X x) (T.X y) (U.X z), S.Stamp₂ T U e f θ A A' := by
  have build d d' : ∃ δ, ∀ {k k'} (h : S.Pass x d k) (i : T.Pass y d' k'),
      S.Label₂ T U e f θ A h i (D := σ d d') δ := by
    obtain ⟨k,h,_⟩ := S.pass_above x d 0
    obtain ⟨j,i,_⟩ := T.pass_above y d' 0
    obtain ⟨δ,r⟩ := step h i
    refine ⟨δ, fun {k' j'} h' i' => ?_⟩
    obtain ⟨δ',r'⟩ := step h' i'
    obtain ⟨_,h'',m⟩ := S.pass_above x d (k ⊔ k')
    obtain ⟨_,i'',n⟩ := T.pass_above y d' (j ⊔ j')
    obtain ⟨δ'',r''⟩ := step h'' i''
    rw [sup_le_iff] at m n
    have a := r.square r'' le_rfl le_rfl m.1 n.1 le_rfl
    have b := r'.square r'' le_rfl le_rfl m.2 n.2 le_rfl
    simp at a b
    rw [Iso.ext (a.symm.trans b)]
    exact r'
  choose g hg using build
  obtain ⟨A',a⟩ := Stack.lift_app rl rr (S.isPMat x) (T.isPMat y) (U.isPMat z)
    conc g (fun {d d' b b'} l m => by
      obtain ⟨_,h',_⟩ := S.pass_above x d' 0
      obtain ⟨_,i',_⟩ := T.pass_above y b' 0
      exact (hg d b (S.clears_grid x l.2 h') (T.clears_grid y m.2 i')).square
        (hg d' b' h' i') l m le_rfl le_rfl _)
  exact ⟨A', fun {d d' _ _} h i => by rw [a]; exact hg d d' h i⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
