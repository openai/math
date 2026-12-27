module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Mileage

/-!
# Pairing resonances

Two coefficients paired, at sharp corners on some trays in the
maneuver. To check compatibility with motion labels on the product,
it suffices to do it separately for the two factors — provided we
used the resonance criterion there, with exact witnesses.

In fact we prove resonance again. The new witness uses:

* Exact stack of the witnesses.
* Equivariance on this stack via the θ external product rule
  (`Matches`). Reduce precision and invoke the equivariances of
  each factor here.
* Compatibility of the pin previews with this stack. We have
  to commute two transaction diagrams:
  vertical (soft comparison of stacks in the chamber), and
  sample (global to chamber, with the stitch compatibility).

There is no need for a precise-jet external product rule on
all arrows in soft slots themselves.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Cabinet

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 Dawn Motion _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Grid

variable {C : Context} {s t z : Finset ℝ} {R : Ray C.R.W.arch}
  (hz : C.Covers R.G z) (d : SplitZone s t z)

section

variable {X Y Z} {X' Y' Z'}
  (w : d.Stitch hz.zone u X Y Z)
  (p : d.Stitch hz.zone (mag lamp R.t) X' Y' Z')

structure Coordinates : Prop where
  line : StepStitch (here_lin R.toLens) w p
  fixed : hz.FixedPair d p.toWeft
  left : (hz.left d).TrayOK X'
  right : (hz.right d).TrayOK Y'
  total : hz.TrayOK Z'



@[instance_reducible]
def exactStack :=
  (hz.inkPair d lamp).stack p

@[instance_reducible]
def softStack :=
  ((R.shaft false).pair hz.zone d).stack p


namespace Coordinates

variable {m : NT lamp s} {n : NT lamp t}
  {i' : ((hz.left d).wx lamp).T} {j' : ((hz.right d).wx lamp).T}
  {i : ((hz.left d).zone.wx u).T} {j : ((hz.right d).zone.wx u).T}

private lemma angles (e : (hz.left d).tm lamp m = i') (f : (hz.right d).tm lamp n = j') :
    hz.tm lamp (d.stackNT lamp m n) = hz.join d lamp i' j' := by
  rw [← hz.join_tm, e, f]

private lemma traced (e : (traceTo (hz.left d)).tm i = i') (f : (traceTo (hz.right d)).tm j = j') :
    (traceTo hz).tm (d.tm hz.zone u i j) = hz.join d lamp i' j' := by
  erw [d.step_tm, e, f]


variable {M : C.exactCat s (mag lamp R.t)} {N : C.exactCat t (mag lamp R.t)}
  (s₁ : Seal (shelf (hz.left d) X') i' M) (s₂ : Seal (shelf (hz.right d) Y') j' N)
  (e : (hz.left d).tm lamp m = i') (f : (hz.right d).tm lamp n = j')



private lemma staged :
    (softStack hz d p).Staged
      (wash (hz.left d) s₁) (wash (hz.right d) s₂)
      (wash hz (Seal.via (exactStack hz d p) s₁ s₂))
      (hiss hz d ((hz.left d).dim.obj M) ((hz.right d).dim.obj N)).inv := by
  have z := ((R.shaft false).pair_softSquare hz.zone d p).staged s₁ s₂
  exact z


variable {hz d w p}


private lemma via_action
    {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
    {T U V T₀ U₀ V₀ : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    [AddCommGroup T₀] [Preorder T₀] [IsOrderedAddMonoid T₀]
    [AddCommGroup U₀] [Preorder U₀] [IsOrderedAddMonoid U₀]
    [AddCommGroup V₀] [Preorder V₀] [IsOrderedAddMonoid V₀]
    {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    {A : Bimod.{0} P} {B : Bimod.{0} Q} {D : Bimod.{0} R}
    {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
    {a : TMap T₀ T} {b : TMap U₀ U} {c : TMap V₀ V} {x : P} {y : Q}
    {θ : Theta A (a.functor ⋙ X)} {φ : Theta B (b.functor ⋙ Y)}
    {ψ : Theta D (c.functor ⋙ Z)} {μ : BiAdd P Q R} {m : μ.Edges A B D}
    {τ : TMap₂ T U V} {τ₀ : TMap₂ T₀ U₀ V₀}
    {S : Stack μ.day τ X Y Z} {sq : ∀ t u, τ (a t) (b u) = c (τ₀ t u)}
    (h : (S.trunc a b c τ₀ sq).Matches m θ φ ψ)
    {t u t₀ u₀} (p : Seal X t x) (q : Seal Y u y)
    (e : a t₀ = t) (f : b u₀ = u) (g : c (τ₀ t₀ u₀) = τ t u) :
    ψ.actAt g (Seal.via S p q).rep =
      m.edge (θ.actAt e p.rep) (φ.actAt f q.rep) := by
  have z := h.actAt e f g rfl rfl (.inl p.conc)
    p.rep q.rep (Seal.via S p q).rep
  erw [Seal.via_iso,Iso.refl_hom,Bimod.Equivar,Bimod.Square,Bimod.id_pre,Bimod.post_id] at z
  exact z.symm

private lemma sound (k : Coordinates hz d w p) :
    ringOut hz (Seal.via (exactStack hz d p) s₁ s₂) (angles hz d e f) =
      (hz.meterPair d).edge (ringOut (hz.left d) s₁ e) (ringOut (hz.right d) s₂ f) := by
  unfold ringOut
  rw [← hz.fade_tensor]
  have z := via_action (hz.theta_join d p k.fixed k.left k.right k.total)
    s₁ s₂ e f (angles hz d e f)
  have := congrArg hz.fade.edge z
  exact this


variable (k : Coordinates hz d w p)

private lemma parallel :
    (combine w).TransAt (softStack hz d p)
      (tracked (hz.left d) w.left_blank p.left_blank k.line.left)
      (tracked (hz.right d) w.right_blank p.right_blank k.line.right)
      (tracked hz w.final_blank p.final_blank k.line.total)
      ((Grid.pass R.toLens).reCmp hz.zone d).day i j :=
  k.line.paint (Grid.pass R.toLens) i j

variable {A : (hz.left d).meterBase.Cat} {B : (hz.right d).meterBase.Cat}
  {x₀ x : rail.Cat C s} {y₀ y : rail.Cat C t}
  {l : Entry (hz.left d) x A} {r : Entry (hz.right d) y B}
  {o : Entry hz ((outer hz d).obj x y) ((hz.meterTensor d).obj A B)}
  (c : Coupled hz d l r o)

include c in
private lemma leads {M' N'} (m : M' ⟶ A) (n : N' ⟶ B) :
    Stack.Ends ((Grid.pass R.toLens).reCmp hz.zone d)
      (feed (hz.left d) l m) (feed (hz.right d) r n)
      (hiss hz d M' N').inv (feed hz o ((hz.meterTensor d).map m n)) := by
  have g := couple_feed hz d c m n
  exact g.trans (Category.comp_id _).symm



include k c

variable {a : (hz.left d).meter.Hom A A} {b : (hz.right d).meter.Hom B B}

-- Avoid unfolding comparisons when checking proof arguments across
-- the various leg twist aliases.
attribute [local irreducible] LegTwist.instPartialOrder
lemma pair {p₁ : Seal (canvasSlot X) i x₀} {p₂ : Seal (canvasSlot Y) j y₀}
    {pin₁ pin₂}
    (px : Resonance (hz.left d) X X' m p₁ pin₁ l a)
    (py : Resonance (hz.right d) Y Y' n p₂ pin₂ r b) :
    Resonance hz Z Z' (d.stackNT lamp m n) (Seal.via (combine w) p₁ p₂)
      ((outer hz d).map pin₁ pin₂) o ((hz.meterPair d).edge a b) := by
  obtain ⟨i',e₁,l₁,M,r₁,g,sq₁,wx⟩ := px
  obtain ⟨j',e₂,l₂,N,r₂,h,sq₂,wy⟩ := py
  refine ⟨_,angles hz d e₁ e₂,traced hz d l₁ l₂,_,
    Seal.via (exactStack hz d p) r₁ r₂, (hz.meterTensor d).map g h, ?_,?_⟩
  · erw [sound r₁ r₂ e₁ e₂ k]
    exact (hz.meterPair d).square sq₁ sq₂
  · intro _ _ _
    have z := (k.parallel (i := i) (j := j)).preview (t' := i') (u' := j')
      (traced hz d l₁ l₂).le (wx _ _ _) (wy _ _ _)
      (staged hz d p r₁ r₂) (leads c g h)
    exact z



variable {u₃ : (hz.zone.wx u).T} (eq : d.tm hz.zone u i j = u₃)

/-- Extend with a negative/other seal on the right. -/
lemma right_glint {g : Glint (canvasSlot X) i x} {s₂ : Seal (canvasSlot Y) j y}
    (px : Tremolo (hz.left d) X X' m g l a)
    (py : Resounds (hz.right d) Y Y' n s₂ r b) :
    Tremolo hz Z Z' (d.stackNT lamp m n) (Glint.extendRight (combine w) g s₂ eq)
      o ((hz.meterPair d).edge a b) := by
  obtain ⟨_,wx,h⟩ := px
  refine ⟨_, k.pair c wx py, ?_⟩
  have e := Resonance.angle py
  intro i
  obtain ⟨v,lo,hi,p⟩ := h i
  exact ⟨_, (d.stackNT lamp).monotone lo le_rfl, (d.stackNT lamp).monotone hi le_rfl,
    (angles hz d p e).trans (traced hz d rfl rfl).symm⟩



/-- Extend with a negative/other seal on the left. -/
lemma left_glint {s₁ : Seal (canvasSlot X) i x} {g : Glint (canvasSlot Y) j y}
    (px : Resounds (hz.left d) X X' m s₁ l a)
    (py : Tremolo (hz.right d) Y Y' n g r b) :
    Tremolo hz Z Z' (d.stackNT lamp m n) (Glint.extendLeft (combine w) s₁ g eq)
      o ((hz.meterPair d).edge a b) := by
  obtain ⟨_,wy,h⟩ := py
  refine ⟨_, k.pair c px wy, ?_⟩
  have e := Resonance.angle px
  intro i
  obtain ⟨v,lo,hi,p⟩ := h i
  exact ⟨_, (d.stackNT lamp).monotone le_rfl lo, (d.stackNT lamp).monotone le_rfl hi,
    (angles hz d e p).trans (traced hz d rfl rfl).symm⟩

end Coordinates
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Cabinet
