module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat

/-!
# Freezing a stack at a represented twist
-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory SharedCat

universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R P' Q' R' : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

variable {X X₁ : Sh I T (Obj P)} {Y Y₁ : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')} {Z' : Sh K V (Obj R')}
variable {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'} [i.Additive] [j.Additive] [k.Additive]
variable {t t' : T} {u : U} {x x₁ : P} {y y₁ : Q} {z : R}

variable {a : Txn (Obj.change i) (TMap.id T) X X'}
  {b : Txn (Obj.change j) (TMap.id U) Y Y'}
  {c : Txn (Obj.change k) (TMap.id V) Z Z'}

namespace Txn
variable {F : P ⥤ Q} [F.Additive] {G : P' ⥤ Q'} [G.Additive]
  {τ : TMap T U}
  {S : Txn (Obj.change F) τ X Y}
  {S' : Txn (Obj.change G) τ X' Y'}
  {e : i ⋙ G ≅ F ⋙ j}

def RepSquare (S : Txn (Obj.change F) τ X Y)
    (S' : Txn (Obj.change G) τ X' Y')
    (a : Txn (Obj.change i) (TMap.id T) X X')
    (b : Txn (Obj.change j) (TMap.id U) Y Y')
    (e : i ⋙ G ≅ F ⋙ j) :=
  ∀ ⦃t x y⦄ (r : RepAt X t x) (s : RepAt Y (τ t) y),
    S'.repIso (r.viaTxn a) (s.viaTxn b) =
    e.app x ≪≫ j.mapIso (S.repIso r s)

lemma Square.repSquare (h : S.Square S' a b (Obj.changeSq e)) :
    S.RepSquare S' a b e := by
  rw [h.eq_rebase]
  exact fun _ _ _ r s => repIso_rebase ..

end Txn

namespace Txn
variable {F₁ F₂ : Obj P ⥤ Obj Q}
  {τ : TMap T U}
  {S : Txn F₁ τ X Y} {S₁ : Txn F₁ τ X₁ Y₁}
  {iso : F₁ ≅ F₂}

lemma fromChange {d e} {f : Sat X X₁ d} {g : Sat Y Y₁ e}
    (h : (S.changeF iso).Rel (S₁.changeF iso) f g) :
    S.Rel S₁ f g := by
  refine ⟨h.fee, fun x y w => ?_⟩
  have t := h.comm x y w
  simpa only [changeF_app,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    iso.inv.naturality_assoc,Category.assoc,cancel_epi] using t

lemma natChange {f : X ⟶ X₁} {g : Y ⟶ Y₁} (h : S.NatRel S₁ f g) :
    (S.changeF iso).NatRel (S₁.changeF iso) f g := by
  intro x
  rw [changeF_app,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
      changeF_app,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
      iso.inv.naturality_assoc,h x,Category.assoc]

end Txn

namespace Stack
variable {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
  {τ : TMap₂ T U V}
  {S : Stack μ.day τ X Y Z} {S' : Stack ν.day τ X' Y' Z'}
  {e : μ.Compare ν i j k} {Z₁ : Sh K V (Obj R)}

def leftIso (e : μ.Compare ν i j k) (x : P) :
    j ⋙ ν.left (i.obj x) ≅ μ.left x ⋙ k :=
  NatIso.ofComponents (e.app x) fun f => by
    simpa using! e.naturality (𝟙 x) f

def rightIso (e : μ.Compare ν i j k) (y : Q) :
    i ⋙ ν.right (j.obj y) ≅ μ.right y ⋙ k :=
  NatIso.ofComponents (fun x => e.app x y) fun f => by
    simpa using! e.naturality f (𝟙 y)

lemma Square.leftRep (h : S.Square S' a b c e.day) (r : RepAt X t x)
    (hx : Concentrated X t) (hx' : Concentrated X' t) :
    (S.leftRep r hx).RepSquare (S'.leftRep (r.viaTxn a) hx') b c (leftIso e x) := by
  intro _ _ _ s z
  rw [leftRep_repIso,leftRep_repIso,h.eq_rebase]
  exact repIso_rebase ..

lemma Square.rightRep (h : S.Square S' a b c e.day) (s : RepAt Y u y)
    (hy : Concentrated Y u) (hy' : Concentrated Y' u) :
    (S.rightRep s hy).RepSquare (S'.rightRep (s.viaTxn b) hy') a c (rightIso e y) := by
  intro _ _ _ r z
  rw [rightRep_repIso,rightRep_repIso,h.eq_rebase]
  exact repIso_rebase ..

lemma NatRel.leftRep {S₁ : Stack μ.day τ X Y₁ Z₁}
    {f : Y ⟶ Y₁} {g : Z ⟶ Z₁}
    (h : S.NatRel S₁ (𝟙 X) f g)
    (r : RepAt X t x) (hx : Concentrated X t) :
    (S.leftRep r hx).NatRel (S₁.leftRep r hx) f g := by
  refine Txn.natChange ?_
  intro u
  simpa only [Γmap_id,NatTrans.id_app] using! h t u

lemma NatRel.rightRep {S₁ : Stack μ.day τ X₁ Y Z₁}
    {f : X ⟶ X₁} {g : Z ⟶ Z₁}
    (h : S.NatRel S₁ f (𝟙 Y) g)
    (r : RepAt Y u y) (hy : Concentrated Y u) :
    (S.rightRep r hy).NatRel (S₁.rightRep r hy) f g := by
  refine Txn.natChange ?_
  intro t
  simpa only [Γmap_id,NatTrans.id_app] using! h t u

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsDirectedOrder D]
  {ρ : RayData I D T} {σ : RayData J D U} {θ : RayData K D V}
  {dL : T} {dR : U} {d : V}
  {f : Sat X' X' dL} {g : Sat Y' Y' dR} {q : Sat Z' Z' d}

variable (a) in
lemma test_leftRep (rl : ∀ t, (τ.left t).Rays σ θ) (rr : ∀ u, (τ.right u).Rays ρ θ)
    (hz : IsPMat θ Z') (hx : IsPMat ρ X) (hx' : IsPMat ρ X')
    (fee : Fee τ τ 0 dR d)
    (test : ∀ {t x} (r : RepAt X t x), Concentrated X t → ∀ h,
      (S'.leftRep (r.viaTxn a) h).Rel (S'.leftRep (r.viaTxn a) h) g q) :
    S'.Rel S' (.id _) g q := by
  refine rel_of_left rl rr hz.toIsWeak fee ?_
  filter_upwards [hx.repr_high,hx.conc_high,hx'.conc_high] with t ht h h'
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy ht
  exact ⟨h',Txn.fromChange (test r h h')⟩

variable (b) in
lemma test_rightRep (rl : ∀ t, (τ.left t).Rays σ θ) (rr : ∀ u, (τ.right u).Rays ρ θ)
    (hz : IsPMat θ Z') (hy : IsPMat σ Y) (hy' : IsPMat σ Y')
    (fee : Fee τ τ dL 0 d)
    (test : ∀ {u y} (r : RepAt Y u y), Concentrated Y u → ∀ h,
      (S'.rightRep (r.viaTxn b) h).Rel (S'.rightRep (r.viaTxn b) h) f q) :
    S'.Rel S' f (.id _) q := by
  suffices S'.flip.Rel S'.flip (.id _) f q from this.flip
  refine rel_of_left (r:=σ) (s:=ρ) ?_ ?_ hz.toIsWeak fee.flip ?_
  · exact rr
  · exact rl
  filter_upwards [hy.repr_high,hy.conc_high,hy'.conc_high] with t ht h h'
  obtain ⟨_,⟨r⟩⟩ := RepBy.exists_repBy ht
  exact ⟨h',Txn.fromChange (test r h h')⟩

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
