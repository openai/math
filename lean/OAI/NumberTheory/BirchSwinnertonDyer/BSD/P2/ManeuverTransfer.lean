module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Viewer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt

/-!
# Reader labels for motion testing

Suppose we have a transaction to another physical slot equipped
with a Delta-action at nominal twists. We get labels back at the
source at twists getting taken to nominal twists.
Compatibility for other arrows such as wires, and reading formulas
based on peaks and seals.
-/

public noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory SharedCat
open P4.Dawn

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T U : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {W : Type}
  [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]


namespace Txn
section

variable {X X' : Sh I T (Obj P)} {Y Y' : Sh I U (Obj Q)}
  {τ : TMap T U}

private lemma rel_cmp {F G : Obj P ⥤ Obj Q}
    {S : Txn F τ X Y} {S' : Txn F τ X' Y'}
    {d e} {f : Sat X X' d} {g : Sat Y Y' e}
    (i : F ≅ G) (h : S.Rel S' f g) :
    (S.changeF i).Rel (S'.changeF i) f g :=
  ⟨h.fee,fun x y a => by
    change G.map _ ≫ i.inv.app _ ≫ _ = (_ ≫ _) ≫ _
    rw [i.inv.naturality_assoc,h.comm,Category.assoc]
    rfl⟩

variable {F : P ⥤ Q} [F.Additive] (G : Q ⥤ R) [G.Additive]
  (S : Txn (Obj.change F) τ X Y)

/-- Push coefficients on the right. -/
def relay : Txn (Obj.change (F ⋙ G)) τ X ((Sh.push (Obj.change G)).obj Y) :=
  S.chain (.push _ _)


lemma via_relay {t x} (r : RepAt X t x) :
    r.viaTxn (S.relay G) = (r.viaTxn S).viaPush G :=
  S.viaTxn_chain _ _

variable {S}

lemma Rel.relay {S' : Txn (Obj.change F) τ X' Y'}
    {d e} {f : Sat X X' d} {g : Sat Y Y' e} (h : S.Rel S' f g) :
    (S.relay G).Rel (S'.relay G) f (g.push (Obj.change G)) :=
  rel_cmp (Obj.changeComp F G).symm (h.trans (rel_push ..))
end
end Txn

variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {b : TMap V U} {B : Bimod.{0} Q}
  {X X' : Sh I T (Obj P)} {Y Y' : Sh I U (Obj Q)}
  {m m' : V} {u u' : U}

namespace Theta

variable (θ : Theta B (b.functor ⋙ Y))

private abbrev Panel (Y : Sh I U (Obj Q)) (B : Bimod.{0} Q) :=
  (Sh.push (Obj.change B.inc)).obj Y

private def card (e : b m = u) :
    (Panel Y B).obj u ⟶ (Panel Y B).obj u :=
  e ▸ θ.hom.app m



private lemma card_send (e : b m = u) {x} (r : RepAt Y u x) :
    (r.viaPush B.inc).Rel (r.viaPush B.inc)
      ((sections I _).map (θ.card e)) (B.edge (θ.actAt e r)) := by
  cases e
  exact (RepBy.send_eq ..).mp (θ.send (t := m) r)

variable {θ}

omit [Finite I] [LinearOrder I] in
private lemma card_sq {φ : Theta B (b.functor ⋙ Y')} {d d₀}
    {g : Sat Y Y' d} (a : Plays b θ φ d₀ g)
    (e : b m = u) (e' : b m' = u') (p : m + d₀ ≤ m') (q : u + d ≤ u') :
    (g.push (Obj.change B.inc)).app _ _ q ≫ φ.card e' =
      θ.card e ≫ (g.push (Obj.change B.inc)).app _ _ q := by
  cases e; cases e'
  exact ((respects_app ..).mp a.respects m m' p).symm

end Theta

namespace Txn

abbrev listener (F : P ⥤ Q) [F.Additive] (B : Bimod.{0} Q) : Viewer P where
  Q := _
  L := F ⋙ B.inc
  R := F ⋙ B.inc

lemma respects_listener (F : P ⥤ Q) [F.Additive] (B : Bimod.{0} Q) {x y} (a c) (f : x ⟶ y) :
    (listener F B).Respects (B.edge a) (B.edge c) f ↔
      B.Equivar (F.map f) a c := by
  rw [Bimod.Equivar,B.square_iff]
  exact eq_comm

variable {r : RayData I W T} {τ : TMap T U}
  {F : P ⥤ Q} [F.Additive]
  (S : Txn (Obj.change F) τ X Y)
  (S' : Txn (Obj.change F) τ X' Y')
  (x : PairedPM r τ X Y) (x' : PairedPM r τ X' Y')
  (θ : Theta B (b.functor ⋙ Y)) (θ' : Theta B (b.functor ⋙ Y'))
  {t t' : T}

private abbrev speaker (B : Bimod.{0} Q) (t) :=
  (S.relay B.inc).sharp (x.push B.inc) t

/-- Label pulled back from the nominal action. -/
def tune (e : b m = τ t) : (listener F B).Look (X.obj t) :=
  (S.speaker x B t).hom ≫ θ.card e ≫ (S.speaker x B t).inv

variable {S S' θ θ'}

lemma Rel.tune {d e d₀} {f : Sat X X' d} {g : Sat Y Y' e}
    (a : S.Rel S' f g) (p : Theta.Plays b θ θ' d₀ g)
    (h : b m = τ t) (h' : b m' = τ t') (l : m + d₀ ≤ m') (q : t+d ≤ t') :
    (listener F B).Follows (S.tune x θ h) (S'.tune x' θ' h') (f.app _ _ q) := by
  have z := (a.relay B.inc).sharp (x.push B.inc) (x'.push B.inc) _ _ q
  have w := Theta.card_sq p h h' l (a.fee q)
  have square {C : Type _} [Category C] {X X' Y Y' : C}
      {f : X ⟶ X'} {g : Y ⟶ Y'} {k : X ≅ Y} {k' : X' ≅ Y'}
      {a : Y ⟶ Y} {a' : Y' ⟶ Y'} (e : f ≫ k'.hom = k.hom ≫ g) (d : g ≫ a' = a ≫ g) :
      f ≫ k'.hom ≫ a' ≫ k'.inv = (k.hom ≫ a ≫ k.inv) ≫ f := by
    rw [← cancel_mono k'.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, e, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, e, Category.assoc,d]
  have := square z w
  exact this

lemma NatRel.tune {f : X ⟶ X'} {g : Y ⟶ Y'}
    (a : S.NatRel S' f g) (p : θ.Natural θ' (Functor.whiskerLeft b.functor g))
    (h : b m = τ t) :
    (listener F B).Follows (S.tune x θ h) (S'.tune x' θ' h) (f.app t) := by
  have := a.ofNat.tune x x' ((Theta.Plays.ofNat_iff ..).mpr p) h h
    (add_zero _).le (add_zero _).le
  simpa [Sat.ofNat_app] using this

variable (S θ)

lemma tune_le (h : b m = τ t) (h' : b m' = τ t') (l : m ≤ m') (q : t ≤ t') :
    (listener F B).Follows (S.tune x θ h) (S.tune x θ h') (X.map (homOfLE q)) :=
  (Rel.id S).tune x x (.id ..) h h'
    (by simpa using l) (by simpa using q)


section
omit [IsDirectedOrder W]

private lemma detect_sharp {z} (r : RepAt X t z)
    (a : Y.obj (τ t) ⟶ Y.obj (τ t)) {f}
    (p : (r.viaTxn S).Rel (r.viaTxn S) ((sections I _).map a) f) :
    DetectLook (Obj.change F) (Obj.change F) (X.obj t) (r.change F) (r.change F)
      ((S.sharp x t).hom ≫ a ≫ (S.sharp x t).inv) f := by
  have w : (sections I _).map (S.sharp x t).inv ≫ (Sh.secPush (Obj.change F) (X.obj t)).inv =
      (S.app t).inv := by
    have hh : Sh.secPush (Obj.change F) (X.obj t) ≪≫ (sections I _).mapIso (S.sharp x t) =
        S.app t := Iso.ext (S.sec_sharp x t)
    exact congrArg Iso.inv hh
  rw [DetectLook,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,w,
    S.sec_sharp_assoc]
  have j := r.rel_viaTxn S
  have l := RepBy.Rel.symm (i := Iso.refl _) j
  simpa using! j.comp (p.comp l)

lemma sees_tune {z} (p : Seal X t z) (e : b m = τ t) :
    (listener F B).Sees p (S.tune x θ e) (B.edge (θ.actAt e (p.rep.viaTxn S))) := by
  rw [sees_detect]
  refine (S.relay B.inc).detect_sharp (x.push B.inc) p.rep _ ?_
  rw [via_relay]
  exact θ.card_send e _


/-- Action on the peak, via the tested transaction. -/
def peakAct {z} (p : Seal X t z) (e : b m = τ t) : B.Hom (F.obj z) (F.obj z) :=
  θ.actAt e (p.rep.viaTxn S)

lemma peak_iso {z} (p : Seal X t z) (e : b m = τ t)
    (k : τ t = u) {y} (q : RepAt Y u y) :
    B.Equivar (S.repIsoTo k p.rep q).hom (S.peakAct θ p e) (θ.actAt (e.trans k) q) := by
  cases k
  rw [repIsoTo_rfl,repIso_cmp]
  exact θ.actAt_cmp ..

/-- Pin criterion for a specified edge, via nominal twist `m`. -/
@[expose] def Carries {y z} (m : V) (p : Seal X t z) (pin : z ⟶ y)
    (a : B.Hom (F.obj y) (F.obj y)) : Prop :=
  ∃ e : b m = τ t, B.Equivar (F.map pin) (S.peakAct θ p e) a

variable {S θ}

lemma Carries.sees {z} {p : Seal X t z} {a}
    (h : S.Carries θ m p (𝟙 _) a) (e : b m = τ t) :
    (listener F B).Sees p (S.tune x θ e) (B.edge a) := by
  obtain ⟨_,h⟩ := h
  rw [F.map_id,Bimod.Equivar,B.square_iff,B.inc.map_id,Category.comp_id,Category.id_comp] at h
  rw [← h]
  exact S.sees_tune ..


/-- The arms of a pane come from nominal twists in response to
the transaction; these lie between prescribed nominal twists. -/
@[expose] def ArmAngles (τ : TMap T U) (b : TMap V U) (q : Pane t) (m n : V) : Prop :=
  ∀ i, ∃ v, m ≤ v ∧ v ≤ n ∧ b v = τ (q.arm i)

end
variable {S θ}

lemma Carries.reads {z n} {g : Glint X t z} {a}
    (h : S.Carries θ n g.hat g.pin a)
    (e : b m = τ t) (hg : ArmAngles τ b g.pane m n) :
    (listener F B).Reads g (S.tune x θ e) (B.edge a) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨v,l,r,f⟩ := hg false
  obtain ⟨v',l',r',f'⟩ := hg true
  refine ⟨_,_,?_, S.sees_tune x θ _ k, (respects_listener ..).mpr h⟩
  exact ⟨⟨_,_,S.tune_le x θ e f l _, S.tune_le x θ e f' l' _,
    S.tune_le x θ f k r _, S.tune_le x θ f' k r' _⟩⟩


omit [IsOrderedAddMonoid T] [IsOrderedAddMonoid U] [IsOrderedAddMonoid V] in
lemma ArmAngles.forward {T' U' V' : Type*}
    [AddCommGroup T'] [Preorder T']
    [AddCommGroup U'] [Preorder U']
    [AddCommGroup V'] [Preorder V']
    {τ' : TMap T' U'} {b' : TMap V' U'} {t'' : T'} {q : Pane t} {n}
    (h : ArmAngles τ b q m n)
    (z : T → T') (hz : Monotone z)
    (r : V → V') (hr : Monotone r)
    (map : ∀ v t, b v = τ t → b' (r v) = τ' (z t))
    (e : z t = t'') :
    ArmAngles τ' b' (q.forward z hz e) (r m) (r n) := by
  intro i
  obtain ⟨v,l,u,c⟩ := h i
  exact ⟨r v,hr l,hr u,map _ _ c⟩



/-- A map out of a transported peak that recovers the sampled pin. -/
@[expose] def Preview (S : Txn (Obj.change F) τ X Y) {y z w}
    (p : Seal X t z) (pin : z ⟶ y) (l : τ t ≤ u) (d : RepAt Y u w) (n : w ⟶ F.obj y) :=
  S.repMap p.rep d l ≫ n = F.map pin

lemma Preview.carries {y z w} {p : Seal X t z} {pin : z ⟶ y}
    (l : τ t = u) (na : b m = u) {d : RepAt Y u w} {n a}
    (h : S.Preview p pin l.le d n)
    (sq : B.Equivar n (θ.actAt na d) a) :
    S.Carries θ m p pin a := by
  refine ⟨na.trans l.symm, ?_⟩
  rw [← h]
  cases l
  rw [repMap_self,repIso_cmp]
  exact (θ.actAt_cmp ..).comp sq

end Txn


namespace Stack

variable {J K : Type*} [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
  {T' U' V' : Type*}
  [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
  [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']
  {P' Q' R' : Type*} [Category.{0} P'] [Category.{0} Q'] [Category.{0} R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

variable {τ : TMap₂ T U V} {σ : TMap₂ T' U' V'}
  {α : TMap T T'} {β : TMap U U'} {γ : TMap V V'}
  {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
  {i : P ⥤ P'} {j : Q ⥤ Q'} {k : R ⥤ R'}
  [i.Additive] [j.Additive] [k.Additive]
  {sq : μ.Compare ν i j k}
  {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
  {S : Stack μ.day τ X Y Z}
  {t : T} {x : P} {y : Q}

section
variable {X' : Sh I T' (Obj P')} {Y' : Sh J U' (Obj Q')} {Z' : Sh K V' (Obj R')}
  {p : Txn (Obj.change i) α X X'} {q : Txn (Obj.change j) β Y Y'}
  {w : Txn (Obj.change k) γ Z Z'} {S' : Stack ν.day σ X' Y' Z'}
  {t' : T'} {u' : U'} {x' : P'} {y' : Q'} {z' : R'}



private lemma via_pair (h : S.TransAt S' p q w sq.day t u)
    (a : Seal X t x) (b : Seal Y u y)
    (d : RepAt X' t' x') (e : RepAt Y' u' y') (f : RepAt Z' (σ t' u') z')
    (l : α t ≤ t') (r : β u ≤ u') (g : γ (τ t u) ≤ σ t' u') :
    ν.map (p.repMap a.rep d l) (q.repMap b.rep e r) ≫ (S'.repIso d e f).hom =
      (sq.app _ _).hom ≫ w.repMap (Seal.via S a b).rep f g := by
  have z := h.repMap a.rep b.rep (Seal.via S a b).rep d e f l r g le_rfl le_rfl
  have s := Seal.via_iso S a b
  rw [repIsoTo_rfl] at s
  rw [repMap_self,repMap_self,s,Iso.refl_hom,k.map_id,Category.id_comp] at z
  exact z


@[expose] def Staged (S' : Stack ν.day σ X' Y' Z')
    (d : RepAt X' t' x') (e : RepAt Y' u' y') (f : RepAt Z' (σ t' u') z')
    (g : ν.obj x' y' ⟶ z') : Prop :=
  (S'.repIso d e f).hom = g

@[expose] def Ends (sq : μ.Compare ν i j k)
    (m : x' ⟶ i.obj x) (n : y' ⟶ j.obj y)
    (g : ν.obj x' y' ⟶ z') (r : z' ⟶ k.obj (μ.obj x y)) : Prop :=
  g ≫ r = ν.map m n ≫ (sq.app _ _).hom



lemma TransAt.preview (h : S.TransAt S' p q w sq.day t u)
    {a : Seal X t x} {b : Seal Y u y}
    {d : RepAt X' t' x'} {e : RepAt Y' u' y'} {f : RepAt Z' (σ t' u') z'}
    {l : α t ≤ t'} {r : β u ≤ u'} (ok : γ (τ t u) ≤ σ t' u')
    {x₁ y₁} {pin : x ⟶ x₁} {tip : y ⟶ y₁} {m n g v}
    (px : p.Preview a pin l d m) (py : q.Preview b tip r e n)
    (stage : S'.Staged d e f g) (z : Ends sq m n g v) :
    w.Preview (Seal.via S a b) (μ.map pin tip) ok f v := by
  rw [Txn.Preview, ← cancel_epi (sq.app _ _).hom,
    ← Category.assoc, ← via_pair h a b d e f l r ok,
    Category.assoc, stage, z, ν.comp_map_assoc, px, py, sq.naturality]

end

lemma Square.staged
    {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')} {Z' : Sh K V (Obj R')}
    {p : Txn (Obj.change i) (.id T) X X'} {q : Txn (Obj.change j) (.id U) Y Y'}
    {w : Txn (Obj.change k) (.id V) Z Z'} {S' : Stack ν.day τ X' Y' Z'}
    (h : S.Square S' p q w sq.day)
    (a : Seal X t x) (b : Seal Y u y) :
    S'.Staged (a.rep.viaTxn p) (b.rep.viaTxn q)
      ((Seal.via S a b).rep.viaTxn w) (sq.app _ _).hom := by
  have sqr : S.TransAt S' p q w sq.day t u :=
    ⟨le_rfl, by erw [Txn.into_self]; exact h.comm ..⟩
  have z := via_pair sqr a b (a.rep.viaTxn p) (b.rep.viaTxn q)
    ((Seal.via S a b).rep.viaTxn w) le_rfl le_rfl le_rfl
  erw [p.repMap_self,q.repMap_self,w.repMap_self,
    Txn.repIso_viaTxn,Txn.repIso_viaTxn,Txn.repIso_viaTxn,
    Iso.refl_hom,Iso.refl_hom,Iso.refl_hom,ν.map_id,Category.id_comp,Category.comp_id] at z
  exact z


end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
