module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Avatar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Spell


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 BSD.Bound

set_option maxHeartbeats 30000

namespace P2.Stack
universe h

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X X₁ : Sh I T (Obj P)} {Y Y₁ : Sh J U (Obj Q)} {Z Z₁ : Sh K V (Obj R)}
variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}
variable (S : Stack μ.day τ X Y Z) (S₁ : Stack μ.day τ X₁ Y₁ Z₁)
variable {t t₁ : T} {u u₁ : U} {v v₁ : V}
variable {x x₁ : P} {y y₁ : Q} {z z₁ : R}
variable (r : RepAt X t x) (s : RepAt Y u y) (w : RepAt Z v z)
variable (r₁ : RepAt X₁ t₁ x₁) (s₁ : RepAt Y₁ u₁ y₁) (w₁ : RepAt Z₁ v₁ z₁)

def atJoin (e : τ t u = v) : RepAt Z v (μ.obj x y) :=
  e ▸ r.viaStack S s

lemma repMap_atJoin (e : τ t u = v) :
    S.repMap r s (S.atJoin r s e) e.le = 𝟙 _ := by
  cases e; simp [atJoin]

lemma atJoin_send (e : τ t u = v) (e₁ : τ t₁ u₁ = v₁)
    (r₁ : RepAt X t₁ x₁) (s₁ : RepAt Y u₁ y₁)
    (a : t ≤ t₁) (b : u ≤ u₁) (c : v ≤ v₁) :
    (S.atJoin r s e).send (S.atJoin r₁ s₁ e₁) ((Γ Z).map (homOfLE c)) =
      μ.map (r.send r₁ ((Γ X).map (homOfLE a))) (s.send s₁ ((Γ Y).map (homOfLE b))) := by
  cases e; cases e₁
  simpa [atJoin] using (repIso_sq S r s (r.viaStack S s) S r₁ s₁
    (r₁.viaStack S s₁) (S.naturality a b)).symm

variable {S S₁}

@[reassoc]
lemma Rel.join_square {d d' d''} {f : Sat X X₁ d} {g : Sat Y Y₁ d'} {k : Sat Z Z₁ d''}
    (h : S.Rel S₁ f g k) (e : τ t u = v) (e₁ : τ t₁ u₁ = v₁)
    (a : t+d ≤ t₁) (b : u+d' ≤ u₁) (c : v+d'' ≤ v₁) :
    μ.map (r.send r₁ (f.Γ.app _ _ a)) (s.send s₁ (g.Γ.app _ _ b)) ≫ S₁.repMap r₁ s₁ w₁ e₁.le =
      S.repMap r s w e.le ≫ w.send w₁ (k.Γ.app _ _ c) := by
  cases e; cases e₁
  rw [repMap_self, repMap_self]
  exact repIso_sq _ _ _ _ _ _ _ _ (h.comm t t₁ u u₁ a b)

variable {T' U' V' : Type*} [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
  [AddCommGroup V'] [Preorder V'] [IsOrderedAddMonoid V']
variable {P' Q' R' : Type*} [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']
variable {I' J' K' : Type*} [Finite I'] [LinearOrder I'] [Finite J'] [LinearOrder J']
  [Finite K'] [LinearOrder K']
variable {X' : Sh I' T' (Obj P')} {Y' : Sh J' U' (Obj Q')} {Z' : Sh K' V' (Obj R')}
variable {μ' : BiAdd P' Q' R'} {τ' : TMap₂ T' U' V'} {S' : Stack μ'.day τ' X' Y' Z'}
variable {t' : T'} {u' : U'} {v' : V'} {z' : R'}

variable {F : P ⥤ P'} {G : Q ⥤ Q'} {H : R ⥤ R'} [F.Additive] [G.Additive] [H.Additive]
variable {sq : μ.Compare μ' F G H}
variable {i : TMap T T'} {j : TMap U U'} {k : TMap V V'}


lemma TransAt.join {x' : P'} {y' : Q'}
    {a : Txn (Obj.change F) i X X'}
    {b : Txn (Obj.change G) j Y Y'}
    {c : Txn (Obj.change H) k Z Z'}
    (w : RepAt Z v (μ.obj x y))
    (r' : RepAt X' t' x') (s' : RepAt Y' u' y') (w' : RepAt Z' v' z')
    (h : S.TransAt S' a b c sq.day t u)
    (l : i t ≤ t') (m : j u ≤ u') (n : k v ≤ v') (e : τ t u ≤ v) (e' : τ' t' u' ≤ v')
    (p : F.obj x = x') (q : G.obj y = y')
    (hr : a.repMap r r' l = eqToHom p) (hs : b.repMap s s' m = eqToHom q)
    (hw : S.repMap r s w e = 𝟙 _) :
    c.repMap w w' n = (sq.app x y).inv ≫ eqToHom (congrArg₂ μ'.obj p q) ≫
      S'.repMap r' s' w' e' := by
  subst x' y'
  simp only [eqToHom_refl,Category.id_comp] at *
  have p := h.repMap r s w r' s' w' l m n e e'
  rw [hr, hs, BiAdd.map_id, Category.id_comp, hw, H.map_id, Category.id_comp] at p
  rw [p,Iso.inv_hom_id_assoc]


lemma Square.joined {A : Sh I T (Obj P')} {B : Sh J U (Obj Q')} {C : Sh K V (Obj R')}
    {D : Stack μ'.day τ A B C}
    {a : Txn (Obj.change F) (.id _) X A} {b : Txn (Obj.change G) (.id _) Y B}
    {c : Txn (Obj.change H) (.id _) Z C}
    (e : τ t u = v)
    (h : S.Square D a b c sq.day) :
    D.repMap (x := t) (y := u) (z := v) (r.viaTxn a) (s.viaTxn b) ((S.atJoin r s e).viaTxn c) e.le =
      (sq.app x y).hom := by
  cases e
  let w := r.viaStack S s
  have l := (r.rel_compare s sq).comp (((RepBy.rel_viaStack S r s).change H).comp (w.rel_viaTxn c))
  have k := ((r.rel_viaTxn a).day μ' (s.rel_viaTxn b)).comp
    (D.rel_repIso (t := t) (u := u) (r.viaTxn a) (s.viaTxn b) (w.viaTxn c))
  erw [μ'.map_id,Category.id_comp,h.comm] at k
  rw [H.map_id,Category.id_comp,Category.comp_id] at l
  rw [repMap_self]
  exact k.unique l

end P2.Stack

namespace P6.Translate
open Epoch Cable

namespace Scenario

variable {X : Stage} (S : Scenario X) {I J : Type}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {A : Avatar X} {d t d' t' : Rise b.u} {m m' : Finset Bool}

abbrev corner (g : A.Gate b d t) (hm : m.Nonempty) :=
  (X.inkJoin b).obj ((A.roster b).E g hm) (S.guest b A.tag)

lemma hinge (A : Avatar X) (b : Bgt I) (d t : Rise b.u) (m) :
    X.split.tm X.zone b.u ((A.roster b).hat d t m) (S.guestPos b) =
      S.pos A b d t m := rfl

def sealAt (g : A.Gate b d t) (hm : m.Nonempty) :
    RepAt (A.ink b) (S.pos A b d t m) (S.corner g hm) :=
  without_expected_type (A.stack b).atJoin ((A.roster b).badge g hm) (S.sample b A.tag)
    (S.hinge A b d t m)

lemma stack_seal (g : A.Gate b d t) (hm : m.Nonempty) :
    (A.stack b).repMap ((A.roster b).badge g hm) (S.sample b A.tag)
      (S.sealAt g hm) (S.hinge A b d t m).le = 𝟙 _ :=
  (A.stack b).repMap_atJoin _ _ (S.hinge A b d t m)

lemma seal_inc (g : A.Gate b d t) (g' : A.Gate b d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : (A.roster b).hat d t m ≤ (A.roster b).hat d' t' m')
    (l' : S.pos A b d t m ≤ S.pos A b d' t' m') :
    (S.sealAt g hm).send (S.sealAt g' hm') ((Γ (A.ink b)).map (homOfLE l')) =
      (X.inkJoin b).map ((A.roster b).ready.inc (g.pole hm) (g'.pole hm')
        ((A.roster b).hat_le.mp l)) (𝟙 _) := by
  have h := (A.stack b).atJoin_send ((A.roster b).badge g hm) (S.sample b A.tag)
    (S.hinge A b d t m) (S.hinge A b d' t' m') ((A.roster b).badge g' hm') (S.sample b A.tag)
    l le_rfl l'
  rw [(A.roster b).badge_inc,show homOfLE (le_refl (S.guestPos b)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, RepBy.send_id] at h
  exact h

abbrev starTxn (A : Avatar X) (h : b.Change c r) :
    Txn (Obj.change (X.C.exactPull X.s h.param)) (X.starHop h).tm
      (A.roster b).film (A.roster c).film :=
  (A.roster b).txn h

lemma transAt (A : Avatar X) (h : b.Change c r) (i j) :
    (A.stack b).TransAt (A.stack c) (starTxn A h)
      (X.guestTxn h A.tag) (A.txn h) (X.zone.exactReCmp X.split h.param).day i j :=
  (A.stepStitch h).ink i j

lemma star_pull (h : b.Change c r) (g : A.Gate b d t) (hm : m.Nonempty) :
    (starTxn A h).repMap ((A.roster b).badge g hm) ((A.roster c).badge (g.pull h) hm)
      ((A.roster b).hat_pull h d t m).le = 𝟙 _ :=
  (A.roster b).badge_pull h g hm

lemma seal_pull (h : b.Change c r) (g : A.Gate b d t) (hm : m.Nonempty) :
    (A.txn h).repMap (S.sealAt g hm) (S.sealAt (g.pull h) hm) (S.pos_hop A h d t m).le =
      𝟙 _ := by
  have e := (transAt A h _ _).join
    ((A.roster b).badge g hm) (S.sample b A.tag) (S.sealAt g hm)
    ((A.roster c).badge (g.pull h) hm) (S.sample c A.tag) (S.sealAt (g.pull h) hm)
    ((A.roster b).hat_pull h d t m).le (S.guestPos_hop h).le (S.pos_hop A h d t m).le
    (S.hinge A b d t m).le (S.hinge A c _ _ m).le
    rfl rfl (star_pull h g hm) (S.sample_pull h A.tag) (S.stack_seal g hm)
  exact e.trans ((Category.id_comp _).trans ((Category.id_comp _).trans (S.stack_seal (g.pull h) hm)))

variable (p : Spend b)

abbrev softCorner (g : A.Gate b d t) (hm : m.Nonempty) : X.canvas p :=
  (p.rail.soft X.C X.t).obj (S.corner g hm)

abbrev softSeal (g : A.Gate b d t) (hm : m.Nonempty) :
    RepAt (A.pm p) (S.pos A b d t m) (S.softCorner p g hm) :=
  without_expected_type p.rail.lighten X.zone (w := A.score b) (ps := A.a.cuts b) (d := S.pos A b d t m)
    (a := S.corner g hm) (S.sealAt g hm)

abbrev bridge (g : A.Gate b d t) (hm : m.Nonempty) :=
  (p.rail.softCmp X.zone X.split).app ((A.roster b).E g hm) (S.guest b A.tag)

lemma softSquare :
    (A.stack b).Square (A.softStack p)
      (p.rail.softTxn X.starZone _ _) (p.rail.softTxn X.specZone _ _)
      (p.rail.softTxn X.zone _ _) (p.rail.softCmp X.zone X.split).day :=
  p.rail.pair_softSquare X.zone X.split (A.stitch b)

lemma bridge_stack (g : A.Gate b d t) (hm : m.Nonempty) :
    (A.softStack p).repMap ((A.roster b).softBadge p.rail g hm) (S.softSample p.rail A.tag)
      (S.softSeal p g hm) (S.hinge A b d t m).le = (S.bridge p g hm).hom :=
  without_expected_type (softSquare (A := A) p).joined ((A.roster b).badge g hm) (S.sample b A.tag) (S.hinge A b d t m)

lemma soft_pull {p : Spend b} {q : Spend c} (h : p.Change q r)
    (g : A.Gate b d t) (hm : m.Nonempty) :
    (A.softTxn h).repMap (S.softSeal p g hm) (S.softSeal q (g.pull h.budget) hm)
      (S.pos_hop A h.budget d t m).le = 𝟙 _ :=
  (h.pass.lighten_pull (A.blank b) (A.blank c) (A.matchesTray h.budget)
    (S.sealAt g hm) (S.sealAt (g.pull h.budget) hm)
    (S.pos_hop A h.budget d t m).le).trans
      ((congrArg (q.rail.soft X.C X.t).map (S.seal_pull h.budget g hm)).trans
        ((q.rail.soft X.C X.t).map_id _))

/-! ## Pins -/

private lemma postTwine {K : Type*} [Category* K] [Preadditive K] {a b d e w : K}
    {f : a ⟶ d} {g : b ⟶ d} {p : d ⟶ e}
    (h : Twine f g p) (i : e ≅ w) : Twine f g (p ≫ i.hom) := by
  refine ⟨{ h.split with s := i.inv ≫ h.split.s, f_π := ?_, g_π := ?_, s_π := ?_, total := ?_ }⟩
  · rw [← Category.assoc, h.left, zero_comp]
  · rw [← Category.assoc, h.right, zero_comp]
  · rw [Category.assoc, ← Category.assoc h.split.s, h.split.s_π]
    simp
  · rw [Category.assoc,Iso.hom_inv_id_assoc]
    exact h.split.total

abbrev inc (g : A.Gate b d t) (g' : A.Gate b d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : S.pos A b d t m ≤ S.pos A b d' t' m') :=
  (S.softSeal p g hm).send (S.softSeal p g' hm') ((Γ (A.pm p)).map (homOfLE l))

abbrev crownSeed (g : A.Gate b d t) := S.softSeal p g Finset.univ_nonempty

abbrev cradle (A : Avatar X) (b : Bgt I) := (X.inkJoin b).right (S.guest b A.tag)

abbrev full (A : Avatar X) (b : Bgt I) (d : Rise b.u) :
    (S.cradle A b).obj ((A.roster b).y.cut d) ≅ (S.copy A b).cut d :=
  (X.inkZip _ _ d).iso

abbrev crest (g : A.Gate b d t) :
    S.corner g Finset.univ_nonempty ⟶ (S.copy A b).cut d :=
  (S.cradle A b).map ((A.roster b).pin g) ≫ (S.full A b d).hom

abbrev pin (g : A.Gate b d t) :
    S.softCorner p g Finset.univ_nonempty ⟶ S.hem A p d :=
  (p.rail.soft X.C X.t).map (S.crest g)

lemma inc_eq (g : A.Gate b d t) (g' : A.Gate b d' t')
    (hm : m.Nonempty) (hm' : m'.Nonempty)
    (l : (A.roster b).hat d t m ≤ (A.roster b).hat d' t' m')
    (l' : S.pos A b d t m ≤ S.pos A b d' t' m') :
    S.inc p g g' hm hm' l' =
      (p.rail.soft X.C X.t).map ((S.cradle A b).map
        ((A.roster b).ready.inc (g.pole hm) (g'.pole hm')
          ((A.roster b).hat_le.mp l))) :=
  (p.rail.lighten_inc (S.sealAt g hm) (S.sealAt g' hm') l').trans
    (congrArg _ (S.seal_inc g g' hm hm' l l'))

lemma full_π (A : Avatar X) (b : Bgt I) (d d' : Rise b.u) :
    (S.cradle A b).map ((A.roster b).y.cutπ d d') ≫ (S.full A b d').hom =
      (S.full A b d).hom ≫ (S.copy A b).cutπ d d' :=
  X.joint.zip_π _ _ _ _

lemma twine (g : A.Gate b d t) :
    Twine
      (S.inc p g g (Finset.singleton_nonempty false) Finset.univ_nonempty
        (S.pos_mono A b le_rfl le_rfl (Finset.subset_univ _)))
      (S.inc p g g (Finset.singleton_nonempty true) Finset.univ_nonempty
        (S.pos_mono A b le_rfl le_rfl (Finset.subset_univ _)))
      (S.pin p g) := by
  rw [S.inc_eq p g g _ _ ((A.roster b).hat_mono le_rfl le_rfl (Finset.subset_univ {false})),
      S.inc_eq p g g _ _ ((A.roster b).hat_mono le_rfl le_rfl (Finset.subset_univ {true}))]
  exact (postTwine (((A.roster b).ready.twine g).map (S.cradle A b)) (S.full A b d)).map
    (p.rail.soft X.C X.t)

lemma pin_epi (g : A.Gate b d t) : Epi (S.pin p g) := (S.twine p g).epi

lemma pin_pull {p : Spend b} {q : Spend c} (h : p.Change q r) (g : A.Gate b d t) :
    (h.pass.pull X.C X.t).map (S.pin p g) = S.pin q (g.pull h.budget) := rfl

private lemma twice {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) {x y x' y' : C} {z z' : D} (f : x ⟶ y) (f' : x' ⟶ y')
    (p : F.obj y ⟶ z) (p' : F.obj y' ⟶ z') {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'}
    (e : f ≫ b = a ≫ f') (e' : F.map b ≫ p' = p ≫ c) :
    G.map (F.map f ≫ p) ≫ G.map c = G.map (F.map a) ≫ G.map (F.map f' ≫ p') := by
  rw [← G.map_comp, ← G.map_comp,Category.assoc, ← e', ← F.map_comp_assoc,e,F.map_comp_assoc]

lemma pin_π (g : A.Gate b d t) (g' : A.Gate b d' t')
    (ld : d' ≤ d) (lt : t ≤ t') :
    S.pin p g ≫ S.π A p d d' =
      S.inc p g g' Finset.univ_nonempty Finset.univ_nonempty
        (S.pos_mono A b ld lt le_rfl) ≫ S.pin p g' := by
  rw [S.inc_eq p g g' _ _ ((A.roster b).hat_mono ld lt le_rfl)]
  exact twice (S.cradle A b) (p.rail.soft X.C X.t) ((A.roster b).pin g)
    ((A.roster b).pin g') _ _ ((A.roster b).ready.pin_shift g g' ld lt) (S.full_π A b d d')

private lemma stack_square
    {C D E C' D' E' : Type*} [Category* C] [Category* D] [Category* E]
    [Category* C'] [Category* D'] [Category* E']
    [Preadditive C] [Preadditive D] [Preadditive E]
    [Preadditive C'] [Preadditive D'] [Preadditive E']
    {μ : BiAdd C D E} {ν : BiAdd C' D' E'}
    {F : C ⥤ C'} {G : D ⥤ D'} {H : E ⥤ E'} (e : μ.Compare ν F G H)
    {x x' : C} (f : x ⟶ x') (y : D) {z : E} (q : μ.obj x' y ⟶ z) :
    (e.app x y).hom ≫ H.map (μ.map f (𝟙 y) ≫ q) =
      ν.map (F.map f) (𝟙 (G.obj y)) ≫ ((e.app x' y).hom ≫ H.map q) := by
  rw [H.map_comp, ← e.naturality_assoc, G.map_id]

lemma bridge_pin (g : A.Gate b d t) :
    (S.bridge p g Finset.univ_nonempty).hom ≫ S.pin p g =
      (X.pmJoin p).map ((A.roster b).softPin p g) (𝟙 _) ≫ (S.zip A p d).hom := by
  rw [zip,X.pmZip_hom]
  exact stack_square (p.rail.softCmp X.zone X.split) ((A.roster b).pin g) (S.guest b A.tag)
    (S.full A b d).hom

end Scenario
end P6.Translate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
