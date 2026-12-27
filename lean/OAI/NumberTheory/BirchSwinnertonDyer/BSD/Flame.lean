module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Dab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shaft

/-!
# Literal rebase of a paint change-of-coefficients transaction

Such transactions arise from a dab, i.e. iso after coefficient change.
Propagates theta placement actions on the nose.

-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits SharedCat Sh

universe v
variable {I T : Type*} [Finite I] [LinearOrder I]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Dab

section Linear
variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D']
variable {F : C ⥤ D} {G : C' ⥤ D'} {i : C ⥤ C'} {j : D ⥤ D'}
variable {X X' : Sh I T C} {Y Y' : Sh I T D}
variable (p : Dab F X Y) (q : Dab F X' Y')

lemma map_zero [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    p.map q 0 = 0 := (p.map_eq q _ _).mpr (by simp)

variable (sq : i ⋙ G ≅ F ⋙ j)

/-- Dab on pushforwards. -/
def rebase : Dab G ((push i).obj X) ((push j).obj Y) where
  iso := Functor.isoWhiskerLeft X ((Functor.whiskeringRight _ _ _).mapIso sq)
    ≪≫ (push j).mapIso p.iso

omit [Finite I] [LinearOrder I] [AddCommGroup T] [IsOrderedAddMonoid T]
  [Abelian C] [Abelian D] [Abelian C'] [Abelian D'] in
lemma rebase_app (t c) :
    ((p.rebase sq).iso.hom.app t).app c =
      sq.hom.app _ ≫ j.map ((p.iso.hom.app t).app c) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma sat_rebase {d} (f : Sat X X' d) :
    (p.rebase sq).sat (q.rebase sq) (f.push i) = (p.sat q f).push j := by
  rw [sat_eq]
  apply Sat.ext
  intro t t' h
  apply NatTrans.ext; funext c
  rw [Sat.append_app, Sat.prepend_app, NatTrans.comp_app, NatTrans.comp_app,
      rebase_app, rebase_app]
  erw [sq.hom.naturality_assoc ((f.app t t' h).app c), Category.assoc]
  congr 1
  exact (j.map_comp _ _).symm.trans ((congrArg j.map
    (NatTrans.congr_app (p.sat_square q f t t' h) c)).trans (j.map_comp _ _))

lemma map_rebase (f : X ⟶ X') :
    (p.rebase sq).map (q.rebase sq) ((push i).map f) = (push j).map (p.map q f) := by
  have := congrArg Sat.nat (p.sat_rebase q sq (Sat.ofNat f))
  rw [nat_sat,sat_ofNat] at this
  change (p.rebase sq).map _ ((push i).map (Sat.ofNat f).nat) =
    (push j).map (Sat.ofNat (p.map q f)).nat at this
  simpa using this

variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable (a : TMap U T)

def trunc : Dab F (a.functor ⋙ X) (a.functor ⋙ Y) where
  iso := Functor.isoWhiskerLeft _ p.iso

lemma map_trunc (f : X ⟶ X') :
    (p.trunc a).map (q.trunc a) (Functor.whiskerLeft _ f) =
      Functor.whiskerLeft _ (p.map q f) :=
  (map_eq ..).mpr (congrArg (Functor.whiskerLeft a.functor) ((p.map_eq q _ _).mp rfl))

lemma sat_trunc {d d₀} (f : Sat X X' d) (h : d ≤ a.lin d₀) :
    (p.trunc a).sat (q.trunc a) (f.trunc a h) = (p.sat q f).trunc a h :=
  (sat_eq ..).mpr (Sat.ext fun _ _ _ => p.sat_square q f _ _ _)

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

set_option backward.isDefEq.respectTransparency false

@[reassoc] lemma txn_π (t c) :
    (p.txn.app t).hom ≫ Γπ Y t c =
      F.map (Γπ X t c) ≫ ((p.iso.hom.app t).app c) := by
  have d := (canon (X := X) (F := F) rfl).natRel p (𝟙 X) t
  have e : (canon rfl).map p (𝟙 X) = p.iso.hom :=
    (map_eq ..).mpr (by rw [(push F).map_id]; rfl)
  rw [Γmap_id,NatTrans.id_app,F.map_id, Category.id_comp,e,txn_canon,Txn.canon_refl] at d
  erw [d, Category.assoc, Γmap_app_π]
  exact Γpush_hom_π_assoc ..

lemma txn_trunc : (p.trunc a).txn = p.txn.vtrunc a := by
  ext t
  apply Γ_hom_ext
  intro c
  erw [txn_π]
  exact (p.txn_π _ _).symm

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable [PreservesFiniteLimits i] [PreservesFiniteColimits i]
variable [PreservesFiniteLimits j] [PreservesFiniteColimits j]

lemma square_rebase :
    p.txn.Square (p.rebase sq).txn (Txn.push i X) (Txn.push j Y) sq := by
  constructor
  intro t
  apply Γ_hom_ext
  intro c
  erw [Category.assoc,txn_π, Category.assoc, Category.assoc]
  change G.map ((Γpush i X).hom.app t) ≫ _ = _ ≫ _ ≫ (Γpush j Y).hom.app t ≫ Γπ _ _ _
  erw [← G.map_comp_assoc, Γpush_hom_π, Γpush_hom_π, ← j.map_comp, txn_π, rebase_app,
    sq.hom.naturality_assoc (Γπ X t c), j.map_comp]
  rfl

end Linear

variable {P Q : Type*} [Category.{v} P] [Category.{v} Q] [Preadditive P] [Preadditive Q]
variable {B : Bimod.{v} P} {E : Bimod.{v} Q}
variable {X X' : Sh I T (Obj P)} {Y Y' : Sh I T (Obj Q)}
variable {F : P ⥤ Q} [F.Additive]
variable (p : Dab (Obj.change F) X Y) (q : Dab (Obj.change F) X' Y') (m : Bimod.Map B E F)

/-- Induced dab for the square-zero extension. -/
abbrev delta := p.rebase (Obj.changeSq (Txn.deltaSq m))

lemma txn_delta : (p.delta m).txn = p.txn.delta m :=
  (p.square_rebase _).eq_rebase

/-- Push an action along the coefficient dab. -/
def theta (θ : Theta B X) : Theta E Y where
  hom := (p.delta m).map (p.delta m) θ.hom
  kernel := by
    let sq : Obj.change B.proj ⋙ Obj.change F ≅ Obj.change m.delta ⋙ Obj.change E.proj :=
      Obj.changeSq (Iso.refl _)
    rw [← map_rebase _ _ sq, θ.kernel,Dab.map_zero]

lemma matches_theta (θ : Theta B X) :
    p.txn.Matches m θ (p.theta m θ) := by
  rw [Txn.Matches, ← txn_delta]
  exact (p.delta m).natRel (p.delta m) θ.hom

variable {θ : Theta B X} {φ : Theta B X'}

lemma natural (f : X ⟶ X') (h : θ.Natural φ f) :
    (p.theta m θ).Natural (q.theta m φ) (p.map q f) := by
  have d := congrArg ((p.delta m).map (q.delta m)) h
  rw [map_comp _ (p.delta m), map_comp _ (q.delta m)] at d
  erw [map_rebase] at d
  exact d

lemma respects {d} (f : Sat X X' d) (h : θ.Respects φ f) :
    (p.theta m θ).Respects (q.theta m φ) (p.sat q f) := by
  have v := congrArg ((p.delta m).sat (q.delta m)) h
  rw [sat_prepend _ (p.delta m), sat_append _ (q.delta m)] at v
  erw [sat_rebase] at v
  exact v

variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable (a : TMap U T)

lemma plays {θ : Theta B (a.functor ⋙ X)} {φ : Theta B (a.functor ⋙ X')}
    {d d₀} {f : Sat X X' d} (h : Theta.Plays a θ φ d₀ f) :
    Theta.Plays a ((p.trunc a).theta m θ) ((q.trunc a).theta m φ) d₀ (p.sat q f) :=
  ⟨h.le, by rw [← sat_trunc]; exact Dab.respects _ _ m _ h.respects⟩

end Dab
end BSD.P2

namespace BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P6 Motion

namespace P6.Rail

variable {C : Context} {I : Type} {u : I → ℝ} {s : Finset ℝ}
variable (P : Rail u) (hs : C.Zone s)

abbrev softDab := ((hs.ink u).further_extend (P.soft C s)).da

lemma softDab_txn (x ps) :
    (P.softDab hs x ps).txn = P.softTxn hs x ps := rfl

lemma softDab_π (x ps) :
    (P.softDab hs x []).map (P.softDab hs x ps)
      (QSlot.π ((hs.ink u).pa x) ps) =
      QSlot.π ((P.paint hs).pa x) ps := by
  rw [softDab, WX.Paint.Further.da, Dab.slot_nil]
  exact Dab.map_π ..

lemma softDab_push {x y ps qs d}
    (f : Sat ((hs.wx u).station.slot x ps) ((hs.wx u).station.slot y qs) d) :
    (P.softDab hs x ps).sat (P.softDab hs y qs) ((hs.ink u).push f) = (P.paint hs).push f :=
  ((hs.ink u).further_extend (P.soft C s)).push f

end P6.Rail

namespace P4.Context.Covers
variable {C : Context} {R : Ray C.R.W.arch} {s t z : Finset ℝ}
variable (h : C.Covers R.G s) (bi : Bool)

/-- Paint in Lens chamber. -/
abbrev lampPaint := (R.shaft bi).paint h.zone

abbrev pane := h.screen (h.lampPaint bi)

/-- Chamber action on every slot. -/
def flame (x ps) : Theta (h.jet bi) (h.pane bi x ps) :=
  (((R.shaft bi).softDab h.zone x ps).trunc (h.tm lamp)).theta (h.fiber bi)
    (h.theta lamp x ps)

lemma flameMatches (x ps) :
    (((R.shaft bi).softTxn h.zone x ps).vtrunc (h.tm lamp)).Matches (h.fiber bi)
      (h.theta lamp x ps) (h.flame bi x ps) := by
  rw [← Rail.softDab_txn, ← Dab.txn_trunc]
  exact Dab.matches_theta _ _ _

lemma flame_π (x) {ps} (hp : h.CutsOK ps) :
    (h.flame bi x []).Natural (h.flame bi x ps) (h.onMap (QSlot.π ((h.lampPaint bi).pa x) ps)) := by
  rw [← Rail.softDab_π, onMap, ← Dab.map_trunc]
  exact Dab.natural _ _ _ _ (h.theta_π _ hp)

open QSlot

private theorem through {I T Q : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category.{0} Q] [Preadditive Q]
    {S : Type*} [AddCommGroup S] [Preorder S] [IsOrderedAddMonoid S]
    {B : Bimod.{0} Q}
    {X : Sh I T (Obj Q)} (F : S ⥤ T) {ps qs}
    {a : Theta B (F ⋙ X)} {b : Theta B (F ⋙ QSlot X ps)} {c : Theta B (F ⋙ QSlot X qs)}
    (x : a.Natural b (Functor.whiskerLeft F (π X ps)))
    (y : a.Natural c (Functor.whiskerLeft F (π X qs)))
    (f : Restr X ps qs) :
    b.Natural c (Functor.whiskerLeft F (res X ps qs f)) := by
  have : Epi (Functor.whiskerLeft F (π X ps)) :=
    inferInstanceAs (Epi (((Functor.whiskeringLeft _ _ _).obj F).map (π X ps)))
  apply Theta.natural_desc x
  rw [← Functor.whiskerLeft_comp,π_res]
  exact y

lemma flame_res (x) {ps qs} (hp : h.CutsOK ps) (hq : h.CutsOK qs)
    (f : Restr ((h.lampPaint bi).pa x) ps qs) :
    (h.flame bi x ps).Natural (h.flame bi x qs) (h.onMap (res ((h.lampPaint bi).pa x) ps qs f)) := by
  exact through _ (h.flame_π bi x hp) (h.flame_π bi x hq) f

variable {x y : ℕ × Cab R.t → Wrd ↥s} {ps qs : List (Cut (h.wx lamp).T)}
  {d : (h.wx lamp).T} {d₀ : NT lamp s}

/-- Playing with Lens chamber action, paying nominal fee. -/
abbrev Fire (d₀ : NT lamp s)
    (f : Sat ((h.lampPaint bi).slot x ps) ((h.lampPaint bi).slot y qs) d) :=
  Theta.Plays (h.tm lamp) (h.flame bi x ps) (h.flame bi y qs) d₀ f

lemma fireDab {f : Sat ((h.ink lamp).slot x ps) ((h.ink lamp).slot y qs) d}
    (hf : h.Plays d₀ f) :
    h.Fire bi d₀ (((R.shaft bi).softDab h.zone x ps).sat
      ((R.shaft bi).softDab h.zone y qs) f) :=
  Dab.plays _ _ (h.fiber bi) _ hf

lemma fire_push {f : Sat ((h.wx lamp).station.slot x ps) ((h.wx lamp).station.slot y qs) d}
    (hf : h.Plays d₀ ((h.ink lamp).push f)) :
    h.Fire bi d₀ ((h.lampPaint bi).push f) := by
  rw [← Rail.softDab_push]
  exact h.fireDab bi hf

lemma fire_eval (a : Gate (h.wx lamp).b ↥s) (ha : a.WF)
    (e : ps = a.cuts (h.wx lamp).dial) (hp : h.CutsOK ps)
    (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
    (hf : (h.wx lamp).station.Has ps d f)
    (sg : ∀ i, (f i).Single (a.key i)) (mf : FixedMat f)
    (le : d ≤ (h.tm lamp).lin d₀) :
    h.Fire bi d₀ ((h.lampPaint bi).push ((h.wx lamp).station.eval ps d f)) :=
  h.fire_push bi (h.plays_eval a ha e hp sx sy hf sg mf le)

lemma fire_works (a : Gate (h.wx lamp).b ↥s)
    (hp : h.CutsOK (a.cuts (h.wx lamp).dial))
    (sx : Still x) (sy : Still y) {f : ∀ i, WOp (x i) (y i)}
    (hf : (h.wx lamp).station.Works a d f) (mf : FixedMat f)
    (le : d ≤ (h.tm lamp).lin d₀) :
    h.Fire bi d₀ ((h.lampPaint bi).push ((h.wx lamp).station.eval (a.cuts (h.wx lamp).dial) d f)) :=
  h.fire_push bi (h.plays_works a hp sx sy hf mf le)

lemma flame_act {t t₀} (e : h.tm lamp t₀ = t) {X}
    (r : RepAt ((h.ink lamp).slot x ps) t X) :
    (h.flame bi x ps).actAt e (r.viaTxn ((R.shaft bi).softTxn h.zone x ps)) =
      (h.fiber bi).edge ((h.theta lamp x ps).actAt e r) := by
  cases e
  exact (h.flameMatches bi x ps).via (t := t₀) r

variable {h bi}

lemma Fire.after_descend (hp : h.CutsOK ps) (hq : h.CutsOK qs)
    {f : Sat ((h.lampPaint bi).slot x ps) ((h.lampPaint bi).slot y ps) d}
    (hf : h.Fire bi d₀ f)
    (hx : Restr ((h.lampPaint bi).pa x) ps qs) (hy : Restr ((h.lampPaint bi).pa y) ps qs) :
    h.Fire bi d₀ (f.descend hx hy) :=
  hf.descend hx hy (h.flame_res bi _ hp hq hx) (h.flame_res bi _ hp hq hy)

end P4.Context.Covers
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
