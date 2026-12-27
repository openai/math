module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Ward.Price
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Pullbacks.RKE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot

/-!
# Dressing comparisons

Both price (`Paid`) and comparison (`Coat`) have descriptions on sections,
and high criteria here. The price on a sheaf map is defined intrinsically on
the whole map; even for a comparison (potentially along a change of twisting
parameters), one has a whole matching sharp transaction.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P5.Windfall
open P2 SharedCat
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {T U : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {A D : Type} [AddCommGroup A] [PartialOrder A]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid A] [IsOrderedAddMonoid D]
  [IsDirectedOrder A] [IsDirectedOrder D]
  {r : RayData I A T} {s : RayData J D U}
namespace Dress

variable {W V : Store} {X Y Z : Sh I T (Obj W.O)} {B : Sh J U (Obj V.O)}
variable (u : Dress W X) (v : Dress W Y) (w : Dress W Z)

section
-- Keep the full Dress hypotheses in this API (finite ordered axes as in transactions).

open Sh

@[expose] def tag (d : T) (c : Chart I) : Ward W ((X.obj d).obj c) where
  rep := (u.Y.obj d).obj c
  iso := (u.link.app d).app c

lemma match_tag_rise
    {I : Type} [Finite I] [LinearOrder I] {T : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Store} {X : Sh I T (Obj W.O)} (u : Dress W X)
    {d d' : T} (k : d ⟶ d') (c : Chart I) :
    (u.tag d c).Match (u.tag d' c) ((X.map k).app c) ((u.Y.map k).app c) := by
  rw [Ward.match_iff]
  exact NatTrans.congr_app (u.link.hom.naturality k) c

variable {u v w} {e r : T} {f : Sat X Y e} {g : Sat u.Y v.Y e}

lemma match_iff
    {I : Type} [Finite I] [LinearOrder I] {T : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Store} {X Y : Sh I T (Obj W.O)} {u : Dress W X} {v : Dress W Y}
    {e : T} {f : Sat X Y e} {g : Sat u.Y v.Y e} : u.Match v f g ↔
    ∀ d d' h c, (u.tag d c).Match (v.tag d' c) ((f.app d d' h).app c) ((g.app d d' h).app c) := by
  simp only [Ward.match_iff]
  exact ⟨fun k d d' h c => NatTrans.congr_app (congrArg (fun a => Sat.app a d d' h) k) c,
    fun k => Sat.ext fun d d' h => NatTrans.ext (funext (k d d' h))⟩

section
variable {f : X ⟶ Y} {g : u.Y ⟶ v.Y}

lemma matchHom_iff : u.MatchHom v f g ↔
    ∀ d c, (u.tag d c).Match (v.tag d c) ((f.app d).app c) ((g.app d).app c) := by
  constructor
  · intro h d c; simpa using match_iff.mp h d d (by simp) c
  · intro h; exact match_iff.mpr fun d d' k c =>
      (h d c).comp (v.match_tag_rise (homOfLE (by simpa using k)) c)

lemma matchHom_iff' : u.MatchHom v f g ↔
    (push (Obj.change W.relax)).map g ≫ v.link.hom = u.link.hom ≫ (push (Obj.change W.rinse)).map f := by
  simp only [matchHom_iff, Ward.match_iff]
  exact ⟨fun h => NatTrans.ext (funext fun d => NatTrans.ext (funext (h d))),
    fun h d c => NatTrans.congr_app (NatTrans.congr_app h d) c⟩

lemma paidHom_iff
    {I : Type} [Finite I] [LinearOrder I] {T : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Store} {X Y : Sh I T (Obj W.O)} {u : Dress W X} {v : Dress W Y}
    {f : X ⟶ Y} : u.PaidHom v f ↔ ∃ g, u.MatchHom v f g :=
  ⟨fun ⟨g, h⟩ => ⟨g.nat, by simpa [MatchHom] using h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
end

lemma Match.paid
    {I : Type} [Finite I] [LinearOrder I] {T : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Store} {X Y : Sh I T (Obj W.O)} {u : Dress W X} {v : Dress W Y}
    {e : T} {f : Sat X Y e} {g : Sat u.Y v.Y e}
    (h : u.Match v f g) : u.Paid v f := ⟨_, h⟩

lemma Match.relax (h : u.Match v f g) (k : e ≤ r) : u.Match v (f.relax k) (g.relax k) :=
  match_iff.mpr fun d d' _ c => match_iff.mp h d d' _ c

lemma Match.comp {f' : Sat Y Z r} {g' : Sat v.Y w.Y r}
    (h : u.Match v f g) (k : v.Match w f' g') : u.Match w (f.comp f') (g.comp g') :=
  match_iff.mpr fun d d' _ c => (match_iff.mp h d _ le_rfl c).comp (match_iff.mp k _ d' _ c)

lemma Match.append {f' : Y ⟶ Z} {g' : v.Y ⟶ w.Y} (h : u.Match v f g)
    (k : v.MatchHom w f' g') : u.Match w (f.append f') (g.append g') :=
  match_iff.mpr fun d d' hd c => (match_iff.mp h d d' hd c).comp (matchHom_iff.mp k d' c)

lemma Match.prepend {f' : Z ⟶ X} {g' : w.Y ⟶ u.Y} (h : u.Match v f g)
    (k : w.MatchHom u f' g') : w.Match v (f.prepend f') (g.prepend g') :=
  match_iff.mpr fun d d' hd c => (matchHom_iff.mp k d c).comp (match_iff.mp h d d' hd c)

lemma MatchHom.comp {k : X ⟶ Y} {l : Y ⟶ Z} {m : u.Y ⟶ v.Y} {n : v.Y ⟶ w.Y}
    (h : u.MatchHom v k m) (i : v.MatchHom w l n) : u.MatchHom w (k ≫ l) (m ≫ n) :=
  matchHom_iff.mpr fun d c => (matchHom_iff.mp h d c).comp (matchHom_iff.mp i d c)

lemma Paid.comp {f' : Sat Y Z r} (h : u.Paid v f) (k : v.Paid w f') : u.Paid w (f.comp f') :=
  let ⟨_, a⟩ := h; let ⟨_, b⟩ := k; ⟨_, a.comp b⟩

lemma Paid.relax (h : u.Paid v f) (k : e ≤ r) : u.Paid v (f.relax k) :=
  let ⟨_, a⟩ := h; ⟨_, a.relax k⟩

lemma Paid.append {f' : Y ⟶ Z} (h : u.Paid v f) (k : v.PaidHom w f') : u.Paid w (f.append f') :=
  let ⟨_, a⟩ := h; let ⟨_, b⟩ := paidHom_iff.mp k; ⟨_, a.append b⟩

lemma Paid.prepend {f' : Z ⟶ X} (h : u.Paid v f) (k : w.PaidHom u f') : w.Paid v (f.prepend f') :=
  let ⟨_, a⟩ := h; let ⟨_, b⟩ := paidHom_iff.mp k; ⟨_, a.prepend b⟩

lemma PaidHom.comp {k : X ⟶ Y} {l : Y ⟶ Z} (h : u.PaidHom v k) (i : v.PaidHom w l) :
    u.PaidHom w (k ≫ l) :=
  let ⟨_, a⟩ := paidHom_iff.mp h; let ⟨_, b⟩ := paidHom_iff.mp i; (a.comp b).paid

set_option backward.isDefEq.respectTransparency false in
lemma match_iso_iff (d d' : T) (h : d + e ≤ d') :
    (u.ward d).Match (v.ward d') (f.Γ.app d d' h) (g.Γ.app d d' h) ↔
    ((g.push (Obj.change W.relax)).append v.link.hom).Γ.app d d' h =
      ((f.push (Obj.change W.rinse)).prepend u.link.hom).Γ.app d d' h := by
  have comm {X : Sh I T (Obj W.O)} (z : Dress W X) (d : T) : (z.ward d).iso.hom ≫
      ((Txn.push (Obj.change W.rinse) X).app d).hom =
        ((Txn.push (Obj.change W.relax) z.Y).app d).hom ≫ (Γmap z.link.hom).app d := by
    simp [ward, Txn.push, Γpush]
  rw [Ward.match_iff, ← cancel_mono (((Txn.push (Obj.change W.rinse) Y).app d').hom)]
  rw [Category.assoc, comm v, Category.assoc, (Txn.rel_push _ f).comm,
    ← Category.assoc _ _ ((f.push (Obj.change W.rinse)).Γ.app _ _ _), comm u]
  rw [← Category.assoc, (Txn.rel_push _ g).comm, Category.assoc, Category.assoc, cancel_epi]
  simp only [Sat.Γ_append, Sat.append_app, Sat.Γ_prepend, Sat.prepend_app]
  exact Iff.rfl

lemma Match.app (k : u.Match v f g) (d d' : T) (h) :
    (u.ward d).Match (v.ward d') (f.Γ.app d d' h) (g.Γ.app d d' h) := by
  rw [match_iso_iff, k]

lemma MatchHom.app {f : X ⟶ Y} {g : u.Y ⟶ v.Y} (k : u.MatchHom v f g) (d : T) :
    (u.ward d).Match (v.ward d) ((Γmap f).app d) ((Γmap g).app d) := by
  simpa using Match.app k d d (by simp)

lemma Paid.app (k : u.Paid v f) (d d' : T) (h) :
    (u.ward d).Paid (v.ward d') (f.Γ.app d d' h) :=
  let ⟨_, a⟩ := k; (a.app _ _ h).paid

lemma PaidHom.app {f : X ⟶ Y} (k : u.PaidHom v f) (d : T) :
    (u.ward d).Paid (v.ward d) ((Γmap f).app d) :=
  let ⟨_, a⟩ := paidHom_iff.mp k; (a.app d).paid

lemma match_id (u : Dress W X) : u.Match u (.id X) (.id _) :=
  match_iff.mpr fun _ _ _ _ => u.match_tag_rise ..

lemma matchHom_id (u : Dress W X) : u.MatchHom u (𝟙 X) (𝟙 _) :=
  matchHom_iff.mpr fun _ _ => Ward.match_id _

lemma match_rise
    {I : Type} [Finite I] [LinearOrder I] {T : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {W : Store} {X : Sh I T (Obj W.O)} (u : Dress W X) {d d' : T} (k : d ⟶ d') :
    (u.ward d).Match (u.ward d') ((Γ X).map k) ((Γ u.Y).map k) := by
  rw [Ward.match_iff]
  exact (Γpush (Obj.change W.relax) u.Y ≪≫ Γiso u.link ≪≫
    (Γpush (Obj.change W.rinse) X).symm).hom.naturality k

open QSlot

lemma matchHom_pi (u : Dress W X) (ps : List (Cut T)) :
    u.MatchHom (u.slot ps) (π X ps) (π u.Y ps) := by
  rw [matchHom_iff']
  simp [slot]

lemma match_pi (u : Dress W X) (ps : List (Cut T)) (d : T) :
    (u.ward d).Match ((u.slot ps).ward d)
      ((Γmap (π X ps)).app d) ((Γmap (π u.Y ps)).app d) :=
  (u.matchHom_pi ps).app d

lemma match_of_pi {ps : List (Cut T)} {k : Sat (QSlot X ps) Y e}
    {l : Sat (QSlot u.Y ps) v.Y e}
    (h : u.Match v (k.prepend (π X ps)) (l.prepend (π u.Y ps))) : (u.slot ps).Match v k l :=
  match_iff.mpr fun d d' hd c =>
    (matchHom_iff.mp (u.matchHom_pi ps) d c).of_pre (by
      change Epi ((Obj.change W.relax).map (((π u.Y ps).app d).app c))
      infer_instance)
      (match_iff.mp h d d' hd c)

lemma matchHom_of_pi {ps : List (Cut T)} {k : QSlot X ps ⟶ Y}
    {l : QSlot u.Y ps ⟶ v.Y} (h : u.MatchHom v (π X ps ≫ k) (π u.Y ps ≫ l)) :
    (u.slot ps).MatchHom v k l :=
  matchHom_iff.mpr fun d c =>
    (matchHom_iff.mp (u.matchHom_pi ps) d c).of_pre (by
      change Epi ((Obj.change W.relax).map (((π u.Y ps).app d).app c))
      infer_instance)
      (matchHom_iff.mp h d c)

lemma Match.slot (h : u.Match v f g) (ps : List (Cut T)) :
    (u.slot ps).Match (v.slot ps) (f.qslot ps) (g.qslot ps) := by
  apply match_of_pi
  rw [show (f.qslot ps).prepend (π X ps) = f.append (π Y ps) from Sat.ext (f.π_qslot ps)]
  rw [show (g.qslot ps).prepend (π _ ps) = g.append (π _ ps) from Sat.ext (g.π_qslot ps)]
  exact h.append (v.matchHom_pi ps)

lemma Paid.slot (h : u.Paid v f) (ps : List (Cut T)) :
    (u.slot ps).Paid (v.slot ps) (f.qslot ps) :=
  let ⟨_, a⟩ := h; (a.slot ps).paid

lemma matchHom_res (u : Dress W X) (ps qs) (h k) :
    (u.slot ps).MatchHom (u.slot qs) (res X ps qs h) (res u.Y ps qs k) := by
  apply matchHom_of_pi
  rw [π_res, π_res]
  exact u.matchHom_pi qs

lemma matchHom_appendIso (u : Dress W X) (ps qs) :
    (u.slot (ps ++ qs)).MatchHom ((u.slot qs).slot ps)
      (appendIso X ps qs).hom (appendIso u.Y ps qs).hom := by
  apply matchHom_of_pi
  rw [π_appendIso_hom, π_appendIso_hom]
  exact (u.matchHom_pi qs).comp ((u.slot qs).matchHom_pi ps)

lemma MatchHom.paid {k : X ⟶ Y} {l : u.Y ⟶ v.Y} (h : u.MatchHom v k l) : u.PaidHom v k :=
  Match.paid h

lemma MatchHom.inv {k : X ≅ Y} {l : u.Y ≅ v.Y} (h : u.MatchHom v k.hom l.hom) :
    v.MatchHom u k.inv l.inv := by
  rw [matchHom_iff'] at h ⊢
  rw [← cancel_epi ((push _).map l.hom), ← Category.assoc, ← Category.assoc, h]
  simp [← Functor.map_comp]

lemma MatchHom.pIso {k : X ≅ Y} {l : u.Y ≅ v.Y} (h : u.MatchHom v k.hom l.hom) (d : T) :
    (u.ward d).PIso (v.ward d) ((Γiso k).app d) :=
  ⟨(h.app d).paid, (h.inv.app d).paid⟩

lemma match_move (u : Dress W X) {ps qs} {d}
    (f : Move X ps qs d) (g : Move u.Y ps qs d) :
    (u.slot ps).Match (u.slot qs) f.sat g.sat := by
  apply match_of_pi
  rw [show (f.sat.prepend (π X ps)) = ((Sat.id (QSlot X qs)).relax f.nonneg).prepend (π X qs)
    from Sat.ext f.π_sat]
  rw [show (g.sat.prepend (π _ ps)) = ((Sat.id (QSlot _ qs)).relax g.nonneg).prepend (π _ qs)
    from Sat.ext g.π_sat]
  exact ((u.slot qs).match_id.relax f.nonneg).prepend (u.matchHom_pi qs)

lemma match_step (u : Dress W X) {ps qs} {d k}
    (f : Step X d ps k qs) (g : Step u.Y d ps k qs) :
    ((u.slot ps).ward d).Match ((u.slot qs).ward k) f.arrow g.arrow :=
  (u.match_move f.move g.move).app _ _ (add_sub_cancel ..).le

lemma Coat.app {b : Dress V B} {p : Aisle W V} {τ : TMap T U}
    {σ : Txn (Obj.change p.O) τ X B} (h : u.Coat p b σ) (d : T) :
    ((u.ward d).hike p).PIso (b.ward (τ d)) (σ.app d) :=
  let ⟨σ', a⟩ := h; (a d).pIso (g := σ'.app d)

end

variable {u v}

/-- To earn the sharper price it suffices to check sufficiently high components.
For a saturated transformation one need only check the exact output twist. -/
lemma paid_high {e : T} {f : Sat X Y e} (hx : IsPMat r u.Y) (hy : IsPMat r v.Y)
    (h : ∀ᶠ d in r.high, (u.ward d).Paid (v.ward (d + e)) (f.Γ.app d _ le_rfl)) :
    u.Paid v f := by
  let P (d : T) := (u.ward d).Shows ∧ (v.ward (d + e)).Shows ∧
    (u.ward d).Paid (v.ward (d + e)) (f.Γ.app d _ le_rfl)
  have hp : ∀ᶠ d in r.high, P d := hx.repr_high.and (((r.high_shift e).eventually hy.repr_high).and h)
  have hh : ∀ d, P d → ∃ a, (u.ward d).Match (v.ward (d + e)) (f.Γ.app d _ le_rfl) a :=
    fun _ h => h.2.2
  choose a ha using hh
  obtain ⟨g, hg⟩ := hx.toIsSheaf.sat_lift_high hy.toIsSheaf hp a (by
    intro d k hd hk hdk
    have m := (u.match_rise (homOfLE hdk)).comp (ha k hk)
    have n := (ha d hd).comp (v.match_rise (homOfLE (add_le_add_left hdk e)))
    rw [Sat.pre] at m
    rw [Sat.post] at n
    exact m.unique n hd.1 hk.2.1)
  refine ⟨g, Sat.ext_Γ_high (hx.toIsSheaf.push (Obj.change W.relax))
    ((hy.toIsSheaf.push (Obj.change W.relax)).of_iso v.link) (hp.mono ?_)⟩
  intro d hd
  exact (match_iso_iff ..).mp (by rw [hg d hd]; exact ha d hd)

lemma paidHom_high {f : X ⟶ Y} (hx : IsPMat r u.Y) (hy : IsPMat r v.Y)
    (h : ∀ᶠ d in r.high, (u.ward d).Paid (v.ward d) ((Γmap f).app d)) :
    u.PaidHom v f :=
  paid_high hx hy (h.mono fun d hd => by
    simp only [Sat.Γ_ofNat, Sat.ofNat_app]
    exact hd.comp (v.match_rise _).paid)

variable {b : Dress V B} {p : Aisle W V} {τ : TMap T U}
  {σ : Txn (Obj.change p.O) τ X B}

omit [IsOrderedAddMonoid D] [IsDirectedOrder D] in
private lemma coat_extend {σ' : Txn (Obj.change p.S) τ u.Y b.Y} (rays : τ.Rays r s)
    (hy : s.IsWeak b.Y)
    (h : ∀ᶠ d in r.high, ((u.ward d).hike p).Match (b.ward (τ d)) (σ.app d).hom (σ'.app d).hom) :
    u.Coat p b σ := by
  refine ⟨σ', fun d => ?_⟩
  rw [Ward.match_iff']
  refine ((hy.pullbacks.precomp rays).map (Obj.change V.relax)).high_ext (h.mono ?_)
  intro k hk t
  apply (b.match_rise (homOfLE (τ.monotone t.le))).testing
  simpa only [Txn.naturality] using ((u.match_rise (homOfLE t.le)).hike p).comp hk

/-- Comparison analogue of `paid_high`. Need concentration on the target
(e.g. along a pullback of parameters that need not be cofinal). -/
lemma coat_high (rays : τ.Rays r s)
    (hx : IsPMat r u.Y) (hy : IsPMat s b.Y)
    (h : ∀ᶠ d in r.high, Concentrated b.Y (τ d) ∧
      ((u.ward d).hike p).PIso (b.ward (τ d)) (σ.app d)) :
    u.Coat p b σ := by
  let P (d : T) := (u.ward d).Shows ∧ Concentrated b.Y (τ d) ∧
    ((u.ward d).hike p).PIso (b.ward (τ d)) (σ.app d)
  have hp : ∀ᶠ d in r.high, P d := hx.repr_high.and h
  have hh : ∀ d, P d → ∃ i, ((u.ward d).hike p).Match (b.ward (τ d)) (σ.app d).hom (Iso.hom i) :=
    fun _ h => h.2.2.exists_match (h.1.hike p) (hy.repr h.2.1)
  choose a ha using hh
  let S : Txn.Seed (Obj.change p.S) τ r s u.Y b.Y := {
    p := P, hp := hp, rays := rays
    weakX := hx.toIsWeak, weakY := hy.toIsWeak
    highX := hx.conc_high
    conc h := h.2.1
    app h := a _ h
    naturality := by
      intro d k hd hk t
      have m := ((u.match_rise (homOfLE t)).hike p).comp (ha k hk)
      have n := (ha d hd).comp (b.match_rise (homOfLE (τ.monotone t)))
      rw [Txn.naturality] at m
      exact m.unique n (hd.1.hike p) (hy.repr hk.2.1)
  }
  obtain ⟨σ', he⟩ := Txn.extendable S
  refine coat_extend (σ' := σ') rays hy.toIsWeak (hp.mono ?_)
  intro d hd
  rw [he hd]
  exact ha d hd

lemma Coat.slot {ps : List (Cut T)} {qs : List (Cut U)}
    {σq : Txn (Obj.change p.O) τ (QSlot X ps) (QSlot B qs)}
    (hc : u.Coat p b σ) (rays : τ.Rays r s)
    (hx : IsPMat r u.Y) (hy : IsPMat s b.Y)
    (hp : QSlot.Regular u.Y ps) (hq : QSlot.Regular b.Y qs)
    (cuts : ∀ q, q ∈ qs ↔ q ∈ ps.map τ.cut)
    (hσ : σ.NatRel σq (QSlot.π X ps) (QSlot.π B qs)) :
    (u.slot ps).Coat p (b.slot qs) σq := by
  obtain ⟨σ', h⟩ := hc
  obtain ⟨σq', hσ'⟩ := σ'.descends rays hx.toIsWeak hy.toIsWeak hx.conc_high hp hq cuts
  refine coat_extend (σ' := σq') rays (hy.toIsWeak.qslot _) ((hx.splitEpi_high hp).mono ?_)
  intro d hd
  refine ((u.match_pi ps d).hike p).of_pre (by infer_instance) ?_
  rw [hσ, hσ']
  exact (h d).comp (b.match_pi qs _)

open Sh

open scoped Cut in
omit [LinearOrder I] in
lemma mkHigh {S : Sh I T (Obj W.S)} {P : T → Prop}
    (hx : r.IsSheaf X) (hs : r.IsSheaf S) (hp : ∀ᶠ d in r.high, P d)
    (e : ∀ d, P d → ((Obj.change W.relax).obj ((Γ S).obj d) ≅ (Obj.change W.rinse).obj ((Γ X).obj d)))
    (nat : ∀ ⦃d k⦄ hd hk (f : d ⟶ k),
      (Obj.change W.relax).map ((Γ S).map f) ≫ (e k hk).hom =
        (e d hd).hom ≫ (Obj.change W.rinse).map ((Γ X).map f)) :
    ∃ link : (push (Obj.change W.relax)).obj S ≅ (push (Obj.change W.rinse)).obj X,
      ∀ d hd, ((Dress.mk S link : Dress W X).ward d).iso = e d hd := by
  obtain ⟨i, hi, _⟩ := (hx.toIsWeak.pullbacks.map (Obj.change W.rinse)).iso_high hp
    (hs.toIsWeak.pullbacks.map (Obj.change W.relax)) e nat
  have h₁ := hs.push (Obj.change W.relax)
  have h₂ := hx.push (Obj.change W.rinse)
  refine ⟨h₁.liftIso h₂ ((Γpush (Obj.change W.relax) S).symm ≪≫ i ≪≫
    Γpush (Obj.change W.rinse) X), fun d hd => ?_⟩
  rw [← hi d hd]
  apply Iso.ext
  simp [ward, P2.RayData.IsSheaf.liftIso]

end Dress
end BSD.P5.Windfall

end OAI.NumberTheory.BirchSwinnertonDyer
