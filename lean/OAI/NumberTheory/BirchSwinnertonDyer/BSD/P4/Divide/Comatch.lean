module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Bearing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.RelThrough

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# Exact arch transactions on voyages

Rises and the exact signal (transport and correction) commute with
change of weather: the transaction square on sections commutes.
Uses the rational transaction on a blank tray, high epimorphy to descend
compatibility, step access to sensed operations, and price cancellation.
-/

variable {C : Context} {W V : WX C} {s : W.Step V}
variable {w u : W.α → Wrd W.I} {v t : V.α → Wrd V.I}
variable {ps rs : List (Cut W.T)} {qs ks : List (Cut V.T)}
variable {N : W.α → ℝ} {M : V.α → ℝ} {a : W.T} {b : V.T}

namespace Clean

variable (h : Clean W w ps)
include h

lemma earth_pm : IsPMat W.rays ((earth W w).slot ps) := h.pm
lemma sky_pm : IsPMat W.rays ((sky W w).slot ps) := W.pm_shArch h.earth_pm
lemma sea_pm (N) : IsPMat W.rays ((sea W N w).slot ps) := h.pmPrec N

lemma drop_earth_epi (e : Press rs ps) :
    ∀ᶠ d in W.rays.high, Epi ((earth W w).pass e d) := by
  filter_upwards [h.regular.epi_high h.ambient.conc_high] with d hd
  refine @epi_of_epi _ _ _ _ _ ((earth W w).pass Press.nil d) _ ?_
  rw [Deck.pass,Deck.pass, ← NatTrans.comp_app, ← Γmap_comp,Deck.chain]
  rw [show Press.nil.trans e = Press.nil from rfl]
  unfold earth
  rw [Deck.plain_nil]
  exact hd

lemma drop_sea_epi (e : Press rs ps) (N) :
    ∀ᶠ d in W.rays.high, Epi ((sea W N w).pass e d) :=
  (h.drop_earth_epi e).mono (fun _ hd => epi_sea N hd)

lemma drop_sky_epi (e : Press rs ps) :
    ∀ᶠ d in W.rays.high, Epi ((sky W w).pass e d) :=
  (h.drop_earth_epi e).mono (fun _ hd => epi_pushed _ _ hd)

end Clean

structure Comatch (s : W.Step V) (w ps v qs) : Prop where
  source : Clean W w ps
  target : Clean V v qs
  sync : s.MatchTray ⟨w,ps⟩ ⟨v,qs⟩

namespace Comatch
variable (h : Comatch s w ps v qs)

abbrev landTxn := s.slotTxnG h.source h.target h.sync
abbrev skyTxn : Txn (Obj.change s.archPass.p) s.tm
    ((sky W w).slot ps) ((sky V v).slot qs) :=
  s.txnArch h.landTxn h.source.pm h.target.pm

end Comatch

namespace Comatch

variable (x : Comatch s w ps v qs)

lemma rel_drop_earth (y : Comatch s w rs v ks) (e : Press ps rs) (l : Press qs ks) :
    x.landTxn.NatRel y.landTxn ((earth W w).drop e) ((earth V v).drop l) :=
  s.natRel_res x.source x.target x.sync y.source y.target y.sync (e.restrict _) (l.restrict _)

lemma rel_eval (y : Comatch s u ps t qs)
    {f : ∀ i, WOp (w i) (u i)} {g : ∀ i, WOp (v i) (t i)}
    (hf : W.station.Has ps a f)
    (hg : V.station.Has qs b g)
    (m : s.Matches ps qs f g) (le : b ≤ s.tm.lin a) :
    x.landTxn.Rel y.landTxn (W.evalG (.rat _) ps a f) (V.evalG (.rat _) qs b g) :=
  (W.rel_evalG (.rat _) ps a f).through
    (s.same_slotTxnG_more _ hf.src.wxBlank hg.src.wxBlank x.sync).symm
    (s.same_slotTxnG_more _ hf.tgt.wxBlank hg.tgt.wxBlank y.sync).symm
    ((m.rel hf hg x.sync y.sync le).trans (V.rel_evalG (.rat _) qs b g))

lemma rel_drop_sky (y : Comatch s w rs v ks) (e : Press ps rs) (l : Press qs ks) :
    x.skyTxn.NatRel y.skyTxn ((sky W w).drop e) ((sky V v).drop l) :=
  (x.rel_drop_earth y e l).render x.source.pm x.target.pm s.rays
    s.toArchIso y.source.pm y.target.pm

lemma rel_call (y : Comatch s u ps t qs)
    {f : ∀ i, WOp (w i) (u i)} {g : ∀ i, WOp (v i) (t i)}
    (hf : W.station.Has ps a f) (hg : V.station.Has qs b g)
    (m : s.Matches ps qs f g) (le : b ≤ s.tm.lin a) :
    x.skyTxn.Rel y.skyTxn (call ps a f) (call qs b g) :=
  (x.rel_eval y hf hg m le).render x.source.pm x.target.pm s.rays
    s.toArchIso y.source.pm y.target.pm s.rays

variable {x} {y : Comatch s u ps t qs}

lemma rel_dip {f : Air w u ps a} {g : Air v t qs b}
    (h : x.skyTxn.Rel y.skyTxn f g)
    (x' : Comatch s w rs v ks) (y' : Comatch s u rs t ks)
    (e : Press ps rs) (l : Press qs ks) :
    x'.skyTxn.Rel y'.skyTxn (dip e f) (dip l g) := by
  refine Txn.rel_cancel s.rays y'.target.sky_pm.toIsWeak
    (x'.source.drop_sky_epi e) (x.rel_drop_sky x' e l) ?_
  rw [← dip_append, ← dip_append]
  exact h.append (y.rel_drop_sky y' e l)

end Comatch

lemma Comatch.xp_nat (h : Comatch s w ps v qs)
    (l : W.b.Light) (l' : V.b.Light) {x : W.I} {y : V.I}
    (he : s.e x = y)
    (m : Marked ((sky W w).slot ps) x)
    (n : Marked ((sky V v).slot qs) y) (a : ℝ) :
    h.skyTxn.NatRel h.skyTxn (xp _ x a) (xp _ y a) := by
  subst y
  exact (h.source.radiant l).xp_txn (h.target.radiant l') h.skyTxn
    s.archPass.illuminates s.rays (s.sync _) m n a

lemma Comatch.steam_nat (h : Comatch s w ps v qs)
    {m : Lane W} {n : Lane V} (x : s.e m.x = n.x) (y : s.e m.y = n.y)
    (wm : Watches ((sky W w).slot ps) m.y m.x)
    (wn : Watches ((sky V v).slot qs) n.y n.x)
    (a : ℝ) :
    h.skyTxn.NatRel h.skyTxn (m.steam a _) (n.steam a _) :=
  (h.xp_nat m.light n.light x wm.ymark wn.ymark _).pasteComp
    (h.xp_nat m.light n.light y wm.xmark wn.xmark a)

section
open Txn

variable {I J T U D E : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category* D] [Abelian D] [Category* E] [Abelian E]
    {F : D ⥤ E} [F.PreservesMonomorphisms] {τ : TMap T U}
    {X Y Z : Sh I T D} {X' Y' Z' : Sh J U E}
    {s : Txn F τ X X'} {r : Txn F τ Y Y'} {t : Txn F τ Z Z'}
    {a c : T} {b d : U} {f : Sat X Y a} {f' : Sat X' Y' b}

omit [Abelian D] [Abelian E] in
lemma mono_sq {A B : D} {A' B' : E} {s : F.obj A ≅ A'} {r : F.obj B ≅ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'}
    (sq : F.map f ≫ r.hom = s.hom ≫ f') (m : Mono f) : Mono f' := by
  have : Mono (s.hom ≫ f') := by rw [← sq]; infer_instance
  rw [← s.inv_hom_id_assoc f']
  infer_instance

omit [Abelian D] [Abelian E] in
lemma test_sq {A B C : D} {A' B' C' : E}
    {s : F.obj A ≅ A'} {r : F.obj B ≅ B'} {t : F.obj C ≅ C'}
    {f : A ⟶ B} {f' : A' ⟶ B'} {g : B ⟶ C} {g' : B' ⟶ C'}
    (sq : F.map g ≫ t.hom = r.hom ≫ g') (m : Mono g)
    (outer : F.map (f ≫ g) ≫ t.hom = s.hom ≫ f' ≫ g') :
    F.map f ≫ r.hom = s.hom ≫ f' := by
  have := mono_sq sq m
  rw [← cancel_mono g', Category.assoc, Category.assoc,
    ← sq, ← F.map_comp_assoc,outer]

omit [LinearOrder I] in
lemma mono_inc_Γ {p : Cut T} (h : Reg X p)
    {x y : T} (l : x ≤ y) (k : y ≤ x+p) :
    Mono ((Γ X).map (homOfLE l)) := by
  have := h.mono_map (homOfLE l) k
  exact inferInstanceAs (Mono ((sections I D).map _))

lemma paid_rel {g : X ⟶ Y} {g' : X' ⟶ Y'} {p : Cut T} {q : Cut U}
    (h : s.Rel r (pay p g) (pay q g'))
    (reg : Reg Y p) :
    s.NatRel r g g' := by
  intro x
  have k : x ≤ x+p := le_add_of_nonneg_right p.property
  refine test_sq (r.naturality k) (mono_inc_Γ reg k le_rfl) ?_
  simpa only [send_pay] using h.comm x _ le_rfl

end

lemma Comatch.rel_hear (r : Radio W ps) (r' : Radio V qs)
    (x : Comatch s w ps v qs) (y : Comatch s u ps t qs)
    (x₀ : Comatch s w r.band v r'.band) (y₀ : Comatch s u r.band t r'.band)
    {f : ∀ i, WOp (w i) (u i)} {g : ∀ i, WOp (v i) (t i)}
    (hf : r.Works a f) (hg : r'.Works b g)
    (key : ∀ i, WKey.reaxis s.e (r.gate.key (s.r i)) = r'.gate.key i)
    (mat : ∀ i p ℓ, (g i).mat p ℓ ≍ (f (s.r i)).mat p (ℓ ∘ s.e))
    (le : b ≤ s.tm.lin a) :
    x.skyTxn.Rel y.skyTxn (r.hear a f) (r'.hear b g) := by
  refine rel_dip (x₀.rel_call y₀ (r.has hf) (r'.has hg) ?_ le) x y _ _
  rw [← r.cuts,← r'.cuts]
  exact .of_works hf hg key (fun i p ℓ _ => mat i p ℓ)

lemma Clean.bare (h : W.Valid w) : Clean W w [] :=
  (W.loose_ord _).blankG h .nil

/-! ## Shifting the voyage -/

variable (s) (l : V.b.Light)

abbrev Tide.shift (a : Tide W.b.u) : Tide V.b.u :=
  ⟨a.val ∘ s.r, (a.lin.comp s.r).mono s.linLe.lin⟩

lemma Tide.shift_le {a b : Tide W.b.u} (h : a ≤ b) :
    a.shift s ≤ b.shift s :=
  fun i => h (s.r i)

abbrev reedge (p : Edge W.b.u) : Edge V.b.u :=
  ⟨s.ctrl p.val, fun i => p.property (s.r i)⟩

namespace Voyage

variable (v : Voyage W) (x : W.I) (a b : Tide W.b.u)

abbrev shift : Voyage V where
  toLane := ⟨s.e v.x,s.e v.y,s.e.injective.ne v.ne,l⟩
  root := s.e v.root
  endpt := v.endpt.imp (congrArg s.e) (congrArg s.e)
  w := s.word v.w
  valid := s.valid v.valid
  mark := v.mark.reindex s.r s.linLe.lin

lemma Out.shift {v : Voyage W} (o : v.Out) :
    (v.shift s l).Out :=
  congrArg s.e o

lemma shift_word :
    s.word (v.word x a) = (v.shift s l).word (s.e x) (a.shift s) := by
  funext i
  unfold WX.Step.word word pack
  rw [WW.reaxis_mul,WW.reaxis_ins]
  rfl

abbrev Mate (ps : List (Cut W.T)) (qs : List (Cut V.T)) : Prop :=
  Comatch s (v.word x a) ps ((v.shift s l).word (s.e x) (a.shift s)) qs

lemma mate_bare : v.Mate s l x a [] [] :=
  ⟨.bare (v.ok ..),.bare ((v.shift s l).ok ..),v.shift_word ..,.of_eq rfl⟩

lemma mate : v.Mate s l x a v.rim (v.shift s l).rim :=
  ⟨v.clean (v.ok ..), (v.shift s l).clean ((v.shift s l).ok ..),
    (v.mate_bare s l x a).sync.cut (v.mark.tm s v.root)⟩

lemma rel_rise (z : v.Mate s l x a ps qs) (t : v.Mate s l x b ps qs) (h : a ≤ b) :
    z.skyTxn.NatRel t.skyTxn (v.rise x a b ps)
      ((v.shift s l).rise (s.e x) (a.shift s) (b.shift s) qs) :=
  (Comatch.rel_hear (.glob ..) (.glob ..) z t
    (v.mate_bare ..) (v.mate_bare ..)
    (v.tilt_works x h) ((v.shift s l).tilt_works _ (Tide.shift_le s h))
    (fun _ => rfl) (by intros; rfl) (_root_.map_zero _).ge).nat

namespace Focus
variable {v} {d : Cut W.T} (F : v.Focus d)

abbrev shift : (v.shift s l).Focus (s.tm.cut d) where
  p := reedge s F.p
  short :=
    let ⟨t,k,e⟩ := F.short
    ⟨t ∘ s.r,(k.comp _).mono s.linLe.lin,fun i => e (s.r i)⟩
  cut := by
    rw [← congrArg s.tm.cut F.cut,Lane.e,Lane.e,WX.Step.tm_edgeCut]

include F in
lemma mate_edge : v.Mate s l x a [d] [s.tm.cut d] :=
  ⟨F.edge (v.ok ..),(F.shift s l).edge ((v.shift s l).ok ..),
    (v.mate_bare s l x a).sync.cut rfl⟩

include F in
lemma mate : v.Mate s l x a (v.joint d) ((v.shift s l).joint (s.tm.cut d)) :=
  ⟨F.clean (v.ok ..),(F.shift s l).clean ((v.shift s l).ok ..),
    (v.mate s l x a).sync.cut rfl⟩

namespace Good
variable {a b F} (h : F.Good a b)
include h

lemma shift : (F.shift s l).Good (a.shift s) (b.shift s) :=
  let ⟨f,t,k,u⟩ := h
  ⟨fun i => f (s.r i),t ∘ s.r,(k.comp _).mono s.linLe.lin,fun i => u (s.r i)⟩

lemma rel_route :
    (F.mate s l v.x a).skyTxn.NatRel (F.mate s l v.y b).skyTxn
      h.route (h.shift s l).route := by
  refine paid_rel (q:=sunray (v.shift s l).y (b.shift s).cost) ?_
    (F.unit (v.okY b) (white_sunpin b.cost)).reg
  rw [← h.heard h.ticket,← (h.shift s l).heard (h.shift s l).ticket]
  exact Comatch.rel_hear F.radio (F.shift s l).radio _ _
    (F.mate_edge ..) (F.mate_edge ..)
    (h.ticket.works v.valid)
    ((h.shift s l).ticket.works (v.shift s l).valid)
    (fun _ => rfl) (by intros; rfl)
    (congrArg Subtype.val (s.tm_pinCut v.y (sunpin b.cost))).ge

lemma rel_signal :
    (F.mate s l v.x a).skyTxn.NatRel (F.mate s l v.y b).skyTxn
      h.signal (h.shift s l).signal :=
  (h.rel_route s l).pasteComp ((F.mate s l v.y b).steam_nat rfl rfl
    (F.watches (v.okY b)) ((F.shift s l).watches ((v.shift s l).okY _)) _)

end Good
end Focus
end Voyage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
