module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameRecover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.CommSq


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.Division
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List Cut
open QSlot

universe v u
private local instance fm_ab5 (R : Type u) [Ring R] : AB5OfSize.{0,0} (ModuleCat.{u} R) :=
  AB5OfSize_shrink.{0,0,u,u} _

variable {C : Type*} [Category* C] [Abelian C]
section

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

section
variable {F : T ⥤ C} {u v : T} {f : Sat F F u} {g : Sat F F v}

/-- Bicartesian pair: pullback, jointly epi. -/
structure Pair (f : Sat F F u) (g : Sat F F v) : Prop where
  pull {a b c d} (ab : a + u = b) (ac : a + v = c) (bd : b + v = d) (cd : c + u = d) :
    IsPullback (f.app a b ab.le) (g.app a c ac.le) (g.app b d bd.le) (f.app c d cd.le)


  elim {b c d} (bd : b + v = d) (cd : c + u = d)
    {X : C} {x y : F.obj d ⟶ X} :
    g.app b d bd.le ≫ x = g.app b d bd.le ≫ y →
    f.app c d cd.le ≫ x = f.app c d cd.le ≫ y → x = y

lemma Pair.flip {C : Type*} [Category* C] [Abelian C]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {F : T ⥤ C} {u v : T} {f : Sat F F u} {g : Sat F F v}
    (h : Pair f g) : Pair g f :=
  ⟨fun ab ac bd cd => (h.pull ac ab cd bd).flip,fun bd cd _ _ _ h₁ h₂ => h.elim cd bd h₂ h₁⟩


lemma pull {C : Type*} [Category* C] [Abelian C]
    {A B B' D D' E : C} {t : A ⟶ B} {l : A ⟶ E}
    {r : B ⟶ D} {b : E ⟶ D} (r' : B' ⟶ D')
    (p : B ⟶ B') (q : D ⟶ D') [Mono p] [Mono q]
    (h : IsPullback (t ≫ p) l r' (b ≫ q)) (e : p ≫ r' = r ≫ q) :
    IsPullback t l r b := by
  apply IsPullback.mk'
  · rw [← cancel_mono q, Category.assoc, ← e, Category.assoc,
      ← Category.assoc, h.w]
  · intro T f g h₁ h₂
    exact h.hom_ext (by rw [← Category.assoc,h₁,Category.assoc]) h₂
  · intro T x y hx
    obtain ⟨z, hz, hz'⟩ := h.exists_lift (x ≫ p) y
      (by rw [Category.assoc,e,← Category.assoc,hx,Category.assoc])
    exact ⟨z, by rw [← cancel_mono p,Category.assoc,hz], hz'⟩

variable {p : Cut T}

lemma Pair.divide {z : Sat F F (u - p)}
    (hp : Reg F p) (h : Pair (z.relax (sub_le_self _ p.2)) g) : Pair z g := by
  have mono (x) : Mono (F.map (stepR x p)) := hp.mono_map _ le_rfl
  constructor
  · intro a b c d ab ac bd cd
    have bd' : b + p.val + v = d + p.val := by rw [add_right_comm,bd]
    apply Division.pull (g.app _ _ bd'.le) (F.map (stepR b p)) (F.map (stepR d p))

    · rw [z.post,z.post]
      exact h.pull (by rw [← ab]; abel) ac bd' (by rw [← cd]; abel)
    · rw [g.pre,g.post]
  · intro b c d bd cd X x y hb hc
    apply h.elim bd (show c - p + u = d by rw [← cd]; abel) hb
    simpa only [Sat.relax_app,z.pre_assoc] using
      (F.map (homOfLE (sub_le_self _ p.2)) ≫= hc)

abbrev inc (F : T ⥤ C) (p : Cut T) : Sat F F p := (Sat.id F).relax p.2

lemma pair_inc {C : Type*} [Category* C] [Abelian C]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {F : T ⥤ C} {p : Cut T}
    {q : Cut T} (h : CartSq F p q) (k : CoCartSq F p q) :
    Pair (inc F p) (inc F q) := by
  constructor
  · exact fun ab ac bd _ => h.at' ab ac bd _ _ _ _
  · intro b c d bd cd X x y
    have ab := sub_add_cancel b p.val
    have ac : b - p + q = c := add_right_cancel (b := p.val) (by
      rw [add_right_comm,ab,bd,cd])
    have f := homOfLE ((le_add_of_nonneg_right p.2).trans ab.le)
    have g := homOfLE ((le_add_of_nonneg_right q.2).trans ac.le)
    exact (k.at' ab ac bd f g _ _).hom_ext

lemma exists_div {q : Cut T} (hp : Reg F p) (hk : Killed (QSlot F [p]) q)
    (h : Pair (inc F q) g) : ∃ f : Sat F F (q.val - p), Pair f g := by
  have hz : (inc F q).qslot [p] = 0 := by
    ext x y k
    simp [inc,hk.eq_zero _ k]
  exact ⟨(inc F q).divide hp hz, .divide hp (by simpa)⟩
lemma ses {A B D E : C} {t : A ⟶ B} {l : A ⟶ E} {r : B ⟶ D} {b : E ⟶ D}
    (h : IsPullback t l r b)
    (e : ∀ {X} {x y : D ⟶ X}, r ≫ x = r ≫ y → b ≫ x = b ≫ y → x = y) :
    IsSES (biprod.lift t l) (biprod.desc r (-b)) := by
  refine ⟨h.exact_shortComplex'.pair,h.mono_shortComplex'_f,⟨fun x y w =>
    e (by simpa using biprod.inl ≫= w) (by simpa using biprod.inr ≫= w)⟩⟩

abbrev Z (F : T ⥤ C) (a : T) := (TMap.translate a).functor ⋙ F
lemma add_left {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {a b u : T} (h : a + u = b) (x : T) : x + a + u = x + b := by
  rw [add_assoc,h]
def zmap (f : Sat F F u) {a b} (h : a + u = b) : Z F a ⟶ Z F b where
  app x := f.app _ _ (add_left h x).le
  naturality _ _ _ := (f.pre _ _).trans (f.post _ _).symm

lemma Pair.ses (h : Pair f g) {a b c d}
    (ab : a + u = b) (ac : a + v = c) (bd : b + v = d) :
    ∃ (i : Z F a ⟶ Z F b ⊞ Z F c) (p : Z F b ⊞ Z F c ⟶ Z F d), IsSES i p := by
  have cd : c + u = d := by rw [← ac,add_right_comm,ab,bd]

  have hp : IsPullback (zmap f ab) (zmap g ac) (zmap g bd) (zmap f cd) :=
    .of_forall_isPullback_app fun x =>
      h.pull (add_left ab x) (add_left ac x) (add_left bd x) (add_left cd x)
  exact ⟨_,_,Division.ses hp fun hb hc => NatTrans.ext (funext fun x =>
    h.elim (add_left bd x) (add_left cd x)
      (NatTrans.congr_app hb x) (NatTrans.congr_app hc x))⟩

end
variable {D : Type*} [Category* D] [Abelian D] {u v : T}

structure Transfers (L : T → CochainComplex C ℤ) (u v : T) : Prop where
  lower (a b c d) : a + u = b → a + v = c → b + v = d → ∀ n,
    (L b).IsGE n → (L c).IsGE n → (L d).IsGE (n-1) → (L a).IsGE n
  upper (a b c d) : a + u = b → a + v = c → b + v = d → ∀ n,
    (L b).IsLE n → (L c).IsLE n → (L a).IsLE (n+1) → (L d).IsLE n

lemma transfer_pair {F : T ⥤ C} {f : Sat F F u} {g : Sat F F v} (h : Pair f g)
    (G : (T ⥤ C) ⥤ CochainComplex D ℤ)
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    Transfers (fun a => G.obj (Z F a)) u v := by
  have split (b c : T) :=
    ((ShortComplex.Splitting.ofHasBinaryBiproduct (Z F b) (Z F c)).shortExact.ses.map G).les
  constructor <;> intro a b c d ab ac bd n hb hc hk <;> obtain ⟨_,_,s⟩ := h.ses ab ac bd

  · exact (s.map G).les.isGE₁ n hk ((split b c).isGE₂ n hb hc)
  · exact (s.map G).les.isLE₃ n ((split b c).isLE₂ n hb hc) hk

lemma Transfers.of {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {D : Type*} [Category* D] [Abelian D] {u v : T}
    {L : T → CochainComplex C ℤ} {L' : T → CochainComplex D ℤ}
    (h : Transfers L u v)
    (l : ∀ a n, (L' a).IsGE n ↔ (L a).IsGE n)
    (r : ∀ a n, (L' a).IsLE n ↔ (L a).IsLE n) :
    Transfers L' u v where
  lower a b c d ab ac bd n := by simp_rw [l]; exact h.lower a b c d ab ac bd n
  upper a b c d ab ac bd n := by simp_rw [r]; exact h.upper a b c d ab ac bd n

lemma Transfers.rel {L L' : T → CochainComplex C ℤ}
    (h : Transfers L u v) (k : ∀ a, QRel (L' a) (L a)) : Transfers L' u v :=
  h.of (fun a => (k a).isGE) (fun a => (k a).isLE)

variable {ps qs : List (Cut T)} {d : T} {b : ℤ} {R : ChDiagram T C}
variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
variable {g p₁ p₂ g₁ g₂ : Cut T}

section
variable [LinearOrder I] {X : Sh I T C}

lemma transfer_sh_pair {f : Sat X X u} {g : Sat X X v} (h : Pair f g) (qs) :
    Transfers (KSlot (RΓ X) qs).obj u v := by
  apply (transfer_pair h
    (globalComplex T I ⋙ slot qs ⋙ (evaluation _ _).obj 0)).rel
  intro a
  have : qs.map (TMap.translate a).cut = qs :=
    (List.map_congr_left (g := id) (fun p _ => TMap.translate_cut a p)).trans (List.map_id _)
  apply QRel.symm
  apply (QRel.iso ((KSlot.precomp (TMap.translate a) (RΓ X) qs).app 0)).trans
  change QRel ((KSlot _ _).obj (0 + a)) _
  rw [zero_add,this]

variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable (h : r.IsSheaf X)
include h

lemma divisor {p : Cut T} (hc : Regular X ps) (hg : Guarded (RΓ X) (p::ps) g) :
    Reg (QSlot X ps) p ∧ Killed (QSlot (QSlot X ps) [p]) g :=
  let hp := h.reg_qslot hc hg.nonneg
  ⟨hp,(h.qslot ps).killed_qslot (regular_singleton.mpr hp)
    (hg.guard.of_slot_rel (hc.slot_rel_append [p]))⟩

lemma transfer_sh (hc : Clean (RΓ X) ps)
    (h₁ : Guarded (RΓ X) (p₁::ps) g₁) (h₂ : Guarded (RΓ X) (p₂::ps) g₂)
    (ha : SlotAcyclic (RΓ X) [g₁,g₂]) (hq : ps <+~ qs) :
    Transfers (KSlot (RΓ X) qs).obj (g₁.val - p₁) (g₂.val - p₂) := by
  have hr := h.regular hc
  obtain ⟨u,v⟩ := hr.crt h ha
  obtain ⟨r₁,k₁⟩ := divisor h hr h₁
  obtain ⟨r₂,k₂⟩ := divisor h hr h₂
  obtain ⟨_,e⟩ := exists_div r₁ k₁ (pair_inc u v)
  obtain ⟨_,e⟩ := exists_div r₂ k₂ e.flip
  obtain ⟨_,m,n⟩ := List.subperm_iff.mp hq
  obtain ⟨ls,n⟩ := n.exists_perm_append
  exact (transfer_sh_pair e.flip ls).rel
    (((DQRel.iso (KSlot.perm _ (m.symm.trans (n.trans List.perm_append_comm)))).trans
      (hr.slot_rel_append ls)).app)

end

variable (h : r.Sound R)
include h

public lemma guard_extend (hc : Clean R ps) (hg : IsGuard R ps g) (hq : ps <+~ qs) :
    IsGuard R qs g := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let F := FM.embedding C
  have e := (h.post F).loc_rel
  have k := r.isSheaf_loc (H0 (cpost F R))
  exact IsGuard.of_post F ((k.guard_slot (k.regular ((hc.post F).rel e))
    ((hg.post F).rel e) hq).rel e.symm)

lemma transfer (hc : Clean R ps)
    (h₁ : Guarded R (p₁::ps) g₁) (h₂ : Guarded R (p₂::ps) g₂)
    (ha : SlotAcyclic R [g₁,g₂]) (hq : ps <+~ qs) :
    Transfers (KSlot R qs).obj (g₁.val - p₁) (g₂.val - p₂) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let F := FM.embedding C
  have e := (h.post F).loc_rel
  have f := (Sends.post F R).trans (.rel e)
  have b := (Sends.rel e.symm).trans (.of_post F R)
  exact (transfer_sh (r.isSheaf_loc _) (f.clean hc) (f.guarded h₁) (f.guarded h₂)
    (f.slotAcyclic ha) hq).of (fun _ _ => ⟨f.ge,b.ge⟩) (fun _ _ => ⟨f.le,b.le⟩)

public theorem lower_transfer (hc : Clean R ps)
    (h₁ : Guarded R (p₁::ps) g₁) (h₂ : Guarded R (p₂::ps) g₂)
    (ha : SlotAcyclic R [g₁,g₂]) (hq : ps <+~ qs)
    (hl : ((KSlot R qs).obj (d - (p₁.val - g₁.val))).IsGE b)
    (hr : ((KSlot R qs).obj (d - (p₂.val - g₂.val))).IsGE b)
    (hb : ((KSlot R qs).obj
      (d - ((p₁.val - g₁.val) + (p₂.val - g₂.val)))).IsGE (b-1)) :
    ((KSlot R qs).obj d).IsGE b := by
  exact (transfer h hc h₁ h₂ ha hq).lower _ _ _ _ (by abel) (by abel) (by abel) _ hl hr hb

public theorem upper_transfer (hc : Clean R ps)
    (h₁ : Guarded R (p₁::ps) g₁) (h₂ : Guarded R (p₂::ps) g₂)
    (ha : SlotAcyclic R [g₁,g₂]) (hq : ps <+~ qs)
    (hl : ((KSlot R qs).obj (d + (p₁.val - g₁.val))).IsLE b)
    (hr : ((KSlot R qs).obj (d + (p₂.val - g₂.val))).IsLE b)
    (hb : ((KSlot R qs).obj
      (d + ((p₁.val - g₁.val) + (p₂.val - g₂.val)))).IsLE (b+1)) :
    ((KSlot R qs).obj d).IsLE b := by
  exact (transfer h hc h₁ h₂ ha hq).upper _ _ _ _ (by abel) (by abel) (by abel) _ hr hl hb


end

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [Apart P]
variable [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
variable [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
variable {lo hi : I → W} {R : ChDiagram (Twist I P S) C} {G : Rules (Twist I P S)}
variable [Finite I] [IsOrderedAddMonoid W] [IsDirectedOrder W] [SeamSite S] [PoleSite P]

public theorem clean_cut (h : IsFrame lo hi G R) (p : Cut (Twist I P S)) : Clean R [p] := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let A : Atlas P := Classical.choice PoleSite.atlas_exists
  let F := FM.embedding C
  have e := ((h.post F).sound A).loc_rel
  exact ((Sends.rel e.symm).trans (.of_post F R)).clean
    (((h.post F).rel e).regular_single ((A.rays I S).isSheaf_loc _) p).clean

end BSD.P2.Division

end OAI.NumberTheory.BirchSwinnertonDyer
