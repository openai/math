module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Voyage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.PrePost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open QSlot Time LegTwist
open scoped Cut

/-!
# Dipping and prices at exact arch level

(QSlot drops, Sat relaxations, evalG through glass.)
-/

section
variable {T A : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
   [Category* A] {F G H : T ⥤ A} {p q : Cut T}

/-- Regard an arrow as paid for at `p`. -/
abbrev pay (p : Cut T) (f : F ⟶ G) : Sat F G p.val :=
  (Sat.ofNat f).relax p.property

lemma pay_append (p : Cut T) (f : F ⟶ G) (g : G ⟶ H) :
    (pay p f).append g = pay p (f ≫ g) :=
  congrArg (Sat.relax · p.property) (Sat.ofNat_append ..)

lemma pay_prepend (p : Cut T) (f : G ⟶ H) (g : F ⟶ G) :
    (pay p f).prepend g = pay p (g ≫ f) :=
  congrArg (Sat.relax · p.property) (Sat.ofNat_prepend ..)

lemma pay_comp (p q : Cut T) (f : F ⟶ G) (g : G ⟶ H) :
    (pay p f).comp (pay q g) = pay (p+q) (f ≫ g) := by
  rw [pay,pay,pay,Sat.relax_comp,Sat.ofNat_comp]
  rfl

lemma pay_inj (hp : Reg G p) : Function.Injective (pay (F:=F) (G:=G) p) := by
  intro f g h
  have e := Sat.relax_injective hp p.property (zero_add _).ge h
  simpa only [Sat.nat_ofNat] using congrArg Sat.nat e

lemma pay_id (p : Cut T) :
    pay p (𝟙 F) = (Sat.id _).relax p.property := by rw [pay,Sat.ofNat_id]

variable [Abelian A] {ps qs rs : List (Cut T)} {X Y Z : Deck T A}

lemma pay_of_zero (f : Sat F G p.val) (hp : Reg G p)
    (e : f.append (π G [p]) = 0) :
    ∃ g, pay p g = f := by
  have : f.qslot [p] = 0 :=
    (Sat.qslot_eq_zero_iff ..).mpr fun x y h => congrArg (fun f => f.app x y h) e
  refine ⟨((f.divide hp this).relax (sub_self _).le).nat, ?_⟩
  rw [pay,Sat.ofNat_nat]
  exact f.divide_relax hp this

lemma pay_surj (u : UnitCut G p) : Function.Surjective (pay (F:=F) (G:=G) p) := by
  intro f
  refine pay_of_zero f u.reg (Sat.ext fun x y h => ?_)
  exact ((u.reg.ses_app y).isIso_f_iff.mp (u.inc_iso y)).eq_of_tgt ..

variable (e : Press ps qs) (f : X.slot ps ⟶ Y.slot ps)

def skim : X.slot qs ⟶ Y.slot qs := (dip e (Sat.ofNat f)).nat

@[reassoc]
lemma skim_drop :
    X.drop e ≫ skim e f = f ≫ Y.drop e := by
  ext x
  simpa [skim] using dip_app (Sat.ofNat f) e x x (add_zero _).le

lemma skim_eq (g : X.slot qs ⟶ Y.slot qs) :
    skim e f = g ↔ f ≫ Y.drop e = X.drop e ≫ g := by
  rw [← skim_drop, cancel_epi]

lemma dip_pay (p : Cut T) :
    dip e (pay p f) = pay p (skim e f) := by
  rw [pay,pay,dip_relax,skim,Sat.ofNat_nat]

lemma skim_refl :
    skim .refl f = f := by simp [skim_eq]

lemma skim_skim (l : Press qs rs) :
    skim l (skim e f) = skim (e.trans l) f := by
  symm
  rw [skim_eq,← X.chain e l,Category.assoc,skim_drop,skim_drop_assoc,Y.chain]

lemma skim_id :
    skim e (𝟙 (X.slot ps)) = 𝟙 _ := by simp [skim_eq]

lemma skim_comp (g : Y.slot ps ⟶ Z.slot ps) :
    skim e (f ≫ g) = skim e f ≫ skim e g := by
  rw [skim_eq,skim_drop_assoc,skim_drop,Category.assoc]

lemma skim_nat (g : Sat (X.slot ps) (Y.slot ps) 0) :
    skim e g.nat = (dip e g).nat := by rw [skim,Sat.ofNat_nat]

end

section

variable {I T A : Type*} [Finite I] [Category* A] [Abelian A]
    [Preorder T] {X Y Z : Sh I T A}

abbrev send (f : X ⟶ Y) (d : T) := (Γmap f).app d

@[reassoc]
lemma send_comp (f : X ⟶ Y) (g : Y ⟶ Z) (d : T) :
    send f d ≫ send g d = send (f ≫ g) d :=
  NatTrans.congr_app (Γmap_comp ..).symm d

lemma send_id (X : Sh I T A) (d : T) :
    send (𝟙 X) d = 𝟙 _ :=
  NatTrans.congr_app Γmap_id _

@[reassoc]
lemma send_naturality (f : X ⟶ Y) {d e : T} (l : d ⟶ e) :
    (Γ X).map l ≫ send f e = send f d ≫ (Γ Y).map l :=
  (Γmap f).naturality l

variable [AddCommGroup T] [IsOrderedAddMonoid T] {d : T}

lemma send_append (f : Sat X Y d) (g : Y ⟶ Z) (x y : T) (h) :
    (f.append g).Γ.app x y h = f.Γ.app x y h ≫ send g y := by
  rw [Sat.Γ_append]; rfl

lemma send_prepend (f : Sat Y Z d) (g : X ⟶ Y) (x y : T) (h) :
    (f.prepend g).Γ.app x y h = send g x ≫ f.Γ.app x y h := by
  rw [Sat.Γ_prepend]; rfl

lemma send_pay (p : Cut T) (f : X ⟶ Y) (x y) (h) :
    (pay p f).Γ.app x y h =
      send f x ≫ (Γ Y).map (homOfLE ((le_add_of_nonneg_right p.property).trans h)) := by
  rw [pay, Sat.Γ_relax, Sat.Γ_ofNat]
  rfl

end

variable {C : Context} {W : WX C}
    {w v u : W.α → Wrd W.I} {ps qs rs : List (Cut W.T)}

abbrev Air (w v : W.α → Wrd W.I) (ps) :=
  Sat ((sky W w).slot ps) ((sky W v).slot ps)

section
variable (N : W.α → ℝ) (f : (sky W w).slot ps ⟶ (sky W v).slot qs)

/-- From exact arch to hard. -/
abbrev dusk : (sea W N w).slot ps ⟶ (sea W N v).slot qs :=
  (W.shMist N).map f

lemma dusk_comp (g : (sky W v).slot qs ⟶ (sky W u).slot rs) :
    dusk N f ≫ dusk N g = dusk N (f ≫ g) :=
  ((W.shMist N).map_comp ..).symm

lemma dusk_id (w ps) :
    dusk N (𝟙 ((sky W w).slot ps)) = 𝟙 _ := (W.shMist N).map_id _

lemma dusk_drop (w) (e : Press ps qs) :
    dusk N ((sky W w).drop e) = (sea W N w).drop e := rfl

variable (f : (sky W w).slot ps ⟶ (sky W v).slot ps)

lemma skim_dusk (e : Press ps qs) :
    skim e (dusk N f) = dusk N (skim e f) := by
  rw [skim_eq,← dusk_drop,← dusk_drop,dusk_comp,dusk_comp,skim_drop]

lemma fog_pay (p : Cut W.T) :
    fog N (pay p f) = pay p (dusk N f) :=
  congrArg (Sat.relax · p.property) (fog_ofNat ..)

end

/-! ## Listening at a gate -/

abbrev call (ps) (d) (f : ∀ i, WOp (w i) (v i)) : Air w v ps d :=
  (W.evalG (.rat _) ps d f).push W.changeArch

/-- Evaluate Works on a further quotient. -/
structure Radio (W : WX C) (ps : List (Cut W.T)) where
  gate : Gate W.b W.I
  band : List (Cut W.T)
  wf : gate.WF
  cuts : gate.cuts W.dial = band
  press : Press band ps

namespace Radio

variable (r : Radio W ps) {a b : W.T}
    {f f' : ∀ i, WOp (w i) (v i)} {g : ∀ i, WOp (v i) (u i)}

abbrev Works (d) (f : ∀ i, WOp (w i) (v i)) :=
  W.station.Works r.gate d f

lemma of_glob (h : W.station.Works .glob a f) : r.Works a f :=
  h.of_glob r.wf

lemma has (h : r.Works a f) :
    W.station.Has r.band a f :=
  r.cuts ▸ h.has

lemma slot (hw : W.Valid w) :
    W.station.Slot r.band w :=
  r.cuts ▸ W.station.gate r.wf hw

abbrev hear (d) (f : ∀ i, WOp (w i) (v i)) : Air w v ps d :=
  dip r.press (call r.band d f)

lemma hear_eq (h : r.Works a f) (h' : r.Works a f')
    (e : ∀ i p g, (f i).mat p g = (f' i).mat p g) :
    r.hear a f = r.hear a f' :=
  congrArg (fun x : Sat (QSlot _ r.band) (QSlot _ r.band) _ =>
    dip r.press (show Air w v r.band a from x.push W.changeArch))
    (r.cuts ▸ WX.evalG_eq _ h h' (fun i p g _ => e i p g))

lemma hear_relax (h : r.Works a f) (l : a ≤ b) :
    (r.hear a f).relax l = r.hear b f := by
  unfold hear call
  rw [← WX.evalG_relax _ (r.has h) l,← dip_relax]
  rfl

lemma hear_comp (h : r.Works a f) (k : r.Works b g) :
    (r.hear a f).comp (r.hear b g) =
      r.hear (a+b) (fun i => (f i).comp (g i)) := by
  rw [hear,hear,hear,← dip_comp]
  congr 1
  unfold call
  rw [← WX.evalG_comp _ (r.has h) (r.has k)]
  symm
  ext1
  exact ((Functor.whiskeringRight _ _ _).obj W.changeArch).map_comp ..

lemma hear_id (hw : W.Valid w) :
    r.hear 0 (fun i => WOp.id (w i)) = Sat.id _ := by
  rw [hear,call, WX.evalG_id _ (r.slot hw)]
  exact dip_id ..

lemma hear_glob (h : W.station.Works .glob a f) :
    r.hear a f = dip .nil (call [] a f) := by
  rw [hear, ← dip_dip _ .nil r.press]
  congr 1
  rw [call,call,← WX.evalG_descend _ h.has (r.slot h.src) (r.slot h.tgt) W.station.restr_nil]
  exact (dip_push (X:=earth W w) (Y:=earth W v) _ _ _).symm

abbrev glob (W : WX C) (ps) : Radio W ps :=
  ⟨.glob,[],Gate.wf_glob,rfl,.nil⟩

end Radio

abbrev Voyage.Focus.radio {v : Voyage W} {z} (F : v.Focus z) :
    Radio W (v.joint z) :=
  ⟨v.gate F.p,[z],⟨v.ne,F.short⟩,congrArg (fun d => [d]) F.cut,.head⟩

end BSD.P4.Divide

namespace BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# The exact edge formula: transport part

At a focus (marked edge), the transport on an admissible piece
is available: pay on y and refund using pin invertibility. Transports
computed by any ticket agree, and we have the usual path identities,
including paths that involve increasing cutoffs. Proof: on the
joint slot the arch fee used here is a unit; compute by matrices
on the edge.
-/

open scoped Kronecker
namespace Voyage
variable {C : Context} {W : WX C}
variable {v : Voyage W} {a b c : Tide W.b.u} {x y z : W.I}

abbrev plan (v : Voyage W) (x) (a) (y) (b) :=
  ∀ i, WOp (v.word x a i) (v.word y b i)

/-- Transportation matrix, independently of cutoffs. -/
def Course (f : v.plan x a y b) : Prop :=
  ∀ i p (g : W.I → GQ), (f i).mat p g =
    (tplus.coeff.act p (g y / g x)) ⊗ₖ 1

variable {f : v.plan x a y b} {g : v.plan y b z c}

lemma Course.comp (h : Course f) (k : Course g) :
    Course (fun i => (f i).comp (g i)) := by
  intro i p s
  rw [WOp.mat_comp,h,k,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    ← map_mul,div_mul_div_cancel]

lemma Course.id (v : Voyage W) (x a) :
    Course (fun i => WOp.id (v.word x a i)) := by
  intro i p s
  rw [div_self',map_one,Matrix.one_kronecker_one,WOp.mat_id]

abbrev LegSky (v : Voyage W) (ps) (x a y b) :=
  (sky W (v.word x a)).slot ps ⟶ (sky W (v.word y b)).slot ps

variable {ps : List (Cut W.T)} {r : Radio W ps}
    {S T : v.LegSky ps x a y b} {U : v.LegSky ps y b z c}

def Benign (ps : List (Cut W.T)) (p : Cut W.T) : Prop :=
  ∀ ⦃w⦄, W.Valid w → UnitCut ((sky W w).slot ps) p

/-- Witnessed by a ticket-like matrix-valid transport at the gate. -/
def Bears (r : Radio W ps) (S : v.LegSky ps x a y b) : Prop :=
  ∃ (p : Cut W.T) (f : v.plan x a y b),
    Course f ∧ r.Works p.val f ∧ Benign ps p ∧ r.hear p.val f = pay p S

lemma Bears.comp (h : Bears r S) (k : Bears r U) : Bears r (S ≫ U) := by
  obtain ⟨p,f,m,h,u,e⟩ := h
  obtain ⟨q,g,n,k,c,d⟩ := k
  refine ⟨p+q,_,m.comp n,h.comp k,fun w ok => (u ok).add (c ok), ?_⟩
  exact (r.hear_comp h k).symm.trans (by rw [e,d,pay_comp])

lemma Bears.id (v : Voyage W) (x a) (r : Radio W ps) :
    Bears r (𝟙 ((sky W (v.word x a)).slot ps)) :=
  ⟨0,_,Course.id v x a,W.station.id r.wf (v.ok ..), fun _ _ => .zero _,
    (r.hear_id (v.ok ..)).trans (pay_id 0).symm⟩

variable {p : Cut W.T}

lemma Bears.hears (h : Bears r S) (m : Course f) (w : r.Works p.val f) :
    r.hear p.val f = pay p S := by
  obtain ⟨q,g,n,k,u,d⟩ := h
  have l : p.val ≤ p.val + q.val := le_add_of_nonneg_right q.property
  have t : q.val ≤ p.val + q.val := le_add_of_nonneg_left p.property
  apply Sat.relax_injective (u (v.ok ..)).reg l le_rfl
  dsimp only
  rw [r.hear_relax w,
    r.hear_eq (w.relax l) (k.relax t) (fun i a s => (m i a s).trans (n i a s).symm),
    ← r.hear_relax k t,d]
  rfl

lemma Bears.unique (h : Bears r S) (k : Bears r T) : S = T := by
  obtain ⟨q,g,n,w,u,d⟩ := k
  exact pay_inj (u (v.ok ..)).reg ((h.hears n w).symm.trans d)

lemma bears (m : Course f) (w : r.Works p.val f) (u : Benign ps p) :
    ∃ S : v.LegSky ps x a y b, Bears r S := by
  obtain ⟨S,e⟩ := pay_surj (u (v.ok ..)) (r.hear p.val f)
  exact ⟨_,_,_,m,w,u,e.symm⟩

/-! ## Rises -/

abbrev tilt (v : Voyage W) (x : W.I) (a b : Tide W.b.u) : v.plan x a x b :=
  fun i => Ratio.rise (v.w i) x (a i) (b i)

lemma tilt_course (v : Voyage W) (x a b) : Course (v.tilt x a b) := by
  intro i p s
  rw [tilt,Ratio.rise,WOp.mat_right,WOp.mat_cutoff,div_self',map_one]

lemma tilt_works (v : Voyage W) (x) (l : a ≤ b) :
    W.station.Works .glob 0 (v.tilt x a b) :=
  (Station.Ports.cutoff (S := W.station) tplus x a b l
    (valid_plus v.light x a.lin) (valid_plus v.light x b.lin)).right v.valid

variable (v x)

/-- Rise at x (`a ≤ b`). -/
def rise (a b : Tide W.b.u) (ps) : v.LegSky ps x a x b :=
  (dip .nil (call [] 0 (v.tilt x a b))).nat

lemma ofNat_rise (a b ps) :
    Sat.ofNat (v.rise x a b ps) = dip .nil (call [] 0 (v.tilt x a b)) :=
  Sat.ofNat_nat _

lemma skim_rise (a b) {qs} (e : Press ps qs) :
    skim e (v.rise x a b ps) = v.rise x a b qs := by
  rw [rise,skim_nat,dip_dip]; rfl

lemma rise_drop (a b) {qs} (e : Press ps qs) :
    v.rise x a b ps ≫ (sky W _).drop e =
      (sky W _).drop e ≫ v.rise x a b qs :=
  (skim_eq ..).mp (skim_rise ..)

lemma bears_rise (l : a ≤ b) (r : Radio W ps) : Bears r (v.rise x a b ps) :=
  ⟨0,_,v.tilt_course x a b,r.of_glob (v.tilt_works x l),
    fun _ _ => .zero _, (r.hear_glob (v.tilt_works x l)).trans (ofNat_rise ..).symm⟩

lemma rise_comp (l : a ≤ b) (n : b ≤ c) (ps) :
    v.rise x a b ps ≫ v.rise x b c ps = v.rise x a c ps :=
  ((v.bears_rise x l (.glob ..)).comp (v.bears_rise x n _)).unique
    (v.bears_rise x (l.trans n) _)

lemma rise_id (a ps) : v.rise x a a ps = 𝟙 _ :=
  (v.bears_rise x le_rfl (.glob ..)).unique (.id ..)

/-! ## Route -/

variable {v x} {d : Cut W.T} {F : v.Focus d}

namespace Focus

lemma course (F : v.Focus d) (a b t z) :
    Course (v.swing a b v.w F.p t z : v.plan v.x a v.y b) := by
  intro i p s
  rw [Lane.swing,Ratio.hop,WOp.mat_right,WOp.mat_tranSign]

namespace Good

variable (h : F.Good a b)
include h

private lemma exists_route :
    ∃ S : v.LegSky (v.joint d) v.x a v.y b, Bears F.radio S :=
  bears (F.course a b true _) (h.ticket.works v.valid)
    (fun _ ok => F.unit ok (white_sunpin _))

@[no_expose] def route : (sky W (v.X a)).slot (v.joint d) ⟶
    (sky W (v.Y b)).slot (v.joint d) :=
  h.exists_route.choose

lemma bears_route : Bears F.radio h.route :=
  h.exists_route.choose_spec

lemma heard {t z} (k : v.Ticket a b F.p t z p.val) :
    dip (qs:=v.joint d) .head (call [d] p.val (v.swing a b v.w F.p t z)) = pay p h.route :=
  h.bears_route.hears (F.course a b t z) (k.works v.valid)

lemma bears_flip : Bears F.flip.radio h.route := by
  obtain ⟨p,f,m,w,u,d⟩ := h.bears_route
  exact ⟨_,_,m,w.rev,u,d⟩

/-- Transport and time correction: the exact signal on a joint slot. -/
def signal : (sky W (v.X a)).slot (v.joint d) ⟶
    (sky W (v.Y b)).slot (v.joint d) :=
  h.route ≫ v.steam (-1) _

lemma loop (k : F.flip.Good b c) (l : a ≤ c) :
    h.signal ≫ k.signal = v.rise v.x a c (v.joint d) := by
  rw [signal,signal,Category.assoc,← Category.assoc (v.steam _ _) k.route,
    F.steam_nat (v.okY b) (v.okX c),Category.assoc,
    F.steam_inverse (v.okX c),Category.comp_id]
  exact (h.bears_flip.comp k.bears_route).unique (v.bears_rise v.x l _)

lemma depart (l : c ≤ a) (g : F.Good c b) :
    v.rise v.x c a (v.joint d) ≫ h.signal = g.signal := by
  rw [signal,signal,← Category.assoc]
  refine congrArg (· ≫ v.steam (-1) _) ?_
  exact ((v.bears_rise v.x l F.radio).comp h.bears_route).unique g.bears_route

lemma arrive (l : b ≤ c) (g : F.Good a c) :
    h.signal ≫ v.rise v.y b c (v.joint d) = g.signal := by
  rw [signal,signal,Category.assoc,F.steam_nat (v.okY _) (v.okY _), ← Category.assoc]
  refine congrArg (· ≫ v.steam (-1) _) ?_
  exact (h.bears_route.comp (v.bears_rise v.y l _)).unique g.bears_route

/-- Naturality in both cutoffs. -/
lemma square {a' b'} (l : a ≤ a') (k : b ≤ b') (g : F.Good a' b') :
    h.signal ≫ v.rise v.y b b' (v.joint d) =
      v.rise v.x a a' (v.joint d) ≫ g.signal :=
  (h.arrive k (h.widen le_rfl k)).trans (g.depart l _).symm

lemma square_turn {a' b'} (l : a ≤ a') (k : b ≤ b') (g : F.flip.flip.Good a' b') :
    h.signal ≫ v.rise v.y b b' (v.joint d) =
      v.rise v.x a a' (v.joint d) ≫ g.signal := by
  revert g
  rw [flip_flip]
  exact h.square l k

end Good

/-! ## Agreement with prescribed hard operations -/

lemma joint_head (F : v.Focus d) : Press [v.e F.p] (v.joint d) := by
  rw [F.cut]
  exact Press.head

namespace Good

variable {N : W.α → ℝ} (h : F.Good a b)
include h

lemma cross {t z} (k : v.Ticket a b F.p t z p.val) (N) :
    dip F.joint_head (v.cross a b v.w F.p t z p.val N) = pay p (dusk N h.route) := by
  obtain ⟨_,_,rfl⟩ := F
  rw [← fog_pay, ← h.heard k]
  exact dip_fog ..

lemma spliced {f : Oar N (v.X a) (v.Y b) [v.e F.p] p.val}
    (hp : v.Spliced f) :
    dip F.joint_head f = pay p (dusk N h.signal) := by
  obtain ⟨q,r,t,z,k,g,hg,m⟩ := hp
  have wake : dip F.joint_head g = pay r (dusk N (v.steam (-1) _)) := by
    apply dip_eq_of
    rw [pay_prepend,← dusk_drop,dusk_comp]
    exact hg.append (F.lit (v.okY b)) (F.watches (v.okY b)) _
  have e := m.on F.joint_head
  rw [dip_comp,h.cross k,wake,pay_comp,dusk_comp] at e
  exact e.eq

end Good
end Focus
end Voyage

namespace Coast

variable {C : Context} {W : WX C} (c : Coast W)

abbrev voyage : Voyage W :=
  ⟨c.m,c.m.y,.inr rfl,c.w,c.valid,c.mark⟩

abbrev cutoff : Tide W.b.u := ⟨_,c.lin⟩

variable {p : Edge W.b.u} (h : Beacon c.q p)

lemma good : (c.voyage.focus h.short).Good c.cutoff 0 := h

lemma pay_signal (N) :
    c.signal N p =
      pay (c.m.beam + 0) (dusk N (c.good h).signal) := by
  have ship : dip (qs:=c.atSea p) .head (c.ship N p) =
      pay c.m.beam (dusk N (c.good h).route) :=
    (c.good h).cross (c.m.ticket c.lin h) N
  have wake : c.wake N p =
      pay 0 (dusk N (c.m.steam (-1) _)) :=
    fog_ofNat ..
  rw [signal,ship,wake,pay_comp,dusk_comp]
  rfl

end Coast

end BSD.P4.Divide

end OAI.NumberTheory.BirchSwinnertonDyer
