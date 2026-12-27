module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitMV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.RollFee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RollWorks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works.Inverted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Minus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CastStage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Coeff

/-!
# Interval algebra

We will use this with
* `Recovers α p` when `p` is the leg cost for raising a cutoff (`α`),
  i.e., there is a compensated return;
* `Wraps μ p` when `μ` is the twist map for that interval, i.e.
  canonically the multiplication by `p`.

These relations yield the interval properties (including Mayer–Vietoris)
on sections of the slot, in projective representatives.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat
open _root_.CategoryTheory CategoryTheory Limits QSlot
open scoped Cut

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {p q : Cut T}

section
variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z : T ⥤ C} {f : Sat X Y 0}

/-- Admits an inverse costing p. -/
def Recovers (f : Sat X Y 0) (p : Cut T) : Prop :=
  ∃ g : Sat Y X p, f.InvertedBy g

/-- Is itself multiplication by p (also specifies the shift). -/
def Wraps (f : Sat X Y 0) (p : Cut T) : Prop :=
  ∃ f' : Sat X Y (-(p : T)), f'.relax (neg_nonpos.mpr p.2) = f ∧
    ∃ g : Sat Y X p, f'.InvertedBy g

lemma Wraps.recovers : f.Wraps p → f.Recovers p := by
  rintro ⟨_,rfl,g,h⟩
  exact ⟨g,h.relax _ le_rfl⟩

lemma Recovers.map (h : f.Recovers p) (F : C ⥤ D) : (f.map F).Recovers p :=
  h.elim fun _ k => ⟨_,k.map F⟩

lemma Wraps.map (h : f.Wraps p) (F : C ⥤ D) : (f.map F).Wraps p := by
  obtain ⟨f',rfl,_,k⟩ := h
  exact ⟨f'.map F,rfl,_,k.map F⟩

lemma Recovers.qslot [HasZeroMorphisms C] [HasCokernels C]
    (h : f.Recovers p) (ps : List (Cut T)) :
    (f.qslot ps).Recovers p :=
  h.elim fun _ k => ⟨_,k.qslot ps⟩

lemma Wraps.qslot [HasZeroMorphisms C] [HasCokernels C]
    (h : f.Wraps p) (ps : List (Cut T)) :
    (f.qslot ps).Wraps p := by
  obtain ⟨f',rfl,_,k⟩ := h
  exact ⟨f'.qslot ps,(relax_qslot ..).symm,_,k.qslot ps⟩

lemma InvertedBy.zero_cost {g : Sat Y X p} (h : f.InvertedBy g) : h.cost = p :=
  Subtype.ext (zero_add _)

lemma Recovers.of_killed [Abelian C] (h : f.Recovers p)
    (r : Reg X p) (s : Reg Y p) (k : Killed (QSlot X [p]) q) :
    f.Recovers q := by
  obtain ⟨_,g⟩ := h
  have := g.exists_of_killed (q := q)
    (by rwa [g.zero_cost]) (by rwa [g.zero_cost]) (by rwa [g.zero_cost])
  rw [sub_zero] at this
  exact ⟨_,this.choose_spec.1⟩

lemma Recovers.mono (h : f.Recovers p) (le : p ≤ q) : f.Recovers q :=
  h.elim fun _ k => ⟨_,k.relax le_rfl le⟩

/-- Action at one twist. -/
abbrev now (f : Sat X Y 0) (d : T) : X.obj d ⟶ Y.obj d :=
  f.app d d (add_zero _).le

lemma Recovers.pull (h : f.Recovers p) (a b : T) (e : a + p ≤ b) :
    ∃ g, g ≫ f.now b = Y.map (homOfLE ((le_add_of_nonneg_right p.2).trans e)) :=
  h.elim fun _ k => ⟨_,k.right_app e _⟩

lemma Recovers.factors (h : f.Recovers p) {m : Sat Z Y 0} (hm : m.Wraps p) (d) :
    ∃ g, g ≫ f.now d = m.now d := by
  obtain ⟨m',rfl,-⟩ := hm
  obtain ⟨g,hg⟩ := h.pull _ _ (sub_add_cancel d _).le
  refine ⟨m'.app d _ (sub_eq_add_neg ..).ge ≫ g,?_⟩
  rw [Category.assoc,hg,m'.post]
  rfl

lemma Recovers.mono_now (h : f.Recovers p) (r : Reg X p) (d : T) :
    Mono (f.now d) :=
  h.elim fun _ k => k.mono_app (by rwa [k.zero_cost]) _ (add_zero _).ge

lemma Recovers.iso_now (h : f.Recovers p) (r : Reg X p) (d : T) (i : IsIso (inc Y p d)) :
    IsIso (f.now d) :=
  h.elim fun _ k => k.iso_app _ (add_zero _).ge (by rwa [k.zero_cost]) (by rwa [k.zero_cost])

lemma Wraps.cut (h : f.Wraps p) (d) :
    ∃ i : X.obj d ≅ Y.obj (d - p), i.hom ≫ inc Y p d = f.now d := by
  obtain ⟨f',rfl,g,k⟩ := h
  have := k.iso_app_zero (neg_add_cancel _).le (x := d)
    (sub_eq_add_neg ..).ge (sub_eq_add_neg ..).le
  exact ⟨asIso (f'.app d (d - p) (sub_eq_add_neg ..).ge), f'.post _ _⟩

lemma Wraps.mono_now (h : f.Wraps p) (r : Reg Y p) (d) :
    Mono (f.now d) := by
  obtain ⟨i,e⟩ := h.cut d
  have := r d
  rw [← e]; infer_instance

lemma Wraps.ses [Abelian C] (h : f.Wraps p) (r : Reg Y p) (d : T) :
    IsSES (f.now d) ((π Y [p]).app d) := by
  obtain ⟨i,e⟩ := h.cut d
  exact (r.ses_app d).of_iso i.symm (.refl _) (.refl _)
    (by rw [← e, Iso.symm_hom, Iso.inv_hom_id_assoc]; simp) (by simp)
end

/-! ## Sections -/
open P2
variable {I : Type*} [Finite I]

section
variable {C : Type*} [Category* C] [Abelian C]
  {X Y : Sh I T C}
  {f : Sat X Y 0}

lemma Recovers.Γ (h : f.Recovers p) : f.Γ.Recovers p := h.map _
lemma Wraps.Γ (h : f.Wraps p) : f.Γ.Wraps p := h.map _

lemma Wraps.sesΓ [LinearOrder I] (h : f.Wraps p)
    (r : Reg Y p) (d) (hc : Concentrated X d) :
    IsSES (f.Γ.now d) ((Γmap (π Y [p])).app d) :=
  (show IsSES f.nat _ from .of_app (h.ses r)).ses_Γ hc

lemma Recovers.isoΓ (h : f.Recovers p) (d)
    (r : Reg X p) (i : IsIso (inc Y p d)) :
    IsIso (f.Γ.now d) := by
  have := h.iso_now r d i
  exact inferInstanceAs (IsIso ((sections I C).map (f.now d)))

end

/-! ## Represented interval properties -/
variable {P : Type*} [Category* P] [Preadditive P]
  {X Y Z W : Sh I T (Obj P)}
  {d : T}
  {x y z w : P}
  {rx : RepBy ((P2.Γ X).obj d) x} {ry : RepBy ((P2.Γ Y).obj d) y}
  {rz : RepBy ((P2.Γ Z).obj d) z} {rw : RepBy ((P2.Γ W).obj d) w}

lemma Recovers.split {f : Sat X Y 0} (h : f.Recovers p) (r : Reg X p)
    {a : x ⟶ y} (e : rx.Rel ry (f.Γ.now d) a) : IsSplitMono a :=
  e.mono.mp (h.Γ.mono_now r.sections d)

lemma Wraps.split {f : Sat X Y 0} (h : f.Wraps p) (r : Reg Y p)
    {a : x ⟶ y} (e : rx.Rel ry (f.Γ.now d) a) : IsSplitMono a :=
  e.mono.mp (h.Γ.mono_now r.sections d)

lemma Recovers.factors_rep {f : Sat X Y 0} {m : Sat Z Y 0}
    (h : f.Recovers p) (k : m.Wraps p)
    {a : x ⟶ y} {b : z ⟶ y}
    (ef : rx.Rel ry (f.Γ.now d) a)
    (em : rz.Rel ry (m.Γ.now d) b) : ∃ g, g ≫ a = b := by
  obtain ⟨g,hg⟩ := h.Γ.factors k.Γ d
  exact ⟨_,((rz.rel_send rx g).comp ef).unique (by rwa [hg])⟩

lemma Recovers.mv [LinearOrder I] {f : Sat Y W 0}
    {m : Sat X Y 0} {n : Sat Z W 0}
    (h : f.Recovers p) (i : m.Wraps q) (j : n.Wraps q)
    (r : Reg Y q) (s : Reg W q)
    (u : IsIso (increase (QSlot Y [q]) p))
    (v : IsIso (increase (QSlot W [q]) p))
    (cx : Concentrated X d)
    (cz : Concentrated Z d)
    {a : x ⟶ y} {b : y ⟶ w} {c : z ⟶ w}
    (em : rx.Rel ry (m.Γ.now d) a)
    (ef : ry.Rel rw (f.Γ.now d) b)
    (en : rz.Rel rw (n.Γ.now d) c) :
    ∃ g, SplitMV a g b c := by
  have top := i.sesΓ r d cx
  have bot := j.sesΓ s d cz
  have _ := top.mono
  have _ : IsIso ((f.qslot [q]).Γ.now d) :=
    (h.qslot [q]).isoΓ d
      (fun t => inferInstanceAs (Mono ((increase (QSlot Y [q]) p).app t)))
      (inferInstanceAs (IsIso ((increase (QSlot W [q]) p).app d)))
  have eq : (Γmap (π Y [q])).app d ≫ (f.qslot [q]).Γ.now d =
      f.Γ.now d ≫ (Γmap (π W [q])).app d := by
    have := congrArg (sections I (Obj P)).map (f.π_qslot [q] d d (add_zero _).le)
    rw [Functor.map_comp,Functor.map_comp] at this
    exact this
  let g := bot.lift (m.Γ.now d ≫ f.Γ.now d)
    (by rw [Category.assoc, ← eq, top.zero_assoc, Limits.zero_comp])
  have sq : SplitMV (m.Γ.now d) g (f.Γ.now d) (n.Γ.now d) :=
    SplitMV.of_ses (asIso ((f.qslot [q]).Γ.now d)) top bot (bot.lift_f ..).symm eq
      (Obj.splitMono rx.represented ry.represented _)
  exact ⟨rx.send rz g, SplitMV.of_map (reps P)
    (sq.of_iso rx.iso ry.iso rz.iso rw.iso em (rx.rel_send rz g) ef en)⟩

end BSD.SharedCat.Sat



namespace BSD.P4.WX

open P2 SharedCat QSlot _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound LegTwist _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}

/-- Transfer inversion to slots over a new glass. -/
lemma Tray.castSat_inv (x y : W.Tray) (G : Glass C.R) (L : G.Over)
    {d e} {f : Sat (x.slotG G) (y.slotG G) d} {g : Sat (y.slotG G) (x.slotG G) e}
    (h : f.InvertedBy g) :
    (x.castSat y G L f).InvertedBy (y.castSat x G L g) := by
  refine ⟨h.nonneg, ?_, ?_⟩
  · rw [← Tray.castSat_comp, h.left, Tray.castSat_relax, Tray.castSat_id]
  · rw [← Tray.castSat_comp, h.right, Tray.castSat_relax, Tray.castSat_id]

variable {x y z : W.α → Wrd W.I}

abbrev Recipe (W : WX C) (x y : W.α → Wrd W.I) := ∀ i, WOp (x i) (y i)

/-- Two global recipes for inverse operations with a fee. -/
structure Exchange (W : WX C) {x y : W.α → Wrd W.I}
    (d e : W.T) (f : W.Recipe x y) (g : W.Recipe y x) : Prop where
  works : W.station.Works .glob d f
  rev : W.station.Works .glob e g
  nn : 0 ≤ d + e
  left_id (i p l) : (g i).mat p l * (f i).mat p l = 1
  right_id (i p l) : (f i).mat p l * (g i).mat p l = 1

namespace Exchange

variable {d e : W.T} {f : W.Recipe x y} {g : W.Recipe y x} (h : W.Exchange d e f g)
include h

lemma symm : W.Exchange e d g f :=
  ⟨h.rev, h.works, (add_comm d e) ▸ h.nn, h.right_id, h.left_id⟩

lemma src : W.Valid x := h.works.src

lemma tgt : W.Valid y := h.works.tgt

lemma inverted :
    (W.station.eval [] d f).InvertedBy (W.station.eval [] e g) :=
  h.works.invertedBy h.rev h.nn
    (fun i p l _ => h.left_id i p l) (fun i p l _ => h.right_id i p l)

lemma invertedG (G : Glass C.R) :
    (W.evalG G [] d f).InvertedBy (W.evalG G [] e g) :=
  (W.shelf [] x).castSat_inv (W.shelf [] y) (.clear _) G h.inverted

lemma inverted_slot {ps} (hx : W.station.Slot ps x) (hy : W.station.Slot ps y) :
    (W.station.eval ps d f).InvertedBy (W.station.eval ps e g) := by
  rw [← h.works.has.evalX_qslot hx hy, ← h.rev.has.evalX_qslot hy hx]
  exact h.inverted.qslot ps

lemma invertedG_slot (G : Glass C.R)
    {ps} (hx : W.station.Slot ps x) (hy : W.station.Slot ps y) :
    (W.evalG G ps d f).InvertedBy (W.evalG G ps e g) :=
  (W.shelf ps x).castSat_inv (W.shelf ps y) (.clear _) G (h.inverted_slot hx hy)

/-- Replace the forward operation, even changing its cost. -/
lemma replace {a} {u : W.Recipe x y} (hu : W.station.Works .glob a u)
    (pos : 0 ≤ a + e) (he : ∀ i p l, (u i).mat p l = (f i).mat p l) :
    W.Exchange a e u g :=
  ⟨hu, h.rev, pos, by simp [he, h.left_id], by simp [he, h.right_id]⟩

lemma relax {d' e'} (hd : d ≤ d') (he : e ≤ e') :
    W.Exchange d' e' f g :=
  ⟨h.works.relax hd, h.rev.relax he, h.nn.trans (add_le_add hd he), h.left_id, h.right_id⟩

lemma right (hz : W.Valid z) :
    W.Exchange d e (fun i => (f i).right (z i)) (fun i => (g i).right (z i)) := by
  refine ⟨h.works.right hz, h.rev.right hz, h.nn, ?_, ?_⟩
  all_goals
    intro i p l
    rw [WOp.mat_right, WOp.mat_right, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · rw [h.left_id, Matrix.one_kronecker_one]
  · rw [h.right_id, Matrix.one_kronecker_one]

lemma left (hz : W.Valid z) :
    W.Exchange d e (fun i => (f i).left (z i)) (fun i => (g i).left (z i)) := by
  refine ⟨h.works.left hz, h.rev.left hz, h.nn, ?_, ?_⟩
  all_goals
    intro i p l
    rw [WOp.mat_left, WOp.mat_left, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  · rw [h.left_id, Matrix.one_kronecker_one]
  · rw [h.right_id, Matrix.one_kronecker_one]

lemma comp {a b} {u : W.Recipe y z} {v : W.Recipe z y}
    (k : W.Exchange a b u v) :
    W.Exchange (d+a) (b+e) (fun i => (f i).comp (u i)) (fun i => (v i).comp (g i)) := by
  refine ⟨h.works.comp k.works, k.rev.comp h.rev, ?_, ?_, ?_⟩
  · rw [show d+a+(b+e)=d+e+(a+b) by abel]; exact add_nonneg h.nn k.nn
  · intro i p l
    rw [WOp.mat_comp, WOp.mat_comp, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ((f i).mat p l),
      k.left_id, Matrix.one_mul, h.left_id]
  · intro i p l
    rw [WOp.mat_comp, WOp.mat_comp, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ ((v i).mat p l),
      h.right_id, Matrix.one_mul, k.right_id]

end Exchange

/-! ## Cutoff change -/

/-- Physical log cutoffs, moved on axis x. -/
structure Stair (W : WX C) where
  x : W.I
  q : W.α → ℝ
  r : W.α → ℝ
  light : W.b.Light
  lq : Lin W.b.u q
  lr : Lin W.b.u r
  le : q ≤ r

namespace Stair
variable (s : W.Stair)

def band : Cut W.L :=
  ⟨ClosedLeg.band s.light s.lq s.lr, fun i => Leg.band_nonneg.mpr (s.le i)⟩

abbrev cut : Cut W.T := legCut s.x s.band

lemma band_val (i) : s.band.val i = Leg.band (s.q i) (s.r i) := rfl

variable (A : Primary)

abbrev lo : W.α → Wrd W.I := fun i => .ins (.plus A) s.x (s.q i)
abbrev hi : W.α → Wrd W.I := fun i => .ins (.plus A) s.x (s.r i)

abbrev rise : W.Recipe (s.lo A) (s.hi A) :=
  fun i => .cutoff (.plus A) s.x (s.q i) (s.r i)

lemma valid_lo : W.Valid (s.lo A) :=
  ModelPlan.Valid.ins s.light W.allows (C.model.mem_alphabet _) _ s.lq

lemma valid_hi : W.Valid (s.hi A) :=
  ModelPlan.Valid.ins s.light W.allows (C.model.mem_alphabet _) _ s.lr

end Stair

/-! ## Twisting by the step -/

lemma exchange_peel (c : Leg.Coat W.b W.I) (hx : W.Valid x) :
    W.Exchange c.fee (-c.fee) (c.peel x) (c.wrap x) :=
  ⟨W.works_peel c hx, W.works_wrap c hx, (add_neg_cancel _).ge,
    by simp [c.mat_peel, c.mat_wrap],
    by simp [c.mat_peel, c.mat_wrap]⟩

namespace Stair

variable (s : W.Stair)

/-- Negative coat. -/
abbrev coat := Leg.Coat.pair s.light s.x s.lr s.lq

lemma coat_fee : s.coat.fee = -s.cut.val := by
  classical
  apply LegTwist.ext
  · simp
  · ext j i : 3
    by_cases h : j = s.x <;> simp [coat, band, cut, h]

variable (n : ℕ)

def coats : Leg.Coat W.b W.I :=
  Nat.rec (.one ..) (fun _ c => c.mul s.coat) n

lemma coats_fee : (s.coats n).fee = -(n • s.cut).val := by
  induction n with
  | zero =>
    rw [zero_nsmul]
    change (Leg.Coat.one _ _).fee = -0
    rw [neg_zero]
    exact LegTwist.ext (by simp) rfl
  | succ n ih =>
    have : (s.coats (n+1)).fee = (s.coats n).fee + s.coat.fee :=
      LegTwist.ext (by simp) rfl
    rw [this, ih, coat_fee, ← neg_add, succ_nsmul]; rfl

lemma thick_cut : n • s.cut = legCut s.x (n • s.band) := by
  classical
  apply Subtype.ext
  change n • s.cut.val = _
  apply LegTwist.ext
  · simp [cut]
  · ext j : 1
    by_cases h : j = s.x <;> simp [cut, h]

lemma coats_word (i) :
    ((s.coats n).satin i).word = Leg.plate s.x (s.q i) (s.r i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Leg.plate_succ, ← ih]
    rfl

end Stair

end BSD.P4.WX

/-!
# Cutoff coefficient matrices

For a matrix on the coefficients we can have a `Bid`:
a global recipe and an inverse recipe at some price.
We can even discount (the direct recipe has a negative price).
On all slots this gives the recovery condition (resp. wrap).

The two main examples are raising cutoff and uncoating at a leg band.
-/

namespace BSD.P4.WX
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 SharedCat
open scoped Kronecker

variable {C : Context} {W : WX C}
variable {x y z : W.α → Wrd W.I}

abbrev Marks (W : WX C) (x y : W.α → Wrd W.I) :=
  ∀ i, Matrix (y i).ι (x i).ι ℤ

abbrev stampRecipe (F : W.Marks x y) : W.Recipe x y :=
  fun i => (WAtom.coeff _ _ (F i)).op

/-- A coefficient operation with priced inverse. -/
def Bid (W : WX C) {x y} (p q : Cut W.T) (F : W.Marks x y) : Prop :=
  ∃ f g, W.Exchange (-q.val) p.val (f : W.Recipe x y) g ∧
    ∀ i l s, (f i).mat l s = (F i).castInt _

namespace Bid

variable {p q : Cut W.T} {F : W.Marks x y}
variable (G : Glass C.R) {ps : List (Cut W.T)}

section
variable (h : W.Bid p q F)
include h

lemma works : W.station.Works .glob 0 (stampRecipe F) := by
  obtain ⟨_,_,e,m⟩ := h
  exact (e.works.relax (neg_nonpos.mpr q.2)).coeff (fun i l => m i l _)

lemma right (hz : W.Valid z) :
    W.Bid (x := fun i => x i * z i) (y := fun i => y i * z i)
      p q (fun i => F i ⊗ₖ (1 : Matrix (z i).ι (z i).ι ℤ)) := by
  obtain ⟨_,_,e,m⟩ := h
  refine ⟨_,_,e.right hz,fun i l s => ?_⟩
  erw [WOp.mat_right, m, Matrix.castInt_kronecker, Matrix.castInt_one]

lemma exchange : ∃ g, W.Exchange 0 p.val (stampRecipe F) g := by
  have w := h.works
  obtain ⟨_,_,e,m⟩ := h
  exact ⟨_,e.replace w (add_nonneg le_rfl p.2) (fun i l s => (m i l s).symm)⟩

lemma recovers : (W.bareG G 0 (stampRecipe F)).Recovers p :=
  h.exchange.elim fun _ e => ⟨_,e.invertedG G⟩

lemma recovers_eval (hx : W.station.Slot ps x) (hy : W.station.Slot ps y) :
    (W.evalG G ps 0 (stampRecipe F)).Recovers p :=
  bareG_qslot G h.works.has hx hy ▸ (h.recovers G).qslot _

end

variable (h : W.Bid p p F)
include h

lemma wraps : (W.bareG G 0 (stampRecipe F)).Wraps p := by
  have w := h.works
  obtain ⟨_,_,e,m⟩ := h
  refine ⟨_, ?_, _, e.invertedG G⟩
  have le := neg_nonpos.mpr p.2
  exact (evalG_relax G e.works.has le).trans (evalG_eq G (e.works.relax le) w
    (fun i l s _ => m i l s))

lemma wraps_eval (hx : W.station.Slot ps x) (hy : W.station.Slot ps y) :
    (W.evalG G ps 0 (stampRecipe F)).Wraps p :=
  bareG_qslot G h.works.has hx hy ▸ (h.wraps G).qslot _

end Bid

/-! Height-aware cutoff. -/

namespace Stair

variable (s : W.Stair) (A : Primary)

abbrev land : W.Recipe (s.hi A) (s.lo A) :=
  fun i => .rollFee (.plus A) s.x (s.q i) (s.r i) A.height

lemma exchange :
    W.Exchange 0 (A.height • s.cut).val (s.rise A) (s.land A) := by
  constructor
  · exact Station.Ports.cutoff (.plus A) s.x s.q s.r s.le (s.valid_lo A) (s.valid_hi A)
  · exact W.works_height s.light (.plus A) s.x s.lq s.lr (.inl s.le)
  · rw [zero_add]; exact (A.height • s.cut).property
  · intro i p l; rw [rise, land, WOp.mat_cutoff, WOp.mat_rollFee, Matrix.one_mul]
  · intro i p l; rw [rise, land, WOp.mat_cutoff, WOp.mat_rollFee, Matrix.one_mul]

lemma bid_height :
    W.Bid (x := s.lo A) (y := s.hi A) (A.height • s.cut) 0 (fun _ => 1) := by
  refine ⟨_, _, (s.exchange A).relax (neg_zero .. |>.ge) le_rfl, fun i l t => ?_⟩
  rw [rise,WOp.mat_cutoff]
  exact (Matrix.castInt_one ..).symm

end Stair

lemma Stair.peel_bid (s : W.Stair) (n : ℕ) (hx : W.Valid x)
    (e : ∀ i, z i = Leg.plate s.x (s.q i) (s.r i) n) :
    W.Bid (x := fun i => x i * z i) (y := x) (n • s.cut) (n • s.cut)
      (fun _ => Matrix.of fun a b => if a = b.1 then 1 else 0) := by
  have eq : z = fun i => ((s.coats n).satin i).word :=
    funext fun i => (e i).trans (s.coats_word n i).symm
  subst z
  have k := exchange_peel (s.coats n) hx
  rw [s.coats_fee, neg_neg] at k
  refine ⟨_, _, k, fun i l t => ?_⟩
  rw [(s.coats n).mat_peel]
  ext a b
  simp only [Leg.Satin.perm_apply, Matrix.castInt, Matrix.map_apply, Matrix.of_apply]
  rw [apply_ite (Int.castRingHom _), map_one, map_zero]
  rfl

lemma Stair.plate_bid (s : W.Stair) (n : ℕ) (hx : W.Valid x) :
    W.Bid (x := fun i => (x i).minus s.x (s.q i) (s.r i) n)
      (y := x) (n • s.cut) (n • s.cut)
      (fun i => (x i).muMat s.x (s.q i) (s.r i) n) :=
  s.peel_bid n hx (fun _ => rfl)

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
