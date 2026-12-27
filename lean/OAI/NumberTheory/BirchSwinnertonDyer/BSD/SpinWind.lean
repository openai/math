module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Integral local formulas

For layouts `hx hy`. Working in Sat, so homogeneous arrows usable on
an arbitrary common additional twist.

* `hx.sys`: the quotient-slot sheaf at spokes.
* `hx.res hy`: degree zero, restriction at equal words.
* `hx.goSlot hy`: Sat payload; ticket degree, on `hy`'s list.
* `hx.goSat hy`: same after restriction, `hx.sys`→`hy.sys`.

All width-change/root-change fees incorporated via a single rule:
* `f.advance d` advances that Sat arrow to grade `d := hy.top b - hx.top a`
  at given poles, when `Credit` (automatic at permissible pole pairs).
* `Credit.agrees` means common-twist comparison is automatic.
* `snip` this arrow for band arrows, at any mark pair such that
  after subtracting mark lengths, still permissible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat
open _root_.CategoryTheory CategoryTheory Limits QSlot
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C]
variable {F G H : T ⥤ C} {d e : T}

lemma Agrees.refines {f : Sat F G d} {g : Sat F G e} {p : Cut T}
    (h : g.Agrees f) (le : d ≤ e + p) :
    g.Refines f p := by
  intro x y l
  have lp : x + d ≤ y + p := (add_le_add_right le _).trans
    (by rw [← add_assoc]; exact add_le_add_left l _)
  exact ⟨lp, (g.post ..).trans (h ..)⟩

section
variable [Preadditive C] [HasCokernels C]
variable {ps qs rs : List (Cut T)}

lemma π_head_app (F : T ⥤ C) (p : Cut T) (ps) (x) :
    (π F (p :: ps)).app x = (π F ps).app x ≫ (π _ [p]).app x := by
  have e (G : T ⥤ C) : π G [p] = singleπ G p := Category.id_comp _
  rw [π_cons,e]; rfl

@[reassoc]
lemma Snips.π_cons {p q : Cut T} {f : Sat (QSlot F ps) (QSlot G qs) d}
    (hf : f.Snips p q) (x y h) :
    (π F (p :: ps)).app x ≫ (f.snip p q).app x y h =
      (π F ps).app x ≫ f.app x y h ≫ (π _ [q]).app y := by
  rw [← hf.comm,← Category.assoc, π_head_app]

@[reassoc]
lemma π_prepend_descend (f : Sat (QSlot F ps) (QSlot G ps) d)
    (hF : Restr F ps qs) (hG : Restr G ps qs) (h : Restr F rs qs) (x y k) :
    (π F rs).app x ≫ ((f.descend hF hG).prepend (res _ _ _ h)).app x y k =
      (π F ps).app x ≫ f.app x y k ≫ (res _ _ _ hG).app y := by
  rw [prepend_app,π_res_app_assoc,← res_descend _ hF,π_res_app_assoc]

end

variable [HasZeroMorphisms C]

lemma Credit.eq_of_agrees {f : Sat F G d} {g : Sat F G e}
    (c : Credit G (e-d)) (h : g.Agrees f) :
    g = f.advance e :=
  let ⟨_,r,hp⟩ := c.exists_regular
  c.eq_of_refines (h.refines hp) r

lemma Credit.advance_prepend (h : Credit G (e-d)) (f : Sat F G d) (i : H ⟶ F) :
    (f.prepend i).advance e = (f.advance e).prepend i :=
  (h.eq_of_agrees ((h.agrees f).prepend i)).symm

end BSD.SharedCat.Sat

namespace BSD.P4.WX
open SharedCat

variable {C : Context} (W : WX C)

/-- Clear sheaf of one word family. -/
abbrev trunk := W.XG (.clear _)

/-- Clear slot of one word family. -/
abbrev limb w := QSlot (W.trunk w)

abbrev realize (ps : List (Cut W.T)) (d) {x y : W.α → Wrd W.I}
    (f : ∀ i, WOp (x i) (y i)) :
    Sat (W.limb x ps) (W.limb y ps) d :=
  W.station.eval ps d f

end BSD.P4.WX

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}
variable {X Y : W.α → Ribbon} {p q : W.Pose}
variable (hx : p.Lays X) (hy : q.Lays Y)
variable (le : ∀ i, (X i).star ≤ (Y i).star)

/-- Spoke-slot sheaf for a layout. -/
abbrev sys := hx.box.slot

/-- Ticket twist. -/
abbrev charge := W.pole q.root (hx.ticket hy)

/-- Intermediate Y spokes with X word. -/
abbrev mid := W.limb hx.box.w hy.box.ps

include le in
/-- Slot restriction at the X word. -/
abbrev first : hx.sys ⟶ hx.mid hy :=
  QSlot.res _ _ _ (hx.spokes_restr hy le hx.valid_word)

def sendWord {x y : W.α → Wrd W.I} (e : x = y) {A} {ps}
    (f : A ⟶ W.limb x ps) : A ⟶ W.limb y ps :=
  e ▸ f

/-- Restriction for equal words (if definitionally equal, this is just `first`). -/
def res (e : hx.box.w = hy.box.w) : hx.sys ⟶ hy.sys :=
  sendWord e (hx.first hy le)

/-- Unshifted restriction Sat arrow. -/
abbrev resSat (e : hx.box.w = hy.box.w) : Sat hx.sys hy.sys 0 :=
  Sat.ofNat (hx.res hy le e)

@[reassoc]
lemma π_res (e : hx.box.w = hy.box.w) :
    hx.box.π ≫ hx.res hy le e =
      eqToHom (congrArg W.trunk e) ≫ hy.box.π := by
  have gen {x y : W.α → Wrd W.I} (ee : x = y) {ps qs} (h) :
      QSlot.π (W.trunk x) ps ≫ sendWord ee (QSlot.res _ ps qs h) =
        eqToHom (congrArg W.trunk ee) ≫ QSlot.π _ qs := by
    cases ee
    rw [eqToHom_refl,Category.id_comp]
    exact QSlot.π_res ..
  exact gen e _

/-- Switching Sat payload on Y spokes. -/
def goSlot : Sat (hx.mid hy) hy.sys (hx.charge hy) :=
  W.station.eval hy.box.ps _ (p.go q X Y)

/-- Unshifted switching Sat arrow. -/
def goSat : Sat hx.sys hy.sys (hx.charge hy) :=
  (hx.goSlot hy).prepend (hx.first hy le)

/-- Payload on its single gate. -/
abbrev goGate :=
  W.realize ((hy.gate p).cuts W.dial) (hx.charge hy) (p.go q X Y)

section Gain

/-- Actual gain in twist. -/
abbrev gain (a b : W.Cap) := hy.top b - hx.top a

lemma gain_exact (a b) : hx.top a + hx.gain hy a b ≤ hy.top b :=
  le_of_eq (by unfold gain; abel)

lemma gain_less_marks (v : W.Plc) (a b) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    hx.gain hy (a - v.single t) (b - v.single u) + W.pin q.root v u =
      hx.gain hy a b + W.pin p.root v t := by
  simp only [gain,top,map_sub,coe_pin,sup_eq_left.mpr ht,sup_eq_left.mpr hu]
  abel

/-- Unshifted Sat of degree d can be advanced from poles a to b. -/
abbrev Paid (d : W.T) (a b : W.Cap) :=
  Sat.Credit hy.sys (hx.gain hy a b - d)

variable {hx hy} {a b : W.Cap}

lemma Paid.snips {v : W.Plc} {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) {d}
    (c : hx.Paid hy d a b) (c' : hx.Paid hy d (a - v.single t) (b - v.single u))
    (f : Sat hx.sys hy.sys d) :
    (f.advance (hx.gain hy a b)).Snips (W.pin p.root v t) (W.pin q.root v u) :=
  Sat.Credit.snips c c' f (hx.gain_less_marks hy v a b ht hu).le

end Gain

section Switch
variable [Nonempty W.α]

include hx le in
lemma gate_restr (w) :
    Restr (W.trunk w) ((hy.gate p).cuts W.dial) hy.box.ps :=
  killed_of_subset _ (hx.gate_cuts_sub _ hy (le Classical.ofNonempty))

variable (hs : ∀ i, (X i).Switch (Y i))
include hs

lemma go_has :
    W.station.Has hy.box.ps (hx.charge hy) (p.go q X Y) := by
  exact (hx.go_works hy hs).has.res (hy.spokes hx.valid_word) hy.solid
    (W.station.restr (hx.gate_cuts_sub _ hy (hs Classical.ofNonempty).star))

lemma descend_go :
    (hx.goGate hy).descend
      (hx.gate_restr hy (fun i => (hs i).star) _)
      (hx.gate_restr hy (fun i => (hs i).star) _) = hx.goSlot hy := by
  exact (hx.go_works hy hs).has.eval_descend (hy.spokes hx.valid_word) hy.solid
    (W.station.restr (hx.gate_cuts_sub _ hy (hs Classical.ofNonempty).star))

variable {a b : W.Cap} (pay : ∀ i, (X i).Pays (Y i) (a i) (b i))
include pay

lemma paid_go : hx.Paid hy (hx.charge hy) a b :=
  hx.credit_switch hy hy.valid_word hs pay

omit [Nonempty W.α] in
lemma paid_gate :
    Sat.Credit (W.limb hy.box.w ((hy.gate p).cuts W.dial))
      (hx.gain hy a b - hx.charge hy) :=
  hx.credit_gate hy hy.valid_word hs pay

lemma descend_advance_go :
    ((hx.goGate hy).advance (hx.gain hy a b)).descend
      (hx.gate_restr hy (fun i => (hs i).star) _)
      (hx.gate_restr hy (fun i => (hs i).star) _) =
        (hx.goSlot hy).advance (hx.gain hy a b) := by
  rw [Sat.Credit.descend_advance
    (hx.paid_gate hy hs pay)
    (hx.paid_go hy hs pay), hx.descend_go hy hs]

omit pay in
@[reassoc]
lemma π_goSat (x y k) :
    hx.box.π.app x ≫ (hx.goSat hy (fun i => (hs i).star)).app x y k =
      (π _ _).app x ≫ (hx.goGate hy).app x y k ≫
        (QSlot.res _ _ _ (hx.gate_restr hy (fun i => (hs i).star) _)).app y := by
  rw [goSat, ← hx.descend_go hy hs]
  exact Sat.π_prepend_descend ..

@[reassoc]
lemma π_advance_goSat (x y k) :
    hx.box.π.app x ≫ ((hx.goSat hy (fun i => (hs i).star)).advance (hx.gain hy a b)).app x y k =
      (π _ _).app x ≫ ((hx.goGate hy).advance (hx.gain hy a b)).app x y k ≫
        (QSlot.res _ _ _ (hx.gate_restr hy (fun i => (hs i).star) _)).app y := by
  rw [goSat,(hx.paid_go hy hs pay).advance_prepend,← hx.descend_advance_go hy hs pay]
  exact Sat.π_prepend_descend ..

end Switch

section Bare
variable [Nonempty W.α] {v : W.Plc}
variable {a b : W.Cap}

lemma paid_reset (h : ∀ i, (X i).Reset (Y i) (v i))
    (pay : ∀ i, ((X i).resetShift (Y i) (v i)).pay (a i) ≤ b i) :
    hx.Paid hy 0 a b := by
  rw [Paid,sub_zero]
  exact (hx.reset_bank hy (W.edgeRules hy.valid_word) h pay).credit_spokes hy.valid_word

include hx hy in
lemma restrict_root (h : ∀ i, (X i).Restrict (Y i)) : p.root = q.root :=
  (hx.root_eq_root _ hy.toFits).mp (h Classical.ofNonempty).root

lemma restrict_gain (h : ∀ i, (X i).Restrict (Y i)) (pay : a ≤ b) :
    0 ≤ hx.gain hy a b :=
  sub_nonneg.mpr <| add_le_add
    ((hx.twist_le_iff hy.toSample).mpr fun i => (h i).base)
    (by rw [hx.restrict_root hy h]; exact (W.pole_le ..).mpr pay)

lemma paid_restrict (h : ∀ i, (X i).Restrict (Y i)) (pay : a ≤ b) :
    hx.Paid hy 0 a b := by
  rw [Paid,sub_zero]
  exact .nonneg _ (hx.restrict_gain hy h pay)

lemma paid_zero (hs : ∀ i, (X i).Switch (Y i))
    (pay : ∀ i, (X i).Pays (Y i) (a i) (b i)) :
    hx.Paid hy 0 a b :=
  (hx.paid_go hy hs pay).mono (sub_le_sub_left (map_nonneg _ (hx.ticket_nonneg hy)) _)

end Bare

@[reassoc]
lemma π_resSat (e : hx.box.w = hy.box.w) (x y k) :
    hx.box.π.app x ≫ (hx.resSat hy le e).app x y k =
      (eqToHom (congrArg W.trunk e)).app x ≫
      (W.trunk hy.box.w).map (homOfLE (show x ≤ y from (add_zero x) ▸ k)) ≫
      hy.box.π.app y := by
  rw [resSat,Sat.ofNat_app,← Category.assoc,← NatTrans.comp_app,
    hx.π_res,NatTrans.comp_app,Category.assoc,NatTrans.naturality]

/-- In particular, when the gain is nonnegative, the marked map for bare
restriction is just the bare restriction on marked slots. -/
@[reassoc]
lemma π_snip_advance_resSat (e : hx.box.w = hy.box.w) {d}
    (c : Sat.Credit hy.sys (d - 0)) {r t}
    (h : ((hx.resSat hy le e).advance d).Snips r t)
    (x y k) (xy : x ≤ y) :
    (π _ (r :: hx.box.ps)).app x ≫
        (((hx.resSat hy le e).advance d).snip r t).app x y k =
      (eqToHom (congrArg W.trunk e)).app x ≫
      (W.trunk hy.box.w).map (homOfLE xy) ≫
      (π _ (t :: hy.box.ps)).app y := by
  rw [h.π_cons,c.advance_eq _ _ (by simpa using xy),← Category.assoc,hx.π_resSat,
    Category.assoc,Category.assoc,Sat.π_head_app _ _ hy.box.ps]

end BSD.P4.WX.Pose.Lays

namespace BSD.P4.WX

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

abbrev north : W.Plc := .const _ (.infinite ratInf)

lemma arch_cuts (a : W.I) (s : Cut W.Depth) :
    (Gate.arch a s).cuts W.dial = [W.pin a W.north s.val] := by
  rw [Gate.cuts_arch]
  congr 1
  apply Subtype.ext
  simp [s.property,pole_apply]
  rfl

variable {W} {p : W.Pose} {X : W.α → Ribbon}

namespace Pose

variable {x y : W.α → Wrd Unit}

/-- Unary coefficient WOp at root. -/
abbrev unary (p : W.Pose) {x y : W.α → Wrd Unit}
    (f : ∀ i, Matrix (y i).ι (x i).ι ℤ) (i : W.α) :=
  (WAtom.coeff ((x i).reaxis (fun _ => p.root)) ((y i).reaxis (fun _ => p.root)) (f i)).op

namespace Lays

variable (h : p.Lays X)

/-- An operation that has a global lift has a lift on the spoke slot. -/
lemma has_of_glob {x y : W.α → Wrd W.I} {f : ∀ i, WOp (x i) (y i)} {d}
    (hf : W.station.Has [] d f) :
    W.station.Has h.box.ps d f := by
  exact hf.qslot (h.spokes hf.src.valid) (h.spokes hf.tgt.valid)

lemma has_of_arch {x y : W.α → Wrd W.I} {f : ∀ i, WOp (x i) (y i)} {d} {s : Cut W.Depth}
    (hf : W.station.Works (.arch p.root s) d f) :
    W.station.Has (W.pin p.root W.north s.val :: h.box.ps) d f := by
  exact hf.has.res (h.spokes_mark hf.src ..) (h.spokes_mark hf.tgt ..)
    (W.station.restr (by rw [W.arch_cuts]; simp))

variable (hx : p.Lays (fun i => (X i).tag (x i)))
variable (hy : p.Lays (fun i => (X i).tag (y i)))

abbrev unarySat (f : ∀ i, Matrix (y i).ι (x i).ι ℤ) : Sat hx.sys hy.sys 0 :=
  W.realize hx.box.ps 0 (p.unary f)

lemma unary_has (light : W.b.Light) {f} (hf : Wrd.UnaryCtrl W.b.u x y f) :
    W.station.Has hx.box.ps 0 (p.unary f) :=
  hx.has_of_glob (hf.works light _).has

end Lays

variable (p)
variable (A : Primary) (c : W.α → ℝ) (s : Cut W.Depth)

abbrev flashOut (i : W.α) := WOp.prismOut A p.root (c i) (s.atIndex i)
abbrev flashRow (j) (i : W.α) := WOp.prismRow A p.root (c i) (s.atIndex i) j
abbrev flashIn (i : W.α) := WOp.prismIn A p.root (c i) (s.atIndex i)
abbrev flashCol (j) (i : W.α) := WOp.prismCol A p.root (c i) (s.atIndex i) j

namespace Lays
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {p A c}

abbrev ice (h : p.Lays X) := W.pin p.root W.north s.val :: h.box.ps

variable (hx : p.Lays (fun i => (X i).prim A (c i)))

include hx in
lemma primary_lin : Lin W.b.u c := by
  have h : WrdCtrl W.b.u (fun i => .ins (.plus A) () (c i)) := hx.geo.coeff
  exact h.radius.of_le (fun _ => by simp)

variable [Nonempty W.α]

lemma flashOut_has :
    W.station.Has (hx.ice s) 0 (p.flashOut A c s) :=
  hx.has_of_arch (W.works_prismOut hx.primary_light _ _ hx.primary_lin _)

lemma flashRow_has (j) :
    W.station.Has (hx.ice s) 0 (p.flashRow A c s j) :=
  hx.has_of_arch (W.works_prismRow hx.primary_light _ _ hx.primary_lin _ j)

variable (short : Poly W.b.u (fun i => s.val i / Real.exp (c i)))
include short

lemma flashIn_has :
    W.station.Has (hx.ice s) 0 (p.flashIn A c s) :=
  hx.has_of_arch (W.works_prismIn hx.primary_light _ _ hx.primary_lin _ short)

lemma flashCol_has (j) :
    W.station.Has (hx.ice s) 0 (p.flashCol A c s j) :=
  hx.has_of_arch (W.works_prismCol hx.primary_light _ _ hx.primary_lin _ short j)

end Lays
end Pose
end BSD.P4.WX

namespace BSD.P4.WX

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)
variable {x y : W.α → Wrd W.I}
variable {f : ∀ i, WOp (x i) (y i)} {d} {ps qs : List (Cut W.T)}

abbrev realizeX (d) (f : ∀ i, WOp (x i) (y i)) : Sat (W.trunk x) (W.trunk y) d :=
  W.realize [] d f

lemma descend_realize (hf : W.station.Has ps d f)
    (hx : W.station.Slot qs x) (hy : W.station.Slot qs y) (sub : ps ⊆ qs) :
    (W.realize ps d f).descend (killed_of_subset _ sub) (killed_of_subset _ sub) =
      W.realize qs d f := by
  exact hf.eval_descend hx hy (W.station.restr sub)

@[reassoc]
lemma res_realize (hf : W.station.Has ps d f)
    (hx : W.station.Slot qs x) (hy : W.station.Slot qs y) (sub : ps ⊆ qs) (a b k) :
    (res _ _ _ (killed_of_subset _ sub)).app a ≫ (W.realize qs d f).app a b k =
      (W.realize ps d f).app a b k ≫ (res _ _ _ (killed_of_subset _ sub)).app b := by
  rw [← W.descend_realize hf hx hy sub,Sat.res_descend]

lemma qslot_realizeX (hf : W.station.Has [] d f)
    (hx : W.station.Slot qs x) (hy : W.station.Slot qs y) :
    (W.realizeX d f).qslot qs = W.realize qs d f := by
  exact hf.evalX_qslot hx hy

@[reassoc]
lemma π_realize (hf : W.station.Has [] d f)
    (hx : W.station.Slot qs x) (hy : W.station.Slot qs y) (a b k) :
    (π _ qs).app a ≫ (W.realize qs d f).app a b k =
      (W.realizeX d f).app a b k ≫ (π _ qs).app b := by
  rw [← W.qslot_realizeX hf hx hy,Sat.π_qslot]

lemma snip_realize (hf : W.station.Has ps d f) (q)
    (hx : W.station.Slot (q :: ps) x) (hy : W.station.Slot (q :: ps) y) :
    (W.realize ps d f).snip q q = W.realize (q :: ps) d f := by
  have sub : ps ⊆ q :: ps := fun _ => List.mem_cons_of_mem _
  have e (w : W.α → Wrd W.I) (a) : (π (W.limb w ps) [q]).app a =
      (res _ _ _ (killed_of_subset (W.trunk w) sub)).app a := by
    rw [← cancel_epi ((π _ ps).app a)]
    exact (Sat.π_head_app (W.trunk w) q ps a).symm.trans (π_res_app ..).symm
  exact Sat.Snips.eq _ fun a b k =>
    (congrArg (· ≫ _) (e x a)).trans ((W.res_realize hf hx hy sub ..).trans
      (congrArg (_ ≫ ·) (e y b).symm))

end BSD.P4.WX

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat QSlot _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C}
variable {p : W.Pose} {X : W.α → Ribbon}
variable {x y : W.α → Wrd Unit}
variable (hx : p.Lays (fun i => (X i).tag (x i)))
variable (hy : p.Lays (fun i => (X i).tag (y i)))
variable (light : W.b.Light)
variable {f} (hf : Wrd.UnaryCtrl W.b.u x y f)
include light hf

@[reassoc]
lemma π_unarySat (a b k) :
    hx.box.π.app a ≫ (hx.unarySat hy f).app a b k =
      (W.realizeX 0 (p.unary f)).app a b k ≫ hy.box.π.app b :=
  W.π_realize (hf.works light _).has hx.solid hy.solid ..

lemma snip_unarySat (v t) :
    (hx.unarySat hy f).snip (W.pin p.root v t) (W.pin p.root v t) =
      W.realize (W.pin p.root v t :: hx.box.ps) 0 (p.unary f) :=
  W.snip_realize (hx.unary_has light hf) _
    (hx.spokes_mark hx.valid_word ..) (hy.spokes_mark hy.valid_word ..)

include hx hy in
lemma unary_has_mark (v t) :
    W.station.Has (W.pin p.root v t :: hx.box.ps) 0 (p.unary f) := by
  exact (hf.works light _).has.qslot
    (hx.spokes_mark hx.valid_word ..) (hy.spokes_mark hy.valid_word ..)

end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
