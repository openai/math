module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardPolar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Inscription
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Invoice.Bill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ample
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Services
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BoardFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Matrix certificates after invertible fees

A variant of `Inscribed` applicable to movement.
In particular, in the presence of one long target arch pin,
there is a stele suitable for testing identities between

* source arch-pin operations;
* movements along the edge;
* target arch-pin operations;
* global operations.

Movement is certified by the pure transfer matrix (as if
transport were available at target cutoff without fee). Indeed:
apply paid transport with its fee to arrive at a higher cutoff;
roll back for a further leg fee. Both fees are invertible
at the final slot, so can be absorbed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory

/-! ## Invertible fees -/

variable {C : Context} {W : WX C}
variable {N : W.α → ℝ} {ps : List (Cut W.T)} {x y z : W.α → Wrd W.I}

/-- An invertible fee, on every valid word. -/
def Waiver (W : WX C) (N : W.α → ℝ) (ps : List (Cut W.T)) (d : Cut W.T) : Prop :=
  ∀ ⦃w⦄, W.Valid w →
    ((Sat.id (W.stone N ps w)).relax d.prop).IsInvertible

namespace Waiver
variable {d e : Cut W.T}

lemma zero : W.Waiver N ps 0 := fun _ _ => Sat.IsInvertible.id _

lemma add (h : W.Waiver N ps d) (k : W.Waiver N ps e) :
    W.Waiver N ps (d+e) := by
  intro w hw
  have t := (h hw).comp (k hw)
  rw [Sat.relax_comp, Sat.id_comp, Sat.relax_relax] at t
  exact t

lemma of_rat (h : ∀ ⦃w⦄, W.Valid w →
    ((Sat.id (W.slat ps w)).relax d.prop).IsInvertible) :
    W.Waiver N ps d := fun _ hw =>
  (paid_inv N (h hw).invertedBy).isInvertible

lemma cancel (h : W.Waiver N ps d) (hy : W.Valid y)
    {f g : W.stone N ps x ⟶ W.stone N ps y}
    (e : (Sat.ofNat f).relax d.prop = (Sat.ofNat g).relax d.prop) :
    f = g := by
  apply NatTrans.ext
  funext a
  have := (h hy).app₀ a
  apply (cancel_mono (((Sat.id _).relax d.prop).app a _ le_rfl)).mp
  exact congrArg (fun u => u.app a _ le_rfl) e

end Waiver

namespace Stele

/-- Certificate allowing an invertible fee. -/
def Stamped (S : W.Stele N ps) (f : W.stone N ps x ⟶ W.stone N ps y) (M : W.Insignia x y) :=
  ∃ d, W.Waiver N ps d ∧ S.Inscription ((Sat.ofNat f).relax d.prop) M

variable {S : W.Stele N ps}
variable {f f' : W.stone N ps x ⟶ W.stone N ps y} {M M' : W.Insignia x y}

lemma Inscribed.stamp (h : S.Inscribed f M) :
    S.Stamped f M := ⟨0, .zero, h⟩

namespace Stamped

lemma id (hx : W.Valid x) :
    S.Stamped (𝟙 (W.stone N ps x)) 1 :=
  (Inscribed.id hx).stamp

lemma zero (hx : W.Valid x) (hy : W.Valid y) :
    S.Stamped (0 : W.stone N ps x ⟶ W.stone N ps y) 0 :=
  (Inscribed.zero hx hy).stamp

lemma src (h : S.Stamped f M) : W.Valid x :=
  h.choose_spec.2.src

lemma tgt (h : S.Stamped f M) : W.Valid y :=
  h.choose_spec.2.tgt

lemma replace (h : S.Stamped f M) (e : ∀ i p l, S.labels i l → M i p l = M' i p l) :
    S.Stamped f M' := by
  rcases h with ⟨d,w,t⟩
  exact ⟨d,w,t.replace e⟩

lemma joint (h : S.Stamped f M) (k : S.Stamped f' M') :
    ∃ d, W.Waiver N ps d ∧ S.Inscription ((Sat.ofNat f).relax d.prop) M ∧
      S.Inscription ((Sat.ofNat f').relax d.prop) M' := by
  rcases h with ⟨d,w,t⟩
  rcases k with ⟨e,u,v⟩
  exact ⟨d+e, w.add u, t.relax (le_add_of_nonneg_right e.prop),
    v.relax (le_add_of_nonneg_left d.prop)⟩

lemma eq (h : S.Stamped f M) (k : S.Stamped f' M')
    (e : ∀ i p l, S.labels i l → M i p l = M' i p l) : f = f' := by
  obtain ⟨_, w, a, b⟩ := h.joint k
  exact w.cancel a.tgt (a.eq b e)

lemma comp {g : W.stone N ps y ⟶ W.stone N ps z} {K}
    (h : S.Stamped f M) (k : S.Stamped g K) :
    S.Stamped (f ≫ g) (fun i p l => K i p l * M i p l) := by
  rcases h with ⟨d,w,t⟩
  rcases k with ⟨e,u,v⟩
  refine ⟨d+e, w.add u, ?_⟩
  have i := t.comp v
  rw [Sat.relax_comp] at i
  rw [Sat.ofNat_comp, Sat.relax_relax]
  exact i

abbrev bill (d : Cut W.T) :
    (W.stone N ps x ⟶ W.stone N ps y) →+ W.Tablet N ps x y d.val :=
  AddMonoidHom.mk' (fun u => (Inscribed.ofNatAddHom _ _ u).relax d.prop)
    (fun _ _ => by rw [map_add]; rfl)

lemma add (h : S.Stamped f M) (k : S.Stamped f' M') :
    S.Stamped (f+f') (M+M') := by
  obtain ⟨d,w,a,b⟩ := h.joint k
  refine ⟨d,w,?_⟩
  change S.Inscription (bill d (f+f')) _
  rw [map_add]
  exact a.add b

lemma zsmul (h : S.Stamped f M) (n : ℤ) :
    S.Stamped (n • f) (n • M) := by
  obtain ⟨d,w,a⟩ := h
  refine ⟨d,w,?_⟩
  change S.Inscription (bill d (n • f)) _
  rw [map_zsmul]
  exact a.zsmul n

lemma sum {ι : Type*} [Fintype ι] (hx : W.Valid x) (hy : W.Valid y)
    {u : ι → (W.stone N ps x ⟶ W.stone N ps y)} {m : ι → W.Insignia x y}
    (h : ∀ i, S.Stamped (u i) (m i)) :
    S.Stamped (∑ i, u i) (∑ i, m i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero hx hy
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

end Stamped

private lemma voucher {d e : Cut W.T}
    {t : W.Tablet N ps y z d.val} {a : W.Tablet N ps x z d.val}
    {b : W.Tablet N ps z y e.val}
    (h : t.prepend f = a)
    (k : t.comp b = (Sat.id _).relax (d+e).prop) :
    (Sat.ofNat f).relax (d+e).prop = a.comp b := by
  rw [← h]
  refine Sat.ext fun i j l => ?_
  have r := congrArg (fun u => u.app i j l) k
  let p : i + d.val + e.val ≤ j := (add_assoc ..).le.trans l
  rw [Sat.comp_app _ _ le_rfl p] at r
  rw [Sat.comp_app _ _ le_rfl p, Sat.prepend_app, Category.assoc, r]
  rfl

/-- To get stamped, it suffices to have paid inscription and
a paid rollback through the same stele. -/
lemma paid_stamp {d e : Cut W.T}
    {t : W.Tablet N ps y z d.val} {a : W.Tablet N ps x z d.val}
    {b : W.Tablet N ps z y e.val} {T A B}
    (wd : W.Waiver N ps d) (we : W.Waiver N ps e)
    (ht : S.Inscription t T) (ha : S.Inscription a A)
    (hb : S.Inscription b B)
    (h : t.prepend f = a)
    (k : ∀ i p l, B i p l * T i p l = 1) :
    S.Stamped f (fun i p l => B i p l * A i p l) := by
  refine ⟨d+e, wd.add we, ?_⟩
  rw [voucher h ((ht.comp hb).eq ((Inscription.id ht.src).relax _) (fun i p l _ => k i p l))]
  exact ha.comp hb

end Stele

lemma paid_prepend {X Y Z : W.RatSh} {d : W.T} (t : Sat Y Z d) (f : X ⟶ Y) :
    (paidSat N t).prepend ((W.shPrec N).map f) = paidSat N (t.prepend f) := by
  refine Sat.ext fun i j l => ?_
  exact ((W.precinct N).map_comp (f.app i) (t.app i j l)).symm

namespace Invoice

variable {V : Primary} {s t : W.I} {c d : ℝ}
  (j : W.Invoice ps V s t c d) (r : W.Rear)

/-- Matrix of movement on coherent labels. -/
abbrev emblem (V : Primary) (r : W.Rear) (s t : W.I) (c d : ℝ) :
    W.Insignia (r.voice V s c) (r.voice V t d) :=
  fun i p l => WW.rightMat (Wrd.ins _ s c) (Wrd.ins _ t d) (r.bg i)
    (V.obj.act p (l t / l s))

private lemma working : W.station.Works j.gate j.fee (j.op r) :=
  r.works (Station.Transport.tranSign (.plus V) t s (fun _ => j.top) (fun _ => c)
    j.seam true (Ctrl.const _ j.P) j.wf (fun _ => j.forward) (fun _ => j.pays)
    (W.voice_ok V t j.top j.toTag.light) (W.voice_ok V s c j.fromTag.light))

variable {S : W.Stele N ps}

lemma transfer_cert (a : S.Access j.gate) :
    S.Inscription (paidSat N (j.transfer r j.bound)) (rune (j.op r)) :=
  a.certify_rat (j.working r) _ _

lemma total_cert (a : S.Access j.gate) :
    S.Inscription (paidSat N (j.total r j.bound)) (rune (j.raise r)) := by
  have h : W.station.Works j.gate 0 (j.raise r) :=
    (r.ascend_works t V j.toTag.light j.le_top).of_glob j.wf
  rw [total, finish, Sat.descend_relax, paid_relax]
  exact (a.certify_rat h _ _).relax j.nonneg

private lemma backTrue (i p l) :
    rune (r.roll t V d j.top) i p l * rune (j.raise r) i p l = 1 := by
  unfold rune Rear.roll raise
  rw [WOp.mat_onRight, WOp.mat_onRight, WOp.mat_rollFee, WOp.mat_cutoff]
  cases r.bg i <;> simp

private lemma finishMatrix (i p l) :
    rune (r.roll t V d j.top) i p l * rune (j.op r) i p l =
      emblem V r s t c d i p l := by
  unfold rune Rear.roll op emblem
  rw [WOp.mat_onRight, WOp.mat_onRight, WOp.mat_rollFee, WOp.mat_tranSign]
  cases r.bg i <;> simp

/-- On a suitable stele, certify movement. -/
theorem stamp (a : S.Access j.gate) :
    S.Stamped ((W.shPrec N).map (j.move r)) (emblem V r s t c d) := by
  have roll := (r.roll_works t V j.toTag.light j.le_top).of_glob j.wf
  have fee : W.Waiver N ps ⟨_, j.nonneg⟩ :=
    Waiver.of_rat (fun _ => j.invertible_fee)
  have back : W.Waiver N ps (V.height • W.bandCut j.toTag.light t j.le_top) :=
    Waiver.of_rat (fun _ hw => j.toTag.fee_next hw j.le_top _)
  refine (Stele.paid_stamp fee back (j.total_cert r a) (j.transfer_cert r a)
    (a.certify_rat roll (j.bound roll.src) (j.bound roll.tgt)) ?_ (j.backTrue r)).replace
      (fun i p l _ => j.finishMatrix r i p l)
  rw [paid_prepend, j.paid]

/-! ## Building a stele -/

open LegTwist

variable (g : W.Gnomon N ps t)

private abbrev post := j.cuts ++ g.gate.cuts W.dial

private lemma post_chisel : W.Chisel N (j.post g) ps := by
  intro x hx p hp
  rcases List.mem_append.mp hp with h|h
  · exact chisel N j.bound hx p h
  · exact g.chisel hx p h

private lemma post_slot (h : W.Valid x) :
    W.station.Slot (j.post g) x := by
  -- Two-node forest as in Fax.Route.
  refine (W.loose_ord _).slot h ?_
  change W.Forest false [edgeCut t s j.seam, W.sunCut t g.t]
  rw [← edgeCut_rev]
  have cap : W.edgeRule (revCut j.seam) :=
    Ctrl.Capped.of_edge j.wf.rev.2
  exact ⟨[s,t], fun v => if v = t then 0 else 1,
    .cons (.edge t (by simp [j.distinct]) (.seam _ cap))
      (by simp [j.distinct]) (.cons (.mark (.pin _)) (by simp) .nil)⟩

private lemma far : ∃ u : W.SunSpan,
    W.station.Restr ((Gate.arch s u).cuts W.dial) (j.post g) := by
  obtain ⟨u,h⟩ := RefinesPole.exists_costPin_ctrl Pole j.seam (.of_edge j.wf.2)
    (fun _ => .infinite ratInf) (.const ..) g.t
  refine ⟨u,fun a => ?_⟩
  change a.sense.Restr (a.cuts W.dial [W.sunCut s u])
    (a.cuts W.dial [edgeCut t s j.seam, W.sunCut t g.t])
  simp only [Sonde.cuts, List.map_cons, List.map_nil, sunCut,
    W.tw_edgeCut, W.tw_pinCut]
  exact a.sense.restr_cons.mpr ⟨a.sense.killed_pin_guard j.distinct.symm
    (a.sense.killed List.mem_cons_self)
    (a.sense.killed (List.mem_cons_of_mem _ List.mem_cons_self)) (h a.i),
    a.sense.restr_nil _⟩

/-- Stele covering the edge and long pins at both ends. -/
lemma exists_stele :
    ∃ S : W.Stele N ps, S.Access j.gate ∧ S.Access g.gate ∧
      ∃ u, S.Access (.arch s u) := by
  have spine : W.station.Restr j.cuts (j.post g) :=
    W.station.restr (List.subset_append_left _ _)
  have near : W.station.Restr (g.gate.cuts W.dial) (j.post g) :=
    W.station.restr (List.subset_append_right _ _)
  obtain ⟨u, far⟩ := j.far g
  have l : s ∈ ({s,t} : Set W.I) := .inl rfl
  have r : t ∈ ({s,t} : Set W.I) := .inr rfl
  let S : W.Stele N ps := {
    cuts := j.post g
    chisel := j.post_chisel g
    slot := fun _ => j.post_slot g
    keys := fun _ => WKey.InArchEdge {s,t} t s j.E
    labels := fun _ => (WKey.edge t s j.E).Labels
    globalKey := fun _ => Or.inl (Or.inl rfl)
    rev := WKey.InArchEdge.rev
    accurate := fun a => a.sense.accurate_arch_edge
      (by
        intro x hx
        change x = s ∨ x = t at hx
        rcases hx with rfl|rfl
        · exact listen_of_restrict far a
        · exact listen_of_restrict near a)
      (listen_of_restrict spine a) r l (j.wf.key a.i) }
  exact ⟨S,
    ⟨spine, fun _ => Or.inr (Or.inl rfl)⟩,
    ⟨near, fun _ => Or.inl (Or.inr ⟨_, r, _, rfl⟩)⟩,
    u, far, fun _ => Or.inl (Or.inr ⟨_, l, _, rfl⟩)⟩

end BSD.P4.WX.Invoice

/-!
# Movement of the Betti comparison

At a fixed hard precision, on a pair of legs.
Transport formula for the Betti rows. The sign ambiguity consists
of a common transformation on the scalar object, itself identified
by transport of the Gaussian sign letter.

By matrix certificates. We don't need an auxiliary edge with a
definite color: on each tuple of labels we may have either color, and
the sign transport covers both at once.
-/

namespace BSD.P4

open P2 Common SharedCat _root_.CategoryTheory CategoryTheory

/-! ## Label computations -/

namespace Primary

variable (V : Primary) (p : Nat.Primes) (g h : GQ)

/-- Matrix of Betti rows at an arch label. -/
abbrev aria := V.obj.act p (ArchSector.ofRep g).gal

lemma aria_turn :
    V.aria p g * V.obj.act p (g/h) =
      (if gaussChar (g/h) = 1 then 1 else V.obj.conj.castInt _) * V.aria p h := by
  rw [aria, ← map_mul, ArchSector.ofRep_div, map_mul, ArchSector.reflect]
  split
  · rw [map_one]
  · rw [Coeff.act_conj]

lemma sign_aria : sign.aria p g = 1 :=
  Coeff.kTrivial_sign p _ (ArchSector.ofRep g).property

abbrev noteRow (i : V.obj.ι) := Matrix.replicateRow Unit ((V.aria p g) i)

lemma note_turn (i : V.obj.ι) :
    let a := V.noteRow p g i * V.obj.act p (g/h)
    let b := V.noteRow p h i
    let c := ∑ k, V.obj.conj i k • V.noteRow p h k
    a + a = b + c + sign.obj.act p (g/h) * (b - c) := by
  intro a b c
  have e : a = if gaussChar (g/h) = 1 then b else c := by
    split
    · ext ⟨⟩ j
      change (V.aria p g * V.obj.act p (g/h)) i j = _
      rw [aria_turn, ite_eq_left ‹_›, Matrix.one_mul]
      rfl
    · ext ⟨⟩ j
      change (V.aria p g * V.obj.act p (g/h)) i j = _
      rw [aria_turn, ite_eq_right ‹_›, Matrix.mul_apply]
      simp [c, Matrix.sum_apply, Matrix.castInt, noteRow, zsmul_eq_mul]
  have se : sign.obj.act p (g/h) = if gaussChar (g/h) = 1 then 1 else -1 := by
    rw [sign_obj, Coeff.sign_act]
    rcases Int.units_eq_one_or (gaussChar (g/h)) with s|s <;> simp [s]
  rw [e, se]
  split
  · rw [Matrix.one_mul]; abel
  · rw [Matrix.neg_mul, Matrix.one_mul]; abel

open scoped Kronecker

/-- Betti row on the right, with spectator on the left. -/
abbrev pluck (Y : Primary) (j : Y.obj.ι) :
    Matrix V.obj.ι (V.obj.ι × Y.obj.ι) ℤ_[p] :=
  Matrix.of fun i k => if i = k.1 then Y.aria p g j k.2 else 0

lemma multiply_pluck (Y : Primary) (j : Y.obj.ι) (v : V.obj.ι → ℤ_[p]) (i k) :
    (Matrix.replicateRow Unit v * V.pluck p g Y j) () (i,k) = v i * Y.aria p g j k := by
  simp [Matrix.mul_apply, pluck]

lemma note_polar (Y Z : Primary) (f : V.obj.tensor Y.obj ⟶ Z.obj) (i : Z.obj.ι)
    (T : Matrix V.obj.ι V.obj.ι ℤ_[p]) :
    Z.noteRow p g i * (f.matrix.castInt ℤ_[p] *
      (T ⊗ₖ (1 : Matrix Y.obj.ι Y.obj.ι ℤ_[p]))) =
      ∑ k : V.obj.ι × Y.obj.ι, f.matrix i k •
        (V.noteRow p g k.1 * T * V.pluck p g Y k.2) := by
  have e :
      Z.aria p g * (f.matrix.castInt ℤ_[p] * (T ⊗ₖ (1 : Matrix Y.obj.ι Y.obj.ι ℤ_[p]))) =
        f.matrix.castInt ℤ_[p] * ((V.aria p g * T) ⊗ₖ Y.aria p g) := by
    rw [← Matrix.mul_assoc, aria, f.isEquivariant p _, Coeff.tensor_act,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext ⟨⟩ ⟨a,b⟩
  refine (congrArg (fun M => M i (a,b)) e).trans ?_
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.castInt, Matrix.map_apply, Matrix.smul_apply, zsmul_eq_mul]
  exact congrArg ((f.matrix i k : ℤ_[p]) * ·) (V.multiply_pluck p g Y k.2
    ((V.aria p g * T) k.1) a b).symm

end Primary

lemma Coeff.bend : Coeff.unit.IsKEquivariant Coeff.sign 1 := by
  intro p g hg
  rw [Coeff.kTrivial_sign p g hg]
  simp

namespace WX

variable {C : Context}

section
variable (W : WX C) (N : W.α → ℝ) (ps : List (Cut W.T))

abbrev choir (V : Primary) (s : W.I) (c : ℝ) (i : V.obj.ι) :
    W.stone N ps (W.voice V s c) ⟶ W.stone N ps 1 :=
  W.bar N ps s V (fun _ => c) i

abbrev bowOp (s : W.I) (c : ℝ) (i : W.α) : WOp 1 (W.voice .sign s c i) :=
  (WAtom.coeff _ _ 1).op

abbrev bow (s : W.I) (c : ℝ) :
    W.stone N ps 1 ⟶ W.stone N ps (W.voice .sign s c) :=
  W.mural N ps (W.bowOp s c)

private lemma works_bow (h : W.b.Light) (s c) :
    W.station.Works .glob 0 (W.bowOp s c) :=
  Station.Basic.geo (1 : Wrd Unit) (WW.atom (.plus .sign) ()) s
    (Bound.Lin.const ..) Coeff.bend.geo W.one_ok (W.voice_ok .sign s c h)

end

variable {W : WX C} {N : W.α → ℝ} {ps : List (Cut W.T)}
variable {s : W.I}

namespace Stele

variable (S : W.Stele N ps) (h : W.b.Light)
include h

lemma stamp_bow (s : W.I) (c : ℝ) :
    S.Stamped (W.bow N ps s c) (fun _ _ _ => 1) := by
  refine (S.inscribed_mural (W.works_bow h s c)).stamp.replace (fun i p g _ => ?_)
  simp [rune, bowOp]

variable {u} (a : S.Access (.arch s u))
include a

lemma stamp_choir (V : Primary) (c : ℝ) (i) :
    S.Stamped (W.choir N ps V s c i) (fun _ p g => V.noteRow p (g s) i) :=
  ((W.good_bar h s V (.const _ c) i).certify a).stamp

lemma stamp_choir_sign (c : ℝ) :
    S.Stamped (W.choir N ps .sign s c ()) (fun _ _ _ => 1) := by
  refine (S.stamp_choir h a .sign c ()).replace (fun i p g _ => ?_)
  rw [Primary.noteRow, Primary.sign_aria]
  ext ⟨⟩ ⟨⟩
  rfl

lemma choir_bow (c : ℝ) :
    W.choir N ps .sign s c () ≫ W.bow N ps s c = 𝟙 _ :=
  ((S.stamp_choir_sign h a c).comp (S.stamp_bow h s c)).eq
    (.id (W.voice_ok .sign s c h)) (fun _ _ _ _ => Matrix.mul_one _)

end Stele

namespace Invoice

variable {V : Primary} {t : W.I} {c d : ℝ}
variable (j : W.Invoice ps V s t c d)

/-- Invoice for the other letter across the same edge. -/
lemma also (Y : Primary) : ∃ k : W.Invoice ps Y s t c d, k.E = j.E := by
  obtain ⟨P,h⟩ := exists_pays Y j.compact true
  exact ⟨{ j with P, pays := h }, rfl⟩

variable {S : W.Stele N ps}

variable (N) in
abbrev leap : W.stone N ps (W.voice V s c) ⟶ W.stone N ps (W.voice V t d) :=
  (W.shPrec N).map (j.move .solo)

lemma stamp_leap (a : S.Access j.gate) :
    S.Stamped (j.leap N) (fun _ p g => V.obj.act p (g t / g s)) :=
  j.stamp .solo a

variable (k : W.Invoice ps .sign s t c d)

variable (N) in
/-- Sign transport. -/
abbrev bell : W.stone N ps 1 ⟶ W.stone N ps 1 :=
  W.bow N ps s c ≫ k.leap N ≫ W.choir N ps .sign t d ()

lemma stamp_bell (a : S.Access k.gate) {u} (b : S.Access (.arch t u)) :
    S.Stamped (k.bell N) (fun _ p g => Primary.sign.obj.act p (g t / g s)) := by
  have h := k.toTag.light
  refine ((S.stamp_bow h s c).comp
    ((k.stamp_leap a).comp (S.stamp_choir_sign h b d))).replace ?_
  intro i p g _
  erw [Matrix.mul_one, Matrix.one_mul]

/-- Characterize the bell via the sign row. -/
lemma choir_bell (g : W.Gnomon N ps t) :
    W.choir N ps .sign s c () ≫ k.bell N =
      k.leap N ≫ W.choir N ps .sign t d () := by
  obtain ⟨S, -, -, u, a⟩ := k.exists_stele g
  rw [bell, ← Category.assoc, S.choir_bow k.toTag.light a, Category.id_comp]

/-- Movement formula for Betti rows. -/
lemma leap_choir (g : W.Gnomon N ps t) (e : k.E = j.E) (i : V.obj.ι) :
    let a := j.leap N ≫ W.choir N ps V t d i
    let b := W.choir N ps V s c i
    let r := ∑ m, V.obj.conj i m • W.choir N ps V s c m
    a + a = b + r + ((b - r) ≫ k.bell N) := by
  obtain ⟨S,p,q,u,v⟩ := j.exists_stele g
  have h := j.toTag.light
  have A := (j.stamp_leap p).comp (S.stamp_choir h q V d i)
  have B := S.stamp_choir h v V c i
  have M := Stele.Stamped.sum (W.voice_ok V s c h) W.one_ok
    fun m => (S.stamp_choir h v V c m).zsmul (V.obj.conj i m)
  have p' : S.Access k.gate := by
    rw [show k.gate = j.gate from congrArg
      (fun E => Gate.edge t s ⟨Ctrl.const _ E.val,fun _ => E.prop⟩) e]
    exact p
  have D := (B.add (M.zsmul (-1))).comp (k.stamp_bell p' q)
  rw [neg_one_zsmul, ← sub_eq_add_neg] at D
  refine (A.add A).eq ((B.add M).add D) ?_
  intro a p l _
  simp only [Pi.add_apply, Pi.smul_apply, neg_one_zsmul, Pi.neg_apply, Finset.sum_apply]
  rw [← sub_eq_add_neg]
  exact V.note_turn p (l t) (l s) i

/-! ## Polarized movement

We use the Betti row also on the right leg, with the left leg as
spectator. Here we take such rows as input; the hypothesis is that
they get matrix certificates (given access to a right arch pin).
-/

variable (Y Z : Primary) (f : V.obj.tensor Y.obj ⟶ Z.obj)

abbrev part : W.Rear :=
  .withBg _ (W.voice_ok Y t d j.toTag.light)

variable (N) in
abbrev wLeap : W.stone N ps (W.voice V s c * W.voice Y t d) ⟶ W.stone N ps (W.voice Z t d) :=
  (W.shPrec N).map (j.move (j.part Y)) ≫ W.mural N ps (fun _ => WOp.polar V Y Z t d f)

open scoped Kronecker in
lemma stamp_wLeap (a : S.Access j.gate) :
    S.Stamped (j.wLeap N Y Z f) (fun _ p g => f.matrix.castInt ℤ_[p] *
      (V.obj.act p (g t / g s) ⊗ₖ (1 : Matrix Y.obj.ι Y.obj.ι ℤ_[p]))) := by
  have work := W.works_polar V Y Z t _ f j.toTag.light (.const _ d)
  refine ((j.stamp (j.part Y) a).comp (S.inscribed_mural work).stamp).replace ?_
  intro i p g _
  rfl

lemma wLeap_choir (g : W.Gnomon N ps t)
    (P : Y.obj.ι → (W.stone N ps (W.voice V s c * W.voice Y t d) ⟶ W.stone N ps (W.voice V s c)))
    (pluck : ∀ S : W.Stele N ps, S.Access g.gate →
      ∀ n, S.Stamped (P n) (fun _ p l => V.pluck p (l t) Y n))
    (i : Z.obj.ι) :
    j.wLeap N Y Z f ≫ W.choir N ps Z t d i =
      ∑ k : V.obj.ι × Y.obj.ι, f.matrix i k •
        (P k.2 ≫ j.leap N ≫ W.choir N ps V t d k.1) := by
  obtain ⟨S,a,b,-⟩ := j.exists_stele g
  have h := j.toTag.light
  have A := (j.stamp_wLeap Y Z f a).comp (S.stamp_choir h b Z d i)
  refine A.eq (.sum A.src W.one_ok (fun k : V.obj.ι × Y.obj.ι =>
    ((pluck S b k.2).comp ((j.stamp_leap a).comp
      (S.stamp_choir h b V d k.1))).zsmul (f.matrix i k))) ?_
  intro r p l _
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact V.note_polar p (l t) Y Z f i _

end BSD.P4.WX.Invoice

end OAI.NumberTheory.BirchSwinnertonDyer
