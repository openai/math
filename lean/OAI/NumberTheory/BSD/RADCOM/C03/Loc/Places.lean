module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Window
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Comp
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.PanelDefs

/-!
# Transport of places along morphisms

`F.Places v w` means preservation of the lines, `F.SpecPlaces v w`
adds `Extended` for both and preservation of specialization.

For `p : F.Places v w`, lemmas such as `p.shift`, `p.red`,
`p.reduce` can be used to push `F` through the corresponding operation
at the place. Also `p.coprime`, `p.bound`, `p.spec_reg`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Map
open Sheet Arr Ob

variable {W V Z : Coh} [W.Strict] [V.Strict] [Z.Strict]
variable {v : W.Place} {w : V.Place} {z : Z.Place}
variable {F : W.Map V} {G : V.Map Z} {A B : W.C.Ob} {X : W.G.Cut}

@[wt] theorem line (F : W.Map V) (a : W.Line A) : V.Line (F.c.ob A) :=
  ⟨F.bundle a.bundle, by rw [F.eta_ob, a.eta, F.g.ob_one]⟩

/-- Basic place on the target with transported lines. -/
@[expose] noncomputable def pushPlace (F : W.Map V) (v : W.Place) : V.Place :=
  .basic v.weight (fun t => F.c.ob (v.line t)) v.pos
    (by rw [v.zero, F.c.ob_one])
    (by intros; rw [v.add, F.c.ob_mulT])
    (fun t => F.line (v.isLine t))
    (fun p => F.below (v.mono p))
    (fun t => (F.d (v.line t)).trans (v.d_line t))

theorem places_pushPlace (F : W.Map V) (v) : F.Places v (F.pushPlace v) :=
  ⟨fun _ => rfl⟩

theorem places_id (v : W.Place) : (id W).Places v v := ⟨fun _ => rfl⟩

namespace Places

theorem comp (q : G.Places w z) (p : F.Places v w) :
    (G.comp F).Places v z where
  line t := by rw [comp_c_ob, p.line, q.line]

variable (p : F.Places v w)
include p

theorem weight : w.weight = v.weight := by
  have e := F.d (v.line 1)
  rwa [p.line, w.d_line, v.d_line, mul_one, mul_one] at e

theorem shift (t A) : F.c.ob (v.shift t A) = w.shift t (F.c.ob A) := by
  rw [Place.shift, F.c.ob_mulT, p.line, Place.shift]

theorem shiftArr (t f) : F.c.arr (v.shiftArr t f) = w.shiftArr t (F.c.arr f) := by
  rw [Place.shiftArr, F.c.arr_mulT, F.c.arr_idT, p.line, Place.shiftArr]

theorem shiftCut (t U) : F.c.cut (v.shiftCut t U) = w.shiftCut t (F.c.cut U) := by
  rw [Place.shiftCut, F.c.cut_mul, F.c.cut_fullT, p.line, Place.shiftCut]

theorem step (s t A) : F.c.arr (v.step s t A) = w.step s t (F.c.ob A) := by
  rcases le_or_gt s t with e|e
  · unfold Place.step
    rw [F.c.arr_mulT, F.arr_incl (v.mono e), p.line, p.line, F.c.arr_idT]
  · rw [v.step_eq_zero_of_lt e, w.step_eq_zero_of_lt e,
        F.c.arr_zeroT, p.shift, p.shift]

theorem incoming (h A) : F.c.arr (v.incoming h A) = w.incoming h (F.c.ob A) := by
  rw [v.incoming_eq, p.step, w.incoming_eq]

theorem outgoing (h A) : F.c.arr (v.outgoing h A) = w.outgoing h (F.c.ob A) := by
  rw [v.outgoing_eq, p.step, w.outgoing_eq]

theorem power (h A) : F.c.cut (v.power h A) = w.power h (F.c.ob A) := by
  unfold Place.power
  rw [F.c.cut_imT, p.incoming]

theorem red (h A) : F.c.ob (v.red h A) = w.red h (F.c.ob A) := by
  rwₒ [v.red_eq_quot, F.c.ob_quotT, p.power, w.red_eq_quot]

theorem reduce (h A) : F.c.arr (v.reduce h A) = w.reduce h (F.c.ob A) := by
  rwₒ [v.reduce_eq_proj, F.c.arr_projT, p.power, w.reduce_eq_proj]

theorem tape (h) : F.c.ob (v.tape h) = w.tape h := by
  rw [← v.red_one, p.red, F.c.ob_one, w.red_one]

theorem tapeProj (h) : F.c.arr (v.tapeProj h) = w.tapeProj h := by
  rw [← v.reduce_one, p.reduce, F.c.ob_one, w.reduce_one]

theorem redArr (h f) : F.c.arr (v.redArr h f) = w.redArr h (F.c.arr f) := by
  unfold Place.redArr
  rw [F.c.arr_mulT, F.c.arr_idT, p.tape]

theorem down (h k A) : F.c.arr (v.down h k A) = w.down h k (F.c.ob A) := by
  unfold Place.down
  rw [p.reduce, p.red]

theorem up (h k A) : F.c.arr (v.up h k A) = w.up h k (F.c.ob A) := by
  apply (F.c.epi_arrT (v.epi_shiftArr_of_epi (h-k) (v.epi_reduce h A))).cancel (by wt)
  · rw [p.shiftArr, p.reduce]
    wt
  · have e : -(k-h) = h-k := neg_sub ..
    rwₒ [← F.c.arr_compT, v.up_reduce, F.c.arr_compT,
         p.reduce, p.incoming, p.shiftArr, p.reduce, w.up_reduce]

theorem killed_iff {h} : w.Killed h (F.c.ob A) ↔ v.Killed h A := by
  have e : w.power h (F.c.ob A) = ⊥ ↔ v.power h A = ⊥ := by
    rw [← F.c.cut_injT (v.power_le h A) bot_le, F.c.cut_bot, p.power]
  exact ⟨fun a => ⟨a.nonneg, e.mp a.power⟩, fun a => ⟨a.nonneg, e.mpr a.power⟩⟩

theorem killed {h} (a : v.Killed h A) : w.Killed h (F.c.ob A) :=
  p.killed_iff.mpr a

theorem local_iff : w.Local (F.c.ob A) ↔ v.Local A :=
  exists_congr fun _ => p.killed_iff

theorem coprime_iff {v' w'} (p' : F.Places v' w') :
    w.Coprime w' ↔ v.Coprime v' := by
  apply forall_congr' fun h => forall_congr' fun k => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [← F.c.cut_injT (sup_le (v.power_le h _) (v'.power_le k 1)) le_rfl,
      F.c.cut_sup, p.power, p'.power, F.c.cut_fullT, F.c.ob_one]

theorem coprime {v' w'} (p' : F.Places v' w') (h : v.Coprime v') :
    w.Coprime w' :=
  (p.coprime_iff p').mpr h

theorem spec_reg {h} (e : 0 ≤ h) (x : W.Reg A X) :
    F.c.cut (v.spec h A X) = w.spec h (F.c.ob A) (F.g.cut X) := by
  rw [v.spec_reg e x, w.spec_reg e (F.reg x),
    ← Place.tape, ← Place.tape, F.c.cut_mul, F.c.cut_fullT, p.tape, F.cut_sat x]

theorem win (l u A) :
    F.c.ob (v.win l u A) = w.win l u (F.c.ob A) := by
  unfold Place.win
  rw [p.shift, p.red]

theorem winArr (l u A) :
    F.c.arr (v.winArr l u A) = w.winArr l u (F.c.arr A) := by
  unfold Place.winArr
  rw [p.shiftArr, p.redArr]

theorem winProj (l u A) :
    F.c.arr (v.winProj l u A) = w.winProj l u (F.c.ob A) := by
  unfold Place.winProj
  rw [p.shiftArr, p.reduce]

theorem winDown (l m u A) :
    F.c.arr (v.winDown l m u A) = w.winDown l m u (F.c.ob A) := by
  unfold Place.winDown
  rw [p.shiftArr, p.down]

theorem winUp (l m u A) :
    F.c.arr (v.winUp l m u A) = w.winUp l m u (F.c.ob A) := by
  unfold Place.winUp
  rw [p.shiftArr, p.up]

theorem winSpec_reg {l u} (e : l ≤ u) (x : W.Reg A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec_reg (sub_nonneg.mpr e) x]

theorem bound {l u} (b : v.Bound l u A B) :
    w.Bound l u (F.c.ob A) (F.c.ob B) where
  le := b.le
  bundle := F.bundle b.bundle
  lo := p.shift l A ▸ F.below b.lo
  hi := p.shift u A ▸ F.below b.hi

theorem lat (b : v.Lat A B) :
    w.Lat (F.c.ob A) (F.c.ob B) := by
  obtain ⟨l,u,b⟩ := b
  exact ⟨l,u,p.bound b⟩

theorem modif {h U} (e : U ≤ (v.red h A).full) :
    F.c.ob (v.modif h A U) = w.modif h (F.c.ob A) (F.c.cut U) := by
  unfold Place.modif
  rwₒ [F.c.ob_subT, F.c.cut_comapT, p.reduce]

theorem modifCut (h) (b : W.Below B A) :
    F.c.cut (v.modifCut h A B) = w.modifCut h (F.c.ob A) (F.c.ob B) := by
  unfold Place.modifCut
  rwₒ [F.c.cut_mapT, p.reduce, F.c.cut_imT, F.arr_incl b]

theorem latticeOf {l u U} (e : U ≤ (v.win l u A).full) :
    F.c.ob (v.latticeOf l u A U) = w.latticeOf l u (F.c.ob A) (F.c.cut U) := by
  unfold Place.latticeOf
  rwₒ [F.c.ob_subT, F.c.cut_comapT, p.shift, p.winProj]

theorem latticeCut {l u} (b : v.Bound l u A B) :
    F.c.cut (v.latticeCut l u A B) = w.latticeCut l u (F.c.ob A) (F.c.ob B) := by
  unfold Place.latticeCut
  rwₒ [F.c.cut_mapT, p.winProj, F.c.cut_imT, F.arr_incl b.hi, p.shift]

theorem val (A B) :
    w.val (F.c.ob A) (F.c.ob B) = v.val A B := by
  unfold Place.val
  rw [F.d, F.d, p.weight]

end Places

theorem specPlaces_id (e : v.Extended) : (id W).SpecPlaces v v where
  toPlaces := places_id v
  left := e
  right := e
  spec _ _ := rfl

namespace SpecPlaces

theorem comp (q : G.SpecPlaces w z) (p : F.SpecPlaces v w) :
    (G.comp F).SpecPlaces v z where
  toPlaces := q.toPlaces.comp p.toPlaces
  left := p.left
  right := q.right
  spec h x := by
    rw [comp_c_cut, p.spec h x, q.spec h (F.host x)]
    rfl

variable (p : F.SpecPlaces v w)
include p

theorem dom (x : v.Dom A X) : w.Dom (F.c.ob A) (F.g.cut X) :=
  p.right.dom (F.host x.toHost)

theorem winSpec {l u} (e : l ≤ u) (x : W.Host A X) :
    F.c.cut (v.winSpec l u A X) = w.winSpec l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.winSpec
  rw [p.shiftCut, p.spec (sub_nonneg.mpr e) x]

theorem panel {l u} (e : l ≤ u) (x : W.Host A X) :
    F.c.ob (v.panel l u A X) = w.panel l u (F.c.ob A) (F.g.cut X) := by
  unfold Place.panel
  have s : v.winSpec l u A X ≤ (v.win l u A).full :=
    v.shiftCut_le_full u (p.left.spec_le (sub_nonneg.mpr e) x)
  rw [p.latticeOf s, p.winSpec e x]

end SpecPlaces
end OAI.NumberTheory.BSD.RADCOM.Coh.Map
