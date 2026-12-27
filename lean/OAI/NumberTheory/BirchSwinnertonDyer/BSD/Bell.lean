module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Resonance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat
open _root_.CategoryTheory CategoryTheory P2

variable {I : Type*} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {F G : Sh I T C} {d x y : T}

lemma across {f : Sat F F d} {g : Sat G G d} {a : F ⟶ G}
    (p : x + d ≤ y) (h : f.append a = g.prepend a) :
    f.Γ.app x y p ≫ (Γmap a).app y = (Γmap a).app x ≫ g.Γ.app x y p := by
  rw [← append_app, ← prepend_app, ← Γ_append, ← Γ_prepend, h]

lemma band_row {f : Sat F F d} {g : Sat G G d} {ps}
    {a : QSlot F ps ⟶ QSlot G ps}
    (p : x + d ≤ y) (h : (f.qslot ps).append a = (g.qslot ps).prepend a) :
    f.Γ.app x y p ≫ (Γmap (QSlot.π F ps ≫ a)).app y =
    (Γmap (QSlot.π F ps ≫ a)).app x ≫ (g.qslot ps).Γ.app x y p := by
  rw [Γmap_comp, NatTrans.comp_app, NatTrans.comp_app,
    ← Category.assoc, ← π_band, Category.assoc, Category.assoc, across p h]

end BSD.SharedCat.Sat

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Scroll

variable {C : Context} (B : Bead C) (z : Wrd Unit)
variable {P Q : Width}

/-- A fit unary operator, and widths paying for it. -/
structure Bell (m : B.Move) (P Q : Width) : Prop where
  pays : B.Pays m P Q
  dom : B.top z ≤ P
  cod : B.top z ≤ Q

namespace Bell

variable {B z} {m : B.Move}
variable (h : B.Bell z m P Q)

lemma feeLe (_ : B.Bell z m P Q) : totalPole P + fee P Q ≤ totalPole Q := (add_sub_cancel ..).le

open Filter in
lemma exists_of_fit (z : Wrd Unit) (hf : B.Fit m) : ∃ P Q, B.Bell z m P Q := by
  obtain ⟨Q,p,q⟩ := ((hf.eventually (B.top z)).and (eventually_ge_atTop (B.top z))).exists
  exact ⟨_,Q,p,le_rfl,q⟩

abbrev f := m.repr h.pays

lemma f_motion : h.f.motion = m := Motion.repr_motion ..

abbrev ears := B.hearBack z h.cod

/-- Operator on coefficient pages: expand at a fixed duration, operate on each row,
then use a fixed left inverse for expansion at the target width. -/
def toll : B.verse z P ⟶ B.verse z Q :=
  ∑ i, (B.sing z h.dom h.ears.j i ≫
    B.skim (P infinity) (Q infinity) h.ears.j (current m) ≫ B.again z h.cod i)

variable (d : B.Day)

abbrev wind (w) := d.watch.wind w h.f

abbrev rideArrow := (h.wind d z).Γ.app _ _ (d.due h.feeLe)

abbrev peer :=
  (d.pageView (B.score z) h.dom).peer (d.pageView (B.score z) h.cod) (h.rideArrow d)

end Bell

namespace Day

open WX.Box

variable {B} (d : B.Day)
variable (j : ℕ)

abbrev printVerse (P) := d.printView (P := P) rfl j

abbrev prismWord (i) :=
  d.padπ j z ≫ tone C j z d.k i

lemma peer_prismWord (hp : B.top z ≤ P) (i) :
    (d.pageView (B.score z) hp).peer (d.printVerse j P)
      ((Γmap (d.prismWord z j i)).app (d.date P)) = d.red.map (B.sing z hp j i) := by
  let n := run C j
  exact peer_slot d.k ((master C).sheetSolid _) (n.paneSolid 1)
    (rel_sings B.toSpec z hp j i)
    ((slot_π d.k (n.paneSolid _) ((master C).sheetSolid _)).horiz
      ((note_rings C j z i).has.listenedRel d.k))

lemma printVerse_lamp (P) :
    d.printVerse j P = (lampRep d.k ((run C j).paneSolid 1)
      ((run C j).paneRep rfl)).change d.k.forget :=
  lamp_eq d.k _ _

end Day

namespace Bell

open Day

variable {B z} {m : B.Move}
variable (h : B.Bell z m P Q) (d : B.Day)
variable (j : ℕ)

abbrev flap (w) := (h.wind d w).qslot [(run C j).cut d.k]
abbrev flapArrow (w) := (h.flap d j w).Γ.app _ _ (d.due h.feeLe)

lemma peer_flapArrow :
    (d.printVerse j P).peer (d.printVerse j Q) (h.flapArrow d j 1) =
    d.red.map (B.skim (P infinity) (Q infinity) j (current m)) := by
  rewrite [d.printVerse_lamp j P, d.printVerse_lamp j Q, B.skim_current h.pays (canMove_fee rfl rfl j)]
  let n := run C j
  have hf := d.watch.wind_breeze h.f
  let a := d.watch.breezeOver.map (h.f.onPane (pane (P infinity) j) (pane (Q infinity) j))
  refine RepBy.peer_sat d.k.forget
    ((master C).file_twist d.k) ((master C).file_twist d.k)
    (n.pane_lampRep d.k rfl) (n.pane_lampRep d.k rfl)
    (d.due h.feeLe) (p := hf.fee h.feeLe) (a := a) ?_
  exact by_source _ _ _ _ (hf.onPane_flash
    (n.filed rfl d.k) (n.filed rfl d.k) (by simp [pane]) h.feeLe)

lemma flap_row (i) :
    (h.flap d j z).append (tone C j z d.k i) =
    (h.flap d j 1).prepend (tone C j z d.k i) := by
  let F : d.watch.Air (STw.path d.p (fee P Q)) :=
    ⟨h.wind d, fun w => d.watch.wind_eta w h.f⟩
  erw [← Sat.Sq.ofNat_iff, tone, Sat.ofNat_nat]
  let n := run C j
  let op := noteOp C j z i d.k.i
  have hr : op.Ready d.watch := ((note_rings C j z i).has.admits d.k).ready
  have hs : op.Single (n.key d.k.i) := (note_rings C j z i).single _
  have glide : F.Glides (op.eval d.watch [n.cut d.k]) := by
    have he := (n.filed (P := P) rfl d.k).eq.trans (Sense.path_cut ..)
    rw [he]
    have hg := F.glide_zone hr (by simp [op, noteOp]) (n.canvas_wf (P infinity) d.k)
      (hs.fits (by rw [n.key_canvas]; exact WZone.fits_zone _))
    exact hg
  exact (glide.flip.relax _).flip

lemma rideArrow_prism (i) :
    h.rideArrow d ≫ (Γmap (d.prismWord z j i)).app (d.date Q) =
    (Γmap (d.prismWord z j i)).app (d.date P) ≫ h.flapArrow d j 1 :=
  Sat.band_row (d.due h.feeLe) (h.flap_row d j i)

lemma peer_sing (i) :
    h.peer d ≫ d.red.map (B.sing z h.cod j i) =
    d.red.map (B.sing z h.dom j i) ≫
      d.red.map (B.skim (P infinity) (Q infinity) j (current m)) := by
  rw [← h.peer_flapArrow d]
  exact Viewer.peer_square _ _ _ _ (d.peer_prismWord z j h.dom i)
    (d.peer_prismWord z j h.cod i) (h.rideArrow_prism d j i)

lemma peer_toll : h.peer d = d.red.map h.toll := by
  rw [← Category.comp_id (h.peer d), ← CategoryTheory.Functor.map_id,
    ← B.again_split z h.cod, CategoryTheory.Functor.map_sum, Preadditive.comp_sum,
    toll, CategoryTheory.Functor.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, peer_sing,
    Category.assoc, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- Expand the action, now at any duration (common to both widths). -/
lemma toll_expand (i) :
    h.toll ≫ B.sing z h.cod j i =
    B.sing z h.dom j i ≫ B.skim (P infinity) (Q infinity) j (current m) := by
  apply red_joint (B := B) ⟨2, Nat.prime_two⟩
  intro n
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← h.peer_toll]
  exact h.peer_sing _ j i


section
variable {m' : B.Move}
include h

lemma skims : B.Skims ((Q infinity) - (P infinity)) (current m) :=
  B.pays_skims rfl rfl h.pays

lemma add (k : B.Bell z m' P Q) : B.Bell z (m+m') P Q :=
  ⟨h.pays.add k.pays, h.dom, h.cod⟩

lemma toll_add (k : B.Bell z m' P Q) :
    (h.add k).toll = h.toll + k.toll := by
  refine B.sing_ext z h.cod (fun n i => ?_)
  rw [Preadditive.add_comp, toll_expand, toll_expand, toll_expand]
  erw [B.skim_add h.skims k.skims, Preadditive.comp_add]

lemma seq {U} (k : B.Bell z m' Q U) : B.Bell z (m'*m) P U :=
  ⟨B.pays_mul h.pays k.pays, h.dom, k.cod⟩

lemma toll_seq {U} (k : B.Bell z m' Q U) :
    (h.seq k).toll = h.toll ≫ k.toll := by
  refine B.sing_ext z k.cod (fun n i => ?_)
  rw [toll_expand, Category.assoc, toll_expand, ← Category.assoc, toll_expand, Category.assoc]
  erw [B.skim_mul k.skims h.skims]
end

lemma grow (hp : B.top z ≤ P) (le : P ≤ Q) : B.Bell z 1 P Q :=
  ⟨(B.pays_one P).enlarge le_rfl le, hp, hp.trans le⟩

section
variable (hp : B.top z ≤ P) (le : P ≤ Q)

open WX.Box

lemma rideArrow_grow :
    (grow hp le).rideArrow d =
    (Γ (d.house z)).go ((tw d.k).monotone ((master C).twist_mono le)) := by
  have hn : 0 ≤ fee P Q := sub_nonneg.mpr (Pole.uniform_le.mpr le)
  have e : (grow hp le).f = (Sat.id B.wire).relax hn := by
    have : Sat.Monic B.wire := (C.R.binary_sWire B.axis).monic
    apply Sat.motion_injective
    rw [f_motion, Sat.relax_motion]
    rfl
  erw [rideArrow, wind, e, Sense.wind_relax, Sense.wind_id,
    Sat.relax_relax, Sat.Γ_relax, Sat.Γ_id]
  rfl

lemma toll_grow : (grow hp le).toll = ((B.score z).go hp le).raw B.x := by
  apply red_joint (B := B) ⟨2, Nat.prime_two⟩
  intro n
  rw [← peer_toll, peer, rideArrow_grow _ hp le]
  exact peer_lamp _ ((master C).sheetSolid z) ((master C).sheetSolid z)
    ((B.score z).rep hp) ((B.score z).rep (hp.trans le)) ((B.score z).rel_go hp le)
    (tracks_go _ _ ((master C).sheetSolid z) ((master C).twist_mono le))

end

end BSD.P4.Bead.Bell

end OAI.NumberTheory.BirchSwinnertonDyer
