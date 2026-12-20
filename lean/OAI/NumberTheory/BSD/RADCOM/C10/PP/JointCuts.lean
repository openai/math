module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Adds
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.AtomLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Retag
import OAI.NumberTheory.BSD.RADCOM.C10.PP.InstallJoint
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Geometry
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Joint cuts

The cut of a joint is canonical, so we can write it directly as
`d.sectionCut s f B` for desk d, anchor embedding f, atom B.
Assume separation of pin tints and atom tints
(in particular this always holds when B clean).
Here we show:

* It lives in core times panel.
* Equivariance under desk iso, and separately under full embedding
  of the atom (including padding anchors and/or recoloring).
* It tensors with core when adding a disjoint spectator desk.
* When adding pins it is bounded by plate times old cut.
* It nests under atom embedding, up to tensor with panel remainder.

Also `Term.lift_atom` and `Term.rk_atom` as consequences of PP laws.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Ob Arr Cut

variable (s : Kit)
    {I J : Type} [Fintype I] [Fintype J]
    {B : Atom I} {B' : Atom J}

namespace Kit

theorem panel_pins (P : Pins I) (t : P.J ↪ Shade) :
    s.panel (P.atom t) = s.plate P t := by
  let : IsEmpty (P.atom t).K := inferInstanceAs (IsEmpty Empty)
  rw [panel, tray_empty, mul_one]
  rfl

variable [s.PlugLaw]

theorem panel_map (B : Atom I) (f : I ↪ J) :
    s.panel (B.map f) = s.panel B :=
  s.panel_full (B.full_mapEmb f) (B.preserving_mapEmb f)

theorem panel_withPins (B : Atom I) (P : Pins I) (t : P.J ↪ Shade)
    (hs : Sep t B.tint) :
    s.panel (B.withPins P t) = s.plate P t * s.panel B := by
  have h : AuxSplit (B.inclPins P t) (B.toWithPins P t) :=
    ⟨Split.inl_inr _ _, ⟨fun i => Empty.elim i, fun i => .inr ⟨i, rfl⟩⟩⟩
  rw [s.panel_split h (B.preserving_inclPins ..) (Atom.preserving_toWithPins hs),
    s.panel_pins]

end Kit

namespace Kit

/-! ## Embedding with a complementary panel -/

variable {K : Type} [Fintype K] {A : Atom K}
    {f : I ↪ K} {g : J ↪ K} {e : AtomEmb f B A} {b : AtomEmb g B' A}

theorem boardRest_panel [s.PlugLaw] (t : K ↪ ℕ)
    (hf : Function.Surjective f) (h : AuxSplit e b) (hb : b.Preserving) :
    s.boardRest t e = s.panel B' := by
  rw [boardRest, offRange_empty hf, ancOn, Finset.ten_empty, one_mul]
  exact s.panelRest_split h hb

variable [s.AtomLaw]

theorem atom_le_panel (t : K ↪ ℕ)
    (hf : Function.Surjective f) (h : AuxSplit e b)
    (he : e.Preserving) (hb : b.Preserving) :
    s.atom t A ≤ s.atom (f.trans t) B * (s.panel B').full := by
  rw [← s.boardRest_panel t hf h hb]
  exact s.atom_emb t he

theorem atom_le_panel_left (t : K ↪ ℕ)
    (hf : Function.Surjective f) (h : AuxSplit e b)
    (he : e.Preserving) (hb : b.Preserving) :
    s.atom t A ≤ (s.panel B').full * s.atom (f.trans t) B := by
  rw [← s.boardRest_panel t hf h hb,
    ← ((s.board_apart_rest t he).commute_cut (s.atom_le ..) le_rfl).eq]
  exact s.atom_emb t he

end Kit

namespace Desk

/-- Cut of the canonical joint (when tints separate). -/
@[expose] def sectionCut (d : Desk) (s : Kit) {T : Type} [Finite T]
    (f : T ↪ d.I) (B : Atom T) : s.N.Cut :=
  s.atom d.shade (d.combine f B)

variable {d d' : Desk} {f : I ↪ d.I} {f' : J ↪ d'.I}

namespace Joint

variable {A : Atom d.I} (j : d.Joint f B A)

theorem auxSplit : AuxSplit j.desk j.atomEmb :=
  ⟨j.split, ⟨fun i => Empty.elim i, fun k => .inr (j.surj k)⟩⟩

include j

theorem panel [s.PlugLaw] :
    s.panel A = s.plate d.P (pinTint d.paint) * s.panel B := by
  rw [s.panel_split j.auxSplit j.desk_colors j.atom_colors]
  exact congrArg (· * s.panel B) (s.panel_pins d.P _)

theorem board [s.PlugLaw] :
    s.board d.shade A = d.board s * s.panel B := by
  rw [Kit.board, j.panel s, board_eq, mul_assoc]

theorem apart [s.PlugLaw] :
    (d.board s).Apart (s.panel B) := by
  have hr := s.board_apart_rest d.shade j.desk_colors
  rw [s.boardRest_panel _ Function.surjective_id j.auxSplit j.atom_colors] at hr
  exact hr

theorem atom_le [s.AtomLaw] :
    s.atom d.shade A ≤ d.core s * (s.panel B).full := by
  rw [d.core_eq s]
  exact s.atom_le_panel d.shade Function.surjective_id j.auxSplit j.desk_colors j.atom_colors

theorem sectionCut_eq [s.AtomLaw] :
    d.sectionCut s f B = s.atom d.shade A :=
  (j.canonical s).symm

end Joint

variable [s.AtomLaw]

theorem sectionCut_le (f : I ↪ d.I) (hs : Sep (pinTint d.paint) B.tint) :
    d.sectionCut s f B ≤ d.core s * (s.panel B).full :=
  (d.joint f B hs).atom_le s

/-- Testing by pins is exactly installing them. -/
theorem Adds.sectionCut {R : Pins I} {α : R.J ↪ ℕ} (k : d.Adds d' f R α) :
    d.sectionCut s f (R.atom (pinTint α)) = d'.core s :=
  (k.core_eq s).symm

theorem Adds.core_le {R : Pins I} {α : R.J ↪ ℕ} (k : d.Adds d' f R α) :
    d'.core s ≤ d.core s * (s.plate R (pinTint α)).full := by
  rw [← k.sectionCut s, ← s.panel_pins]
  exact sectionCut_le s _ k.tint_sep

theorem sectionCut_empty (f : I ↪ d.I) (B : Atom I)
    [IsEmpty B.spr.J] [IsEmpty B.K] :
    d.sectionCut s f B = d.core s := by
  let j : d.Joint f B d.atom := {
    desk := AtomEmb.refl _
    atomEmb := ⟨.ofIsEmpty, .ofIsEmpty, QMat.ext (fun _ i => isEmptyElim i),
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    desk_colors := AtomEmb.preserving_refl _
    atom_colors := ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    split := ⟨fun _ i => isEmptyElim i, fun i => .inl ⟨i,rfl⟩⟩
    surj := fun i => Empty.elim i
  }
  rw [j.sectionCut_eq s, d.core_eq s]

theorem Adds.sectionCut_withPins {R : Pins I} {α : R.J ↪ ℕ}
    (k : d.Adds d' f R α)
    {g : I ↪ d'.I} (hg : f.trans k.anc = g) (hs : Sep (pinTint d'.paint) B.tint) :
    d.sectionCut s f (B.withPins R (pinTint α)) = d'.sectionCut s g B :=
  (k.atom_withPins s hg hs).symm

/-! ## Retagging -/

section
variable (e : d.Iso d') {g : I ↪ J} {b : AtomEmb g B B'}
    (h : f.trans e.anc = g.trans f')

include h

/-- Under reindexing, joint retag is desk retag times atom panel retag. -/
private theorem joint_glue_retag {A : Atom d.I} {A' : Atom d'.I}
    (j : d.Joint f B A) (j' : d'.Joint f' B' A') :
    let l := e.atom.trans j'.desk
    let r := b.trans j'.atomEmb
    let z := j.glue l r h (fun _ _ => j'.split.disj _ _)
    s.boardMap d.shade d'.shade z = e.retag s * s.panelMap b := by
  intro l r z
  have hl : s.panelMap (j.desk.trans z) = s.panelMap e.atom := by
    unfold Kit.panelMap
    apply congrArg₂
    · ext i
      change A'.tint (z.spr (j.desk.spr i)) = d'.atom.tint (e.atom.spr i)
      unfold z
      rw [Joint.glue_spr_left]
      exact j'.desk_colors.tint _
    · ext i; exact Empty.elim i
  have hr : s.panelMap (j.atomEmb.trans z) = s.panelMap b := by
    unfold Kit.panelMap
    apply congrArg₂
    · ext i
      change A'.tint (z.spr (j.atomEmb.spr i)) = B'.tint (b.spr i)
      unfold z
      rw [Joint.glue_spr_right]
      exact j'.atom_colors.tint _
    · ext i
      change A'.ink (z.ind (j.atomEmb.ind i)) = B'.ink (b.ind i)
      unfold z
      rw [Joint.glue_ind]
      exact j'.atom_colors.ink _
  rw [Kit.boardMap, s.panelMap_split z j.auxSplit j.desk_colors j.atom_colors,
    hl, hr, e.retag_boardMap, Kit.boardMap, mul_assoc]
  rfl

theorem sectionCut_iso (hb : b.Full)
    (hs : Sep (pinTint d.paint) B.tint) (hs' : Sep (pinTint d'.paint) B'.tint) :
    d'.sectionCut s f' B' =
      (e.retag s * s.panelMap b).map (d.sectionCut s f B) := by
  let j := d.joint f B hs
  let j' := d'.joint f' B' hs'
  let l := e.atom.trans j'.desk
  let r := b.trans j'.atomEmb
  have sp : Split l.spr r.spr := by
    refine ⟨fun _ _ => j'.split.disj _ _, fun i => ?_⟩
    rcases j'.split.cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · obtain ⟨i,rfl⟩ := e.full_atom.spr i
      exact .inl ⟨i,rfl⟩
    · obtain ⟨i,rfl⟩ := hb.spr i
      exact .inr ⟨i,rfl⟩
  let z := j.glue l r h sp.disj
  have hz : z.Full := j.full_glue h sp (j'.surj.comp hb.ind)
  have eq : s.boardMap d.shade d'.shade z = _ :=
    joint_glue_retag s (b := b) e h j j'
  rw [← eq]
  exact s.atom_iso _ _ e.anc_surj hz

end

theorem sectionCut_iso_desk (e : d.Iso d') {f' : I ↪ d'.I}
    (h : f.trans e.anc = f')
    (hs : Sep (pinTint d.paint) B.tint) (hs' : Sep (pinTint d'.paint) B.tint) :
    d'.sectionCut s f' B =
      (e.retag s * (s.panel B).id).map (d.sectionCut s f B) := by
  rw [← s.panelMap_preserving (AtomEmb.preserving_refl B)]
  exact sectionCut_iso s e h (AtomEmb.full_refl B) hs hs'

theorem sectionCut_panelMap (d : Desk) (f : J ↪ d.I)
    {g : I ↪ J} {b : AtomEmb g B B'} (hb : b.Full)
    (hs : Sep (pinTint d.paint) B.tint) (hs' : Sep (pinTint d.paint) B'.tint) :
    d.sectionCut s f B' =
      ((d.board s).id * s.panelMap b).map (d.sectionCut s (g.trans f) B) := by
  rw [← Iso.retag_refl]
  exact sectionCut_iso s (Iso.refl d) rfl hb hs hs'

theorem sectionCut_map (d : Desk) (f : J ↪ d.I) (g : I ↪ J)
    (hs : Sep (pinTint d.paint) B.tint) :
    d.sectionCut s f (B.map g) = d.sectionCut s (g.trans f) B := by
  have h := (sectionCut_le s (g.trans f) hs).trans (mul_le_full (d.core_le s) le_rfl)
  rw [sectionCut_panelMap _ _ _ (B.full_mapEmb g) hs hs,
    s.panelMap_preserving (B.preserving_mapEmb g), ← Ob.id_mul, map_id,
    inf_eq_left.mpr h]

/-! ## Spectators and adding pins -/

omit [Fintype I] [s.AtomLaw] in
theorem Emb.sep_of (e : d.Emb d') (hs : Sep (pinTint d'.paint) B.tint) :
    Sep (pinTint d.paint) B.tint := by
  rw [← e.trans_pinTint]
  exact fun _ _ => hs _ _

theorem sectionCut_product {a : Desk} (k : Sum a d d') {g : I ↪ d'.I}
    (h : f.trans k.right.anc = g)
    (hs : Sep (pinTint d'.paint) B.tint) :
    d'.sectionCut s g B = a.core s * d.sectionCut s f B := by
  let j := d.joint f B (k.right.sep_of hs)
  let j' := d'.joint g B hs
  let l := k.left.atom.trans j'.desk
  have pl : l.Preserving := k.left.preserving_atom.trans j'.desk_colors
  have pr := k.right.preserving_compare j j' h
  have sp : AtomSplit l (k.right.compare j j' h) := {
    anc := k.anc
    spr := (k.right.split_compare j j' h k.pin.symm).symm
    ind := ⟨fun i => Empty.elim i, fun i => .inr (k.right.surj_compare j j' h i)⟩
    cross i := Empty.elim i
  }
  rw [j.sectionCut_eq s, j'.sectionCut_eq s, a.core_eq s,
    s.atom_split _ sp pl pr]
  change s.atom (k.left.anc.trans d'.shade) _ * _ = _
  rw [k.left.trans_shade, k.right.trans_shade]

theorem sectionCut_add_le {r : J ↪ d.I} {R : Pins J} {α : R.J ↪ ℕ}
    (k : d.Adds d' r R α) {g : I ↪ d'.I} (h : f.trans k.anc = g)
    (hs : Sep (pinTint d'.paint) B.tint) :
    d'.sectionCut s g B ≤ (s.plate R (pinTint α)).full * d.sectionCut s f B := by
  let j := d.joint f B (k.sep_of hs)
  let j' := d'.joint g B hs
  let b := (k.new.atom (pinTint α) _).trans j'.desk
  have pb : b.Preserving :=
    (k.new.preserving_atom fun i => congrArg Sum.inl (k.paint_new i)).trans j'.desk_colors
  have sp : AuxSplit (k.compare j j' h) b := {
    spr := k.split_compare j j' h k.split
    ind := ⟨fun _ i => Empty.elim i, fun i => .inl (k.surj_compare j j' h i)⟩
  }
  have := s.atom_le_panel_left d'.shade k.anc_surj sp (k.preserving_compare j j' h) pb
  rw [k.trans_shade, Kit.panel_pins] at this
  exact this

end Desk

/-! ## Atom terms -/

omit [Fintype J] in
theorem Atom.Clean.map (hb : B.Clean) (g : I ↪ J) : (B.map g).Clean := hb

namespace Term

variable [s.PPLaw] {P : Pins I} {Q : Pins J}

theorem eval_atom_eq (hb : B.Clean) (c : Ctx P) :
    (atom s P B).eval c = c.sectionCut s c.incl.anc B :=
  eval_atom s hb (c.joint _ _ (hb.sep _))

theorem lift_atom [s.AtomLaw] (hb : B.Clean) (e : PinEmb P Q) :
    (atom s P B).lift e = (atom s Q (B.map e.anc)).cast (s.panel_map B e.anc) := by
  apply Term.ext; intro c
  rw [eval_lift, eval_cast, eval_atom_eq s hb, eval_atom_eq s (hb.map _),
    c.sectionCut_map s _ _ (hb.sep _)]
  rfl

theorem rk_atom [s.PPRank] [s.RankLaw] (hb : B.Clean)
    {X : HMat I} (h : P.Legal X) :
    (atom s P B).rk X = s.vol B.bg (B.res s.a X) := by
  obtain ⟨c,w⟩ := h.exists_ctx s
  let j := c.joint c.incl.anc B (hb.sep _)
  apply mul_left_cancel₀ (w.pos_core s).ne'
  rw [← w.len_eval h, eval_atom s hb j, s.len_joint j w.pos, w.seen]

end Term

/-! ## Restricting the atom -/

namespace Kit

variable [s.PlugLaw] {g : I ↪ J} {b : AtomEmb g B B'}

theorem plateOn_atom_map (hb : b.Preserving) (t : Finset B.spr.J) :
    s.plateOn B'.spr B'.tint (t.map b.spr) = s.plateOn B.spr B.tint t := by
  unfold plateOn
  refine Finset.ten_map_embedding b.spr _ (s.commutePin B'.tint _) ?_
  intro j _
  rw [hb.tint, b.sprPlug]

theorem trayOn_atom_map (hb : b.Preserving) (t : Finset B.K) :
    s.trayOn B' (t.map b.ind) = s.trayOn B t := by
  unfold trayOn
  refine Finset.ten_map_embedding b.ind _ (s.commuteTrayFull _) ?_
  intro k _
  rw [hb.ink, b.verts, s.full_map]

end Kit

theorem Split.offRange_sq
    {U V V' W W' : Type} [Fintype V'] [Fintype W']
    {l : U ↪ W} {r : V ↪ W} {l' : U ↪ W'} {r' : V' ↪ W'}
    (h : Split l r) (h' : Split l' r')
    (e : W ↪ W') (b : V ↪ V')
    (hl : ∀ i, e (l i) = l' i) (hr : ∀ i, e (r i) = r' (b i)) :
    offRange e = (offRange b).map r' := by
  ext i
  simp only [Finset.mem_map, mem_offRange]
  constructor
  · intro hn
    rcases h'.cover i with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact False.elim (hn ⟨_,hl i⟩)
    · refine ⟨i, ?_, rfl⟩
      rintro ⟨i,rfl⟩
      exact hn ⟨_,hr i⟩
  · rintro ⟨i,hn,rfl⟩ ⟨k,hk⟩
    rcases h.cover k with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · rw [hl] at hk
      exact h'.disj _ _ hk
    · rw [hr] at hk
      exact hn ⟨k,r'.injective hk⟩

namespace Desk
namespace Joint

variable {d : Desk} {g : I ↪ J} {f : J ↪ d.I} {A A' : Atom d.I}
    (j : d.Joint (g.trans f) B A) (j' : d.Joint f B' A')

/-- Compare joints along embedding of atoms. -/
@[expose] def extendAtom (b : AtomEmb g B B') : AtomEmb (.refl _) A A' :=
  j.glue j'.desk (b.trans j'.atomEmb) rfl (fun _ _ => j'.split.disj _ _)

theorem preserving_extendAtom {b : AtomEmb g B B'} (hb : b.Preserving) :
    (j.extendAtom j' b).Preserving :=
  j.preserving_glue rfl _ j'.desk_colors (hb.trans j'.atom_colors)

theorem boardRest_extendAtom [s.PlugLaw] (b : AtomEmb g B B') :
    s.boardRest d.shade (j.extendAtom j' b) = s.panelRest b := by
  let z := j.extendAtom j' b
  have hs : offRange z.spr = (offRange b.spr).map j'.atomEmb.spr := by
    apply j.split.offRange_sq j'.split
    · intro; rw [show z = j.extendAtom j' b from rfl, extendAtom, glue_spr_left]
    · intro; rw [show z = j.extendAtom j' b from rfl, extendAtom, glue_spr_right]; rfl
  have hi : offRange z.ind = (offRange b.ind).map j'.atomEmb.ind := by
    apply j.auxSplit.ind.offRange_sq j'.auxSplit.ind
    · exact fun i => Empty.elim i
    · intro; rw [show z = j.extendAtom j' b from rfl, extendAtom, glue_ind]; rfl
  rw [Kit.boardRest,
    offRange_empty (f := .refl d.I) Function.surjective_id,
    Kit.ancOn, Finset.ten_empty, one_mul, Kit.panelRest, Kit.panelRest,
    hs, hi, s.plateOn_atom_map j'.atom_colors, s.trayOn_atom_map j'.atom_colors]

end Joint

/-- Restricting from a larger atom, joint cuts nest up to tensor
by the remaining panel. -/
theorem sectionCut_emb [s.AtomLaw] (d : Desk) (f : J ↪ d.I)
    {g : I ↪ J} {b : AtomEmb g B B'} (hb : b.Preserving)
    (hs : Sep (pinTint d.paint) B'.tint) :
    d.sectionCut s f B' ≤ d.sectionCut s (g.trans f) B * (s.panelRest b).full := by
  let j := d.joint (g.trans f) B (by rw [← hb.tintEq]; exact fun _ _ => hs _ _)
  let j' := d.joint f B' hs
  rw [← j.boardRest_extendAtom s j' b]
  exact s.atom_emb _ (j.preserving_extendAtom j' hb)

end Desk

theorem Term.atom_emb [s.PPLaw] [s.AtomLaw] {P : Pins I} {Q : Pins J}
    (e : PinEmb P Q) {b : AtomEmb e.anc B B'} (hb : b.Preserving)
    (hc : B'.Clean) :
    atom s Q B' ≤
      (((atom s P B).lift e).amp (s.panelRest b)).cast (by exact (s.panel_emb hb).symm) := by
  have h : B.Clean := by
    intro j n
    rw [← hb.tint]
    exact hc _ n
  intro c
  rw [eval_atom_eq s hc, eval_cast, eval_amp, eval_lift, eval_atom_eq s h]
  exact c.sectionCut_emb s _ hb (hc.sep _)

end OAI.NumberTheory.BSD.RADCOM.C10
