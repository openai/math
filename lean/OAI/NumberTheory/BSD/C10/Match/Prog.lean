module
public import OAI.NumberTheory.BSD.C10.Pair.Seed
public import OAI.NumberTheory.BSD.C10.Match.RibbonBand
public import OAI.NumberTheory.BSD.C10.DSL.Rank
public import OAI.NumberTheory.BSD.C10.Outer.GrowLim
import OAI.NumberTheory.BSD.C10.Outer.Cylinder
import OAI.NumberTheory.BSD.C10.DSL.Decompose
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat

/-!
# Ribbon programs

To a ribbon over the limit of an external coefficient attach its static top.
On the varying system (root powers), this determines a pair of formulas.
We pass often to `peek`, evaluation and restriction to the limit component.
Such passage is only used at places where functional equality there is
sufficient; in particular for ranks at any covariance.

This first section handles: padding & permutations; juxtaposition (top formula);
base case. To identify also the lower endpoint in juxtaposition we need
separated evaluations; this is later in this file.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine}

namespace Formula
variable {C D : Cfg} {E F : e.External}

abbrev peek (t : Formula e C E) (g : C.Hom D) : ((e.sec D).lim ⊗ₒ E.lim).Cut :=
  (t.eval g).lim

def peekHom (g : C.Hom D) :
    BoundedLatticeHom (Formula e C E) ((e.sec D).lim ⊗ₒ E.lim).Cut where
  toFun t := t.peek g
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

theorem peek_infimum {P : Type} [Fintype P] (g : C.Hom D) (t : P → Formula e C E) :
    (Finset.univ.inf t).peek g = ⨅ i, (t i).peek g := by
  rw [← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (peekHom g) _ t

theorem peek_supremum {P : Type} [Fintype P] (g : C.Hom D) (t : P → Formula e C E) :
    (Finset.univ.sup t).peek g = ⨆ i, (t i).peek g := by
  rw [← Finset.sup_univ_eq_iSup]
  exact map_finset_sup (peekHom g) _ t

theorem peek_growLim [Slot.Core e.L] (t : Formula e C E) (g : C.Hom D)
    (p : Slot E.lim F.lim) :
    (t.growLim p).peek g = ((Slot.id _).tens p).cut (t.peek g) :=
  lim_eval_growLim ..

theorem peek_tr {C' : Cfg} (t : Formula e C E) (f : C.Hom C') (g : C'.Hom D) :
    (t.tr f).peek g = t.peek (f.trans g) := rfl

end Formula

namespace PairSeed

variable (s : PairSeed e) {I J : Idx} {E F : e.External} {P Q : Type} [Fintype P] [Fintype Q]

abbrev duo := s.S ⊗ₓ s.S

abbrev Program (I : Idx) (E : e.External) :=
  Formula e (s.base.cfg.pow I) E

/-- The ribbon top, static. -/
def prog (I : Idx) (E : e.External) (d : Ribbon s.duo.lim E.lim P I) : s.Program I E :=
  Finset.univ.inf fun i =>
    (s.pair.tr (s.base.cfg.inj (.of Bool) I (d.sites i))).growLim (d.atPair i)

abbrev Screen (I : Idx) (E : e.External) :=
  Formula e (s.root.pow I).cfg E

def hop (u : I ↪ J) (p : Slot E.lim F.lim) (T : s.Screen I E) :
    s.Screen J F :=
  (T.tr (s.root.cfg.inj I J u)).growLim p

theorem top_prog (d : Ribbon s.duo.lim E.lim P I) :
    s.top (s.prog I E d) = Finset.univ.inf fun i =>
      s.hop (d.sites i) (d.atPair i) (s.top s.pair) := by
  rw [top, prog]
  exact map_finset_inf (Formula.trHom (s.emb.hom.pow I)) _ _

variable [Slot.Core e.L] {C : Cfg}

theorem peek_hop (u : I ↪ J) (p : Slot E.lim F.lim)
    (T : s.Screen I E) (g : (s.root.pow J).cfg.Hom C) :
    (s.hop u p T).peek g = ((Slot.id _).tens p).cut
      (T.peek ((s.root.cfg.inj I J u).trans g)) :=
  Formula.peek_growLim ..

theorem peek_hop_hop {I' : Idx} {G : e.External}
    (u : I ↪ J) (v : J ↪ I') (p : Slot E.lim F.lim) (q : Slot F.lim G.lim)
    (T : s.Screen I E) (g : (s.root.pow I').cfg.Hom C) :
    (s.hop v q (s.hop u p T)).peek g = (s.hop (u.trans v) (q.comp p) T).peek g := by
  rw [peek_hop, peek_hop, peek_hop, ← Slot.comp_cut, ← Slot.tens_comp, Slot.id_comp]
  rfl

theorem peek_hop_prog (d : Ribbon s.duo.lim E.lim P I)
    (u : I ↪ J) (p : Slot E.lim F.lim) (g : (s.root.pow J).cfg.Hom C) :
    (s.hop u p (s.top (s.prog I E d))).peek g = ⨅ i,
      (s.hop ((d.sites i).trans u) (p.comp (d.atPair i)) (s.top s.pair)).peek g := by
  rw [peek_hop, top_prog, Formula.peek_infimum, Slot.cut_iInf]
  refine iInf_congr fun i => ?_
  rw [← s.peek_hop_hop (F := E), peek_hop _ u]

theorem peek_sends_top
    {d : Ribbon s.duo.lim E.lim P I} {d' : Ribbon s.duo.lim F.lim Q J}
    {f u p} (h : d.Sends d' f u p) (g : (s.root.pow J).cfg.Hom C) :
    (s.hop u.toEmbedding p (s.top (s.prog I E d))).peek g =
      (s.top (s.prog J F d')).peek g := by
  rw [peek_hop_prog, top_prog, Formula.peek_infimum]
  simp only [h.atPair, h.sites]
  rw [← f.iInf_comp]

theorem peek_atom_top (g : (s.root.pow (.of Bool)).cfg.Hom C) :
    (s.top (s.prog (.of Bool) s.duo (Ribbon.atom _))).peek g =
      (s.top s.pair).peek g := by
  rw [top_prog, Formula.peek_infimum, iInf_unique, peek_hop,
    show (Ribbon.atom s.duo.lim).atPair default = Slot.id _ from rfl, Slot.tens_id_id, Slot.id_cut]
  rfl

theorem peek_append_top
    (d : Ribbon s.duo.lim E.lim P I) (d' : Ribbon s.duo.lim F.lim Q J)
    (g : (s.root.pow (I.sum J)).cfg.Hom C) :
    (s.top (s.prog (I.sum J) (E ⊗ₓ F) (d.append d'))).peek g =
      (s.hop .inl (Slot.left E.lim F.lim) (s.top (s.prog I E d)) :
        s.Screen (I.sum J) (E ⊗ₓ F)).peek g ⊓
      (s.hop .inr (Slot.right E.lim F.lim) (s.top (s.prog J F d')) :
        s.Screen (I.sum J) (E ⊗ₓ F)).peek g := by
  rw [peek_hop_prog, peek_hop_prog, top_prog, Formula.peek_infimum, iInf_sum]
  rfl

omit [Slot.Core e.L] in
theorem peek_bot (t : s.Program I E) (g : (s.root.pow I).cfg.Hom C) :
    (s.bot t).peek g = (s.top t).peek g ⊓ (s.ker I E).peek g := rfl

theorem peek_hop_bot (u : I ↪ J) (p : Slot E.lim F.lim)
    (t : s.Program I E) (g : (s.root.pow J).cfg.Hom C) :
    (s.hop u p (s.bot t)).peek g =
      (s.hop u p (s.top t)).peek g ⊓ (s.hop u p (s.ker I E)).peek g := by
  simp only [peek_hop, peek_bot, Slot.cut_inf]

theorem peek_atom_bot (g : (s.root.pow (.of Bool)).cfg.Hom C) :
    (s.bot (s.prog (.of Bool) s.duo (Ribbon.atom _))).peek g =
      (s.bot s.pair).peek g := by
  rw [peek_bot, peek_atom_top, peek_bot]

variable [FormulaLaws] [e.Coherent]

omit [Slot.Core e.L] in
theorem peek_ker (g : (s.root.pow I).cfg.Hom C) :
    (s.ker I E).peek g = (e.kernel g s.η).lim ⊗ₛ ⊤ := by
  rw [ker, Formula.peek, Formula.eval_kernel]
  rfl

theorem peek_hop_ker (u : I ↪ J) (p : Slot E.lim F.lim) (g : (s.root.pow J).cfg.Hom C) :
    (s.hop u p (s.ker I E)).peek g =
      (e.kernel ((s.root.cfg.inj I J u).trans g) s.η).lim ⊗ₛ ⊤ := by
  rw [peek_hop, peek_ker, Slot.tens_cut, Slot.id_cut, Slot.cut_top]

theorem peek_sends_bot
    {d : Ribbon s.duo.lim E.lim P I} {d' : Ribbon s.duo.lim F.lim Q J}
    {f u p} (h : d.Sends d' f u p) (g : (s.root.pow J).cfg.Hom C) :
    (s.hop u.toEmbedding p (s.bot (s.prog I E d))).peek g =
      (s.bot (s.prog J F d')).peek g := by
  have hu : (s.root.cfg.inj I J u.toEmbedding).pack.Bij := by
    refine Pack.Hom.Bij.of_section (s.root.cfg.inj J I u.symm.toEmbedding).pack ?_
    rw [← Config.Hom.trans_pack, Config.inj_trans,
      show u.symm.toEmbedding.trans u.toEmbedding = .refl _ from
        Function.Embedding.ext u.apply_symm_apply]
    rfl
  rw [peek_hop_bot, peek_sends_top s h, peek_bot, peek_hop_ker,
    peek_ker, e.kernel_relabel _ hu]

end PairSeed
end OAI.NumberTheory.BSD.C10

end

/-!
# Direct sum step on programs

Attaching a static top to a layout. On root powers, the resulting
lower endpoint also splits at evaluation, since the permanent kernel
is external-coefficient independent.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {e : Engine}
variable {R : Type} [Fintype R]

private theorem cyl_direct {L : Stage} [L.Tensor]
    {A : L.Obj} {B : R → L.Obj} (d : Direct A B) {X : L.Obj} (U : X.Cut) :
    U ⊗ₛ ⊤ = (d.tensLeft X).cut (fun _ => U ⊗ₛ ⊤) := by
  have map {A B : L.Obj} (f : A ⟶ₒ B) :
      (X.id ⊗ₕ f).map (U ⊗ₛ ⊤) ≤ U ⊗ₛ ⊤ := by
    rw [Hom.map_tens, Hom.id_map]
    exact Cut.tens_mono le_rfl le_top
  apply le_antisymm
  · exact (d.tensLeft X).le_cut.mpr fun _ => map _
  · exact (d.tensLeft X).cut_le.mpr fun _ => map _

namespace Formula
variable {C : Cfg} (E : e.External) {F : R → e.External}
    (d : Direct E.lim (fun i => (F i).lim))

def crowd (t : ∀ i, Formula e C (F i)) : Formula e C E :=
  Finset.univ.sup (fun i => (t i).mapLim (d.inj i))

theorem tr_crowd (t : ∀ i, Formula e C (F i)) {D : Cfg} (f : C.Hom D) :
    (crowd E d t).tr f = crowd E d (fun i => (t i).tr f) := by
  unfold crowd
  exact map_finset_sup (trHom f) _ _

theorem peek_crowd (t : ∀ i, Formula e C (F i)) {D : Cfg} (g : C.Hom D) :
    (crowd E d t).peek g =
      (d.tensLeft (e.sec D).lim).cut (fun i => (t i).peek g) := by
  rw [crowd, peek_supremum]
  apply eq_of_forall_ge_iff
  intro u
  simp only [peek, lim_eval_mapLim, iSup_le_iff, Direct.cut_le, Direct.inj_tensLeft]

theorem rank_crowd (p : PConfig) (X : QHerm p.A) (t : ∀ i, Formula e p.cfg (F i)) :
    p.rank X (crowd E d t) = ∑ i, p.rank X (t i) := by
  unfold PConfig.rank
  rw [← Finset.sum_div]
  congr 1
  change len ((crowd E d t).peek (p.chosen X).2.hom) = _
  rw [peek_crowd, Direct.len_cut]

end Formula

namespace PairSeed
variable (s : PairSeed e)
    (I : Idx) (E : e.External) {P : Type} [Fintype P]
    (d : Layout s.duo.lim E.lim R P I)

omit [Fintype P] [Fintype R] in
abbrev part (i : R) : e.External :=
  .ofLim e.ultra (d.piece i)

abbrev stripe (i : R) : s.Program I (s.part I E d i) :=
  s.prog I _ (d.ribbon i)

def panel : s.Program I E :=
  Formula.crowd E d.direct (s.stripe I E d)

theorem top_panel :
    s.top (s.panel I E d) =
      Formula.crowd E d.direct (fun i => s.top (s.stripe I E d i)) :=
  Formula.tr_crowd ..

theorem peek_bot_panel [FormulaLaws] [e.Coherent] {C : Cfg} (g : (s.root.pow I).cfg.Hom C) :
    (s.bot (s.panel I E d)).peek g =
      (Formula.crowd E d.direct (fun i => s.bot (s.stripe I E d i))).peek g := by
  rw [Formula.peek_crowd, peek_bot, top_panel, Formula.peek_crowd]
  simp only [peek_bot, peek_ker]
  rw [cyl_direct d.direct, ← Direct.cut_inf]

end PairSeed
end OAI.NumberTheory.BSD.C10

end

/-!
# Splicing at separated peeks

At split evaluations, programs on juxtaposed ribbons have endpoint
interval the box product of the endpoint intervals, through interchange.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj ShaFiniteness.Stage.Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine} {A B C : Cfg}

namespace Formula
variable [FormulaLaws] [e.Coherent] [Slot.Core e.L]
    (b : Block A C B) {E : e.External} {D : Cfg} (t : Formula e D E)

theorem peek_left (l : D.Hom A) :
    t.peek (l.trans b.toHom) =
      (((Slot.iso (e.split b).lim.symm).comp (.left _ _)).tens (.id E.lim)).cut (t.peek l) := by
  have w : Slot.whiskerFac (e.split b).lim.symm E.lim =
      (e.splitR b E).lim.symm := by
    have u : (e.splitR b E).lim =
        ((e.split b).lim.tens (.refl _)).trans (rightComm _ _ _) := rfl
    rw [u, Iso.symm_trans, Iso.tens_symm, Iso.symm_refl, Slot.whiskerFac]
  rw [Slot.iso_comp_left, Slot.tens_of_id, w, Slot.of_cut]
  exact (e.splitR b E).lim.hom_map_eq_iff.mp <|
    congrArg External.Cut.lim (t.eval_block l b)

theorem peek_right (r : D.Hom B) :
    t.peek (r.trans b.rest) =
      (((Slot.iso (e.split b).lim.symm).comp (.right _ _)).tens (.id E.lim)).cut (t.peek r) := by
  have w : (e.split b.flip).lim = (e.split b).lim.trans (braid _ _) := by
    rw [e.split_flip]
    rfl
  rw [← b.flip_toHom, peek_left, w, Iso.symm_trans, Slot.iso_trans, Slot.comp_assoc,
    Slot.iso_braid_symm, Slot.iso_braid_comp_left]

end Formula

namespace PairSeed

variable {s : PairSeed e} {I J : Idx}

structure Splice
    (g : (s.root.pow (I.sum J)).cfg.Hom C)
    (l : (s.root.pow I).cfg.Hom A)
    (r : (s.root.pow J).cfg.Hom B) where
  b : Block A C B
  left : l.trans b.toHom = (s.root.cfg.inj I (I.sum J) .inl).trans g
  right : r.trans b.rest = (s.root.cfg.inj J (I.sum J) .inr).trans g

namespace Splice
variable {g : (s.root.pow (I.sum J)).cfg.Hom C}
    {l : (s.root.pow I).cfg.Hom A} {r : (s.root.pow J).cfg.Hom B}
    (z : Splice g l r) (E F : e.External)

def iso :
    ((e.sec A).lim ⊗ₒ E.lim) ⊗ₒ ((e.sec B).lim ⊗ₒ F.lim) ≅ₒ
      (e.sec C).lim ⊗ₒ (E ⊗ₓ F).lim :=
  (interchange ..).trans <| (e.split z.b).lim.symm.tens (.refl _)

variable [FormulaLaws] [e.Coherent] [Slot.Core e.L]

local notation "L(" t ")" => (s.hop Function.Embedding.inl (Slot.left E.lim F.lim) t :
  s.Screen (I.sum J) (E ⊗ₓ F))

local notation "R(" t ")" => (s.hop Function.Embedding.inr (Slot.right E.lim F.lim) t :
  s.Screen (I.sum J) (E ⊗ₓ F))

theorem peek_hop_left (t : s.Screen I E) :
    L(t).peek g = (z.iso E F).hom.map (t.peek l ⊗ₛ ⊤) := by
  rw [peek_hop, ← z.left, t.peek_left, ← Slot.comp_cut, ← Slot.tens_comp,
    Slot.id_comp, Slot.comp_id, ← Slot.left_cut, ← Slot.iso_cut, ← Slot.comp_cut,
    iso, Slot.iso_trans, Slot.comp_assoc, Slot.iso_interchange_comp_left,
    Slot.iso_tens, Slot.iso_refl, ← Slot.tens_comp, Slot.id_comp]

theorem peek_hop_right (t : s.Screen J F) :
    R(t).peek g = (z.iso E F).hom.map (⊤ ⊗ₛ t.peek r) := by
  rw [peek_hop, ← z.right, t.peek_right, ← Slot.comp_cut, ← Slot.tens_comp,
    Slot.id_comp, Slot.comp_id, ← Slot.right_cut, ← Slot.iso_cut, ← Slot.comp_cut,
    iso, Slot.iso_trans, Slot.comp_assoc, Slot.iso_interchange_comp_right,
    Slot.iso_tens, Slot.iso_refl, ← Slot.tens_comp, Slot.id_comp]

include z in
theorem peek_kernel :
    (s.ker (I.sum J) (E ⊗ₓ F)).peek g =
      L(s.ker I E).peek g ⊔ R(s.ker J F).peek g := by
  rw [peek_ker, peek_hop_ker, peek_hop_ker,
    e.kernel_block (s.root.cfg.powBlock I J (I.sum J) .inl_inr) g z.b l r z.left z.right,
    ← Cut.sup_tens]
  rfl

end Splice

@[simps]
def box (s : PairSeed e) {E : e.External}
    (g : (s.root.pow I).cfg.Hom C) (t : s.Program I E) :
    Span ((e.sec C).lim ⊗ₒ E.lim) where
  lo := (s.bot t).peek g
  hi := (s.top t).peek g
  le := inf_le_left

theorem box_eq (s : PairSeed e) {E : e.External}
    (g : (s.root.pow I).cfg.Hom C) (t : s.Program I E) :
    s.box g t = .clip ((s.ker I E).peek g) ((s.top t).peek g) := rfl

variable [FormulaLaws] [e.Coherent] [Slot.Core e.L]

theorem Splice.box_append {g : (s.root.pow (I.sum J)).cfg.Hom C}
    {l : (s.root.pow I).cfg.Hom A} {r : (s.root.pow J).cfg.Hom B}
    (z : Splice g l r) (E F : e.External)
    {P Q : Type} [Fintype P] [Fintype Q]
    (d : Ribbon s.duo.lim E.lim P I) (d' : Ribbon s.duo.lim F.lim Q J) :
    s.box g (s.prog _ (E ⊗ₓ F) (d.append d')) =
      ((s.box l (s.prog I E d)).tens (s.box r (s.prog J F d'))).map (z.iso E F).hom := by
  rw [box_eq, box_eq, box_eq, Span.tens_clip, ← Span.cyl_iso, Span.cyl_clip,
    Slot.iso_cut, Slot.iso_cut, peek_append_top,
    z.peek_kernel, z.peek_hop_left, z.peek_hop_right, z.peek_hop_left, z.peek_hop_right,
    ← Iso.hom_map_inf, ← Hom.map_sup, ← Cut.tens_eq_inf]
  rfl

end PairSeed
end OAI.NumberTheory.BSD.C10
