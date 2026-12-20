module

public import OAI.NumberTheory.BSD.C11.A.Grade.API
public import OAI.NumberTheory.BSD.C12.Diag.Spec

import OAI.NumberTheory.BSD.C11.A.Grade.Thread
import OAI.NumberTheory.BSD.C11.Script.BookTensor
import OAI.NumberTheory.BSD.C11.GradeColumn.Sheet
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.C11.A.Twin.GoodAPI
import OAI.NumberTheory.BSD.C12.Diag.NeutralOps
import OAI.NumberTheory.BSD.C03.Form.TensorMaps
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Degree.Ops
import OAI.NumberTheory.BSD.C08.Ext.FullPad
import OAI.NumberTheory.BSD.C10.Spot.CertF

/-!
# Assembling graded realizations

Given all old word realizations (twins), we can grade a twin at a word w
to give one at its target word under grading. A `Band` tracks this move,
carrying the common categorical data over the mural prescribed by Book,
and asserting the color relation on all diagram representatives.

Choosing one band into each target word (via a source word) gives the
desired twins. A pair of bands automatically gives a thread over the
mural on the concatenation, by tensoring the categorical data and
reindexing the cells. The colors also tensor: thus the agreement,
witness and Bridge conditions all transfer on pairs as well.
-/

set_option autoImplicit false
noncomputable section

/-!
## Colored grading of diagram representatives

As for colors on forms; the restrictions now preserve witnesses.
-/

namespace OAI.NumberTheory.BSD.C11.Socket
open ShaFiniteness Stage Obj AC

variable {A : AC} [A.Tensor] {ι κ : Type} [Finite ι] [Finite κ]
variable {X X' Y Y' P P' : A.G.Obj} {Z : ι → A.G.Obj} {Z' : κ → A.G.Obj}

variable {s : Socket X Y P Z} {t : Socket X' Y' P' Z'}
variable {L : A.Form X} {L' : A.Form X'} {M : A.Form Y} {M' : A.Form Y'}
variable {u : ι → ℝ} {u' : κ → ℝ}

namespace Color

variable [A.Ambient] in
theorem tens (h : s.Color L M u) (k : t.Color L' M' u') :
    (s.tens t).Color (L.tens L') (M.tens M') (fun i => u i.1 + u' i.2) := by
  intro i
  obtain ⟨W, T, a, b, c, d⟩ := h i.1
  obtain ⟨W', T', a', b', c', d'⟩ := k i.2
  refine ⟨W.tens W', T.tens T', a.tens a', dirac_tens b b', ?_⟩
  obtain ⟨p, q⟩ := Form.transport_eq_iff.mp (W.transport_interchange W' T T')
  simp only [Socket.tens, Direct.inj_change, Direct.proj_change,
    Direct.inj_tens, Direct.proj_tens, Iso.symm_symm]
  exact ⟨(c.tens c').comp p, q.comp (d.tens d')⟩

theorem copies (h : s.Color L M u) (j : Type) [Finite j] :
    (s.copies j).Color (.pi fun _ => L) (.pi fun _ => M) u := by
  intro i
  obtain ⟨W, T, a, b, c, d⟩ := h i
  refine ⟨.pi (fun _ => W), T, .pi (fun _ => a), b, ?_⟩
  obtain ⟨p, q⟩ := Form.transport_eq_iff.mp (Form.transport_piTens (fun _ : j => W) T)
  simp only [Socket.copies, Direct.inj_change, Direct.proj_change,
    Direct.inj_copies, Direct.proj_copies, Iso.symm_symm]
  exact ⟨(Form.Integral.piMap fun _ => c).comp p,
         q.comp (Form.Integral.piMap fun _ => d)⟩

end Color
end OAI.NumberTheory.BSD.C11.Socket

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness Stage Obj AC Deck Deck.Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type}
variable {E : D.Screen I} {f : Facet}
variable {ι κ : Type} [Finite ι] [Finite κ]
variable {X X' Y Y' P P' : E.B.G.Obj} {Z : ι → E.B.G.Obj} {Z' : κ → E.B.G.Obj}

/-- Spectator changes slope freely below a given shift. -/
def Sponsor (E : D.Screen I) (P : E.B.G.Obj) : Prop :=
  ∀ (f : Facet) (a b : ℝ), a < b →
    ∃ r : E.Rep f P, r.Valid (fun _ => b) ∧
      ∀ z, (r.form z).D.law = Law.dirac ((z.lim E.u).freq * a)

namespace Socket

def ColorRep (s : Socket X Y P Z) (r : E.Rep f X) (t : E.Rep f Y) (u : ι → ℝ) : Prop :=
  ∀ i, ∃ w : E.Rep f (Z i), ∃ v : E.Rep f P,
    r.Restricts w (s.q i) ∧
    (∀ z, (v.form z).D.law = Law.dirac ((z.lim E.u).freq * u i)) ∧
    (w.tens v).Good t (s.d.inj i) ∧
    t.Good (w.tens v) (s.d.proj i)

namespace ColorRep

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI]

theorem obtain_rep (s : Socket X Y P Z) (u : ι → ℝ)
    (sp : Sponsor E P)
    {r : E.Rep f X} {b : I → ℝ} (hr : r.Valid b)
    (lo : ∀ i, r.Witness ((s.q i).pull ⊥))
    (hi : ∀ i, r.Witness ((s.q i).pull ⊤)) :
    ∃ t : E.Rep f Y, (∃ c, t.Valid c) ∧ s.ColorRep r t u := by
  classical
  obtain ⟨a, ha⟩ := (Set.finite_range u).bddAbove
  choose w hx hw using fun i => r.exists_restricts (s.q i) (lo i) (hi i)
  choose v hv hx' using fun i => sp f (u i) (a+1)
    (lt_of_le_of_lt (ha (Set.mem_range_self _)) (lt_add_one a))
  let t := Rep.pi fun i => (w i).tens (v i)
  have g := t.goodIso_rebase s.d.iso.symm
  refine ⟨_, ⟨_, (Rep.Valid.pi fun i => (hw i hr).tens (hv i)).rebase s.d.iso.symm⟩,
    fun i => ⟨_, _, hx i, hx' i, ?_, ?_⟩⟩
  · rw [← iso_symm_single]
    exact g.hom.comp (Rep.Good.single (fun i => (w i).tens (v i)) i)
  · have e := g.inv
    rw [Iso.symm_symm] at e
    exact (Rep.Good.eval _ i).comp e

variable {s : Socket X Y P Z} {s' : Socket X' Y' P' Z'}
variable {r : E.Rep f X} {r' : E.Rep f X'} {t : E.Rep f Y} {t' : E.Rep f Y'}
variable {u : ι → ℝ} {u' : κ → ℝ}

omit [DiagramAPI] in
theorem form (h : s.ColorRep r t u) (z : f.Zs I G) :
    s.Color (r.form z) (t.form z) (fun i => (z.lim E.u).freq * u i) := by
  intro i
  obtain ⟨w, v, a, b, c, d⟩ := h i
  obtain ⟨_, a, a'⟩ := a
  refine ⟨_, _, ⟨_, a.form z, a'.form z⟩, b z, ?_, ?_⟩
  · simpa only [Rep.tens_form] using c.integral z
  · simpa only [Rep.tens_form] using d.integral z

theorem witness (h : s.ColorRep r t u) (x : ι → X.Cut) (hx : ∀ i, r.Witness (x i))
    (lo : ∀ i, (s.q i).pull ⊥ ≤ x i) (hi : ∀ i, x i ≤ (s.q i).pull ⊤) :
    t.Witness (s.plug x) := by
  classical
  choose w v a b c d using h
  have e : t.GoodIso (.pi fun i => (w i).tens (v i)) s.d.iso :=
    ⟨.of_eval (fun i => d i),
     .of_single (fun i => by rw [iso_symm_single]; exact c i)⟩
  rw [plug, Direct.cut, e.witness_comap_iff]
  refine Rep.Witness.pi fun i => Rep.Witness.tens ?_ (.top _)
  rw [← (a i).witness_iff, (s.q i).pull_part_of (lo i) (hi i)]
  exact hx i

omit [DiagramAPI] in
theorem reindex (h : s.ColorRep r t u) (e : κ ≃ ι) :
    (s.reindex e).ColorRep r t (u ∘ e) :=
  fun j => h (e j)

theorem tens (h : s.ColorRep r t u) (k : s'.ColorRep r' t' u') :
    (s.tens s').ColorRep (r.tens r') (t.tens t') (fun i => u i.1 + u' i.2) := by
  intro i
  obtain ⟨w, v, a, b, c, d⟩ := h i.1
  obtain ⟨w', v', a', b', c', d'⟩ := k i.2
  refine ⟨w.tens w', v.tens v', a.tens a', fun z => ?_, ?_⟩
  · rw [Rep.tens_form, mul_add]
    exact Color.dirac_tens (b z) (b' z)
  simp only [Socket.tens, Direct.inj_change, Direct.proj_change,
    Direct.inj_tens, Direct.proj_tens, Iso.symm_symm]
  have g := Rep.GoodIso.interchange w w' v v'
  exact ⟨(c.tens c').comp g.hom, g.inv.comp (d.tens d')⟩

theorem copies (h : s.ColorRep r t u) (j : Type) [Finite j] :
    (s.copies j).ColorRep (.pi fun _ => r) (.pi fun _ => t) u := by
  intro i
  obtain ⟨w, v, a, b, c, d⟩ := h i
  refine ⟨.pi (fun _ => w), v, .pi (fun _ => a), b, ?_⟩
  simp only [Socket.copies, Direct.inj_change, Direct.proj_change,
    Direct.inj_copies, Direct.proj_copies, Iso.symm_symm]
  have g := Rep.GoodIso.piTens (fun _ : j => w) v
  exact ⟨(Rep.Good.piMap fun _ => c).comp g.hom,
         g.inv.comp (Rep.Good.piMap fun _ => d)⟩

end ColorRep
end Socket
end OAI.NumberTheory.BSD.C11

/-!
## A padding spectator

From the ability to pad in a story (concentrated codes, rank error
arbitrarily small), we obtain a spectator in the shop. Its diagram
representatives will be used with a common shift (vacuous for
horizontal) across all cells
in the grading of one representative. Only a naked generic link
from the coordinates matters here: we don't need witnesses of arbitrary
cuts within the spectator.
-/

namespace OAI.NumberTheory.BSD.C11
open Filter Topology HeckeWeil.AR ShaFiniteness Stage Obj Deck Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Story} {E : D.Shop I}

/-- Families of spectator and code, with rank loss tiny
and limiting slope minus one. -/
private theorem initial (h : CanPad s) (b : E.Flashback s) :
    ∃ P : E.M.Obj, ∃ e : Easel false E P, P.vol = 1 ∧
    ∃ C : I → D.A.Bundle,
      Nonempty (E.tr.G.Link (fun i => (C i).fiber) e.y) ∧
    ∃ U, D.FullPad E.rate C U (fun _ => 0) (-1) := by
  obtain ⟨ε, t, pos⟩ := E.rate.exists_pos
  choose X p link vol hu using fun i => h (ε i) (pos i)
  choose U code loss dev using hu
  let l (i) := (link i).some
  have rank : Tendsto (fun i => (X i).vol) E.u (𝓝 1) := by
    have t' : E.rate.Tiny (fun i => (X i).vol - 1) :=
      t.mono (.of_forall fun i => (vol i).trans (le_abs_self _))
    simpa using t'.tendsto.add_const 1
  have rank' : Tendsto (fun i => 1 * (X i).vol) E.u (𝓝 1) := by simpa using rank
  obtain ⟨P, ⟨m⟩⟩ := b.PM.has
    (b.ultra_PM.adm ⟨2, rank'.eventually_le_const (by norm_num)⟩)
  let e := Easel.bare E P
  have rk : Tendsto (fun i => (D.A.nb (p i)).rank) E.u (𝓝 1) :=
    rank.congr fun i => (l i).vol.symm
  have tiny : E.rate.Tiny (fun i => (D.A.nb (p i)).rank - len (U i)) :=
    t.of_le' (fun i => sub_nonneg.mpr (U i).len_le_vol) loss
  refine ⟨P, e, tendsto_nhds_unique (b.ultra_PM.tendsto_vol m) rank',
    fun i => D.A.nb (p i), ?_, U, code, rk, tiny, ?_⟩
  · let n := b.sqm.bottom l e.viaRaw m
    exact ⟨E.sqn.bottom (fun i => D.A.nG.root (p i)) e.gen n⟩
  · simp only [sub_neg_eq_add, zero_add]
    exact (t.of_le' (fun _ => Law.absMean_nonneg _) dev).tendsto

private theorem tune {u : Ultrafilter I} {r : BareRate u}
    {C : I → D.A.Bundle} {U : ∀ i, (C i).Cut}
    (h : D.FullPad r C U (fun _ => 0) (-1))
    {a b : ℝ} (ab : a < b) :
    ∃ V, D.FullPad r C V (fun _ => b) a := by
  obtain ⟨c, rank, t, dev⟩ := h
  simp only [sub_neg_eq_add, zero_add] at dev
  let z : Z G := Z.e (Real.log (b-a))
  have k : z.freq = b-a := by rw [Z.freq_e, Real.exp_log (sub_pos.mpr ab)]
  refine ⟨_, fun i => (c i).tr z, rank, ?_, ?_⟩
  · exact t.congr (.of_forall fun i => by dsimp only; rw [D.len_tr (c i)])
  · have m := dev.const_mul |z.freq|
    rw [mul_zero] at m
    refine m.congr fun i => ?_
    rw [← Law.absMean_scale, Law.scale_shift, D.lawOn_tr (c i), mul_one, k]

private theorem law_dirac {P : E.B.G.Obj} {f} (r : E.toScreen.Rep f P)
    (v : P.vol = 1) (z) {x} (h : (r.bundle z).Semistable x) :
    (r.form z).D.law = Law.dirac x := by
  rw [Rep.form, AC.Bundle.form_D, ← AC.Bundle.law, h.law,
    show (r.bundle z).rank = 1 from v, Law.amp, Real.toNNReal_one, one_smul]

theorem Sponsor.exists_pad (h : CanPad s) (b : E.Flashback s) :
    ∃ p : Padder E.M true, ∃ e : Easel false E p.val, Sponsor E.toScreen e.y := by
  obtain ⟨P, e, p, C, ⟨l⟩, U, H⟩ := initial h b
  refine ⟨⟨P, p⟩, e, ?_⟩
  have v := e.all.vol.trans p
  intro f a b' ab
  cases f with
  | ver =>
    obtain ⟨V, q⟩ := tune H ab
    obtain ⟨w, g, s, _⟩ := E.toScreen.exists_fullPad q l
    exact ⟨w, g, fun z => law_dirac w v z (s z)⟩
  | hor =>
    obtain ⟨w, s⟩ := (e.neut .hor).exists_twist a
    refine ⟨w, w.valid_hor _, fun z => ?_⟩
    rw [s.form, AC.ShiftDatum.D_shift, E.v_n, one_mul, mul_comm a,
      (e.neut _ |>.form z).closed_D.law_shift, e.neut_law _ _ p,
      Law.shift, one_mul]

end OAI.NumberTheory.BSD.C11

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness Stage Obj Deck Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {ι J : Type} [PartialOrder J] [Fintype J]
variable {X Y : E.M.Obj} {m : Mural J X Y}

section Thread

variable {e : Easel false E X} {f : Easel true E Y}
variable [_root_.OAI.NumberTheory.BSD.DiagramAPI]

/-- Compatibility with witnesses on each unpacked cell. -/
private theorem Thread.witness (p : Thread m e f)
    {k : Facet} {r : E.toScreen.Rep k e.y} {s : E.toScreen.Rep k f.y} {u : J → ℝ}
    (c : p.socket.ColorRep r s u)
    {V : Y.Cut} (split : m.Split V)
    (old : ∀ i, r.Witness (e.image (m.back i V))) :
    s.Witness (f.image V) := by
  rw [← split.pack_unpack, ← p.plug]
  refine c.witness _ old ?_ ?_
  · intro i; rw [p.lo]; exact e.embed_image.mono (m.lo_le_back i V)
  · intro i; rw [p.hi]; exact e.embed_image.mono (m.back_le_hi i V)

/-- Color for the neutral representatives uses the intermediate
socket in the neutral stage. -/
private theorem Thread.neutral (p : Thread m e f) (k) :
    p.socket.ColorRep (e.neut k) (f.neut k) 0 := by
  intro i
  have g := E.neut_tens_rebase k (p.cell i).gen p.pad.gen
  refine ⟨(p.cell i).neut k, p.pad.neut k,
    E.restricts_neut_rel k (p.ng.q i), ?_, ?_, ?_⟩
  · intro z
    rw [Pi.zero_apply, mul_zero, Law.dirac_zero, p.pad.neut_law _ _ f.pad.2]
  · have h := g.symm
    rw [Iso.symm_refl] at h
    exact (E.good_neut_rel k (p.ng.d.inj i)).comp h.hom
  · exact g.hom.comp (E.good_neut_rel k (p.ng.d.proj i))

end Thread

/-! ## Per-word grading, with pair compatibility -/

private def shade (q : J → QHerm ι) (w : Duo X Y ι) (x : QCol w.axis) (j : w.idx → J) : ℝ :=
  -(w.shifts q j).eval x

omit [PartialOrder J] [Fintype J] in
private lemma shade_zero (q : J → QHerm ι) (w : Duo X Y ι) : shade q w 0 = 0 := by
  funext j
  simp [shade]

omit [PartialOrder J] [Fintype J] in
private lemma shade_probe (q : J → QHerm ι) (w : Duo X Y ι)
    {k} (x : Option (QCol w.axis)) (z : Facet.Zs k I G) :
    shade q w (Twin.probe E.u x z) =
      fun j => (z.lim E.u).freq * shade q w (x.getD 0) j := by
  funext j
  rw [shade, shade, Twin.probe, QHerm.eval_mulRight, Z.norm_mark, Z.rho_sq, mul_neg]

omit [Fintype J] in
private lemma shade_add [Fintype ι] (q : J → QHerm ι) (w w' : Duo X Y ι)
    (x : QCol w.axis) (x' : QCol w'.axis) :
    shade q (w.add w') (Matrix.fromRows x x') =
      (fun i => shade q w x i.1 + shade q w' x' i.2) ∘ (w.addCells w'.toShape) := by
  funext j
  simp only [Function.comp_apply, Shape.addCells_apply, shade]
  rw [w.add_eval_shifts w'.toShape q j x x', neg_add]

/-- Relation (with data) between old twin on the left and
new twin on the right. -/
private structure Band (b : Book m) (q : J → QHerm ι) (w : Duo X Y ι)
    (t : Twin false E w.axis w.leftObj) (v : Twin true E w.axis w.rightObj) where
  p : Thread (b.mur w) t.toEasel v.toEasel
  valid (k x) : ∃ a, (v.rep k x).Valid a
  rep (k x) : p.socket.ColorRep (t.rep k x) (v.rep k x) (shade q w (x.getD 0))

variable {S : Script X ι} {T : Script Y ι} {b : Book m} {q : J → QHerm ι}

namespace Band

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI] in
private lemma exists_twin {d : Twins false E ι X}
    (g : S.Grading T b q) (good : d.Good S)
    (p₀ : Padder E.M true) (e : Easel false E p₀.val) (sp : Sponsor _ e.y)
    (w : Duo X Y ι) :
    ∃ v, Nonempty (Band b q w (d.atWord w.left) v) := by
  let t := d.atWord w.left
  let f := Easel.root E w.rightObj p₀
  let p := Thread.canon (b.mur w) t.toEasel f e
  have flat := ((g.col w).base.probe 0).flat
  have aux (k) (x : QCol w.axis) :
      ∃ r : E.toScreen.Rep k f.y, (∃ c, r.Valid c) ∧
        p.socket.ColorRep (t.rep k (some x)) r (shade q w x) := by
    obtain ⟨_, valid⟩ := good.valid w.left k (some x)
    refine Socket.ColorRep.obtain_rep _ _ sp valid ?_ ?_
    · intro i; rw [p.lo]; exact good.witness _ _ _ _ (flat.reg_lo i)
    · intro i; rw [p.hi]; exact good.witness _ _ _ _ (flat.reg_hi i)
  choose r ok c using aux
  refine ⟨⟨f, r⟩, ⟨p, ?_, ?_⟩⟩
  · rintro k (_|x)
    · exact ⟨_, f.neut_valid k⟩
    · exact ok k x
  · rintro k (_|x)
    · simpa only [Option.getD_none, shade_zero] using! p.neutral k
    · exact c k x

variable {w w' : Duo X Y ι}
variable {t : Twin false E w.axis w.leftObj} {v : Twin true E w.axis w.rightObj}
variable {t' : Twin false E w'.axis w'.leftObj} {v' : Twin true E w'.axis w'.rightObj}
variable (h : Band b q w t v) (h' : Band b q w' t' v')

private theorem color (k x z) :
    h.p.socket.Color ((t.rep k x).form z) ((v.rep k x).form z)
      (shade q w (Twin.probe E.u x z)) := by
  rw [shade_probe]; exact (h.rep k x).form z

private theorem pic (k x) :
    h.p.socket.Color ((t.pic k x).form 1) ((v.pic k x).form 1) (shade q w x) := by
  simpa only [Twin.probe_one] using! h.color k (some x) 1

/-- Tensor the bands' threads. (Not itself a band:
neither family need use the tensored easel on the sum word.) -/
private def pair :
    Thread (b.mur (w.add w')) (t.tens t'.toEasel) (v.tens v'.toEasel) :=
  (h.p.tens h'.p).reindex _ (b.add w w')

variable [Fintype ι]

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI] in
private lemma pair_rep (k x x') :
    (h.pair h').socket.ColorRep
      ((t.rep k x).tens (t'.rep k x'))
      ((v.rep k x).tens (v'.rep k x'))
      (shade q (w.add w') (Matrix.fromRows (x.getD 0) (x'.getD 0))) := by
  rw [shade_add, pair, Thread.socket_reindex, Thread.socket_tens]
  exact ((h.rep k x).tens (h'.rep k x')).reindex _

private lemma pair_color (k x z k' x' z') :
    (h.pair h').socket.Color
      (((t.rep k x).form z).tens ((t'.rep k' x').form z'))
      (((v.rep k x).form z).tens ((v'.rep k' x').form z'))
      (shade q (w.add w') (Matrix.fromRows (Twin.probe E.u x z) (Twin.probe E.u x' z'))) := by
  rw [shade_add, pair, Thread.socket_reindex, Thread.socket_tens]
  exact ((h.color k x z).tens (h'.color k' x' z')).reindex _

end Band

/-! ## Lifting verification to sheets -/

variable {β : ℝ}
variable {fee : (w : Word X ι) → Sheet w.obj → QCol w.axis → ℝ}
variable {fee' : (w : Word Y ι) → Sheet w.obj → QCol w.axis → ℝ}

namespace Thread

variable {w : Duo X Y ι} {e : Easel false E w.leftObj} {f : Easel true E w.rightObj}
variable (p : Thread (b.mur w) e f)
variable (g : S.Grading T b q) (s : Sheet w.rightObj)

local notation "a" => Sheet.copies w.leftObj s.idx
include g

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI] in
private theorem pass_wit {k u} {r : E.toScreen.Rep k e.y} {r' : E.toScreen.Rep k f.y}
    (c : p.socket.ColorRep r r' u)
    (old : ∀ U, ((S.col w.left).d a).reg U →
      (Rep.pi (fun _ : s.idx => r)).Witness ((e.sheet a).image U)) :
    ∀ V, ((T.col w.right).d s).reg V →
      (Rep.pi (fun _ : s.idx => r')).Witness ((f.sheet s).image V) := by
  intro V hv
  have col := (b.mur w).columns_sheet a s (.refl _)
  obtain ⟨split, back⟩ := (((g.col w).columns col).reg V).mp hv
  refine (p.sheet s col).witness (u := u) ?_ split (fun i => old _ (back i))
  rw [socket_sheet]
  exact c.copies _

variable {x : QCol w.axis} {L L' : E.B.Form e.y} {M M' : E.B.Form f.y}

local notation "D₁" => QDegree.probe (QColumn.d (S.col w.left) a) x
local notation "D₂" => QDegree.probe (QColumn.d (T.col w.right) s) x
local notation "E₁" => (e.sheet a)
local notation "E₂" => (f.sheet s)
local notation "L₁" => AC.Form.D (L.copies s.idx)
local notation "L₂" => AC.Form.D (M.copies s.idx)

omit g in
private theorem sheet_color (c : p.socket.Color L M (shade q w x))
    {n} (col : (b.mur w).Columns a s (.refl _) n) :
    (p.sheet s col).socket.Color (L.copies s.idx) (M.copies s.idx) (shade q w x) := by
  rw [socket_sheet]
  exact c.copies _

private theorem pass_fit (c : p.socket.Color L M (shade q w x))
    (m₁ : Matches (E₁).image D₁ L₁) :
    Matches (E₂).image D₂ L₂ := by
  have col := (b.mur w).columns_sheet a s (.refl _)
  exact (p.sheet s col).agreement (((g.col w).columns col).probe x)
    (p.sheet_color s c col) m₁

variable [_root_.OAI.NumberTheory.BSD.C11.BridgeGrade] in
private theorem pass_weave (hβ : 0 < β) (cf : FeeUpdate S b q β fee fee')
    (c : p.socket.Color L M (shade q w x)) (m₁ : Matches (E₁).image D₁ L₁)
    (br : Bridge (E₁).image (D₁).reg D₁ L₁ β (fee w.left a x)) :
    Bridge (E₂).image (D₂).reg D₂ L₂ β (fee' w.right s x) := by
  have col := (b.mur w).columns_sheet a s (.refl _)
  rw [← cf w s x _ col]
  exact (p.sheet s col).bridge (((g.col w).columns col).probe x)
    (p.sheet_color s c col) m₁ hβ br

private theorem pass_claim
    (c : p.socket.Color L M (shade q w x)) (c' : p.socket.Color L' M' (shade q w x))
    (m₁ : Matches (E₁).image D₁ L₁)
    (m₁' : Matches (E₁).image D₁ (L'.copies s.idx).D)
    (sk : Sketch (D₁).reg (E₁).image (E₁).gen.defect L₁ (L'.copies s.idx).D) :
    Sketch (D₂).reg (E₂).image (E₂).gen.defect L₂ (M'.copies s.idx).D := by
  have col := (b.mur w).columns_sheet a s (.refl _)
  exact (p.sheet s col).sketch (((g.col w).columns col).probe x)
    (p.sheet_color s c col) (p.sheet_color s c' col) m₁ m₁' sk

end Thread

/-! ## Verification of target properties -/

section

variable (g : S.Grading T b q)
variable {d : Twins false E ι X} {v : Twins true E ι Y}
variable (old : d.Good S)
variable (band : (w : Word Y ι) →
  Band b q (w.onLeft X) (d.atWord (w.onLeft X).left) (v.atWord w))
include g old band

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI] in
private theorem good_transfer [Fintype ι] : v.Good T where
  valid w := (band w).valid
  fit := {
    unary w s k x z :=
      (band w).p.pass_fit g s
        ((band w).color k x z)
        (old.fit.unary (w.onLeft X).left _ k x z)
    binary w w' s k x z k' x' z' :=
      ((band w).pair (band w')).pass_fit g s
        ((band w).pair_color (band w') k x z k' x' z')
        (old.fit.binary (w.onLeft X).left (w'.onLeft X).left _ k x z k' x' z') }
  wit w s k x :=
    (band w).p.pass_wit g s
      ((band w).rep k x)
      (old.wit (w.onLeft X).left _ k x)
  pairWit w w' s k x x' :=
    ((band w).pair (band w')).pass_wit g s
      ((band w).pair_rep (band w') k x x')
      (old.pairWit (w.onLeft X).left (w'.onLeft X).left _ k x x')

variable [_root_.OAI.NumberTheory.BSD.C11.BridgeGrade] in
private theorem weaves_transfer [Fintype ι] (hβ : 0 < β) (cf : FeeUpdate S b q β fee fee')
    (weaves : d.Weaves S β fee) : v.Weaves T β fee' where
  unary w s k x z :=
    (band w).p.pass_weave g s hβ cf
      ((band w).color k x z)
      (old.fit.unary (w.onLeft X).left _ k x z)
      (weaves.unary (w.onLeft X).left _ k x z)
  binary w w' s k x z k' x' z' :=
    ((band w).pair (band w')).pass_weave g s hβ cf
      ((band w).pair_color (band w') k x z k' x' z')
      (old.fit.binary (w.onLeft X).left (w'.onLeft X).left _ k x z k' x' z')
      (weaves.binary (w.onLeft X).left (w'.onLeft X).left _ k x z k' x' z')

private theorem claims_transfer (claims : d.Claims S) : v.Claims T := by
  intro w s x
  refine (band w).p.pass_claim g s
    ((band w).pic .hor x) ((band w).pic .ver x)
    ?_ ?_ (claims (w.onLeft X).left _ x)
  · simpa only [Twin.probe_one] using!
      old.fit.unary (w.onLeft X).left (.copies _ s.idx) .hor (some x) 1
  · simpa only [Twin.probe_one] using!
      old.fit.unary (w.onLeft X).left (.copies _ s.idx) .ver (some x) 1

end

variable [_root_.OAI.NumberTheory.BSD.DiagramAPI] [_root_.OAI.NumberTheory.BSD.C11.BridgeGrade]

public theorem twinGrading : TwinGrading where
  grade {G D I s E ι J _ _ _ X Y S T m b q β fee fee'}
      pad back g hβ cf {t} old claims weaves := by
    obtain ⟨p, e, sp⟩ := Sponsor.exists_pad pad back
    choose twins ok using fun w : Word Y ι =>
      Band.exists_twin g old p e sp (w.onLeft X)
    let v : Twins true E ι Y := ⟨twins⟩
    let band := fun w => (ok w).some
    exact ⟨v, good_transfer g old band, claims_transfer g old band claims,
      weaves_transfer g old band hβ cf weaves⟩

end OAI.NumberTheory.BSD.C11
