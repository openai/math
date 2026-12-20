module

public import OAI.NumberTheory.BSD.C11.H.Final.Scene
public import OAI.NumberTheory.BSD.C11.A.Twin.Easel
public import OAI.NumberTheory.BSD.C06.Split.Wire
public import OAI.NumberTheory.BSD.C06.Lex.Push
public import OAI.NumberTheory.BSD.C11.H.Final.Glass
public import OAI.NumberTheory.BSD.C11.A.Twin.Prefix
public import OAI.NumberTheory.BSD.Central.Nearest.Def
public import OAI.NumberTheory.BSD.C12.Recover.Realization
public import OAI.NumberTheory.BSD.C12.Diag.Neutral
import OAI.NumberTheory.BSD.Cat.PairExtra
import OAI.NumberTheory.BSD.C11.A.Twin.PadAPI
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.C06.XP.RelBasic
import OAI.NumberTheory.BSD.C06.Split.Slot
import OAI.NumberTheory.BSD.C06.Lex.Scalars
import OAI.NumberTheory.BSD.C12.Action.Link
import OAI.NumberTheory.BSD.C12.Diag.NeutralOps
import OAI.NumberTheory.BSD.Central.Nearest.Basic
import OAI.NumberTheory.BSD.C12.Amp.Lex
import OAI.NumberTheory.BSD.C03.Form.TensorMaps

/-!
# Hoisting the focused scene to the joint rank stage

Pad both families (tensor right by the spectator resp. its square)
and send to N and B.G. Preserve split external-product structure,
base retractions and label actions, and now obtain also a splitting
of the rotation cocycle in N.

# Tests on the realized families

The result of combining
* focused scenes in chart categories;
* Hoist to generic square;
* realizations of all chart windows with one-way agreement of degrees,
  with diagram versions;
* neutrality on realized bases of ambient letter-tensor bundles;
* the prefix bound given on every sheet.

The pair comparison on bases is automatic from the common retraction.
The same argument with diagram arrows gives a decorated joint-observable
action on the tensor square of bases in any setting where such windows
are realized at the same facet (to be applied to a program paired with
neutral spectator).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

section

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness Stage

/-! ## Tools on the padding spectator -/

section
open OAI.NumberTheory.BSD.C11 OAI.NumberTheory.ShaFiniteness.Stage.AddFun

variable {C D : Stage} [C.Tensor] [C.TensorVol] [D.Tensor] {X Y : C.Obj} {x y : D.Obj}
variable {p : Padder C true}
variable {F : AddFun C D} [F.Monoidal]

private def padPair (p : Padder C true) (F : AddFun C D) [F.Monoidal] :
    Pairing (F.comp (p.tens p).functor) (F.comp p.functor) (F.comp p.functor) :=
  F.pairing.comp (.tensBothRight p.1 p.1)

variable (l : (F.comp p.functor).Link X x) (m : (F.comp p.functor).Link Y y)

private theorem padPair_link : (padPair p F).link l m = l.padTens m := by
  apply Link.ext
  exact Obj.Iso.trans_assoc (F.mapIso (X.interchange Y p.1 p.1))
    (F.tensIso ..) (l.padRaw.iso.tens m.padRaw.iso)

variable [C.Full] [C.TensorFlat] [D.Full] [D.TensorVol] [F.Exact] [F.Vol]

section
variable {α : Type} [MeasurableSpace α]

omit [D.Tensor] [F.Monoidal] [D.TensorVol] in
private theorem padRaw_label {u : Label X.Cut α} {v : Label x.Cut α} (h : l.relLabel u v) :
    l.padRaw.relLabel (u.left p.1) v := by
  refine .of_ev fun s _ => ?_
  rw [Label.ev_left]
  exact (h.ev s).padRaw_true

private theorem pad_left {u : Label X.Cut α} {v : Label x.Cut α} (h : l.relLabel u v) :
    (l.padTens m).relLabel (u.left Y) (v.left y) := by
  refine .of_ev fun s _ => ?_
  rw [Label.ev_left, Label.ev_left]
  exact (h.ev s).padTens m.rel_top

private theorem pad_right {u : Label Y.Cut α} {v : Label y.Cut α} (h : m.relLabel u v) :
    (l.padTens m).relLabel (u.right X) (v.right x) := by
  refine .of_ev fun s _ => ?_
  rw [Label.ev_right, Label.ev_right]
  exact l.rel_top.padTens (h.ev s)

end

variable {K : Type} [Group K] [MeasurableSpace K] [StandardBorelSpace K]
variable [MeasurableMul₂ K] [MeasurableInv K]

private theorem pad_split (hs : F.MapsSplit K)
    {u : Label (X ⊗ₒ X).Cut K} {v : Label (x ⊗ₒ x).Cut K}
    (hu : u.IsCocycle) (h : (l.padTens l).relLabel u v) :
    v.IsSplit := by
  have hc := hu.slot (Slot.left X p.1)
  rw [Slot.left_tens_left_label] at hc
  have hr := (padRaw_label _ h).iso (l.rel_padTens_interchange l)
  rw [Label.iso_refl] at hr
  rw [← hr.eq]
  exact hs.link l.padRaw hc

private theorem pad_frame {a : ℕ}
    (hs : F.MapsSplit (Rot a)) (r : RotFrame a X) (hc : r.R.IsCocycle) :
    ∃ s : RotFrame a x, l.relLabel r.Y s.Y ∧ (l.padTens l).relLabel r.obs s.obs ∧
      s.R.IsSplit := by
  have hy := l.rel_label r.Y
  have ho := (l.padTens l).rel_label r.obs
  refine ⟨{ Y := l.label r.Y
            obs := (l.padTens l).label r.obs
            compact := hy.mass.symm ▸ r.compact
            indep := by
              rw [hy.mass]
              exact @r.indep
            fst := by
              have f := ho.map measurable_fst
              rw [r.fst] at f
              exact f.unique (pad_left _ _ hy)
            snd := by
              have f := ho.map (measurable_fst.comp measurable_snd)
              rw [Function.comp_def, r.snd] at f
              exact f.unique (pad_right _ _ hy) }, hy, ho, ?_⟩
  exact pad_split l hs hc (ho.map (measurable_snd.comp measurable_snd))

end

namespace OAI.NumberTheory.BSD.C11

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {X : E.M.Obj}

abbrev Easel.trail (e : Easel true E X) := E.old.comp e.pad.functor

abbrev Easel.route (e : Easel true E X) := (E.view.comp E.old).comp e.pad.functor

theorem Easel.linear_route (e : Easel true E X) :
    e.route.Linear E.kM.toScalars E.k.G.toScalars :=
  ((E.k.nG_linear.comp E.linear_lift).comp E.linear_old).comp (e.pad.linear E.kM)

namespace Focus

open LexMod C12.Recover

variable {a : ℕ} {s : StageSet a}

/-- Generic data after hoisting. -/
structure Hoist (g : Scene s X) (e : Easel true E X) where
  good : g.Good E.kM.toScalars
  n : LexMod s.S E.N
  exact_n : n.Exact
  fr : RotFrame a n.base
  u : Label n.base.Cut (Rot a)
  split : u.coboundary = fr.R
  trail : Link e.trail g.F n
  Y : (trail.link s.S.baseObj).relLabel g.fr.Y fr.Y
  obs : ((trail.link s.S.baseObj).padTens (trail.link s.S.baseObj)).relLabel g.fr.obs fr.obs

  F : LexMod s.S E.B.G
  exact_F : F.Exact
  gen : Link E.view n F
  link : Link e.route g.F F
  compat : link = LexMod.Link.comp gen trail
  H : LexMod s.T E.B.G
  exact_H : H.Exact
  link₂ : Link (e.tens e).route g.H H

  xp : XP₂ s.p s.q F F H
  base : (link₂.link s.T.baseObj).relIso
    ((link.link s.S.baseObj).padTens (link.link s.S.baseObj)) g.xp.base xp.base

theorem exists_hoist {g : Scene s X} (hg : g.Good E.kM.toScalars)
    (hs : E.old.MapsSplit (Rot a)) (e : Easel true E X) :
    Nonempty (Hoist g e) := by
  let trail := g.F.rootLink e.trail
  obtain ⟨fr, hy, ho, u, hu⟩ := pad_frame (trail.link s.S.baseObj) hs g.fr hg.cocycle
  let d := padPair e.pad (E.view.comp E.old)
  let link := g.F.rootLink e.route
  let gen : Link E.view _ _ := LexMod.Link.factor (P := e.trail) (Q := E.view) link trail
  let link₂ := g.H.rootLink (e.tens e).route
  refine ⟨{
    good := hg
    n := g.F.push e.trail
    exact_n := hg.exact.push _
    fr := fr
    u := u
    split := hu
    trail := trail
    Y := hy
    obs := ho
    F := g.F.push e.route
    exact_F := hg.exact.push _
    gen := gen
    link := link
    compat := (LexMod.Link.factor_comp (P := e.trail) (Q := E.view) link trail).symm
    H := g.H.push (e.tens e).route
    exact_H := hg.exact₂.push _
    link₂ := link₂
    xp := g.xp.pushPairAlong d link link link₂
    base := ?_
  }⟩
  rw [← padPair_link]
  exact (g.xp.pairRel_pushPairAlong d link link link₂).base

variable {g : Scene s X} {e : Easel true E X}

namespace Hoist

variable (l : Hoist g e)

abbrev core : Core E.B.G a where
  S := s.S
  T := s.T
  marks := s.marks
  p := s.p
  q := s.q
  lines := s.lines
  lines₂ := s.lines₂
  geometry := s.geometry
  N := E.N
  view := E.view
  n := l.n
  exact_n := l.exact_n
  pos := (l.trail.link s.S.baseObj).vol.symm ▸ l.good.pos
  fr := l.fr
  u := l.u
  split := l.split
  F := l.F
  l := l.gen
  H := l.H
  xp := l.xp
  exact_H := l.exact_H

theorem linear : l.F.IsLinear E.k.G.toScalars :=
  l.link.isLinear_of e.linear_route l.good.linear

theorem linear₂ : l.H.IsLinear E.k.G.toScalars :=
  l.link₂.isLinear_of (e.tens e).linear_route l.good.linear₂

abbrev baseLink : e.route.Link g.F.base l.F.base := l.link.link s.S.baseObj

abbrev baseLink₂ : (e.tens e).route.Link g.H.base l.H.base := l.link₂.link s.T.baseObj

theorem link_eq (U : s.S.Obj) :
    l.link.link U = (l.gen.link U).comp (l.trail.link U) := by
  rw [l.compat]
  exact LexMod.Link.comp_link l.gen l.trail U

theorem map_Y : l.baseLink.relLabel g.fr.Y l.core.Y := by
  unfold baseLink
  rw [l.link_eq]
  exact l.Y.trans ((l.gen.link s.S.baseObj).rel_label l.fr.Y)

theorem map_obs : (l.baseLink.padTens l.baseLink).relLabel g.fr.obs l.core.obs := by
  unfold baseLink
  have b : l.link.link s.S.baseObj = l.core.l₀.padComp (l.trail.link s.S.baseObj) := l.link_eq _
  rw [b, ← AddFun.Link.tens_comp_padTens]
  exact l.obs.trans ((l.core.l₀.tens l.core.l₀).rel_label l.fr.obs)

theorem map_obs₂ : l.baseLink₂.relLabel g.obs l.core.obs₂ :=
  l.map_obs.iso l.base.symm

theorem act : l.F.Act l.core.Y :=
  l.good.act.link_rel l.link l.map_Y

theorem act₂ : l.H.Act l.core.obs₂ :=
  l.good.act₂.link_rel l.link₂ l.map_obs₂

/-! ## Base retractions -/

def incl : l.F.base ⟶ₒ e.y := l.baseLink.map e.all g.incl

def proj : e.y ⟶ₒ l.F.base := e.all.map l.baseLink g.proj

theorem map_incl : l.baseLink.relHom e.all g.incl l.incl := l.baseLink.rel_map e.all _

theorem map_proj : e.all.relHom l.baseLink g.proj l.proj := e.all.rel_map l.baseLink _

theorem proj_incl : l.proj ∘ₒ l.incl = l.F.base.id := by
  have h := l.map_proj.comp l.map_incl
  rw [l.good.split] at h
  exact h.unique l.baseLink.rel_id

/-- Inclusion lifts out of n. -/
theorem exists_incl :
    ∃ f, l.core.l₀.relHom e.gen f l.incl := by
  refine ⟨(l.trail.link s.S.baseObj).map e.via g.incl, ?_⟩
  unfold incl baseLink
  rw [l.link_eq]
  exact (AddFun.Link.comp_map ..).symm

theorem exists_proj :
    ∃ f, e.gen.relHom l.core.l₀ f l.proj := by
  refine ⟨e.via.map (l.trail.link s.S.baseObj) g.proj, ?_⟩
  unfold proj baseLink
  rw [l.link_eq]
  exact (AddFun.Link.comp_map ..).symm

theorem map_incl₂ : l.baseLink₂.relHom (e.tens e).all g.incl₂
    ((l.incl ⊗ₕ l.incl) ∘ₒ l.xp.base.hom) := by
  rw [e.all_tens]
  exact (l.map_incl.padTens l.map_incl).comp l.base.hom

theorem map_proj₂ : (e.tens e).all.relHom l.baseLink₂ g.proj₂
    (l.xp.base.symm.hom ∘ₒ (l.proj ⊗ₕ l.proj)) := by
  rw [e.all_tens]
  exact l.base.symm.hom.comp (l.map_proj.padTens l.map_proj)

end Hoist
end Focus
end OAI.NumberTheory.BSD.C11

end

/-! ## Tests on the realized families -/

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness Stage Obj MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11.Focus
open Palette Deck Screen C12.Recover AC

private theorem neutral_retract {A : AC} {x y : A.G.Obj} {m : A.Form x} {n : A.Form y}
    {i : x ⟶ₒ y} {p : y ⟶ₒ x} (hi : m.Integral n i) (hp : n.Integral m p)
    (s : p ∘ₒ i = x.id) (hn : n.bundle.Neutral) :
    m.bundle.Neutral := by
  have ei := hi.embeds hp s
  have ep := hp.projects hi s
  have top : m.deg ⊤ = m.mass := m.bundle.deg_top
  have k := ep.strict.balance
  rw [Hom.range_eq_top.mpr ep.surjective, top, show n.mass = 0 from hn.mass_zero,
    WithBot.coe_zero] at k
  have g : ∀ U, m.deg U ≤ 0 := fun U => (ei.deg_map U).ge.trans (hn.deg_nonpos _)
  have a : 0 ≤ (m.mass : WithBot ℝ) := k.ge.trans
    (add_le_of_nonpos_left (hn.deg_nonpos _))
  rw [Bundle.neutral_iff]
  refine ⟨?_, g⟩
  exact WithBot.coe_eq_coe.mp ((top.symm.trans_le (g _)).antisymm a)

/-! ## Unary prefix -/

private theorem restrict_bound
    {A B C : Type*} [HeckeWeil.AR.RankLat A] [HeckeWeil.AR.RankLat B] [HeckeWeil.AR.RankLat C]
    {d : Degree A} {h v : Degree B} {f g : Degree C} {i : A → B}
    {a b : A} {defect : B → ℝ} {u : C → B}
    (test : Recognize d i defect h v)
    (ha : d.reg a) (hb : d.reg b) (ab : a ≤ b)
    (hf : h.Crops u f 0) (hg : v.Crops u g 0)
    (ch : h.Closed) (cv : v.Closed)
    (lo : u ⊥ = i a) (hi : u ⊤ = i b)
    {r : ℝ} {j : C} (fs : j = f.strict r) (fw : j = f.weak r)
    (gs : j = g.strict r) (gw : j = g.weak r) (clear : defect (u j) = 0) :
    f.call r ≤ d.callBetween a b r := by
  have t := test _ _ ha hb ab (r - 0)
  dsimp only at t
  rw [← lo, ← hi, ← hf.call, ← hf.strictBetween ch f.reg_bot bot_le,
    ← hf.weakBetween ch f.reg_bot bot_le, ← hg.strictBetween cv g.reg_bot bot_le,
    ← hg.weakBetween cv g.reg_bot bot_le] at t
  change u (f.strict r) = u (f.weak r) →
    u (f.strict r) = u (g.strict r) →
    u (f.strict r) = u (g.weak r) →
    defect (u (f.strict r)) = 0 → _ at t
  rw [← fs, ← fw, ← gs, ← gw, sub_zero] at t
  exact t rfl rfl rfl clear

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {X : E.M.Obj} {R : (sheets X).Domain}

/-- Unary shared-prefix comparison for realizations at the same index
and carrier. -/
def Sees (d : Chart R.palette) (e : Easel true E X) (L P : E.B.Form e.y) : Prop :=
  ∀ {Y : E.M.Obj} {N : E.N.Obj} {y : E.B.G.Obj}
    (m : e.trail.Link Y N) (g : E.view.Link N y)
    (j : e.route.Link Y y), j = g.comp m →
    ∀ (w : R.Win Y) (M Q : E.B.Form y),
    Traced e.all L j w M → Traced e.all P j w Q →
    ∀ (r : ℝ) (U : N.Cut),
    g.cut U = M.D.strict r → g.cut U = M.D.weak r →
    g.cut U = Q.D.strict r → g.cut U = Q.D.weak r →
    M.D.call r ≤ (d.d w.expr).call r

variable {e : Easel true E X}

theorem Sees.windows (c : Chart (sheets X)) (h : R ≤ c.domain) {L P : E.B.Form e.y}
    (test : ∀ s : Sheet X, Recognize (c.d s) (e.sheet s).image (e.sheet s).gen.defect
      (L.copies s.idx).D (P.copies s.idx).D) :
    Sees (c.windows h) e L P := by
  intro Y N y m g j comp w M Q hm hq r U hs hw hs' hw'
  rw [Chart.windows_d, Chart.window_call]
  have cm := Form.Restricts.crops hm
  have cq := Form.Restricts.crops hq
  rw [paneQ, ← e.all_sheet] at cm cq
  refine restrict_bound (test (pane w)) (h _ _ w.bot) (h _ _ w.top)
    (w.q.pull_mono bot_le) cm cq (Form.closed_D _) (Form.closed_D _)
    (AddFun.Link.subquot_pull_bot ..) (AddFun.Link.subquot_pull_top ..)
    hs hw hs' hw' ?_
  -- This interval identification respects lifting from N.
  rw [comp, Easel.all, AddFun.Link.comp_subquot, AddFun.Link.subquot_pull,
    AddFun.Link.defect_cut]

variable {a : ℕ} {s : StageSet a} {g : Scene s X} {r : g.F.Rep R}
variable {d : Chart R.palette}

namespace Hoist

variable (l : Hoist g e)

theorem compare {L P : E.B.Form e.y}
    (test : Sees d e L P)
    (front : g.Front d r 1)
    {m n : BLex.Form E.B l.F}
    (hm : TracedFamily e.all L l.link r m)
    (hn : TracedFamily e.all P l.link r n) :
    l.core.Compare m n := by
  intro t b i _ _ _ hs hw hs' hw'
  let U : s.S.Obj := .ofVB (s.theta t).vb
  have bound := test (l.trail.link U) (l.gen.link U) (l.link.link U) (l.link_eq U)
    (r.obj U) _ _ (hm U) (hn U) b i hs hw hs' hw'
  refine bound.trans_eq ?_
  refine ((front.reads t).call b).trans ?_
  have mass : (g.F.label g.fr.Y U).mass = l.core.Y.mass :=
    (l.good.act.label_mass_of_rank_one (l.good.exact.homRank s.lines)
      (by simp [U])).trans l.map_Y.mass.symm
  rw [← mass]

/-! ## Unary bases -/

/-- Common retraction at the base. -/
structure Dock (L : E.B.Form e.y) (m : BLex.Form E.B l.F) : Prop where
  incl : m.base.Integral L l.incl
  proj : L.Integral m.base l.proj

variable {l} in
theorem Dock.neutral {L : E.B.Form e.y} {m : BLex.Form E.B l.F}
    (h : l.Dock L m) (hl : L.bundle.Neutral) :
    m.base.bundle.Neutral :=
  neutral_retract h.incl h.proj l.proj_incl hl

theorem dock {L : E.B.Form e.y} {q : ℍ} (fit : Fits d e.all L) (h : g.Front d r q)
    {m : BLex.Form E.B l.F} (hm : TracedFamily e.all L l.link r m) :
    l.Dock L m where
  incl := fit.integral (hm _) (traced_one ..) l.map_incl h.proper.incl
  proj := fit.integral (traced_one ..) (hm _) l.map_proj h.proper.proj

variable {f : Facet}

/-- Decorated common retraction. -/
structure Holds (L : E.toScreen.Rep f e.y) (M : E.toScreen.Rep f l.F.base) : Prop where
  incl : M.Good L l.incl
  proj : L.Good M l.proj

theorem holds [DiagramAPI] {c : f.Zs I G → Chart R.palette} {z : f.Zs I G → ℍ}
    {L : E.toScreen.Rep f e.y} {b : I → ℝ}
    (showing : Displays c e.all L) (h : ∀ p, g.Front (c p) r (z p))
    {t : (E.toScreen.decor f b).Lift l.F} (ht : GlazedFamily e.all L l.link r t) :
    l.Holds L (t.rep s.S.baseObj) where
  incl := showing.good (ht _) (glazed_one ..) l.map_incl fun p => (h p).proper.incl
  proj := showing.good (glazed_one ..) (ht _) l.map_proj fun p => (h p).proper.proj

/-! ## Mixed pairs -/

theorem tens_split :
    (l.proj ⊗ₕ l.proj) ∘ₒ (l.incl ⊗ₕ l.incl) = (l.F.base ⊗ₒ l.F.base).id := by
  rw [Hom.tens_comp_tens, l.proj_incl, id_tens_id]

variable {T : (sheets (X ⊗ₒ X)).Domain} {b : g.H.Rep T}
variable {c : Chart T.palette} {z z' : ℍ}

section
variable {L L' : E.B.Form e.y} {m m' : BLex.Form E.B l.F}

private theorem on_base (left : l.Dock L m) (right : l.Dock L' m')
    (fit : Fits c (e.tens e).all (L.tens L'))
    (pair : g.Pair c b z z')
    {n : BLex.Form E.B l.H}
    (hn : TracedFamily (e.tens e).all (L.tens L') l.link₂ b n) :
    n.base.transport l.xp.base = m.base.tens m'.base := by
  rw [Form.transport_eq_iff]
  constructor
  · have i := fit.integral (hn _) (traced_one ..) l.map_incl₂ pair.proper.incl
    have h := (left.proj.tens right.proj).comp i
    rwa [← Hom.assoc, l.tens_split, Hom.id_comp] at h
  · have p := fit.integral (traced_one ..) (hn _) l.map_proj₂ pair.proper.proj
    have h := p.comp (left.incl.tens right.incl)
    rwa [Hom.assoc, l.tens_split, Hom.comp_id] at h

theorem exists_pairTest (left : l.Dock L m) (right : l.Dock L' m')
    (fit : Fits c (e.tens e).all (L.tens L'))
    (pair : g.Pair c b z z') :
    ∃ n, l.core.PairTest z z' m m' n := by
  obtain ⟨n,hn,ex⟩ := fit.family l.link₂ pair.proper.valid
  refine ⟨n, l.on_base left right fit pair hn, ex, ?_⟩
  intro t t' S hS
  let U : s.T.Obj := .ofVB (s.theta₂ t t').vb
  have hs : g.H.HomRank := l.good.exact₂.homRank s.lines₂
  have hr := l.good.act₂.label_link_rel hs (l.exact_H.homRank s.lines₂) l.link₂ l.map_obs₂ U
  change (n.obj U).D.d ((l.H.label l.core.obs₂ U).ev S) = _
  rw [← (hr.ev S).eq]
  refine ((fit.forward (hn U)).d ((pair.reads t t').reg S)).trans
    (((pair.reads t t').d hS).trans ?_)
  have mass : (g.H.label g.obs U).mass = l.core.obs₂.mass :=
    (l.good.act₂.label_mass_of_rank_one hs (by simp [U])).trans l.map_obs₂.mass.symm
  rw [← mass]

end

theorem obs_good [DiagramAPI]
    {L L' : E.toScreen.Rep f e.y} {M M' : E.toScreen.Rep f l.F.base}
    (left : l.Holds L M) (right : l.Holds L' M')
    {c : f.Zs I G → Chart T.palette} {z z' : f.Zs I G → ℍ}
    (showing : Displays c (e.tens e).all (L.tens L'))
    (pair : ∀ p, g.Pair (c p) b (z p) (z' p)) (S) :
    (M.tens M').Good (M.tens M') (l.core.obs.proj S) := by
  have w := glazed_one T (e.tens e).all (L.tens L')
  have k := showing.good w w
    (l.map_incl₂.comp ((l.map_obs₂.proj S).comp l.map_proj₂))
    (fun p => (pair p).proper.incl.comp
      (((pair p).proper.cells S).comp (pair p).proper.proj))
  have h := ((left.proj.tens right.proj).comp k).comp (left.incl.tens right.incl)
  have eq : l.core.obs₂ = l.core.obs.iso l.xp.base.symm := rfl
  rw [eq, Label.proj_iso, Iso.symm_symm] at h
  simp only [Hom.assoc, l.tens_split, Hom.comp_id, Iso.hom_symm_comp] at h
  rwa [← Hom.assoc, l.tens_split, Hom.id_comp,
    ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp] at h

end Hoist
end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11.Focus
open Palette Deck Screen C12.Recover AC

/-! ## All programs -/

variable {G : PhaseGroup} {D : Deck G} {I : Type} {E : D.Shop I}
variable {X : E.M.Obj} {R : (sheets X).Domain}
variable {T : (sheets (X ⊗ₒ X)).Domain}

/-- Spectator at the ambient level. -/
def silence (e : Easel true E X) (f : Facet) : E.toScreen.Rep f e.y :=
  (E.neut f e.n).rebase e.gen.iso

/-- Window comparison input needed on each realized program. -/
structure Beam (c : ℍ → Chart R.palette) (d : ℍ → ℍ → Chart T.palette)
    (e : Easel true E X) (L : (p : Program) → E.toScreen.Rep p.f e.y) : Prop where
  valid (p) : ∃ b, (L p).Valid b
  shows (p : Program) : Displays (fun z => c (p.q E.u z)) e.all (L p)
  neutral (p z) : ((L p).form z).bundle.Neutral
  pairs (p p' : Program) (z z') :
    Fits (d (p.q E.u z) (p'.q E.u z')) (e.tens e).all
      (((L p).form z).tens ((L p').form z'))
  spectator (p : Program) :
    Displays (fun z => d (p.q E.u z) 0) (e.tens e).all ((L p).tens (silence e p.f))
  sees :
    Sees (c 1) e ((L (.one .hor)).form 1) ((L (.one .ver)).form 1)

variable {c : ℍ → Chart R.palette} {d : ℍ → ℍ → Chart T.palette} {e : Easel true E X}
variable {L : (p : Program) → E.toScreen.Rep p.f e.y}

variable {a : ℕ} {s : StageSet a} {g : Scene s X} {r : g.F.Rep R} {r' : g.H.Rep T}

namespace Hoist
variable (l : Hoist g e) (f : Facet)

/-- Spectator realized on hoisted base. -/
def spect : E.toScreen.Rep f l.F.base :=
  (E.neut f l.n.base).rebase l.core.l₀.iso

theorem valid_spect : (l.spect f).Valid 0 := (E.valid_neut ..).rebase _

variable [DiagramAPI]

theorem spect_neutral (z : f.Zs I G) :
    ((E.push f 0 z).map (l.valid_spect f).mark).form.bundle.Neutral := by
  rw [Screen.push_form, Rep.Valid.form_rep_mark]
  exact ((l.spect f).bundle z).form_neutral.mpr
    ((E.neutral_neut f l.n.base z).transport l.core.l₀.iso)

theorem spect_u (t : Set (Rot a)) :
    (l.valid_spect f).mark.Allows (l.valid_spect f).mark (l.core.U.proj t) := by
  rw [Rep.Valid.allows_mark]
  exact E.good_neut_rel f ((l.core.l₀.rel_label l.u).proj t)

theorem spect_holds : l.Holds (silence e f) (l.spect f) :=
  ⟨E.good_neut_rel f l.exists_incl.choose_spec,
   E.good_neut_rel f l.exists_proj.choose_spec⟩

variable (beam : Beam c d e L) (front : ∀ u, g.Front (c u) r u)
variable (pair : ∀ u v, g.Pair (d u v) r' u v)
include beam front pair

/-- Decorated test. Keep also the window realization at each
rotation for the shared-prefix and mixed-pair comparisons. -/
theorem run (p : Program) :
    ∃ run : Run E.toScreen l.core p.f,
      ∀ z, TracedFamily e.all ((L p).form z) l.link r (run.d.turn z) := by
  obtain ⟨b,hb⟩ := beam.valid p
  obtain ⟨t,ht⟩ := (beam.shows p).family hb l.link
    (fun z => (front (p.q E.u z)).proper.valid)
  refine ⟨{
    b := b
    d := t
    neutral := fun z =>
      (l.dock (beam.shows p z).toFits (front _) (ht.traced z)).neutral (beam.neutral p z)
    w := (l.valid_spect p.f).mark
    neutral_spec := l.spect_neutral p.f
    allows_u := l.spect_u p.f
    allows_obs := ?_ }, fun z => ht.traced z⟩
  have h := l.obs_good
    (l.holds (beam.shows p) (fun _ => front _) ht)
    (l.spect_holds p.f) (beam.spectator p)
    (fun z => pair (p.q E.u z) 0)
  intro S
  dsimp only
  have m : t.base = (t.rep_valid s.S.baseObj).mark := (t.mark_rep _).symm
  rw [m, Screen.tensor_mark, Rep.Valid.allows_mark]
  exact h S

include l in
theorem realize : Nonempty (Realization E.toScreen a) := by
  choose run hr using l.run beam front pair
  have h (p : Program) (z) : l.Dock ((L p).form z) ((run p).d.turn z) :=
    l.dock (beam.shows p z).toFits (front _) (hr p z)
  exact ⟨{
    c := l.core
    linear := l.linear
    act := l.act₂
    run := run
    pair p p' z z' := l.exists_pairTest (h p z) (h p' z') (beam.pairs ..) (pair ..)
    compare := l.compare beam.sees (front 1) (hr _ _) (hr _ _) }⟩

end Hoist

theorem Beam.realize [DiagramAPI] (beam : Beam c d e L)
    (hs : E.old.MapsSplit (Rot a))
    (good : g.Good E.kM.toScalars)
    (front : ∀ u, g.Front (c u) r u)
    (pair : ∀ u v, g.Pair (d u v) r' u v) :
    Nonempty (Realization E.toScreen a) :=
  (exists_hoist good hs e).elim fun l => l.realize beam front pair

end OAI.NumberTheory.BSD.C11.Focus
