module

public import OAI.NumberTheory.BSD.C11.H.Forward
public import OAI.NumberTheory.BSD.C10.Spot.Restricts
public import OAI.NumberTheory.BSD.C11.A.Twin.Copies
public import OAI.NumberTheory.BSD.C11.C.Lift.Rep
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.Diag.RestrictsOps
import OAI.NumberTheory.BSD.C10.Spot.CertF
import OAI.NumberTheory.BSD.C06.Decor.StrictOps
import OAI.NumberTheory.BSD.C11.A.Twin.EaselAPI
import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
import OAI.NumberTheory.BSD.C06.Lex.Push

/-!
# Hoisting window presentations and their arrows to bundle forms

An exact additive functor on generic categories carries each window to a
subquotient of a sheet. We realize sheets by copies of a fixed form.
`Traced` says an evaluated form is realized by a given window this way;
`Fits` says all windows are realized, with agreement on each regular cut.
This follows if there is agreement on all sheets, and then graph tests
in the window charts give integrality, embeddings and projections on
these realizations. Thus exact families realized by windows (Rep) hoist
to exact BLex families.

Finally `Displays` is the diagram version of `Fits`, requiring witnesses.
Here we fix a chart for each rotation. A window thus gives a decorated
realization invariant in the sense that this one and the same window
maps to the prescribed forms at all rotations, and `Displays.family`
lifts a whole family so represented to a diagram family.

See also `Displays.good`, applicable beyond the arrows of that family.
In particular if a window is integrally retracted from the full carrier,
its realized diagram is itself a retract. We even apply `Displays.good`
in a special spectator situation where the decorated tensor-product
realization gives `Displays` and we test a base projector.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.C11.Focus
open Palette

section
/-! ## Image subquotients -/

variable {C D : Stage} {X Y Z : C.Obj} {x y z : D.Obj} {F : AddFun C D}
variable (l : F.Link X x) (m : F.Link Y y) (n : F.Link Z z)
variable {R : (sheets X).Domain}

abbrev pane (w : R.Win Y) : Sheet X := w.x

private theorem rel_pair (s t : Sheet X) :
    (l.copy (s.pair t)).relIso ((l.copy s).prod (l.copy t))
      (.refl _) (x.copiesSum s.idx t.idx) := by
  apply AddFun.Link.rel_into_prod
  · apply AddFun.Link.rel_into_copy
    intro i
    have he : s.coord i ∘ₒ fst _ _ = (s.pair t).coord (.inl i) :=
      (Hom.ext (Sheet.coord_pair_inl _ _ _)).symm
    rw [Iso.refl_hom, Hom.comp_id, he]
    exact l.rel_copy_coord (s.pair t) (.inl i)
  · apply AddFun.Link.rel_into_copy
    intro i
    have he : t.coord i ∘ₒ snd _ _ = (s.pair t).coord (.inr i) :=
      (Hom.ext (Sheet.coord_pair_inr _ _ _)).symm
    rw [Iso.refl_hom, Hom.comp_id, he]
    exact l.rel_copy_coord (s.pair t) (.inr i)

variable [F.LExact] [F.RExact]

def paneQ (w : R.Win Y) : (D.copies (pane w).idx x).Subquot y :=
  (l.copy (pane w)).subquot m w.q

theorem paneQ_pair (w : R.Win Y) (v : R.Win Z) :
    paneQ l (m.prod n) (w.pair v) =
      (Subquot.iso (x.copiesSum (pane w).idx (pane v).idx)).trans
        ((paneQ l m w).prod (paneQ l n v)) :=
  (rel_pair l (pane w) (pane v)).subquot.trans
    (((l.copy (pane w)).rel_subquot m w.q).prod ((l.copy (pane v)).rel_subquot n v.q))

variable (R) in
theorem paneQ_one :
    paneQ l l (.full R (.one X)) = Subquot.iso (x.copiesUnique Unit) :=
  l.rel_copy_one.subquot

end

theorem windowPair_degree {C : Stage} [C.Full] {P : Palette C}
    {R : P.Domain} (D : Chart R.palette)
    {Y Z : C.Obj} (w : R.Win Y) (v : R.Win Z) :
    D.d (w.pair v).expr = D.paired w.expr v.expr := by
  apply Degree.extd_ext
  intro U
  rw [Chart.paired, Degree.extd_pull]
  have e : (R.palette.pairIso w.expr v.expr).symm = Iso.refl _ := Iso.symm_refl _
  rw [e, Iso.cut_refl]; rfl

open AC
variable {A : AC}

theorem copiesSum_form {x : A.G.Obj} (L : A.Form x)
    (ι κ : Type) [Finite ι] [Finite κ] :
    (L.copies (ι ⊕ κ)).transport (x.copiesSum ι κ) = (L.copies ι).prod (L.copies κ) := by
  apply Form.transport_eq_of_integral
  · apply Form.integral_prod_iff.mpr
    exact ⟨Form.integral_pi_iff.mpr (fun i => Form.integral_eval (fun _ : ι ⊕ κ => L) (.inl i)),
      Form.integral_pi_iff.mpr (fun i => Form.integral_eval (fun _ : ι ⊕ κ => L) (.inr i))⟩
  · let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    rw [Form.mass_prod, Form.mass_pi, Form.mass_pi, Form.mass_pi, Fintype.sum_sum_type]

private theorem form_graph {x y : A.G.Obj} (L : A.Form x) (M : A.Form y) (f : x ⟶ₒ y) :
    L.Integral M f ↔ (L.prod M).D.extd f.graph = L.D.extd ⊤ := by
  have h : (L.bundle ×ᵦ M.bundle).form = L.prod M := by
    rw [Bundle.prod_form, L.bundle_form, M.bundle_form]
  rw [← h, Bundle.form_D, L.D_eq, Bundle.extd_D, Bundle.extd_D, Bundle.deg_top]
  exact Bundle.integral_iff_graph ..

theorem spanPre {C : Stage} {X X' Y : C.Obj} (q : X.Subquot Y) (e : X' ≅ₒ X) :
    ((Subquot.iso e).trans q).Span (e.symm.hom ∘ₒ q.incl) q.proj := by
  refine ⟨e.symm.injective.comp q.incl_injective, fun a b => ?_⟩
  rw [Subquot.trans_r]
  simp only [Subquot.iso_r, exists_eq_left']
  refine (q.canonical.iff _ _).trans ?_
  refine exists_congr fun z => and_congr_left fun _ => ?_
  exact ⟨fun h => (congrArg e.symm h).trans (e.symm_apply_apply a),
    fun h => (e.apply_symm_apply (q.incl z)).symm.trans (congrArg e h)⟩

section

/-! ## Form restrictions

Parallel to C12 Diag Restricts.
-/

open Function
variable {X X' Y Y' Z : A.G.Obj} {q : X.Subquot Y}
variable {L : A.Form X} {L' : A.Form X'} {M : A.Form Y}

private theorem viaIso {e : X ≅ₒ Y} (h : L.transport e = M) :
    L.Restricts M (.iso e) := by
  subst M
  exact .of_span (Subquot.span_epi ..) (.id L) (L.projects_transport e)

private theorem viaPre {e : X' ≅ₒ X} (he : L'.transport e = L) (h : L.Restricts M q) :
    L'.Restricts M ((Subquot.iso e).trans q) := by
  subst L
  obtain ⟨_, i, p⟩ := h
  exact .of_span (spanPre ..) ((L'.embeds_transport_symm e).comp i) p

private theorem viaProd {q' : X'.Subquot Y'} {M' : A.Form Y'}
    (h : L.Restricts M q) (h' : L'.Restricts M' q') :
    (L.prod L').Restricts (M.prod M') (q.prod q') := by
  obtain ⟨_, i, p⟩ := h
  obtain ⟨_, i', p'⟩ := h'
  exact .of_span (q.canonical.prod q'.canonical) (i.prodMap i') (p.prodMap p')

private theorem exists_embeds {f : Y ⟶ₒ X} (hg : L.Good f.range) (hf : Injective f) :
    ∃ M, Form.Embeds M L f := by
  let B := L.bundle
  let K := (B.sub f.range hg).form
  have i : K.Embeds L f.range.incl := by
    have h := (B.incl f.range hg).form_strict_iff.mpr (B.isStrict_incl hg)
    rw [show B.form = L from L.bundle_form] at h
    exact ⟨h, f.range.incl_injective⟩
  let e := f.subIso hf rfl
  refine ⟨K.transport e.symm, ?_⟩
  have he := i.comp (K.embeds_transport_symm e.symm)
  have eq : f.range.incl ∘ₒ e.hom = f := Hom.ext (f.incl_subIso hf rfl)
  rwa [Iso.symm_symm, eq] at he

private theorem exists_projects {f : X ⟶ₒ Y} (hg : L.Good f.ker) (hf : Surjective f) :
    ∃ M, L.Projects M f := by
  let B := L.bundle
  let K := (B.quot f.ker hg).form
  have p : L.Projects K f.ker.proj := by
    have h := (B.proj f.ker hg).form_strict_iff.mpr (B.isStrict_proj hg)
    rw [show B.form = L from L.bundle_form] at h
    exact ⟨h, f.ker.proj_surjective⟩
  let e := f.quotIso hf rfl
  refine ⟨K.transport e, ?_⟩
  have he := (K.projects_transport e).comp p
  have eq : e.hom ∘ₒ f.ker.proj = f := Hom.ext (f.quotIso_proj hf rfl)
  rwa [eq] at he

private theorem exists_restricts (hb : L.Good (q.pull ⊥)) (ht : L.Good (q.pull ⊤)) :
    ∃ M, L.Restricts M q := by
  rw [Subquot.pull, Hom.comap_top, Hom.map_top] at ht
  obtain ⟨K,i⟩ := exists_embeds ht q.incl_injective
  rw [Subquot.pull, i.good_map, Hom.comap_bot] at hb
  obtain ⟨M,p⟩ := exists_projects hb q.proj_surjective
  exact ⟨M,K,i,p⟩

end

/-! ## Realization of windows -/

variable {C : Stage} {F : AddFun C A.G} [F.LExact] [F.RExact]
variable {X Y Z : C.Obj} {x y z : A.G.Obj}
variable {R : (sheets X).Domain}

def Traced (l : F.Link X x) (L : A.Form x)
    (m : F.Link Y y) (w : R.Win Y) (M : A.Form y) : Prop :=
  (L.copies (pane w).idx).Restricts M (paneQ l m w)

variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}
variable {L : A.Form x} {M : A.Form y} {N : A.Form z}
variable {w : R.Win Y} {v : R.Win Z}


theorem traced_one (R : (sheets X).Domain) (l : F.Link X x) (L : A.Form x) :
    Traced l L l (.full R (.one X)) L := by
  rw [Traced, paneQ_one]
  exact viaIso (Form.transport_piOne (fun _ : Unit => L))

theorem Traced.pair (h : Traced l L m w M) (k : Traced l L n v N) :
    Traced l L (m.prod n) (w.pair v) (M.prod N) := by
  rw [Traced, paneQ_pair]
  exact viaPre (copiesSum_form L ..) (viaProd h k)

variable [C.Full]

/-- Realization and degree agreement on all regular cuts. -/
structure Fits (d : Chart R.palette) (l : F.Link X x) (L : A.Form x) : Prop where
  realized {Y : C.Obj} {y : A.G.Obj} (m : F.Link Y y) (w : R.Win Y) :
    ∃ M, Traced l L m w M
  forward {Y : C.Obj} {y : A.G.Obj} {m : F.Link Y y} {w : R.Win Y} {M : A.Form y} :
    Traced l L m w M → (d.d w.expr).Forward M.D m.cut

namespace Fits

theorem windows (d : Chart (sheets X)) (g : R ≤ d.domain)
    (h : ∀ s : Sheet X, (d.d s).Forward (L.copies s.idx).D (l.copy s).cut) :
    Fits (d.windows g) l L where
  realized m w := by
    apply exists_restricts
    · rw [paneQ, AddFun.Link.subquot_pull_bot]
      exact (h _).reg (g _ _ w.bot)
    · rw [paneQ, AddFun.Link.subquot_pull_top]
      exact (h _).reg (g _ _ w.top)
  forward {Y y m w M} hm := by
    have c := Form.Restricts.crops hm
    have hr {U} (hu : (d.window g w).reg U) : M.D.reg (m.cut U) := by
      rw [← c.reg_iff, paneQ, AddFun.Link.subquot_pull]
      exact (h _).reg hu
    rw [d.windows_d]
    refine ⟨fun hu => hr hu, fun {U} hu => ?_⟩
    rw [c.d_eq (hr hu), d.d_window g w hu, paneQ, AddFun.Link.subquot_pull,
      AddFun.Link.subquot_pull_bot, (h _).d hu, (h _).d (g _ _ w.bot), zero_mul, add_zero]

variable {d : Chart R.palette}
variable (h : Fits d l L)
include h

theorem top (hw : Traced l L m w M) :
    M.D.extd ⊤ = (d.d w.expr).extd ⊤ := by
  rw [← m.rel_top.eq]
  exact (h.forward hw).extd (Degree.reg_top _)

variable {f : Y ⟶ₒ Z} {k : y ⟶ₒ z}

theorem integral (hw : Traced l L m w M) (hv : Traced l L n v N)
    (hr : m.relHom n f k) (hf : d.Integral w.expr v.expr f) :
    M.Integral N k := by
  have hwv := h.forward (hw.pair hv)
  rw [windowPair_degree] at hwv
  rw [form_graph, ← hr.graph.eq, hwv.extd hf.rational, h.top hw]
  exact hf

private theorem strict (hw : Traced l L m w M) (hv : Traced l L n v N)
    (hr : m.relHom n f k) (hf : d.Integral w.expr v.expr f)
    (eq : (d.d w.expr).extd ⊤ = (d.d w.expr).extd f.ker + (d.d v.expr).extd f.range) :
    M.IsStrict N k := by
  refine ⟨h.integral hw hv hr hf, ?_⟩
  have e : M.D.extd ⊤ = M.mass := M.bundle.deg_top
  rw [← M.extd_D, ← N.extd_D, ← hr.ker.eq, ← hr.range.eq,
    (h.forward hw).extd hf.reg_ker, (h.forward hv).extd hf.reg_range,
    ← e, h.top hw, eq]

theorem embeds (hw : Traced l L m w M) (hv : Traced l L n v N)
    (hr : m.relHom n f k) (hf : d.SatMono w.expr v.expr f) :
    M.Embeds N k :=
  ⟨h.strict hw hv hr hf.integral (by
    rw [Hom.ker_eq_bot.mpr hf.injective, Degree.extd_bot, zero_add, hf.eq]),
    hr.injective hf.injective⟩

theorem projects (hw : Traced l L m w M) (hv : Traced l L n v N)
    (hr : m.relHom n f k) (hf : d.StrictEpi w.expr v.expr f) :
    M.Projects N k :=
  ⟨h.strict hw hv hr hf.integral (by
    rw [Hom.range_eq_top.mpr hf.surjective, hf.eq]),
    hr.surjective hf.surjective⟩

end Fits

/-! ## Lifting exact families -/

variable {S : LexChart} {G : LexMod S C} {H : LexMod S A.G}

def TracedFamily (l : F.Link X x) (L : A.Form x) (j : LexMod.Link F G H)
    (r : G.Rep R) (t : BLex.Form A H) : Prop :=
  ∀ U, Traced l L (j.link U) (r.obj U) (t.obj U)

theorem Fits.family {d : Chart R.palette} (h : Fits d l L)
    (j : LexMod.Link F G H) {r : G.Rep R} (hr : r.Valid d) :
    ∃ t, TracedFamily l L j r t ∧ t.Exact := by
  choose M hm using fun U => h.realized (j.link U) (r.obj U)
  let t : BLex.Form A H := {
    obj := M
    map_integral U V f :=
      h.integral (hm U) (hm V) (j.rel_mapObj ..) (hr.integral ..)
    map_embeds U V _ _ _ s :=
      h.embeds (hm U) (hm V) (j.rel_mapObj ..) (hr.satMono _ _ s.inj) }
  refine ⟨t, hm, fun _ => LexMod.acyclic_of_surj fun V W _ _ s => ?_⟩
  exact (h.projects (hm (.ofVB V)) (hm (.ofVB W)) (j.rel_mapObj ..)
    (hr.strictEpi _ _ s.surj)).surjective_lift

end OAI.NumberTheory.BSD.C11.Focus

namespace OAI.NumberTheory.BSD.C11.Focus

/-! ## Diagram version -/

open Deck Screen AC Palette

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {C : Stage} {F : AddFun C s.B.G} [F.LExact] [F.RExact]
variable {X Y Z : C.Obj} {x y z : s.B.G.Obj}
variable {R : (sheets X).Domain}

abbrev repeatRep (L : s.Rep f x) (ι : Type) [Finite ι] := Rep.pi (fun _ : ι => L)

def Glazed (l : F.Link X x) (L : s.Rep f x)
    (m : F.Link Y y) (w : R.Win Y) (M : s.Rep f y) : Prop :=
  (repeatRep L (pane w).idx).Restricts M (paneQ l m w)

variable {l : F.Link X x} {m : F.Link Y y} {n : F.Link Z z}
variable {L : s.Rep f x} {M : s.Rep f y} {N : s.Rep f z}
variable {w : R.Win Y} {v : R.Win Z} {b : I → ℝ}

theorem Glazed.traced (h : Glazed l L m w M) (p) :
    Traced l (L.form p) m w (M.form p) := by
  have h' := Rep.Restricts.form h p
  rw [Rep.pi_form] at h'
  exact h'

section

variable [DiagramAPI]

theorem goodIso_of_transport {e : x ≅ₒ y} (g : L.Good M e.hom)
    (h : ∀ p, (L.form p).transport e = M.form p) : L.GoodIso M e :=
  Rep.Embeds.goodIso ⟨g, fun p => by rw [← h]; exact Form.embeds_transport ..⟩

theorem copiesSum_rep (L : s.Rep f x) (ι κ : Type) [Finite ι] [Finite κ] :
    (repeatRep L (ι ⊕ κ)).GoodIso ((repeatRep L ι).prod (repeatRep L κ)) (x.copiesSum ι κ) := by
  apply goodIso_of_transport
  · exact Rep.Good.prod
      (Rep.Good.pi (fun i : ι => Rep.Good.eval (fun _ : ι ⊕ κ => L) (.inl i)))
      (Rep.Good.pi (fun i : κ => Rep.Good.eval (fun _ : ι ⊕ κ => L) (.inr i)))
  · intro p
    rw [Rep.prod_form, Rep.pi_form, Rep.pi_form, Rep.pi_form]
    exact copiesSum_form ..

theorem glazed_one (R : (sheets X).Domain) (l : F.Link X x) (L : s.Rep f x) :
    Glazed l L l (.full R (.one X)) L := by
  rw [Glazed, paneQ_one]
  apply Rep.GoodIso.restricts
  apply goodIso_of_transport
  · exact Rep.Good.eval (fun _ : Unit => L) ()
  · intro p
    rw [Rep.pi_form]
    exact Form.transport_piOne (fun _ : Unit => L.form p)

theorem Glazed.pair (h : Glazed l L m w M) (k : Glazed l L n v N) :
    Glazed l L (m.prod n) (w.pair v) (M.prod N) := by
  rw [Glazed, paneQ_pair]
  obtain ⟨_,i,j⟩ := Rep.Restricts.prod h k
  exact .mk' ((copiesSum_rep L ..).symm.embeds.comp i) j (spanPre ..).iff

theorem Glazed.congr {M' : s.Rep f y} (h : Glazed l L m w M)
    (k : M.GoodIso M' (.refl y)) :
    Glazed l L m w M' := by
  obtain ⟨_,i,j⟩ := h
  have t := k.projects.comp j
  rw [Iso.refl_hom, Hom.id_comp] at t
  exact ⟨_,i,t⟩

end

variable [C.Full]

/-- Simultaneous realization at a rotation. Witnesses provided on the
presentations of any chart-regular cuts; hence also on their images. -/
structure Shows (d : Chart R.palette) (l : F.Link X x) (L : s.Rep f x)
    (p : f.Zs I G) : Prop extends Fits d l (L.form p) where
  lit {Y : C.Obj} (w : R.Win Y) (U : Y.Cut) (h : (d.d w.expr).reg U) :
    (repeatRep L (pane w).idx).Witness ((l.copy (pane w)).cut (w.q.pull U))

namespace Shows

variable {d : Chart R.palette} {p : f.Zs I G}

theorem windows (e : Chart (sheets X)) (g : R ≤ e.domain)
    (h : Fits (e.windows g) l (L.form p))
    (k : ∀ (t : Sheet X) (U), (e.d t).reg U →
      (repeatRep L t.idx).Witness ((l.copy t).cut U)) :
    Shows (e.windows g) l L p :=
  ⟨h, fun _ _ hu => k _ _ hu⟩

variable [DiagramAPI]

theorem witness (h : Shows d l L p)
    (hw : Glazed l L m w M) {U : Y.Cut} (hu : (d.d w.expr).reg U) :
    M.Witness (m.cut U) := by
  rw [← Rep.Restricts.witness_iff hw, paneQ, AddFun.Link.subquot_pull]
  exact h.lit w U hu

theorem glazes (h : Shows d l L p) (hb : L.Valid b) (m : F.Link Y y) (w : R.Win Y) :
    ∃ M, Glazed l L m w M ∧ M.Valid b := by
  have a := h.lit w ⊥ (Degree.reg_bot _)
  have c := h.lit w ⊤ (Degree.reg_top _)
  rw [← AddFun.Link.subquot_pull_bot _ m] at a
  rw [← AddFun.Link.subquot_pull_top _ m] at c
  obtain ⟨M,hm,hv⟩ := Rep.exists_restricts _ (paneQ l m w) a c
  exact ⟨M,hm,hv (.pi fun _ => hb)⟩

end Shows

/-- Realization at all rotations. -/
def Displays (d : f.Zs I G → Chart R.palette) (l : F.Link X x) (L : s.Rep f x) : Prop :=
  ∀ p, Shows (d p) l L p

variable {d : f.Zs I G → Chart R.palette}

theorem Displays.good [DiagramAPI] (h : Displays d l L)
    {g : Y ⟶ₒ Z} {k : y ⟶ₒ z}
    (hw : Glazed l L m w M) (hv : Glazed l L n v N)
    (hr : m.relHom n g k)
    (hg : ∀ p, (d p).Integral w.expr v.expr g) :
    M.Good N k where
  integral p := (h p).integral (hw.traced p) (hv.traced p) hr (hg p)
  witness := by
    rw [← hr.graph.eq]
    apply (h 1).witness (hw.pair hv)
    rw [windowPair_degree]
    exact (hg 1).rational

variable {S : LexChart} {P : LexMod S C} {H : LexMod S s.B.G}

def GlazedFamily (l : F.Link X x) (L : s.Rep f x) (j : LexMod.Link F P H)
    (r : P.Rep R) (t : (s.decor f b).Lift H) : Prop :=
  ∀ U, Glazed l L (j.link U) (r.obj U) (t.rep U)

variable [DiagramAPI]

omit [C.Full] in
theorem GlazedFamily.traced {j : LexMod.Link F P H} {r : P.Rep R} {t : (s.decor f b).Lift H}
    (h : GlazedFamily l L j r t) (p) :
    TracedFamily l (L.form p) j r (t.turn p) := by
  intro U
  rw [t.turn_obj]
  exact (h U).traced p

theorem Displays.family (h : Displays d l L) (hb : L.Valid b)
    (j : LexMod.Link F P H) {r : P.Rep R} (hr : ∀ p, r.Valid (d p)) :
    ∃ t : (s.decor f b).Lift H, GlazedFamily l L j r t := by
  choose M hm hv using fun U => (h 1).glazes hb (j.link U) (r.obj U)
  have a U V g : (hv U).mark.Allows (hv V).mark (H.map U V g) := by
    rw [Rep.Valid.allows_mark]
    exact h.good (hm U) (hm V) (j.rel_mapObj ..) (fun p => (hr p).integral ..)
  let t : (s.decor f b).Lift H := {
    obj U := (hv U).mark
    map_allows := a
    map_integral U V g := (a U V g).integral
    map_embeds U V _ _ _ q := by
      rw [Rep.Valid.form_mark, Rep.Valid.form_mark]
      exact (h 1).embeds ((hm U).traced 1) ((hm V).traced 1)
        (j.rel_mapObj ..) ((hr 1).satMono _ _ q.inj)
    map_projects U V _ _ _ q := by
      rw [Rep.Valid.form_mark, Rep.Valid.form_mark]
      exact (h 1).projects ((hm U).traced 1) ((hm V).traced 1)
        (j.rel_mapObj ..) ((hr 1).strictEpi _ _ q.surj) }
  exact ⟨t, fun U => (hm U).congr (hv U).goodIso_rep⟩

end OAI.NumberTheory.BSD.C11.Focus
