module
public import OAI.NumberTheory.BSD.C10.Twins.Darkroom
public import OAI.NumberTheory.BSD.C10.Project.Film
public import OAI.NumberTheory.BSD.C10.Twins.ReactorBeam
public import OAI.NumberTheory.BSD.C10.Twins.Sketch
public import OAI.NumberTheory.BSD.C10.Sec.Actual
import OAI.NumberTheory.BSD.Cat.Scale
import OAI.NumberTheory.BSD.Cat.Ultra.LimitMore
import OAI.NumberTheory.BSD.Prob.Penalty.Approx
import OAI.NumberTheory.BSD.C10.Outer.Visible
import OAI.NumberTheory.BSD.C10.Shadow.Basic
import OAI.NumberTheory.BSD.Central.Nearest.Basic
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Realizing profiles by synchronizing a darkroom

We use the following scan estimates, all against actual word masks:
* pressure convergence testing directed-stage templates,
* lifting sharp templates,
* lower shadow bound from later-stage test.

This file projects to a simultaneous realization of vertical and horizontal
degrees, their witnesses and prefix comparisons. Importantly:
* pressure convergence already suffices for the recovery theorem;
* we only need lifts at *plain* probes;
* we compare shadows only for the *same* probe; the finite
  test with later templates is used before any density argument;
* pressure on mixed-facet products is handled in the first bullet to begin
  with—not inferred from weaker unary agreement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
## Recovering horizontal readings against a film

* It's enough to test pressure on templates to ensure a generic realization
  is horizontal.
* Shadow comparison for the same setting, reducing to template tests.
* From film recovery of a reactor beam we get all the reactor profile laws.
-/

namespace OAI.NumberTheory.BSD.C10.Outer

open HeckeWeil.AR ShaFiniteness Stage

variable {e : Engine} {Ω : Sample} {X : XSystem e Ω}
variable {M N : Stage} [M.Tensor] [M.Full] {P : Carrier e.L M}
variable (O : Outer X P)
variable {I : Idx} [Nonempty I] {E : e.External}
variable [N.Full] {F : AddFun M N} {y : N.Obj}

/-- Pressure comparison against arbitrary stage-template penalties,
for a generic realization. -/
structure Lens (x : QCol I) (k : F.Link (P.base I E) y) (D : Degree y.Cut) : Prop where
  closed : D.Closed
  pressure (s : X.Sel) (t : ℝ) (p : Penalty (X.Tpl s I E)) :
    D.pressure t ((p.push (O.embed s)).push k.cut) = (X.space s I).W 0 x t p

namespace Lens
variable {O} [O.Good] [F.Exact] [F.Vol]
variable {x : QCol I} {k : F.Link (P.base I E) y}
variable {H V : Degree y.Cut} {π : P.Profile}
variable (h : O.Lens x k H)
include h

theorem horizontal (f : O.Film π) :
    Horizontal (π.D I E.lim) (π.W I E.lim) x k.cut H := by
  have ha : PressureAx len (fun t p => H.pressure t (p.push k.cut)) :=
    H.pressureAx.pullback k.cut k.cut_bot k.cut_top k.cut_inf k.cut_sup
      zero_le_one (fun a => by rw [one_mul, k.len_cut]) (fun _ _ => by rw [one_mul])
  refine f.toSound.horizontal k.embed h.closed fun t p hp =>
    ha.eq_closure (f.pressure I E.lim x).toPressureAx (s := O.image I E) t ?_ p
      (fun a hu => (f.vis I E _).mpr (π.visible (hp a hu)))
  intro p hp
  obtain ⟨s, q, rfl⟩ := (O.exists_penalty p hp).exists
  rw [h.pressure, f.W_embed]

omit [M.Full] [Nonempty I] in
/-- Evaluate the shadow of a template, with stage penalty. -/
theorem shadow (s : X.Sel) (p : Penalty (X.Tpl s I E)) (t l : ℝ)
    (U : X.Tpl s I E) :
    sh H.pressure len t l ((p.push (O.embed s)).push k.cut) (k.cut (O.embed s U)) =
      sh ((X.space s I).W 0 x) ((X.space s I).rho 0) t l p U := by
  simp only [sh, ← h.pressure, Penalty.add_push, Penalty.one_push, k.len_cut, O.len_embed]

omit [M.Full] [Nonempty I] in
theorem shadow_lift {s s' : X.Sel} (le : s ≤ s')
    (p : Penalty (X.Tpl s I E)) (t l : ℝ) (U : X.Tpl s' I E) :
    sh H.pressure len t l ((p.push (O.embed s)).push k.cut) (k.cut (O.embed s' U)) =
      sh ((X.space s' I).W 0 x) ((X.space s' I).rho 0) t l (p.push (X.lift le)) U := by
  have hp : (p.push (X.lift le)).push (O.embed s') = p.push (O.embed s) := by
    rw [Penalty.push_push]
    exact p.push_congr fun _ _ => O.embed_lift le _
  rw [← h.shadow, hp]

/-- Prefix comparison from the shadow inequality between later-stage
template bounds and the two lenses' cost with an arbitrary old comparison cut.
We don't even need that cut visible. -/
theorem sketch (v : O.Lens x k V) (f : O.Film π)
    {δ : y.Cut → ℝ} (hloc : Located k δ V) (hδ : Continuous δ)
    (key : ∀ (t l : ℝ), 0 < l → l < t →
      ∀ (s : X.Sel) (p : Penalty (X.Tpl s I E)) (d : ℝ),
      (∀ (s') (hst : s ≤ s') (U : X.Tpl s' I E),
        d ≤ sh ((X.space s' I).W 0 x) ((X.space s' I).rho 0)
          t l (p.push (X.lift hst)) U) →
      let q := (p.push (O.embed s)).push k.cut
      ∀ c, d ≤ sh H.pressure len t l q (k.cut c) + sh V.pressure len t l q (k.cut c)) :
    C11.Sketch (π.D I E.lim).reg k.cut δ H V := by
  refine hloc.sketch hδ h.closed v.closed (T := O.image I E) (D := (π.D I E.lim).probe x)
    (fun a ha => ((h.horizontal f).agree a ha).1)
    (fun a ha => ((v.horizontal f).agree a ha).1)
    (fun a ha => (f.vis I E _).mpr (π.visible ha)) ?_
  intro a ha b hb t l R hl ht _
  obtain ⟨s, ⟨A, rfl⟩, ⟨B, rfl⟩⟩ :=
    ((O.eventually_mem_range ha).and (O.eventually_mem_range hb)).exists
  have hi := key t l hl ht s (Penalty.one R A + Penalty.one R B)
  simp only [← h.shadow_lift] at hi
  simp only [Penalty.add_push, Penalty.one_push] at hi
  exact fun d hd => hi d fun s' _ U => hd _ (f.reg_embed s' U)

end Lens

namespace Film

variable {O} [O.Good] {A : AC} [A.Tensor] {g : AddFun M A.G}
  [g.Monoidal] [g.Exact] [g.Vol] {R : P.Reactor g}
variable [M.TensorVol] [M.TensorFlat] {π : P.Profile}

theorem reactor (f : O.Film π) (h : R.Valid) (hb : π.toBeam = R.beam) :
    R.Works π where
  toValid := h
  toRegular := R.beam_regular hb f.toSound
  horizontal := R.beam_horizontal hb f.toSound
  regular _ _ _ := R.reg_of_coat hb f.toSound
  visible_map := by
    intro I _ _ _ u _ hv
    rw [← f.visible] at hv ⊢
    exact hv.map u
  visible_comap := by
    intro I _ _ _ u _ hv
    rw [← f.visible] at hv ⊢
    exact hv.comap u
  visible_slot := by
    intro I J _ _ d _ _ p _ hv
    rw [← f.visible] at hv ⊢
    exact hv.slot d p

end Film
end OAI.NumberTheory.BSD.C10.Outer

/-!
## Reading a finite shadow test

With a fixed section of cut representatives at low level,
shadow tests use the *same* comparison representative
for both readings.
-/

namespace OAI.NumberTheory.BSD.C10.Darkroom

open HeckeWeil.AR ShaFiniteness Stage Filter
open scoped Topology

variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {L : Stage} [L.Tensor]
variable {s : D.Shop ι} {forget : ι → Ind}
variable {T : Transport (fun _ : Ind => A.A.N) L} [T.Exact] [T.Monoidal]
variable {P : Carrier L s.M}

variable (S : Darkroom A s forget T P)
variable {I : Idx} {E : T.External}

def back (i : ι) (a : (P.base I E).Cut) : (S.spool.raw I E i).Cut :=
  (S.ultraU.cut_surj (S.spool.linkRaw I E) a).choose i

theorem rel_back (a : (P.base I E).Cut) :
    (S.spool.linkRaw I E).relCut (fun i => S.back i a) a :=
  (S.ultraU.cut_surj ..).choose_spec

namespace Read
variable {S} {c : I → Pick G ι} {y : s.B.G.Obj}
variable {k : s.look.Link (P.base I E) y} {F : s.B.Form y}
variable (h : S.Read c E k F)
include h

theorem pressure (t : ℝ) (p : Penalty (P.base I E).Cut) :
    Tendsto (fun z : (_ : ι) × ℕ =>
        (S.σ.word S.spool c E z.1 z.2).W t (p.push (S.back z.1))) (plusJ s.u)
      (𝓝 (F.D.pressure t (p.push k.cut))) :=
  h.reading.pressure (S.light ..) t p _ S.rel_back

theorem shadow (t l : ℝ) (p : Penalty (P.base I E).Cut) (a : (P.base I E).Cut) :
    Tendsto (fun z : (_ : ι) × ℕ =>
        sh (S.σ.word S.spool c E z.1 z.2).W len t l (p.push (S.back z.1)) (S.back z.1 a))
      (plusJ s.u)
      (𝓝 (sh F.D.pressure len t l (p.push k.cut) (k.cut a))) := by
  refine tendsto_sh (h.pressure t p) (h.pressure (t-l) p) ?_ ?_
  · simpa only [Penalty.add_push, Penalty.one_push] using
      h.pressure t (Penalty.one l a + p)
  · rw [k.len_cut]
    exact (S.ultraU.tendsto_len_one (S.rel_back a)).comp tendsto_uSum_fst

theorem le_shadow {c' : I → Pick G ι} {F'}
    (h' : S.Read c' E k F')
    {t l : ℝ} {p : Penalty (P.base I E).Cut} {d : ℝ}
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : (_ : ι) × ℕ in (plusJ s.u).toFilter,
      ∀ b, d - ε ≤
        sh (S.σ.word S.spool c E z.1 z.2).W len t l (p.push (S.back z.1)) b +
        sh (S.σ.word S.spool c' E z.1 z.2).W len t l (p.push (S.back z.1)) b)
    (a : (P.base I E).Cut) :
    d ≤ sh F.D.pressure len t l (p.push k.cut) (k.cut a) +
      sh F'.D.pressure len t l (p.push k.cut) (k.cut a) :=
  le_of_forall_pos_le_add fun ε he =>
    sub_le_iff_le_add.mp <| ge_of_tendsto ((h.shadow t l p a).add (h'.shadow t l p a))
      ((hd ε he).mono fun _ hz => hz _)

end Read
end OAI.NumberTheory.BSD.C10.Darkroom

/-! ## Synchronization -/

namespace OAI.NumberTheory.BSD.C10.Darkroom

open HeckeWeil.AR ShaFiniteness Stage Filter
open scoped Topology

variable {G : PhaseGroup} {A D : Deck G} {ι : Type} {s : D.Shop ι}
variable {a : Actual A} {Ω : Sample} {X : XSystem a.engine Ω} {forget : ι → Ind}
variable {P : Carrier a.engine.L s.M}
variable (O : Outer X P) (S : Darkroom A s forget a.engine.P P)
variable {I : Idx} {E : a.engine.External}

structure Sync (S : Darkroom A s forget a.engine.P P) (O : Outer X P) : Prop where
  pressure {I : Idx} [Nonempty I] {E : a.engine.External} (c : I → Pick G ι) (t : ℝ)
      (r : X.Sel) (p : Penalty (X.Tpl r I E)) :
    Tendsto (fun z : (_ : ι) × ℕ =>
        (S.σ.word S.spool c E z.1 z.2).W t ((p.push (O.embed r)).push (S.back z.1)))
      (plusJ s.u)
      (𝓝 ((X.space r I).W 0 (probes c s.u) t p))

  lift {I : Idx} [Nonempty I] {E : a.engine.External} (f) (x : QCol I)
      (r : X.Sel) {U : X.Tpl r I E} {d} :
    (X.space r I).Sharp U d →
    Liftable s.u (S.spool.linkRaw I E) (S.σ.word S.spool (plains f x) E)
      f (O.embed r U) (d.eval x)

  shadow {I : Idx} [Nonempty I] {E : a.engine.External} (x : QCol I) {t l : ℝ} :
    0 < l → l < t → ∀ (r : X.Sel) (p : Penalty (X.Tpl r I E)) (d : ℝ),
      (∀ (r') (hr : r ≤ r') (U : X.Tpl r' I E),
        d ≤ sh ((X.space r' I).W 0 x) ((X.space r' I).rho 0)
          t l (p.push (X.lift hr)) U) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z : (_ : ι) × ℕ in (plusJ s.u).toFilter,
        let q := (p.push (O.embed r)).push (S.back z.1)
        ∀ b, d - ε ≤
          sh (S.σ.word S.spool (plains .hor x) E z.1 z.2).W len t l q b +
          sh (S.σ.word S.spool (plains .ver x) E z.1 z.2).W len t l q b

namespace Sync
variable {S O} (h : S.Sync O)
include h
variable [Nonempty I]
variable {y : s.B.G.Obj} {k : s.look.Link (P.base I E) y} {F : s.B.Form y}
variable {x : QCol I} {f : Facet}

theorem lens {c} (v : S.Read c E k F) :
    O.Lens (probes c s.u) k F.D where
  closed := F.closed_D
  pressure r t p :=
    tendsto_nhds_unique (v.pressure t _) (h.pressure _ _ r p)

theorem lens_plain (v : S.Read (plains f x) E k F) :
    O.Lens x k F.D := by
  simpa only [probes_plains] using h.lens v

theorem works : O.Works S.reactor.beam where
  pressure I _ E x := S.reactor.beam_ok (S.valid.coat_neutral ..)
  W_embed := by
    intro I _ E r x t p
    have hi := (h.lens_plain (S.read_coat I x E)).pressure r t p
    rw [funext (s.look.root_cut)] at hi
    exact hi

variable {π : P.Profile} (w : O.Film π)
include w

open scoped Matrix Matrix.Norms.Frobenius in
theorem liftable (f : Facet) (x : QCol I) {u : (P.base I E).Cut}
    (hu : (π.D I E.lim).reg u) :
    Liftable s.u (S.spool.linkRaw I E) (S.σ.word S.spool (plains f x) E)
      f u (((π.D I E.lim).probe x).d u) := by
  obtain ⟨r, V, d, -, sharp, hv, hd, -⟩ := w.approx_seq ⊥ I E hu
  rw [QDegree.d_probe]
  have hd' := (QHerm.continuous_eval.tendsto ((π.D I E.lim).d u, x)).comp
    (hd.prodMk_nhds tendsto_const_nhds)
  simp only [Function.comp_def] at hd'
  exact Liftable.limit S.ultraU (fun n => h.lift f x _ (sharp n)) hv hd'

variable [O.Good]

theorem witness {t : s.toScreen.Rep f y} (v : S.Pass x E k t)
    (u) (hu : (π.D I E.lim).reg u) : t.Witness (k.cut u) := by
  obtain ⟨reg, eq⟩ := ((h.lens_plain v.read).horizontal w).agree _ hu
  apply v.witness_of_lift reg
  rw [eq]
  exact h.liftable w f x hu

theorem projects : S.Projects π where
  horizontal v := (h.lens v).horizontal w
  witness v := h.witness w v
  sketch := by
    intro I _ E x n y j k H V rh rv
    refine (h.lens_plain rh).sketch (h.lens_plain rv) w rv.located k.continuous_defect
      (fun t l hl ht r p d hd => ?_)
    exact rh.le_shadow rv (h.shadow x hl ht r p d hd)

omit w in
theorem exists_profile [Recovery] [ReactorAPI]
    [P.Good] [a.engine.Good] [a.engine.N.Master] [a.engine.Queryable] :
    ∃ π, O.Film π ∧ π.Good ∧ S.Projects π := by
  obtain ⟨D, hπ⟩ := h.works.exists_film
  exact ⟨_, hπ, (hπ.reactor S.valid rfl).good, h.projects hπ⟩

end Sync
end OAI.NumberTheory.BSD.C10.Darkroom
