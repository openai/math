module

public import OAI.NumberTheory.BSD.C06.Frame.Symmetrize
public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.Formation.Layers
import OAI.NumberTheory.BSD.C06.PLim.Euler
import OAI.NumberTheory.BSD.C06.PLim.XP
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-! # Formation: pass to a rank limit -/

noncomputable section

namespace OAI.NumberTheory.BSD.C06.Frame.FormationProof

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage Obj Copy Pattern Filter
open scoped ComplexOrder
open Transport

variable {E : Geo} {R S : RankStage}
variable {u : Pattern Unit} {r : ℝ}
variable {w : Ultrafilter ℕ} {p : RankStage.Lim ℕ w R S}
variable {A B : ℕ → R.C.Obj} {a b : S.C.Obj}
variable {I : Type} [Finite I]

abbrev copies (l : p.P.Link A a) (I : Type) [Finite I] :
    p.P.Link (fun n => R.C.copies I (A n)) (S.C.copies I a) :=
  Link.pi fun _ => l

lemma rel_arrow {l : p.P.Link A a} {k : p.P.Link B b} {f g} (h : l.relHom k f g) :
    (copies l I).relHom (copies k I) (fun n => arrow I (f n)) (arrow I g) :=
  Link.rel_piMap fun _ => h

def Related (l : p.P.Link A a) (X : ∀ n, Profile (A n)) (x : Profile a) : Prop :=
  ∀ ⦃I⦄ [Finite I] e (r : Row I), (copies l I).relCut (fun n => (X n).cut e r) (x.cut e r)

def merge (l : p.P.Link A a) (T : ∀ n, Tape E R Unit (A n)) : Tape E S Unit a where
  profile i e := ⟨fun d r => (copies l _).cut fun n => ((T n).profile i e).cut d r⟩

variable {T : ∀ n, Tape E R Unit (A n)}

lemma related_merge (l : p.P.Link A a) (e) :
    Related l (fun n => (T n).profile () e) ((merge l T).profile () e) :=
  by intro _ _ _ _; rfl

lemma Related.transfer {l : p.P.Link A a} {k : p.P.Link B b}
    {X : ∀ n, Profile (A n)} {x : Profile a} {Y : ∀ n, Profile (B n)} {y : Profile b}
    (hx : Related l X x) (hy : Related k Y y)
    {f g} (h : l.relHom k f g)
    (he : ∀ᶠ n in (w : Filter ℕ), (X n).Matches (f n) (Y n)) :
    x.Matches g y :=
  Profile.matches_of_cut fun e r =>
    p.limit.eq (hx e r) ((rel_arrow h).comap (hy e r)) (he.mono fun _ h => h.cut e r)

lemma Layers.symmetric (h : Layers T r) (hw : (w : Filter ℕ) ≤ atTop)
    (l : p.P.Link A a) : (merge l T).Symmetric := by
  intro u f hf
  obtain ⟨g, move, s, keep⟩ := h.symmetry hf
  have rel := (l.rel_mapIso l g).hom
  refine ⟨_, fun _ _ he => (related_merge l _).transfer (related_merge l _) rel
    ((move _ (unit_bare.mpr he)).filter_mono hw), s, ?_⟩
  exact fun _ e d => (related_merge l _).transfer (related_merge l _) rel
    ((keep e d).filter_mono hw)

section model
variable {s : Scope} {m : ∀ n, Model E R s (A n)} {y : Model E S s a}

lemma rel_row (q : p.P.LLink (fun n => (m n).lex) y.lex)
    (r : Row I) (U V : Width) :
    (copies (q.eval U) I).relHom (q.eval V) (fun n => r.arrow (m n).lex U V)
      (r.arrow y.lex U V) := by
  let := Fintype.ofFinite I
  simp only [Row.arrow, Hom.descPi_eq]
  exact Link.relHom.sum (fun i _ => (q.rel_act U V _).comp
    (Link.rel_eval (fun _ : I => q.eval U) i))

lemma related_model (l : p.P.Link A a) (q : p.P.LLink (fun n => (m n).lex) y.lex)
    (q₀ : l.relIso (q.eval (dflt s)) (fun n => (m n).point) y.point)
    (e : Edge) : Related l (fun n => (m n).profile e) (y.profile e) := by
  intro j _ d r
  by_cases h : d.a.color = e.a.color ∧ r.Ok E d.scope
  · simp only [Model.profile_cut _ h.1 h.2]
    exact (rel_arrow q₀.hom).comap (rel_row q _ (dflt s) _).ker
  · simp only [Model.profile_cut_bad _ h]
    exact Link.rel_top _

end model

lemma diag_of {s W} (h : DiagonalWidthIn s W) :
    ∃ x, W = diagW s x := by
  refine ⟨fun i => (W i i).re, ?_⟩
  ext i j : 1
  rw [diagW, FMat.diag_apply]
  split
  · rename_i hm
    rcases hm with ⟨_, rfl⟩
    have he := congrArg (fun W : Width => W i i) h.valid.1.herm
    change star (W i i) = W i i at he
    exact (Complex.conj_eq_iff_re.mp he).symm
  · rename_i hm
    by_cases e : i = j
    · exact h.2.1 (fun hi => hm ⟨hi, e⟩)
    exact h.off e

variable [EP.EulerAPI] [AG.stage.GradeAPI] [AG.stage.SetupAPI]

lemma model_lAdm (p : RankStage.Lim ℕ w R S) {m : ∀ n, Model E R u.scope (A n)}
    (h : ∀ n, Ideal r u 1 (m n).euler) :
    p.P.LAdm (fun n => (m n).lex) := by
  apply LAdm.of_diagonal
  intro W hw pd
  obtain ⟨x, rfl⟩ := diag_of hw
  refine p.adm ⟨1 * diagVal u x, .of_forall fun n => ?_⟩
  rw [← (m n).lex.volEuler_eval ((m n).pd _ hw.valid pd)]
  exact ((h n).diag x).le

variable [AG.stage.PDDAPI] [LexSiteAPI]

lemma model_limit (l : p.P.Link A a)
    {m : ∀ n, Model E R u.scope (A n)}
    (h : ∀ n, Ideal r u 1 (m n).euler) :
    ∃ y : Model E S u.scope a,
      Ideal r u 1 y.euler ∧ ∀ e, Related l (fun n => (m n).profile e) (y.profile e) := by
  obtain ⟨F, ⟨q⟩⟩ := p.P.has_llink (model_lAdm p h)
  let y : Model E S u.scope a :=
    ⟨F, u.allDiv, q.goodPD fun n => (m n).pd, q.isLinear p.linear fun n => (m n).lin,
     l.mapIso (q.eval _) (fun n => (m n).point)⟩
  refine ⟨y, ?_, related_model l q (l.rel_mapIso ..)⟩
  have v := dflt_valid u.allDiv
  exact Ideal.limit (.of_forall h) (q.tendsto_volEuler_one p.limit
    (.of_forall fun n => (m n).pd _ v.gin v.pd))

variable [Maker]

lemma Layers.limit (h : Layers T r) (hw : (w : Filter ℕ) ≤ atTop)
    (l : p.P.Link A a) (u : Pattern Unit) :
    ∃ y : Model E S u.scope a, Ideal r u 1 y.euler ∧ (merge l T).Fits u y := by
  let Ok n := ∃ m : Model E R u.scope (A n), Ideal r u 1 m.euler ∧ (T n).Fits u m
  have ok : ∀ᶠ n in (w : Filter ℕ), Ok n := (h.model u).filter_mono hw
  have pad (n) : ∃ (B : R.C.Obj) (m : Model E R u.scope B) (f : A n ⟶ₒ B),
      Ideal r u 1 m.euler ∧ (Ok n → Function.Bijective f ∧
        ∀ e ∈ u.bare, ((T n).profile () e).Matches f (m.profile e)) := by
    by_cases hn : Ok n
    · obtain ⟨m,h₁,h₂⟩ := hn
      exact ⟨_,m,(A n).id,h₁,fun _ =>
        ⟨Function.bijective_id, fun _ he => (h₂ (unit_bare.mp he)).symm⟩⟩
    obtain ⟨k,m,h₁,_⟩ := ok.exists
    exact ⟨_,m,0,h₁,fun h => (hn h).elim⟩
  choose B m f ideal fit using pad
  have adm : p.P.adm B := p.adm ⟨1, .of_forall fun n => (ideal n).vol.le⟩
  obtain ⟨b, ⟨k⟩⟩ := p.P.has adm
  obtain ⟨y, yi, yr⟩ := model_limit k ideal
  have rel := l.rel_map k f
  let g : a ≅ₒ b := ⟨_, p.limit.bijective rel (ok.mono fun n hn => (fit n hn).1)⟩
  refine ⟨y.rebase g, yi, ?_⟩
  intro e _ he
  rw [Model.rebase_profile]
  symm
  exact (related_merge l e).transfer (yr e) rel
    (ok.mono fun n hn => (fit n hn).2 e (unit_bare.mpr he))

open Edge

lemma Layers.pack (h : Layers T r) (hr : r < 1) (hw : (w : Filter ℕ) ≤ atTop)
    (p : RankStage.Lim ℕ w R S) : Packed E S := by
  have adm : p.P.adm A := by
    refine p.adm ⟨1, ((h.model ∅).filter_mono hw).mono ?_⟩
    rintro _ ⟨_,hi,_⟩
    exact hi.vol.le
  obtain ⟨a, ⟨l⟩⟩ := p.P.has adm
  have model := h.limit hw l
  obtain ⟨_,i₀,_⟩ := model ∅
  refine ⟨a, merge l T, i₀.vol, ⟨h.symmetric hw l, ?_⟩, ?_⟩
  · intro u
    obtain ⟨y,i,fit⟩ := model u
    exact ⟨y,fit,i.diagonal⟩
  intro c
  obtain ⟨y,i,fit⟩ := model (dbl c () ())
  have d := base_twin_disjoint c
  have edges : (dbl c () ()).bare = {base c} ∪ {twin c} := by
    rw [dbl, bare_union (by rw [scope_single, scope_single]; exact d), bare_single, bare_single]
  have ne : base c ≠ twin c := fun e =>
    Finset.disjoint_left.mp d (base c).a_mem (by rw [e]; exact (twin c).a_mem)
  have score := i.score (by rw [edges]; simp) (by rw [edges]; simp) ne
    ((base_color c).trans (twin_color c).symm)
  rw [← one_mul r] at hr
  exact ⟨y,fit,score.pair,fun hc => (score.phase ((base_color c).trans hc)).trans_lt hr⟩

public theorem formation : Formation where
  form closed input pr := by
    obtain ⟨r, hr, _, _, h⟩ := symmetrize input
    obtain ⟨S, ps, w, hw, ⟨p⟩⟩ := closed _ pr
    exact ⟨S, ps, h.pack hr hw p⟩

end OAI.NumberTheory.BSD.C06.Frame.FormationProof
