module

public import OAI.NumberTheory.Langlands.AG.ECy.Top
public import OAI.NumberTheory.Langlands.AG.Op.Composition

/-! # Bivariant operations applied into top-dimensional étale cycles -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.AG.ECy

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y U V U' V' T W : Space k} {f : Y ⟶ X}
variable {u : U ⟶ X} {v : V ⟶ Y} {g : V ⟶ U}
  {u' : U' ⟶ X} {v' : V' ⟶ Y} {g' : V' ⟶ U'}

private lemma cube (s : IsPullback v g f u) (s' : IsPullback v' g' f u')
    {a : T ⟶ U} {a' : T ⟶ U'} (t : IsPullback a a' u u')
    {b : W ⟶ V} {b' : W ⟶ V'} (w : IsPullback b b' v v') :
    ∃ p, IsPullback b p g a ∧ IsPullback b' p g' a' := by
  have e : (b ≫ g) ≫ u = (b' ≫ g') ≫ u' := by
    rw [Category.assoc, ← s.w, ← Category.assoc, w.w, Category.assoc, s'.w, Category.assoc]
  refine ⟨t.lift _ _ e,
    .of_bot ?_ (t.lift_fst ..).symm t,
    .of_bot ?_ (t.lift_snd ..).symm t.flip⟩
  · rw [t.lift_snd, ← s.w]
    exact w.paste_vert s'
  · rw [t.lift_fst, ← s'.w]
    exact w.flip.paste_vert s

variable [BM (Space k)]

private structure ChartTest (f : Y ⟶ X) where
  U : Space k
  V : Space k
  [good : Good U]
  u : U ⟶ X
  v : V ⟶ Y
  g : V ⟶ U
  chart : PQPChart u
  sq : IsPullback v g f u

variable [Biv (Space k)] [ChartChow k]
  [ChartDimAPI k] [ECyAPI k] {m n : ℤ}

/-- To test equality on Y, it suffices to evaluate on charts pulled from X. -/
lemma ext_above (hx : Charted X) (hy : Charted Y) (hf : PQPRep f) (hd : DimLE Y m)
    {y y' : ECy Y m}
    (h : ∀ ⦃U V : Space k⦄ [Good U] ⦃u : U ⟶ X⦄ ⦃v : V ⟶ Y⦄ ⦃g : V ⟶ U⦄,
      PQPChart u → IsPullback v g f u → eval v y = eval v y') : y = y' := by
  obtain ⟨U, u, hu, hs⟩ := hx.atlas
  have := hu.good
  have s := pb.isPullback f u
  apply eval_injective hy hd (hu.base hf s) _ (h hu s)
  intro x _
  rw [s.range_ptMap]
  exact hs _

/-- Compatibility of applying an operation on two charts: interchange with
étale pull on the overlap, presenting the same test there two ways. -/
private lemma overlap_act (hx : Charted X) (hf : PQPRep f) (α : Op f)
    (x : ECy X n)
    [Good U] [Good U'] (hu : PQPChart u) (hu' : PQPChart u')
    (s : IsPullback v g f u) (s' : IsPullback v' g' f u')
    {b : W ⟶ V} {b' : W ⟶ V'} (w : IsPullback b b' v v') :
    etPull b (α.act s (eval u x)) = etPull b' (α.act s' (eval u' x)) := by
  have t := pb.isPullback u u'
  obtain ⟨p, r, r'⟩ := cube s s' t w
  have hv := hu.base hf s
  have hv' := hu'.base hf s'
  have ha := hu'.base (hu.domain.rep hx u) t
  have ha' := hu.base (hu'.domain.rep hx u') t.flip
  have ht := ha.comp hu.etale
  have := ht.good
  rw [etPull_act hu.domain hv.domain ht.domain α s ha.etale r,
    etPull_act hu'.domain hv'.domain ht.domain α s' ha'.etale r',
    compat ht hu _ rfl, compat ht hu' _ t.w.symm]
  simp only [w.w, t.w]

lemma cap_graph (hx : Charted X) (hy : Charted Y)
    (hf : PQPRep f) (hd : DimLE Y m)
    {α : Op f} (hα : α.HasDegree (n - m))
    (x : ECy X n) :
    CapGraph α x (cap α m x) := by
  refine byGraph_spec (CapGraph α) ?_ ?_ ?_ x
  · intro z
    let c (i : ChartTest f) : CH i.V :=
      letI := i.good
      α.act i.sq (eval i.u z)
    have hc (i : ChartTest f) : c i ∈ grade i.V m := by
      have := i.good
      have h : c i ∈ grade i.V (n - (n - m)) := hα i.sq (eval_grade ..)
      simpa using h
    obtain ⟨y, h⟩ := glue hy hd
      (fun i : ChartTest f => i.chart.base hf i.sq) c hc (by
        intro i j
        have := i.good
        have := j.good
        exact overlap_act hx hf α z i.chart j.chart i.sq j.sq (pb.isPullback ..))
    have e : CapGraph α z y := fun _ _ _ _ _ _ hu s => h ⟨_, _, _, _, _, hu, s⟩
    exact ⟨y, e, fun y' (e' : CapGraph ..) => ext_above hx hy hf hd
      (fun _ _ _ _ _ _ hu s => by rw [e hu s, e' hu s])⟩
  · intro _ _ _ _ a b _ _ _ _ _ _ hu s
    rw [map_add, map_add, map_add, a hu s, b hu s]
  · intro _ _ a _ _ _ _ _ _ _ hu s
    rw [map_smul, map_smul, map_smul, a hu s]

lemma eval_cap (hx : Charted X) (hy : Charted Y)
    (hf : PQPRep f) (hd : DimLE Y m)
    {α : Op f} (hα : α.HasDegree (n - m))
    [Good U] (hu : PQPChart u) (s : IsPullback v g f u) (x : ECy X n) :
    eval v (cap α m x) = α.act s (eval u x) :=
  cap_graph hx hy hf hd hα x hu s

lemma pull_cap (hx : Charted X) (hy : Charted Y)
    (hU : Charted U) (hV : Charted V)
    (hf : PQPRep f) (hd : DimLE Y m)
    {α : Op f} (hα : α.HasDegree (n - m))
    (hu : Etale u) (s : IsPullback v g f u) (x : ECy X n) :
    pull v (cap α m x) = cap (α.base s) m (pull u x) := by
  have hv := ChartedAPI.etale_base hu s.flip
  have hd' := hV.dimLE_etale hy hv hd
  refine ext_above hU hV (hf.base s) hd' ?_
  intro _ _ _ a b c ha t
  rw [eval_pull hv (ha.base (hf.base s) t),
    eval_cap hx hy hf hd hα (ha.comp hu) (t.paste_horiz s),
    eval_cap hU hV (hf.base s) hd' (hα.base s) ha t,
    eval_pull hu ha, Op.base_act]

lemma cap_push (hx : Charted X) (hy : Charted Y)
    (hU : Charted U) (hV : Charted V)
    (hf : PQPRep f) (hd : DimLE Y m) (hd' : DimLE V m)
    {α : Op f} (hα : α.HasDegree (n - m))
    (hu : PQPProper u) (s : IsPullback v g f u) (x : ECy U n) :
    cap α m (push u x) = push v (cap (α.base s) m x) := by
  have hv := hu.base s.flip
  refine ext_above hx hy hf hd ?_
  intro _ _ _ a b c ha r
  have t := pb.isPullback u a
  have w := pb.isPullback v b
  obtain ⟨p, s', r'⟩ := cube s r t w
  have ha' := ha.base hu.rep t
  have := ha'.good
  rw [eval_cap hx hy hf hd hα ha r, eval_push hu ha t,
    eval_push hv (ha.base hf r) w,
    eval_cap hU hV (hf.base s) hd' (hα.base s) ha' s',
    Op.base_act]
  exact α.natural _ _ ((hu.base t).bproper_of_target ha.domain)
    t.w.symm w.w.symm r'.w _

lemma cap_thenAs [Limits.HasPullbacks (Space k)] {Z : Space k} {o : ℤ}
    {q : Z ⟶ Y} {p : Z ⟶ X}
    (hx : Charted X) (hy : Charted Y) (hz : Charted Z)
    (hf : PQPRep f) (hq : PQPRep q)
    (hd : DimLE Y m) (hd' : DimLE Z o)
    {α : Op f} (hα : α.HasDegree (n - m))
    {β : Op q} (hβ : β.HasDegree (m - o))
    (e : q ≫ f = p) (x : ECy X n) :
    cap (α.thenAs β e) o x = cap β o (cap α m x) := by
  subst e
  have hp := hq.comp hf
  have hγ := hα.thenAs hβ rfl
  rw [show n - m + (m - o) = n - o by omega] at hγ
  obtain ⟨A, a, ha, sur⟩ := hx.atlas
  have s := pb.isPullback f a
  have t := pb.isPullback q (pb.fst f a)
  have r := t.paste_vert s
  have hb := ha.base hf s
  have := ha.good
  have := hb.good
  apply eval_injective hz hd' (ha.base hp r)
  · intro z _
    rw [r.range_ptMap]
    exact sur _
  · rw [eval_cap hx hz hp hd' hγ ha r, eval_cap hy hz hq hd' hβ hb t,
      eval_cap hx hy hf hd hα ha s]
    exact α.thenAs_act β (hf.brep hy hx) (hq.brep hz hy) s t rfl r _

end OAI.NumberTheory.Langlands.AG.ECy
