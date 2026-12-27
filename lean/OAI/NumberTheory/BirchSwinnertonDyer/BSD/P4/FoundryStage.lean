module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Foundry.Stove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KilnAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job.Frost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Urn.KilnGlue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.Extra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Data
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Accessor


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log BSD.Bound Short

variable {R : Realization} [R.World] {M N : ModelPlan}

public lemma Catalog.Pure.extra {C : Catalog R M ⊤} (h : C.Pure)
    (k : ∀ {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I),
      M.exact → (C.station b B).ExactWorks) :
    C.Extra :=
  C.extra_iff.mpr ⟨h.shortWorks,h.bleachHas,k⟩

namespace Foundry
open Factor

variable {P : Pantry} {F : Orchard P} {n : ℕ} {C : Catalog R (F.layer n N) n}
    {α I : Type} [Finite I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I}
    {j : Job R (F.layer n N) n b I (.ordinary R)} {X : j.Disc}

omit [Finite I] [LinearOrder I] in
public lemma Actor.Pass.top {s : Actor} (p : s.Pass R P N)
    (hb : b.Light) (hw : (F.layer n.succ N).OK n b B w)
    (x : I) {c : α → ℝ} (hc : Lin b.u c) (ht : ∀ i, (w i).Ceiling x (c i)) :
    (p.job hb hw x hc).Peak :=
  fun i => WW.ceiling_mul.mpr ⟨by simp [WW.ceiling_iff],ht i⟩

namespace Stove

/-- Valid peak job used in the step. -/
private structure Cake (C : Catalog R (F.layer n N) n) (X : j.Disc) : Prop where
  valid : (F.layer n.succ N).Valid b j.B j.P
  peak : j.Peak
  snow : Job.Snow C X

private inductive Fresh (C : Catalog R (F.layer n N) n) (I : Type) [Finite I] [LinearOrder I] :
    ∀ ⦃α : Type⦄ ⦃b : Budget α⦄ ⦃B : α → AxBlock ℝ I⦄ ⦃w⦄,
    Urn R b B w → Prop
  | intro {α : Type} {b : Budget α} {j : Job R (F.layer n N) n b I (.ordinary R)}
      {X : j.Disc} : Cake C X → Fresh C I X

private lemma Cake.ok (x : Cake C X) : (F.layer n.succ N).OK n.succ b j.B j.P :=
  ⟨x.valid,fun i => by have := j.ok.2 i; simp [Job.P]; omega⟩

private lemma Cake.pull (x : Cake C X) {β : Type} (q : β → α) :
    ∃ Y : (j.pull q).Disc, Cake C Y ∧ X.Pulls q .rfl Y :=
  let ⟨_,y,k⟩ := x.snow.pull q
  ⟨_,⟨x.valid.comp q,x.peak.pull q,y⟩,k⟩

variable (h : Stove R P N) (k : C.Pure)
include h k

private lemma pivot (hw : (F.layer n.succ N).OK n.succ b B w)
    (x : I) (a : Letter) (ha : a ∈ N.alphabet) (c : α → ℝ)
    (hp : ∀ i, (w i).Pivot x (c i) a) :
    ∃ v, ∃ X : Urn R b B v, Fresh C I X ∧
      Job.Ridge (F.layer n N) X x c ∧ Nonempty (∀ i, WW.Weave (w i) (v i)) := by
  obtain ⟨hb,hc,z,hz,ht,hl,e⟩ := peel hw.valid x c a hp
  have hv : (F.layer n.succ N).OK n b B z :=
    ⟨hz,fun i => Nat.le_of_lt_succ ((hl i).trans_le (hw.2 i))⟩
  have p := (h a ha).top hb hv x hc ht
  obtain ⟨X,t⟩ := p.launch C
  exact ⟨_,X,.intro ⟨(Actor.still a).valid (M := F.layer _ N) ha hb hz x hc,p,t⟩,t.ridge p k,e⟩

omit h k in
private lemma stitch {v : α → Wrd I} {X : Urn R b B w} {Y : Urn R b B v}
    {Q : Panel b I} {hp : Q.Safe} {V} {e : WashAll V w v} (o : OpenOn R B Q V)
    {κ : Type} [Finite κ] (t : α → κ)
    (z : ∀ u, ∃ X' Y' hp', X.Pulls (fiberIn t u) .rfl X' ∧
      Y.Pulls (fiberIn t u) .rfl Y' ∧
      X'.Tints Y' (P := Q.pull (fiberIn t u) .rfl) hp' (fun i => e i.val)) :
    X.Tints Y hp e :=
  .of_both (.of_patch o t fun u => let ⟨_,_,_,l,r,t⟩ := z u; ⟨_,_,_,l,r,t.hom⟩)
    (.of_patch o t fun u => let ⟨_,_,_,l,r,t⟩ := z u; ⟨_,_,_,r,l,t.inv⟩)

private lemma compare (x : Cake C X)
    (y : I) {d : α → ℝ} (hd : Lin b.u d)
    (hh : ∀ i, (j.P i).Hit y (d i))
    {s : Span b.u} (hs : Slate d s.val) :
    X.Bleaches y d s (C.urn (j.ok_bleach hh)) := by
  by_cases ne : j.x = y
  · subst y; exact x.snow.own hh x.peak k hd hs
  have pick (i) : ∃ a c, (j.P i).Pivot y c a :=
    WW.exists_pivot ((WW.mem_axes_iff_occurs ..).mpr (let ⟨_,_,m,_⟩ := hh i; ⟨_,_,m⟩))
  obtain ⟨κ,_,t,z⟩ := color x.valid (fun _ => False) (fun _ : Unit => y)
    (fun _ _ _ => True) (fun i => let ⟨_,_,p⟩ := pick i; .inr ⟨(),_,_,p,trivial⟩)
  have o := (Panel.armed_beacon y s).openOn R j.B
  refine stitch o t ?_
  intro u
  let q := fiberIn t u
  let s' : Span (b.comp q).u := s.onIndex q (.refl _)
  obtain ⟨_,xx,px⟩ := x.pull q
  refine ⟨_,_,Panel.safe_beacon y s',px,C.urn_pulls (j.ok_bleach hh) q .rfl,?_⟩
  rcases z u with empty|⟨_,a,c,ha,hp,_⟩
  · exact stitch (o.pull q .rfl) (fun i => (empty i).elim) (fun i : Empty => nomatch i)
  obtain ⟨_,_,_,r,⟨e⟩⟩ := pivot h k xx.ok y a ha c hp
  exact xx.snow.cross xx.peak k ne r e (fun i => hh (q i))
    (hd.comp q) (s := s') (hs.reindex q (.refl _))

omit h k in
private lemma empty_unif [IsEmpty α] {B : α → AxBlock ℝ I} {w v}
    (u : Urn R b B w) (t : Urn R b B v) :
    u.Uniform t :=
  fun _ _ _ => Urn.Paints.of_patch (openOn_empty _ _ _) (fun i => isEmptyElim i)
    (fun i : Empty => nomatch i)

private lemma pure {X : Urn R b B w} (hx : Fresh C I X) :
    X.Pure N.cost := by
  refine Urn.Pure.coinduct (Fresh C I) hx ?_
  rintro A _ _ _ _ (@⟨J, _, x⟩)
  refine ⟨J.validP.ctrl,x.snow.frame,?_,?_,?_⟩
  · intro hs
    have : IsEmpty A := ⟨fun i => by simpa [Job.P] using hs i⟩
    exact ⟨empty_unif _ _,empty_unif _ _⟩
  · intro _ q
    obtain ⟨_,y,t⟩ := x.pull q
    exact ⟨_,.inl (.intro y),t⟩
  · intro y d hd hh s hs
    exact ⟨_,.inr (k (J.ok_bleach hh)),compare h k x y hd hh hs⟩

public lemma insert {s : Actor} (p : s.Pass R P N)
    (hb : b.Light) (hw : (F.layer n.succ N).OK n b B w)
    (x : I) {c : α → ℝ} (hc : Lin b.u c) (ht : ∀ i, (w i).Ceiling x (c i)) :
    ∃ X : (p.job hb hw x hc).Disc, Job.Snow C X ∧ X.Pure N.cost :=
  have peak := p.top hb hw x hc ht
  let ⟨_,z⟩ := peak.launch C
  ⟨_,z,pure h k (.intro ⟨s.valid (M := F.layer _ N) p.mem hb hw.valid x hc,peak,z⟩)⟩

omit h k [Finite I] [LinearOrder I] in
private lemma pick (v : Wrd I) :
    v.length = 0 ∨ ∃ x c a, v.Pivot x c a ∧ True := by
  rw [← WW.axes_empty_iff_short]
  rcases Set.eq_empty_or_nonempty v.axes with e|⟨x,hx⟩
  · exact .inl e
  obtain ⟨_,_,hp⟩ := WW.exists_pivot hx
  exact .inr ⟨_,_,_,hp, trivial⟩

private lemma step
    (hw : (F.layer n.succ N).OK n.succ b B w) :
    ∃ X : Urn R b B w, X.Pure N.cost := by
  obtain ⟨κ,_,t,d⟩ := color hw.valid (fun i => (w i).length = 0)
    id (fun _ _ _ => True) (fun i => pick (w i))
  refine Urn.Pure.of_cover R hw.ctrl (fun j : κ => {i | t i = j})
    (fun _ => ⟨_,rfl⟩) ?_
  intro j
  have hv := hw.comp (fiberIn t j)
  rcases d j with hl|⟨x,a,c,ha,hp,_⟩
  · exact Urn.Pure.of_scalar _ _ _ hv.ctrl hl
  · obtain ⟨_,_,z,_,⟨e⟩⟩ := pivot h k hv x a ha c hp
    exact (pure h k z).exists_weave hv.ctrl (fun i => (e i).symm)

public lemma successor :
    ∃ D : Catalog R (F.layer n.succ N) n.succ, D.Pure :=
  Catalog.of_pure (step h k)

omit h k in
public lemma initial :
    ∃ D : Catalog R (F.layer 0 N) (0 : ℕ), D.Pure :=
  Catalog.of_pure fun hw =>
    Urn.Pure.of_scalar _ _ _ hw.ctrl (fun i => Nat.eq_zero_of_le_zero (hw.2 i))

end Stove
end Foundry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
