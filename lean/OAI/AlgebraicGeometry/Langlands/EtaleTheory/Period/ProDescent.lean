module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Relative
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI

/-! Proper descent for torsion sheaves in characteristic zero. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y U : Spc}

lemma disc_push {S : Site} (f : Y ⟶ X) (A : Coeff Y) (i)
    (d : (A.term i).Discontinuous S) :
    ((A.push f).term i).Discontinuous S := by
  obtain ⟨D⟩ := d
  let lifts (p : S.Pt X) := { y : S.space p.probe ⟶ Y // y ≫ f = p.x }
  let rise {U} (u : U ⟶ X) (q : S.Pt U) (y : lifts (q.map u)) : S.Pt (pb f u) :=
    ⟨q.probe,pb.lift y.1 q.x y.2⟩
  let fall {U} (u : U ⟶ X) (p : S.Pt (pb f u)) :
      lifts ((p.map (pb.snd f u)).map u) :=
    ⟨p.x ≫ pb.fst f u, congrArg (p.x ≫ ·) (pb.condition ..)⟩
  refine ⟨{
    pt := fun p => .of (∀ y : lifts p, D.pt ⟨p.probe,y.1⟩)
    coord := fun hu => AddMonoidHom.mk'
      (fun x q y => D.coord (S.fst f hu) x (rise _ q y))
      (fun x y => funext fun q => funext fun z =>
        congrFun (map_add (D.coord (S.fst f hu)) x y) (rise _ q z))
    bij := ?_
    natural := ?_ }⟩
  · intro U u hu
    constructor
    · intro x y e
      exact (D.bij (S.fst f hu)).1 (funext fun p =>
        congrFun (congrFun e (p.map (pb.snd f u))) (fall u p))
    · intro x
      obtain ⟨y,e⟩ := (D.bij (S.fst f hu)).2 (fun p => x _ (fall u p))
      exact ⟨y,funext fun q => funext fun z => congrFun e (rise u q z)⟩
  · intro U V u g hu hv x q
    exact funext fun y => D.natural (Coeff.pushMap f u g)
      (S.fst f hu) (S.fst f hv) x (rise _ q y)

variable [ProperBC] [Concrete] {ℓ n : ℕ} [Fact ℓ.Prime]

omit [Concrete] in
lemma solid_dp [IsScheme X] (c : ∀ p : etale.Pt X, CharZero p.F)
    {f : Y ⟶ X} (hf : Proper f)
    {A : Sh etale Y} (k : A.Killed (ℓ^n)) :
    Solid etale (A.dp f) where
  disc i := disc_push f A.resolved i (A.psh.one.discontinuous_derived etale i)
  qi q := by
    have := c q
    exact (spec_qi_iff ..).mpr (ProperBC.fiber hf k q (by
      exact_mod_cast (Fact.out : ℓ.Prime).ne_zero))

/-- Hypotheses for proper descent; intended for a proper scheme over
a field of characteristic zero. The finite sample only needs to detect
coverage by proper maps (take generic probes). -/
structure Radar (X : Spc) : Prop where
  scheme {U : Spc} {u : U ⟶ X} (h : properSite.Chart u) : IsScheme U
  char (p : etale.Pt X) : CharZero p.F
  sample {U : Spc} {u : U ⟶ X} (h : properSite.Chart u) :
    ∃ t : Finset (properSite.Pt U),
      ∀ q : properSite.Pt U, ∃ p ∈ t, ∀ {V : Spc} (f : V ⟶ U), properSite.Chart f →
        (∃ y, y ≫ f = p.x) → ∃ y, y ≫ f = q.x

lemma proUnit (r : Radar X)
    {A : Sh etale X} (k : A.Killed (ℓ^n)) :
    ((A.resolved.unit properSite).atX).QI := by
  refine Coeff.unit_on_basis A.resolved (fun u => properSite.Chart u)
    (fun _ _ h => h) ?_ (properSite.id X)
  intro U u hu P _ l
  obtain ⟨t,ht⟩ := r.sample hu
  choose M hM using fun p : t => l p.1
  let Q : Family U := ⟨_, fun p => (M p).U, fun p => (M p).u⟩
  have c : Q.Cover properSite := by
    refine ⟨fun p => (M p).chart, fun g x => ?_⟩
    obtain ⟨p,hp,f⟩ := ht ⟨g,x⟩
    let j : t := ⟨p,hp⟩
    exact ⟨j,f _ (M j).chart ⟨_,(M j).w⟩⟩
  refine ⟨Q,c,?_,fun _ _ => properSite.comp (c.base _) hu,hM⟩
  have := r.scheme hu
  have ch (q : etale.Pt U) : CharZero q.F := r.char (q.map u)
  have : Finite Q.I := inferInstanceAs (Finite t)
  refine Relative.descent _ Q etale ?_ ?_
  · intro q
    obtain ⟨i,y,e⟩ := c.lift ⟨q.probe,ch q⟩ q.x
    exact ⟨⟨i,y,e⟩⟩
  · intro n w
    exact solid_dp ch (Concrete.proper (c.base w)) ((k.pull u).pull (Q.base w))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
