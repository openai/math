module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AffineCartesian
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit

/-! # Continuity for coefficients restricted from a base -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Function

variable {S : Site} {X U V W : Spc}

namespace Sh

public lemma atPoint_base_compare (F : Sh S X) (g : U ⟶ X) (p : S.Pt U) (z) :
    (F.pull g).atPoint p (F.psh.base S g (y := p.x) rfl z) =
      F.atPoint (p.map g) z :=
  congrArg (fun s => s.1 ⟨_, 𝟙 _⟩) (F.psh.cartBase_ε S (u := g) p.x z)

public lemma bijective_psh_base (F : Sh S X) (g : U ⟶ X) (p : S.Pt U) :
    Bijective (F.psh.base S g (y := p.x) rfl) := by
  change Bijective (β := (F.pull g).psh.stalk S p.x) _
  apply (((F.pull g).bijective_atPoint p).of_comp_iff' _).mp
  exact Eq.mpr (congrArg Bijective (funext (F.atPoint_base_compare g p))) (F.bijective_atPoint _)

public lemma bijective_stalk_derived_step (F : Sh S X) (g : U ⟶ X)
    (p : S.Pt U) (n : ℕ) :
    Bijective ((F.derived.H n).base S g (y := p.x) rfl) := by
  cases n with
  | zero =>
    let t := F.psh.enterPresheaf S
    have hl : Bijective (t.stalk S (p.x ≫ g)) := F.psh.local_enter S (p.map g)
    have hr : Bijective ((t.pull g).stalk S p.x) := (F.psh.pull g).local_enter S p
    have e : (F.derived.H 0).base S g (y := p.x) rfl ∘ t.stalk S _ =
        (t.pull g).stalk S p.x ∘ F.psh.base S g (y := p.x) rfl :=
      funext fun _ => ((S.stalkBase g (y := p.x) rfl).natural t _).symm
    apply (hl.of_comp_iff _).mp
    rw [e]
    exact hr.comp (F.bijective_psh_base g p)
  | succ n =>
    exact ⟨fun _ _ _ => (F.psh.pos_germ (p.map g) n).allEq ..,
      fun _ => ⟨0, ((F.psh.pull g).pos_germ p n).allEq ..⟩⟩

end Sh

namespace Coeff

variable (A : Coeff X)
variable {u : U ⟶ X} {v : V ⟶ X} {w : W ⟶ X}

private def reb (f : V ⟶ U) (e : f ≫ u = v) :
    ((A.pull u).pull f).Hom (A.pull v) := by subst v; exact id _

private abbrev tr (f : V ⟶ U) (e : f ≫ u = v) :
    (A.pull u).Step (A.pull v) := ⟨f, reb A f e⟩

private lemma tr_id (f : U ⟶ U) (e : f ≫ u = u) (h : f = 𝟙 U) :
    tr A f e = Step.unit (A.pull u) := by subst f; rfl

private lemma tr_comp (f : V ⟶ U) (e : f ≫ u = v)
    (g : W ⟶ V) (d : g ≫ v = w)
    (k : W ⟶ U) (l : k ≫ u = w) (h : g ≫ f = k) :
    (tr A f e).next (tr A g d) = tr A k l := by subst k v w; rfl

private lemma tr_run (f : V ⟶ U) (e : f ≫ u = v) :
    (tr A f e).run = A.res f e := by subst v; rfl

private lemma tr_germ (f : V ⟶ U) (e : f ≫ u = v) (n : ℕ) (p : S.Pt V)
    (h : Bijective (((A.pull u).H n).base S f (y := p.x) rfl)) :
    Bijective ((tr A f e).germMap S (y := p.x) rfl n) := by
  subst v
  unfold Step.germMap
  have hz : Bijective (((A.pull (f ≫ u)).id.H n).stalk S p.x) :=
    Psh.Hom.stalk_bijective _ _ _ (fun M => by
      change Bijective ((A.val (M.u ≫ f ≫ u)).id.H n)
      rw [Cx.Hom.id_H]
      exact bijective_id)
  exact hz.comp h

variable {ι : Type} [Preorder ι] {s : InvSystem ℤ ι}
  {L : Spc} {π : ∀ i, L ⟶ s.obj i}

public theorem affine_sections [AffineSpreadLaw] [S.Spreading]
    [IsDirectedOrder ι] [Nonempty ι]
    (h : s.IsAffineLimit π)
    (b : ∀ i, s.obj i ⟶ X) (l : L ⟶ X)
    (w : ∀ {i j} (a : i ≤ j), s.map a ≫ b i = b j) (e : ∀ i, π i ≫ b i = l)
    (desc : A.Descent S)
    (loc : ∀ i n (p : S.Pt L), Bijective
      (((A.pull (b i)).H n).base S (π i) (y := p.x) rfl))
    (push : ∀ i, ∃ B : Coeff (s.obj i), B.Descent S ∧
      ∃ f : (B.pull (π i)).Hom (A.pull l), (Step.mk (A := B) _ f).Cartesian)
    (n : ℕ) :
    Colim (fun a => (A.res _ (w (leOfHom a))).H n) (fun i => (A.res _ (e i)).H n) := by
  let d : Stage s := {
    A i := A.pull (b i)
    τ a := reb A _ (w a)
    refl i := tr_id A _ _ (s.map_refl i)
    comp a z := tr_comp A _ _ _ _ _ _ (s.map_trans a z)
  }
  let c : d.CoCone π (A.pull l) := {
    leg i := reb A _ (e i)
    comm a := tr_comp A _ _ _ _ _ _ (h.comm a)
  }
  have iso (p : S.Pt L) m i : Bijective (c.endJump p m i) :=
    tr_germ A _ (e i) _ _ (loc i m p)
  have hc : c.global n := by
    refine c.affine_compare h push ?_ ?_ ?_ n
    · intro i V v P hp; exact desc (v ≫ b i) hp
    · intro p m i x hx
      have : x = 0 := (iso p m i).1 (by rw [hx,map_zero])
      exact ⟨i,le_rfl,by rw [this,map_zero]⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact fun p m z => ⟨i,(iso p m i).2 z⟩
  simp only [← tr_run]
  exact hc

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
