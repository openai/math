module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CohomSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adjunction
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Batch
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar
import Mathlib.Topology.LocallyConstant.Basic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Closed

/-! # Connectedness and disjoint sums -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space

variable {S : Site} {X : Spc}

namespace Adic

variable {ℓ : ℕ} (T : Tower ℓ)

lemma gammaConst_conn [Concrete] [ConnectedSpace X.Pt] :
    (gammaConst etale X T).Bijective := by
  let p : etale.Pt X := Classical.ofNonempty
  intro n
  refine ⟨fun x y e => congrArg (fun z => z.1 p) e, fun s => ?_⟩
  let z : etale.Pt X → T.obj n := s.1
  have lc : IsLocallyConstant z :=
    (IsLocallyConstant.iff_eventually_eq z).mpr fun q =>
      Site.Pt.eventually_iff.mpr ((Sh.const_mem_iff (𝟙 X) _).mp s.2 q)
  exact ⟨s.1 p,Subtype.ext (funext fun q =>
    lc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial)⟩

lemma gammaConst_split (p : S.Pt X) (h : p.Split) :
    (gammaConst S X T).Bijective := by
  intro n
  apply ((((const S X T).obj n).split_eval p h).of_comp_iff' _).mp
  exact bijective_id

end Adic

namespace RAdic

open Adic

variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma connected_of_gamma
    (h : (gammaConst S X (Tower.scalar ℓ)).Bijective) :
    (alg S ℓ X).Connected := by
  let F := ((unit ℓ S X).enter).comp (gammaConst S X (Tower.scalar ℓ))
  have t : F.Bijective :=
    fun n => (((unit ℓ S X).obj n).enter_bijective).comp (h n)
  have e : F.Q (Tower.qOne ℓ) = (alg S ℓ X).one :=
    F.Q_of _
  refine (congrArg Bijective ?_).mp (t.Q.comp (Tower.qOne_bijective ℓ))
  funext x
  rw [Function.comp_apply,map_smul,e]

lemma connected [Concrete] [ConnectedSpace X.Pt] :
    (alg etale ℓ X).Connected :=
  connected_of_gamma ℓ (gammaConst_conn _)

lemma point (p : S.Pt X) (h : p.Split) : (alg S ℓ X).Point := by
  refine ⟨connected_of_gamma ℓ (gammaConst_split _ p h), ?_⟩
  rintro (_|n) e
  · exact (e rfl).elim
  let A := unit ℓ S X
  have zero (x : (A.H (n+1)).Q) : x = 0 := by
    obtain ⟨a,x,rfl⟩ := Tower.smul_integral x
    have t : x = 0 := Tower.lim.ext' fun m => ((A.obj m).split_vanish p h n).allEq _ _
    rw [t,map_zero,smul_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end RAdic

universe u

structure Sheets (S : Site) {ι : Type u} {Y : ι → Spc} (f : ∀ i, Y i ⟶ X) : Prop where
  chart (i) : S.Chart (f i)
  bij : Bijective (fun x : (Σ i, S.Pt (Y i)) => x.2.map (f x.1))

variable {ι : Type 1} {Y : ι → Spc} {f : ∀ i, Y i ⟶ X}

lemma Sheets.pt (h : Sheets S f) (V : S.Pt X → Type*) :
    Bijective (fun x : ∀ p, V p => fun i (q : S.Pt (Y i)) => x (q.map (f i))) := by
  let e := Equiv.ofBijective _ h.bij
  exact (Equiv.piCurry (fun i (q : S.Pt (Y i)) => V (q.map (f i)))).bijective.comp
    (Equiv.piCongrLeft' V e.symm).bijective

private lemma Sheets.disc (h : Sheets S f) (A : Psh X)
    (d : A.Discontinuous S) :
    Bijective (fun x => fun i => A.ρ (f i) x) := by
  obtain ⟨D⟩ := d
  have a : Bijective (fun y : ∀ i, (A.val (f i)) => fun i => D.coord (h.chart i) (y i)) :=
    (Equiv.piCongrRight (fun i => Equiv.ofBijective _ (D.bij (h.chart i)))).bijective
  apply (a.of_comp_iff' _).mp
  refine (congrArg Bijective ?_).mpr
    ((h.pt (fun p => D.pt p)).comp (D.bij (S.id X)))
  funext x i q
  exact D.natural (f i) (S.id X) (h.chart i) x q

lemma Sh.sheets (A : Sh S X) (h : Sheets S f) (k) :
    Bijective (fun x i => A.pullH (f i) k x) := by
  let B i := (A.pull (f i)).R
  let g : A.R.Hom (Cx.pi B) := Cx.Pi.lift (fun i => A.pullR (f i))
  have t : g.QI := by
    apply Cx.Hom.qi_of_bijective
    intro j
    exact h.disc (A.resolved.term j) (A.psh.one.discontinuous_derived S j)
  refine (congrArg Bijective ?_).mp ((Cx.Pi.H_bijective k).comp (t k))
  funext x i
  change ((Cx.Pi.eval i).H k) (g.H k x) = _
  rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H]
  rfl

private lemma Tower.Q_many {ℓ : ℕ} [Fact ℓ.Prime] [Finite ι]
    (T : ι → Tower ℓ) (U : Tower ℓ) (g : ∀ i, U.Hom (T i))
    (h : ∀ n, Bijective (fun x i => (g i).app n x)) :
    Bijective (fun x i => (g i).Q x) := by
  let := Fintype.ofFinite ι
  let b : U.Hom (batch T) :=
    { app := fun n => AddMonoidHom.pi (fun i => (g i).app n)
      comm := fun n x => funext fun i => (g i).comm n x }
  have hb : b.Bijective := h
  refine (congrArg Bijective ?_).mp ((idx_Q T).comp hb.Q)
  funext x i
  change (idx T i).Q (b.Q x) = _
  rw [← LinearMap.comp_apply, ← Tower.Hom.comp_Q]
  rfl

lemma Adic.sheets {ℓ : ℕ} [Fact ℓ.Prime] [Finite ι]
    (A : Adic ℓ S X) (h : Sheets S f) (k) :
    Bijective (fun x i => (A.pullH (f i) k).Q x) :=
  Tower.Q_many _ _ (fun i => A.pullH (f i) k) (fun n => (A.obj n).sheets h k)

lemma Sheets.open [Concrete]
    (ho : ∀ i, OpenImm (f i))
    (hd : Pairwise (fun i j => Disjoint (Set.range (ptMap (f i))) (Set.range (ptMap (f j)))))
    (hc : ∀ x, ∃ i, x ∈ Set.range (ptMap (f i))) :
    Sheets etale f := by
  refine ⟨fun i => open_etChart (ho i),?_,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ e
    change p.map (f i) = q.map (f j) at e
    have : i = j := by
      by_contra h
      exact (Set.disjoint_left.mp (hd h)) (p.hit (f i)).loc
        (by rw [e]; exact (q.hit (f j)).loc)
    subst j
    exact congrArg _ ((embedded_open (ho i)).inj e)
  · intro p
    obtain ⟨i,hi⟩ := hc p.loc
    obtain ⟨q,rfl⟩ := (Site.Pt.hit_open (ho i)).mpr hi
    exact ⟨⟨i,q⟩,rfl⟩

lemma RAdic.pieces [Concrete] (ℓ : ℕ) [Fact ℓ.Prime]
    {I : Type} [Finite I] {Y' : I → Spc} (g : ∀ i, Y' i ⟶ X)
    (ho : ∀ i, OpenImm (g i))
    (hd : Pairwise (fun i j => Disjoint (Set.range (ptMap (g i))) (Set.range (ptMap (g j)))))
    (hc : ∀ x, ∃ i, x ∈ Set.range (ptMap (g i)))
    (k) :
    Bijective (fun x i => pull etale ℓ (g i) k x) := by
  let e : ULift.{1} I ≃ I := Equiv.ulift
  have h : Sheets etale (fun i => g (e i)) := by
    apply Sheets.open (fun i => ho _) (fun _ _ t => hd (e.injective.ne t))
    intro x
    obtain ⟨i,hi⟩ := hc x
    exact ⟨⟨i⟩,hi⟩
  apply ((Equiv.piCongrLeft' (fun i => alg etale ℓ (Y' i) k) e.symm).bijective.of_comp_iff' _).mp
  exact (Adic.unit ℓ etale X).sheets h k

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
