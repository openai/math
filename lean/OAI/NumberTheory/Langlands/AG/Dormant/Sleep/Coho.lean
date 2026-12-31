module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Short
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Clad
public import OAI.NumberTheory.Langlands.AG.BComplex.Sleep.Top
public import OAI.NumberTheory.Langlands.AG.Dormant.Dress
public import OAI.NumberTheory.Langlands.AG.KoszE

/-!
# Cohomology under a pull of rooms
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Dormant.Sleep

open Space Mesh

variable {k : Type} [Field k]
variable {X Y : Room k} {A B : CommAlgCat.{0} k}

open Function BComplex

variable [MeshAPI k]

lemma rep {X : Space k} {G : GD X} (h : G.CanNet)
    (P : WPerf X G.steps) (i) : CohoRep P i (coho P i) := by
  have w : (P.cd.H i).Wet :=
    fun _ _ _ _ _ a fl => MeshFlatAPI.h_bc fl (P.cart a) i
  have n : (P.cd.H i).net.Wet :=
    fun _ _ _ _ _ a fl => w (G.toMesh.arr a) fl
  obtain ⟨M,⟨e⟩⟩ := n.exists_net h
  obtain ⟨f,b⟩ := (MeshAPI.md_hom h M.cart_md w).2 e.hom
  exact cohoRep_coho P ⟨M,f,b.symm ▸ MD.bij_iso e⟩

lemma net_iso_test {x : X.space A} (hx : Moon x) (t : X.gd.CanNet)
    {M N : EQC X.gd} (f : M.net ⟶ N.net) (b : Bijective (f.app ⟨x,hx.flat⟩)) :
    Nonempty (M ≅ N) := by
  obtain ⟨g,rfl⟩ := (EQC.net_map_bijective t).2 f
  have e : MD.Bij g.md.net :=
    fun _ y => ⟨inj_test (f := g.hom) hx b.1 y.2,
      onto_test (g := g) hx.surj b.2 y.val⟩
  exact ⟨EQC.ofNetIso t e.iso⟩

variable [AtlasInput k] [ChartedAPI k] [ChartedExtra k]

variable {n : ℤ} {P : Y.Gen}

lemma iso_net (P : Y.Gen) (i) :
    Nonempty ((coho P.val i).net ≅ P.val.net.H i) :=
  let ⟨_,b⟩ := rep (can Y) P.val i
  ⟨b.iso⟩

lemma iso_app (P : Y.Gen) (i) {y : Y.space A} (a : Flat (ofPoint y)) :
    Nonempty ((coho P.val i).val.obj y ≃ₗ[A] (P.val.obj y).H i) :=
  let ⟨e⟩ := iso_net P i
  ⟨MD.isoApp e ⟨y,a⟩⟩

lemma pd (h : Above Y n P) {y : Y.space A} (a : Flat (ofPoint y)) (i) (hi : n < i) :
    PerfLength A 1 ((P.val.obj y).H i) :=
  let ⟨e⟩ := iso_app P i a
  ((h i hi).len y a).congr e

lemma coat (h : Above Y n P) : Coat Y (coho P.val n) := by
  obtain ⟨_,y,a⟩ := moon Y.floor.chart
  have := BComplex.Sleep.coho_fp (P.val.perf y) (pd h a.flat)
  obtain ⟨e⟩ := iso_app P n a.flat
  have fp := fp_test _ a.surj (Module.FinitePresentation.of_equiv e.symm)
  have hs := (MeshAPI.support (can Y) _ _).mp P.property n
  refine ⟨fp,held (can Y) fp.isFinite ?_⟩
  obtain ⟨E⟩ := iso_net P n
  intro B _ x hx
  have := hs x hx
  exact (MD.isoApp E x).injective.subsingleton

lemma iso_pull (u : Arrow X Y) (h : Above Y n P) :
    Nonempty (coho (u.gen P).val n ≅ u.pull.obj (coho P.val n)) := by
  obtain ⟨f,b⟩ := rep (can Y) P.val n
  obtain ⟨e⟩ := iso_net (u.gen P) n
  let m : (u.pull.obj (coho P.val n)).md ⟶ (u.gen P).val.cd.H n := {
    app x := f.app (u.f.app x)
    nat {A B ψ x z} a v :=
      (f.nat ((show X.gd.Step ψ x z from a).push u.gd) v).trans
        (congrArg _ (EQC.md_map_pull u.gd _ a v)) }
  obtain ⟨_,y,hy⟩ := moon Y.floor.chart
  obtain ⟨_,x,hx,φ,p⟩ := moon_over X.floor.chart Y.floor.chart u.f hy
  refine Nonempty.map Iso.symm (net_iso_test hx (can X) (m.net ≫ e.inv) ?_)
  suffices Bijective (f.app (u.f.app x)) from
    (MD.bij_iso e.symm ⟨x,hx.flat⟩).comp this
  let a := Y.gd.step p
  have g i (hi : n < i) : Fresh (ring φ) ((P.val.obj y).H i) :=
    let ⟨l⟩ := iso_app P i hy.flat
    (fresh u (h i hi) hx hy.flat φ p).equiv l
  have c : IsBC ((P.val.cd.H n).map a) :=
    BComplex.Sleep.step (P.val.perf y) (P.val.cart a) (pd h hy.flat) g
  have s : Bijective (f.app y) := b ⟨y,hy.flat⟩
  rw [← IsBC.bijective_iff,← ((coho P.val n).cart_md a).comp_iff]
  have eq : ((P.val.cd.H n).map a).comp (f.app y) =
      (f.app (u.f.app x)).comp ((coho P.val n).md.map a) :=
    LinearMap.ext (f.nat a)
  rw [← eq]
  exact c.comp (IsBC.bijective_iff.mpr s)

lemma bound (P : Y.Gen) :
    ∃ a b : ℤ, ∀ ⦃X⦄ (u : Arrow X Y) (i), i ∉ Set.Icc a b → Van (coho (u.gen P).val i) := by
  obtain ⟨_,y,hy⟩ := moon Y.floor.chart
  obtain ⟨a,b,t⟩ := (P.val.obj y).bound
  refine ⟨a,b,fun X u i h => ?_⟩
  rw [Set.mem_Icc] at h
  obtain ⟨_,x,hx,φ,p⟩ := moon_over X.floor.chart Y.floor.chart u.f hy
  obtain ⟨Z,j,l,c,r,_⟩ := P.val.cart (Y.gd.step p)
  have z : Z.p i = 0 := c.ext (fun _ => by rw [j.p_m,t i (by omega),map_zero]; rfl)
  have v : Z.Vanish i := vanishes (by rw [z]; exact fun _ => rfl)
  have : Subsingleton (Z.H i) := ⟨fun _ _ => (v _).trans (v _).symm⟩
  have : Subsingleton (((u.gen P).val.obj x).H i) := (r.qi i).2.subsingleton
  obtain ⟨e⟩ := iso_app (u.gen P) i hx.flat
  exact van_test hx.surj e.injective.subsingleton

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
