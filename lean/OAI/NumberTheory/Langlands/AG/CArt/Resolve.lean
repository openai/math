module

public import OAI.NumberTheory.Langlands.AG.CArt.Counit
public import OAI.NumberTheory.Langlands.AG.WK.EulerEW
public import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Resolving diagrams from the net
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace CArt

open Function Space Mesh BComplex

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {s t : EStamp G} {u : Set X.Pt}
variable {A B C : CommAlgCat.{0} k} {φ : A ⟶ B} {ψ : B ⟶ C}
variable {x : X A} {y : X B} {z : X C}

variable {D E F : CD G.mesh}

def NetQI (f : D ⟶ E) := CD.QI f.net

def Supp (D : CD G.mesh) (u : Set X.Pt) := ∀ n, (D.net.H n).NetSupp u

structure Ready (D : CD G.mesh) (u : Set X.Pt) : Prop where
  cart : D.Cart
  res : ∀ ⦃A⦄ (x : G.net.pt A), (D.obj x.val).Res
  supp : Supp D u

lemma Ready.of_qi {f : D ⟶ E} (i : NetQI f) (d : D.Cart) (e : Ready E u) :
    Ready D u where
  cart := d
  res _ x := (i x).res.mpr (e.res x)
  supp n _ _ x h := ⟨fun _ _ => (i x n).injective ((e.supp n x h).allEq ..)⟩

private lemma bc_change {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {M M' : ModuleCat.{0} R} {N N' : ModuleCat.{0} S}
    {f : M →ₛₗ[σ] N} {g : M' →ₛₗ[σ] N'}
    {a : M →ₗ[R] M'} {b : N →ₗ[S] N'} (e : ∀ x, g (a x) = b (f x))
    (i : Bijective a) (j : Bijective b) (h : IsBC g) : IsBC f := by
  let v := LinearEquiv.ofBijective b j
  have k : f = v.symm.toLinearMap.comp (g.comp a) := by
    apply LinearMap.ext; intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
    exact (v.left_inv _).symm
  rw [k]
  exact (IsBC.equiv _).comp (h.comp (IsBC.bijective_iff.mpr i))

abbrev wt (u : Set X.Pt) (D : CD G.mesh) := WK.netClass u D.net

variable [MeshAPI k]

lemma Ready.resolve (h : G.CanNet) (d : Ready D u) :
    ∃ P : WPerf X G.steps, P.Supp u ∧ ∃ f : P.cd ⟶ D, NetQI f := by
  obtain ⟨L, l, f, i⟩ := CD.exists_resolution (P := D.net) d.res
  have c : L.Cart := by
    apply MeshAPI.cart_cd h l
    intro A B φ x y a flat
    refine MeshFlatAPI.cart_of_h flat (l x) (l y) fun n => ?_
    refine bc_change ?_ (i x n) (i y n)
      (MeshFlatAPI.h_bc flat (d.cart (G.toMesh.arr a)) n)
    exact (f.H n).nat a
  obtain ⟨P, j, b⟩ := MeshAPI.cd_ext h l c
  obtain ⟨g, e⟩ := (MeshAPI.cd_hom (Q := D) h P.perf_cd P.cart_cd
    (fun _ _ _ _ _ a _ => d.cart a)).1 (j ≫ f)
  have r : NetQI g := fun _ x => ((i x).comp (b x).qi).congr (e x).symm
  have p := d.of_qi r P.cart_cd
  exact ⟨P, (MeshAPI.support h _ _).mpr p.supp, g, r⟩

lemma wt_qi (h : G.CanNet) {f : D ⟶ E} (i : NetQI f) (d : Ready D u) :
    wt u D = wt u E := by
  obtain ⟨P, p, g, q⟩ := d.resolve h
  have r : CD.Resolution P.net D.net := ⟨P.perf_net, g.net, q⟩
  exact (WK.netClass_resolution h p r).trans (WK.netClass_resolution h p (r.trans i)).symm

lemma wt_triangle (h : G.CanNet) (d : Ready D u) (e : Ready E u) (w : Ready F u)
    (t : CD.Triangle D E F) : wt u E = wt u D + wt u F := by
  obtain ⟨P, p, f, a⟩ := d.resolve h
  obtain ⟨S, b, g, c⟩ := e.resolve h
  obtain ⟨T, r, j, k⟩ := w.resolve h
  have x : CD.Resolution P.net D.net := ⟨P.perf_net, f.net, a⟩
  have y : CD.Resolution S.net E.net := ⟨S.perf_net, g.net, c⟩
  have z : CD.Resolution T.net F.net := ⟨T.perf_net, j.net, k⟩
  unfold wt
  rw [WK.netClass_resolution h p x, WK.netClass_resolution h b y, WK.netClass_resolution h r z]
  exact WK.of_triangle _ _ _ (MeshAPI.triangle h ((t.pull _).resolve x y z))

lemma wt_resolution (h : G.CanNet) {P : WPerf X G.steps} (p : P.Supp u)
    {f : P.cd ⟶ D} (i : NetQI f) : wt u D = WK.of P p :=
  WK.netClass_resolution h p ⟨P.perf_net, f.net, i⟩

-- A test condition on a point, stable upwards for flat base change.
lemma lift_resolution (h : G.CanNet)
    {P : WPerf X G.steps} {f : P.cd ⟶ D} (q : NetQI f) (cart : D.Cart)
    (c : ∀ {A}, X A → Prop)
    (flat : ∀ ⦃A B⦄ (φ : A ⟶ B) (x : X A), (ring φ).Flat → c x → c (X.map φ x))
    (solid : ∀ ⦃A B⦄ (φ : A ⟶ B) (x : G.net.pt A), c (X.map φ x.val) →
      Solid (scalarC (ring φ)) (D.obj x.val))
    {x : X A} (cx : c x) : (f.app x).QI := by
  obtain ⟨B, y, g, j⟩ := h.atlas
  have test {C} (φ : A ⟶ C) (ψ : B ⟶ C) (e : X.map ψ y = X.map φ x) (l : (ring φ).Flat) :
      (f.app (X.map φ x)).QI := by
    have d := solid ψ ⟨y, g⟩ (e.symm ▸ flat φ x l cx)
    exact (qi_base (f.nat (G.step e)) (P.cart _) (cart _)).mp
      (d.tensor (P.perf y) (q ⟨y, g⟩))
  intro n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro m hm
    refine eq_zero_of_near (A := A) fun p => ?_
    obtain ⟨C, φ, r, rfl, l, ψ, e⟩ := (j x).exists_flat p
    let a := G.step (φ := φ) (x := x) rfl
    apply (MeshFlatAPI.h_bc l (P.cart a) n).nearZero l
    refine .of_eq_zero _ ((test φ ψ e l n).injective ?_)
    have t : ((D.map a).H n) ((f.app x).H n m) = 0 := by rw [hm, map_zero]
    exact ((f.H n).nat a m).symm.trans (t.trans (map_zero ((f.app _).H n)).symm)
  · intro m
    change m ∈ ((f.app x).H n).range
    refine mem_of_near fun p => ?_
    obtain ⟨C, φ, r, rfl, l, ψ, e⟩ := (j x).exists_flat p
    let a := G.step (φ := φ) (x := x) rfl
    apply (MeshFlatAPI.h_bc l (cart a) n).nearMem l r
    apply (MeshFlatAPI.h_bc l (P.cart a) n).range_le_spanMap
      (j := (f.app (X.map φ x)).H n)
      (fun m => ((f.H n).nat a m).symm)
    exact (test φ ψ e l n).surjective _

end CArt
end OAI.NumberTheory.Langlands.AG
