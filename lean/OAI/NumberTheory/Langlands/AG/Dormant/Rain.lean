module

public import OAI.NumberTheory.Langlands.AG.Dormant.Fuel
public import OAI.NumberTheory.Langlands.AG.Mesh.MD.Rain

/-! # Rain splashes -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open _root_.CategoryTheory Space Mesh

variable {k : Type} [Field k] [MeshAPI k] [DressAPI k]

omit [DressAPI k] in
lemma rain_lift {X : Space k} {G : GD X} (c : G.CanNet)
    {L M : EQC G} {N : MD G.mesh} (e : M.md ⟶ N) (b : MD.Bij e.net)
    (f : L.md ⟶ N) :
    ∃ g : L ⟶ M, ∀ ⦃A⦄ (x : X A), Flat (ofPoint x) →
      ∀ v, e.app x (g.md.app x v) = f.app x v := by
  let r {A} (x : G.net.pt A) := LinearEquiv.ofBijective _ (b x)
  let j {A} (x : G.net.pt A) := (r x).symm.toLinearMap.comp (f.net.app x)
  have w {A} (x : G.net.pt A) (v) :
      e.net.app x (j x v) = f.net.app x v :=
    (r x).apply_symm_apply _
  let z : L.net ⟶ M.net := ⟨j,by
    intro _ _ _ x y a v
    apply (b y).1
    rw [← e.net.nat, w,w]
    exact f.net.nat _ _⟩
  obtain ⟨g,h⟩ := (MeshAPI.md_hom c L.cart_md (N := M.md)
    (fun _ _ _ _ _ a _ => M.cart_md a)).2 z
  refine ⟨EQC.ofMdHom g, fun _ x y v => ?_⟩
  change e.app x (g.net.app ⟨x,y⟩ v) = _
  rw [h]
  exact w ⟨x,y⟩ v

lemma rain_splash {Y : Pane k} (c : Y.gd.CanNet)
    {P : WPerf Y.space Y.gd.steps} {n : ℤ}
    {U : Set Y.space.Pt} (o : IsOpen U) (d : Y.Thin Uᶜ)
    {r : ℕ} {L : Fin r → ELine Y.gd} (a : ∀ i, Seen Y (L i))
    (f : ∀ i, (L i).sheaf.md ⟶ P.cd.H n)
    (h : ∀ ⦃A⦄ (x : Y.space A), Set.range (point x) ⊆ U → MD.Rains f x) :
    Splash Y (coho P n) := by
  obtain ⟨e,b⟩ := DressAPI.rep c P n
  choose g w using fun i => rain_lift c e b (f i)
  refine ⟨_,d,_,_,a,g,?_⟩
  intro A F x p hp
  change MD.Rains (fun i => (g i).md) x
  refine MD.rains_field_of_open c (fun i => (L i).sheaf.cart_md) (coho P n).cart_md
    o ?_ F p (not_not.mp hp)
  intro B y t s
  exact (MD.rains_iff (e.app y) (b ⟨y,t⟩) (fun i => w i y t)).mpr (h _ s)

omit [DressAPI k] [MeshAPI k] in
lemma pull_rain {X Y : Space k} {G : GD X} {H : GD Y} {q : Y ⟶ X} (u : GD.Map H G q)
    {P : WPerf X G.steps} {n : ℤ} {r : ℕ} {L : Fin r → ELine G}
    (f : ∀ i, (L i).sheaf.md ⟶ P.cd.H n) :
    ∃ g : ∀ i, ((L i).pull u).sheaf.md ⟶ (P.pullF u.steps).cd.H n,
    ∀ ⦃A⦄ (y : Y A), MD.Rains f (q.app y) → MD.Rains g y := by
  refine ⟨fun i => ⟨fun x => (f i).app (q.app x),?_⟩, fun _ _ h => h⟩
  intro _ _ _ _ y a v
  exact ((f i).nat (u.steps.arr a) v).trans (congrArg ((f i).app (q.app y))
    ((L i).sheaf.stepMap_eq (a.push u) (q.naturality _ _).symm v))

end OAI.NumberTheory.Langlands.AG.Dormant
