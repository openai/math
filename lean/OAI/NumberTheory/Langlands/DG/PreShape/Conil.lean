module

public import OAI.NumberTheory.Langlands.DG.Shape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace PreShape

variable {K : PreShape}

abbrev Sub (K : PreShape) := ∀ i j, Submodule ℚ (K.edge i j)

def Inductive (K : PreShape) (S : K.Sub) : Prop :=
  ∀ {i j n} {x : K.edge i j}, Deg n x → K.eps x = 0 →
    K.reduced x ∈ K.reducedSpan S i j → x ∈ S i j

theorem join_mem {S : K.Sub} {i j k m n} {x : K.edge j k} {y : K.edge i j}
    (hx : Deg m x) (ex : K.eps x = 0) (sx : x ∈ S j k)
    (hy : Deg n y) (ey : K.eps y = 0) (sy : y ∈ S i j) :
    K.join x y ∈ K.reducedSpan S i k :=
  Submodule.subset_span ⟨j,x,sx,y,sy,m,n,hx,hy,ex,ey,rfl⟩

theorem reducedSpan_le {S : K.Sub} {i k} {T : Submodule ℚ (K.duo i k)}
    (h : ∀ j x y m n, Deg m x → K.eps x = 0 → x ∈ S j k →
          Deg n y → K.eps y = 0 → y ∈ S i j → K.join x y ∈ T) :
    K.reducedSpan S i k ≤ T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,x,sx,y,sy,m,n,hx,hy,ex,ey,rfl⟩
  exact h j x y _ _ hx ex sx hy ey sy

theorem reduced_eq {i j} (x : K.edge i j) :
    K.reduced x = K.delta x - K.join (K.point j) x - K.join x (K.point i) := rfl

theorem mod_reduced {S : K.Sub} {i k} {a : K.edge i k}
    (ha : K.reduced a ∈ K.reducedSpan S i k)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (f : K.duo i k →ₗ[ℚ] V)
    (h : ∀ j x y m n, Deg m x → K.eps x = 0 → x ∈ S j k →
          Deg n y → K.eps y = 0 → y ∈ S i j → f (K.join x y) = 0) :
    f (K.delta a) = f (K.join (K.point k) a) + f (K.join a (K.point i)) := by
  have e : f (K.reduced a) = 0 := reducedSpan_le (T := f.ker) h ha
  rwa [reduced_eq,map_sub,map_sub,sub_sub,sub_eq_zero] at e

theorem Hom.map_reduced {L : PreShape} (r : K.Hom L) {i j} (a : K.edge i j) :
    L.reduced (r.map a) = r.duoMap (K.reduced a) := by
  rw [reduced_eq,reduced_eq,map_sub,map_sub,r.map_delta,r.duoMap_join,r.duoMap_join,
    r.map_point,r.map_point]

theorem Inductive.on_map {L : Shape} (r : L.toPreShape.Hom K) {S : K.Sub}
    (h : K.Inductive S)
    {i j} {a : L.edge i j} (ha : L.eps a = 0) :
    r.map a ∈ S (r.obj i) (r.obj j) := by
  refine L.conil (fun _ _ => (S _ _).comap r.map.val) ?_ _ _ a ha
  intro i j n x hx ex p
  apply h (r.map.deg hx) ((r.map_eps _).trans ex)
  rw [r.map_reduced]
  refine reducedSpan_le (T := (K.reducedSpan S _ _).comap r.duoMap) ?_ p

  intro _ y z _ _ hy ey sy hz ez sz
  rw [Submodule.mem_comap,r.duoMap_join]
  exact join_mem (r.map.deg hy) ((r.map_eps _).trans ey) sy
    (r.map.deg hz) ((r.map_eps _).trans ez) sz

end PreShape
end OAI.NumberTheory.Langlands.DG
