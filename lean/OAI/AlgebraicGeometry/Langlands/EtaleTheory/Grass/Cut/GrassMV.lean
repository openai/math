module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass.GrassCut
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.MV
import OAI.NumberTheory.Langlands.Fpqc

/-! # Binary Mayer–Vietoris and mapping fibers -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass

open CategoryTheory NumberTheory.Langlands.AG Space

variable {O : CommAlgCat.{0} ℤ}

namespace Cut

open NumberTheory.Langlands

variable (c : Cut O)



lemma binary : zariski.Binary c.u c.v where
  left := zarChart (openImm_toAway _)
  right := zarChart (openImm_toAway _)
  mono_left := (openImm_toAway _).mono
  mono_right := (openImm_toAway _).mono
  cover := by
    rintro ⟨K,x⟩
    change GeoFld at K
    change spec K ⟶ Spec O at x
    obtain ⟨y,rfl⟩ : ∃ y : O ⟶ .of ℤ K, Spec.map y = x :=
      ⟨x.app (𝟙 _), ofPoint_app_id x⟩
    let p : zariski.Pt (Spec O) := ⟨K,Spec.map y⟩
    have lift z (h : y z ≠ 0) : p.Hit (Spec.map (toAway z)) := by
      obtain ⟨t,ht⟩ := exists_liftAway z y (isUnit_iff_ne_zero.mpr h)
      exact ⟨⟨K,Spec.map t⟩, congrArg (Site.Pt.mk (S:=zariski) K) (congrArg Spec.map ht)⟩
    by_cases ha : y c.a = 0
    · right; apply lift; intro hb
      obtain ⟨r,s,e⟩ := c.e.map y.hom.toRingHom
      change r * y c.a + s * y c.b = 1 at e
      rw [ha,hb,mul_zero,mul_zero,zero_add] at e
      exact zero_ne_one e
    · exact .inl (lift _ ha)

variable {F G : Coeff (Spec O)}

abbrev MV (F : Coeff (Spec O)) :=
  Cx.MV (F.ρ c.u) (F.ρ c.v) (F.r c.u c.f) (F.res c.g c.w)

lemma derived (F : Coeff (Spec O)) : c.MV (F.derived zariski) :=
  c.binary.coeff c.po.spec F

lemma mv_iff : c.MV F ↔ ∀ i, c.Part (F.term i) := by
  constructor
  · intro h i
    refine ⟨fun x e f ↦ (h i).inj ?_, ?_, ?_⟩
    · rw [map_zero]
      exact Prod.ext e f
    · intro y z e
      obtain ⟨x,hx⟩ := ((h i).exact (y,z)).mp (sub_eq_zero.mpr e)
      exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
    · intro t
      obtain ⟨⟨y,z⟩,e⟩ := (h i).surj t
      exact ⟨y,z,e⟩
  · intro h i
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x e
      exact (h i).sep x (congrArg Prod.fst e) (congrArg Prod.snd e)
    · intro t
      change (F.r c.u c.f).f i t.1 - (F.res c.g c.w).f i t.2 = 0 ↔ _
      rw [sub_eq_zero]
      constructor
      · intro e
        obtain ⟨x,ex,hx⟩ := (h i).glue _ _ e
        exact ⟨x,Prod.ext ex hx⟩
      · rintro ⟨x,rfl⟩
        exact (F.r_ρ ..).trans (F.res_ρ c.g c.w i x).symm
    · intro t
      obtain ⟨y,z,e⟩ := (h i).parts t
      exact ⟨(y,z),e⟩

lemma shift (h : c.MV F) : c.MV F.shift := by
  unfold MV
  rw [F.shift_res]
  intro i
  cases i with
  | zero =>
    exact ⟨fun _ _ _ ↦ rfl,fun _ ↦ ⟨fun _ ↦ ⟨0,rfl⟩,fun _ ↦ rfl⟩, fun _ ↦ ⟨0,rfl⟩⟩
  | succ i => exact h i

private lemma pair {P Q R T P' Q' R' T' : Ab}
    {a : P →+ Q} {b : P →+ R} {u : Q →+ T} {v : R →+ T}
    {a' : P' →+ Q'} {b' : P' →+ R'} {u' : Q' →+ T'} {v' : R' →+ T'}
    (h : Partition a b u v) (k : Partition a' b' u' v') :
    @Partition (.of (P × P')) (.of (Q × Q')) (.of (R × R')) (.of (T × T'))
      (a.prodMap a') (b.prodMap b') (u.prodMap u') (v.prodMap v') where
  sep _ e d := Prod.ext
    (h.sep _ (congrArg Prod.fst e) (congrArg Prod.fst d))
    (k.sep _ (congrArg Prod.snd e) (congrArg Prod.snd d))
  glue _ _ e := by
    obtain ⟨x,u,v⟩ := h.glue _ _ (congrArg Prod.fst e)
    obtain ⟨y,r,s⟩ := k.glue _ _ (congrArg Prod.snd e)
    exact ⟨(x,y),Prod.ext u r,Prod.ext v s⟩
  parts t := by
    obtain ⟨x,y,r⟩ := h.parts t.1
    obtain ⟨z,w,s⟩ := k.parts t.2
    exact ⟨(x,z),(y,w),Prod.ext r s⟩

private lemma fiber_res (φ : F.Hom G) (i) {X Y} {u : X ⟶ Spec O} {v : Y ⟶ Spec O}
    (t : Y ⟶ X) (w : t ≫ u = v) :
    (φ.fiber.term i).res t w =
    ((F.term i).res t w).prodMap ((G.shift.term i).res t w) := by
  subst v
  rfl

lemma fiber (φ : F.Hom G) (h : c.MV F) (k : c.MV G) :
    c.MV φ.fiber := by
  rw [c.mv_iff]
  intro i
  unfold Part
  rw [fiber_res]
  exact pair (c.mv_iff.mp h i) (c.mv_iff.mp (c.shift k) i)

/-- Separated binary restriction. -/
def Sep (P : Psh (Spec O)) : Prop :=
  ∀ x, P.ρ c.u x = 0 → P.ρ c.v x = 0 → x = 0

lemma mv_sep (h : c.MV F) (i : ℕ)
    (prev : ∀ j, j+1 = i →
      ∀ x, ∃ y z, (F.H j).r c.u c.f y - (F.H j).res c.g c.w z = x) :
    c.Sep (F.H i) := by
  intro x u v
  cases i with
  | zero =>
    exact h.injective (u.trans (map_zero _).symm) (v.trans (map_zero _).symm)
  | succ j =>
    obtain ⟨z,rfl⟩ := (h.exact_left j x).mp ⟨u,v⟩
    obtain ⟨a,b,e⟩ := prev j rfl z
    rw [F.H_res] at e
    exact (h.exact_right j z).mpr ⟨a,b,e⟩


private lemma nρ {X Y : Spc} {P Q : Psh X} (p : P.Hom Q)
    (t : Y ⟶ X) (x) : Q.ρ t (p.atX x) = p.app t (P.ρ t x) :=
  p.natural (𝟙 X) t x

private lemma parts {P Q : Psh (Spec O)} (p : P.Hom Q) (h : c.Part P)
    (hs : Function.Surjective (p.app (c.f ≫ c.u))) (x) :
    ∃ y z, Q.r c.u c.f y - Q.res c.g c.w z = x := by
  obtain ⟨x,rfl⟩ := hs x
  obtain ⟨y,z,rfl⟩ := h.parts x
  exact ⟨p.app _ y, p.app _ z, by rw [p.natural,p.res,map_sub]⟩

private lemma lift {P Q : Psh (Spec O)} (p : P.Hom Q)
    (h : c.Part P) (k : c.Sep Q)
    (hi : Function.Injective (p.app (c.f ≫ c.u)))
    (x : Q.Ob) (hu : ∃ y, p.app c.u y = Q.ρ c.u x)
    (hv : ∃ y, p.app c.v y = Q.ρ c.v x) :
    ∃ y, p.atX y = x := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  obtain ⟨y,hy,ey⟩ := h.glue a b (hi (by rw [← p.natural,← p.res,ha,hb,Q.r_ρ,Q.res_ρ]))
  exact ⟨y,sub_eq_zero.mp (k _ (by rw [map_sub,nρ,hy,ha,sub_self])
    (by rw [map_sub,nρ,ey,hb,sub_self]))⟩

lemma fiber_sep (φ : F.Hom G)
    (h : c.MV F ∨ ∀ i, c.Part (F.H i))
    (k : c.MV G) (i : ℕ)
    (ih : ∀ j, j+1 = i → Subsingleton ((φ.fiber.H j).val (c.f ≫ c.u))) :
    c.Sep (φ.fiber.H i) := by
  rcases h with h|h
  · exact c.mv_sep (c.fiber φ h k) i fun _ e _ ↦ ⟨0,0,(ih _ e).elim ..⟩
  intro x hu hv
  have hz : (φ.outFiber.H i).atX x = 0 :=
    (h i).sep _ (by rw [nρ,hu,map_zero]) (by rw [nρ,hv,map_zero])
  cases i with
  | zero => exact φ.atX.out_injective (hz.trans (map_zero _).symm)
  | succ j =>
    obtain ⟨y,hy⟩ := (φ.atX.exact_fiber j x).mp hz
    change (φ.loop j).atX y = x at hy
    subst x
    rw [nρ] at hu hv
    have hg := ((φ.app _).gap_fiber j).mpr (ih j rfl)
    exact (φ.atX.exact_loop j y).mpr (c.lift (φ.H j) (h j)
      (c.mv_sep k _ fun m e ↦ c.parts (φ.H m) (h m) (hg.surj e.symm)) hg.inj y
      (((φ.app c.u).exact_loop j _).mp hu) (((φ.app c.v).exact_loop j _).mp hv))

end Cut
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass
