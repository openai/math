module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tangent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Diagonal.FiniteDiagonal

/-!
# Tangent criterion for still fiber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory

namespace BSD.P6.PathMark.Fabric

variable {X Y : QP ℚ} {p : X ⟶ Y} {u : ℚ →+* ℂ} {y : Y.space.pt u}
    {a : Y.space.AffChart} {b : X.space.AffChart}

open TrivSqZeroExt

theorem point_over (m : b.MapsTo p.hom a) (hy : a.contains y)
    (χ : b.S →+* ℂ) (hχ : χ.comp m.map = a.lift hy) :
    p.hom.app u (X.space.map χ (Subsingleton.elim _ _) b.pt) = y := by
  rw [p.hom.naturality,←m.app_pt,map_map]
  exact (Y.space.map_congr hχ _).trans (a.map_lift hy)

theorem still_tangent (m : b.MapsTo p.hom a) (hy : a.contains y)
    (h : ∀ x, p.hom.app u x = y → Function.Injective (p.hom.tangent x)) :
    Diagonal.Still m.map (a.lift hy) := by
  intro χ hχ d add mul zero z
  let i := SplitSq.incl ℂ ℂ
  let j : b.S →+* TrivSqZeroExt ℂ ℂ := {
    toFun := fun s => ⟨χ s,d s⟩
    map_zero' := ext (map_zero χ) (by simpa using zero 0)
    map_one' := ext (map_one χ) (by simpa using zero 1)
    map_add' := fun _ _ => ext (map_add χ _ _) (add _ _)
    map_mul' := fun c e => ext (map_mul χ _ _) ((mul c e).trans (by simp [mul_comm]))
  }
  let x := X.space.map (g := u) χ (Subsingleton.elim _ _) b.pt
  let v : X.space.Tangent x :=
    ⟨X.space.map j (Subsingleton.elim _ _) b.pt,by rw [map_map]; rfl⟩
  let v' : X.space.Tangent x :=
    ⟨X.space.map (i.comp χ) (Subsingleton.elim _ _) b.pt,by rw [map_map]; rfl⟩
  have e : v = v' := by
    apply h x (point_over m hy χ hχ)
    apply Split.ext
    rw [NatHom.tangent_val,NatHom.tangent_val]
    change p.hom.app _ (X.space.map j _ _) = p.hom.app _ (X.space.map _ _ _)
    rw [p.hom.naturality,p.hom.naturality,←m.app_pt,map_map,map_map]
    apply Y.space.map_congr
    exact RingHom.ext fun t => TrivSqZeroExt.ext rfl (zero t)
  have eq : j = i.comp χ := b.map_inj (congrArg Split.val e)
  exact congrArg snd (DFunLike.congr_fun eq z)

variable {ι : Type} (z : ι → X.space.pt u) (hz : ∀ i, b.contains (z i))

theorem lift_injective (hi : Function.Injective z) :
    Function.Injective (fun i => b.lift (hz i)) := by
  intro i j e
  apply hi
  exact ((b.map_lift (hz i)).symm.trans (X.space.map_congr e _)).trans (b.map_lift (hz j))

theorem lift_cover (m : b.MapsTo p.hom a) (hy : a.contains y)
    (hs : ∀ x, p.hom.app u x = y → ∃ i, z i = x)
    (χ : b.S →+* ℂ) (hχ : χ.comp m.map = a.lift hy) :
    ∃ i, b.lift (hz i) = χ := by
  obtain ⟨i,e⟩ := hs _ (point_over m hy χ hχ)
  exact ⟨i,b.map_inj ((b.map_lift (hz i)).trans e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric
