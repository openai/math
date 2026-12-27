module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Trunc

/-!
# Coefficient change and brutal truncation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open Function

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}

private theorem transport_back
    {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']
    {f : M → N} {f' : M' → N'} (hf' : IsBC σ f')
    (u : M →ₗ[R] M') (v : N →ₗ[S] N')
    (bu : Bijective u) (bv : Bijective v) (e : ∀ x, v (f x) = f' (u x)) :
    IsBC σ f := by
  let i := LinearEquiv.ofBijective u bu
  let j := LinearEquiv.ofBijective v bv
  refine hf'.transport (.of_linear i.symm.toLinearMap) (.of_linear j.symm.toLinearMap)
    i.symm.bijective j.symm.bijective (fun x => j.injective ?_)
  change j (j.symm (f' x)) = v (f (i.symm x))
  rw [j.apply_symm_apply, e, show u (i.symm x) = x from i.apply_symm_apply _]

namespace DG.Hom

variable {A B A' B' : DG} {i j k : ℤ}

private lemma high {u : A.Hom B} (h : Injective u)
    (hr : u.range = B.tail i) (n) (hn : i ≤ n) :
    Bijective (u.slice n) := by
  refine ⟨(injective_iff_slice u).mp h n, fun y => ?_⟩
  have hd := mem_slice.mp y.property
  obtain ⟨x,hd,e⟩ := u.lift_deg hd (mem_range.mp (hr.symm ▸ hd.mem_tail hn))

  rw [sub_zero] at hd
  exact ⟨⟨x,hd⟩, Subtype.ext e⟩

private lemma low {u : A.Hom B} (h : Injective u)
    (hr : u.range = B.tail i) (n) (hn : n < i) : Subsingleton (A.slice n) := by
  have z (x : A.slice n) : u x = 0 :=
    (mem_slice.mp (u.slice n x).property).eq_zero_of_tail (hr ▸ u.apply_mem_range x) hn
  exact ⟨fun x y => Subtype.ext (h ((z x).trans (z y).symm))⟩

variable [Module R A] [Module S B] [A.Linear R] [B.Linear S]
  [Module R A'] [Module S B'] [A'.Linear R] [B'.Linear S]

theorem BC.tail_of_range {f : A.Hom B k} {g : A'.Hom B' k} (hf : f.BC σ)
    {u : A'.Hom A} {v : B'.Hom B}
    (lu : u.Linear R) (lv : v.Linear S) (hu : Injective u) (hv : Injective v)
    (ru : u.range = A.tail i) (rv : v.range = B.tail j)
    (d : i+k = j) (e : ∀ x, v (g x) = f (u x)) :
    g.BC σ := by
  refine (g.bc_iff_sliceMap).mpr (fun n => ?_)
  rcases le_or_gt i n with h|h
  · exact transport_back (hf.sliceMap n (n+k) rfl) (lu.slice _) (lv.slice _)
      (high hu ru n h) (high hv rv (n+k) (by omega))
      (fun x => Subtype.ext (e x))
  · have := low hu ru n h
    have := low hv rv (n+k) (by omega)
    exact IsBC.of_subsingleton _ _

theorem BC.tailMap {f : A.Hom B k} (hf : f.BC σ) (h : i+k = j) :
    (f.tailMap i j h.ge).BC σ :=
  hf.tail_of_range ((A.tail i).ι_linear R) ((B.tail j).ι_linear S)
    (Sub.injective_ι _) (Sub.injective_ι _) (Sub.range_ι _) (Sub.range_ι _) h (fun _ => rfl)

theorem BC.tail {f : A.Hom B} (hf : f.BC σ) (i : ℤ) :
    (f.tail i).BC σ :=
  hf.tailMap (add_zero _)

end DG.Hom

namespace Sheaf.Map

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Sheaf X} {B : Sheaf Y} {f : CMap Y X} {i j k : ℤ}

theorem Injective.on {D : Sheaf X} {u : A.Hom D i} (hu : u.Injective) (U : Set X) :
    Function.Injective (u.on U) := by
  intro s t e
  ext x
  exact hu x (congrArg (fun z : D.ΓOn U => z x) e)

variable [∀ x, Module R (A.stalk x)] [A.Linear R]
  [∀ y, Module S (B.stalk y)] [B.Linear S]
  {U : Set X} {V : Set Y} {h : Set.MapsTo f V U}

theorem bc_tailMap_ΓOn {u : A.Map f B k} (hu : (u.ΓOn h).BC σ) (e : i+k = j) :
    ((u.tailMap i j e.ge).ΓOn h).BC σ :=
  hu.tail_of_range (((A.tail i).ι_linear R).on U) (((B.tail j).ι_linear S).on V)
    ((A.tail i).injective_ι.on U) ((B.tail j).injective_ι.on V)

    (by rw [← Sub.ΓOn_eq_range, ΓOn_tail])
    (by rw [← Sub.ΓOn_eq_range, ΓOn_tail]) e (fun _ => rfl)

theorem bc_tail_ΓOn {u : A.Map f B} (hu : (u.ΓOn h).BC σ) (i : ℤ) :
    ((u.tail i).ΓOn h).BC σ :=
  bc_tailMap_ΓOn hu (add_zero _)

end Sheaf.Map
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
