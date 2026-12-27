module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.MetricSoft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.PushMaps

/-! # Direct images of soft sheaves -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf

open Topology Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Sheaf X}

lemma Soft.descends [T2Space Y] [ParacompactSpace Y] (h : A.Soft)
    {f : CMap X Y} {B : Sheaf Y} {n} (u : B.Map f A n) (surj : Surjective u.Γ)
    (inj : ∀ W, IsOpen W → Injective (u.ΓOn (mapsTo_preimage f W))) :
    B.Soft := by
  intro U c s
  -- Push sections over a closed set extend to an open neighborhood V.
  obtain ⟨V,o,i,t,rfl⟩ := s.extend_closed c
  obtain ⟨W,w,j,k⟩ := normal_exists_closure_subset c o i
  -- On the preimage of V we have a section of A. From a closed subregion,
  -- it extends globally.
  let b := u.ΓOn (mapsTo_preimage f V) t
  obtain ⟨z,e⟩ := h (isClosed_closure.preimage f.continuous)
    (A.resOn (preimage_mono k) b)
  -- Back over the smaller open W.
  obtain ⟨a,rfl⟩ := surj z
  let l := subset_closure.trans k
  have eq : B.res W a = B.resOn l t := by
    apply inj W w
    have g := congrArg (A.resOn (preimage_mono subset_closure)) e
    change A.resOn _ _ = A.resOn _ _ at g
    rw [resOn_res,resOn_resOn] at g
    rw [← u.res_Γ,g]
    exact u.resOn_ΓOn _ _ _ _ t
  refine ⟨a, ?_⟩
  rw [← resOn_res j,eq,resOn_resOn]

lemma Soft.push [T2Space Y] [ParacompactSpace Y] (h : A.Soft) (f : CMap X Y) :
    (A.push f).Soft :=
  h.descends _ (A.fromPush_bijective_Γ f).2 (fun _ o => (A.fromPush_bijective_ΓOn f o).1)

lemma Flabby.descends (h : A.Flabby)
    {f : CMap X Y} {B : Sheaf Y} {n} (u : B.Map f A n) (surj : Surjective u.Γ)
    (inj : ∀ W, IsOpen W → Injective (u.ΓOn (mapsTo_preimage f W))) :
    B.Flabby := by
  intro U o s
  obtain ⟨z,e⟩ := h (o.preimage f.continuous) (u.ΓOn (mapsTo_preimage f U) s)
  obtain ⟨a,rfl⟩ := surj z
  refine ⟨a, inj U o ?_⟩
  rw [← u.res_Γ]
  exact e

lemma Flabby.push (h : A.Flabby) (f : CMap X Y) : (A.push f).Flabby :=
  h.descends _ (A.fromPush_bijective_Γ f).2 (fun _ o => (A.fromPush_bijective_ΓOn f o).1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf
