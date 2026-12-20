module
public import OAI.NumberTheory.EllipticRank.HX.Biprod
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W : C.Obj}

/-- A monomorphism presents a sector. -/
theorem Sector.of_mono {f : W ⟶ₕ V} (hf : f.Injective) :
    ∃ s : V.Sector, Nonempty (s.obj ≃ₕ W) := by
  let U := f.range
  let g := f.corestrict U le_rfl
  have gi : g.Injective := by
    intro a x y h
    apply hf
    simpa [g] using congrArg (fun t : U.obj.El a => U.inc t) h
  let e : W ≃ₕ U.obj := ⟨g,gi.bijective hf.rank.le⟩
  exact ⟨⟨⊥,U,bot_le⟩,⟨e.symm⟩⟩

theorem Sector.of_epi {f : V ⟶ₕ W} (hf : f.Surjective) :
    ∃ s : V.Sector, Nonempty (s.obj ≃ₕ W) := by
  let g := f.desc f.ker le_rfl
  have gi : g.Injective := by
    rw [Hom.injective_iff]
    intro y hy
    obtain ⟨x,rfl⟩ := f.ker.proj_surjective y
    simpa [g] using hy
  have gs : g.Surjective := by
    intro a y
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨f.ker.proj x,by simp [g]⟩
  exact ⟨⟨f.ker,⊤,le_top⟩,⟨⟨g,gi,gs⟩⟩⟩

namespace Sector

def ksub (s : V.Sector) : s.hi.obj.Sub :=
  ⟨s.lo.zone,s.lo.lo,Sub.zone_le.mpr s.le⟩

def proj (s : V.Sector) : s.hi.obj ⟶ₕ s.obj := s.ksub.proj

theorem proj_surjective (s : V.Sector) : s.proj.Surjective := s.ksub.proj_surjective

@[legal] theorem legal_ksub : Legal (@ksub G κ C) := by unfold ksub; legal
@[legal] theorem legal_proj : Legal (@proj G κ C) := by unfold proj; legal

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj

namespace OAI.NumberTheory.RankCircuits.XTR
open HX HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {O W : C.Obj} {I : NSA.Obj.{0}} [G.Small I]

private theorem block_mono {A B : I → C.Obj} {f : ∀ i, A i ⟶ₕ B i}
    (h : ∀ i, (f i).Injective)
    (ha : Legal A := by legal) (hb : Legal B := by legal) (hf : Legal f := by legal) :
    (Hom.block f).Injective := by
  rw [← Hom.ker_eq_bot_iff, Hom.ker_block]
  simp [fun i => (h i).ker]

private theorem block_epi {A B : I → C.Obj} {f : ∀ i, A i ⟶ₕ B i}
    (h : ∀ i, (f i).Surjective)
    (ha : Legal A := by legal) (hb : Legal B := by legal) (hf : Legal f := by legal) :
    (Hom.block f).Surjective := by
  rw [← Hom.range_eq_top_iff, Hom.range_block]
  simp (disch := licit) [fun i => (h i).range]

namespace Stack

theorem mono (v : Stack O V) {f : W ⟶ₕ V} (h : f.Injective) : Stack O W := by
  obtain ⟨J,j,k,s,⟨e⟩⟩ := v
  obtain ⟨t,n⟩ := Sector.of_mono (e.symm.injective.comp h)
  exact ⟨J,j,k,s.sub t,n⟩

theorem epi (v : Stack O V) {f : V ⟶ₕ W} (h : f.Surjective) : Stack O W := by
  obtain ⟨J,j,k,s,⟨e⟩⟩ := v
  obtain ⟨t,n⟩ := Sector.of_epi (h.comp e.surjective)
  exact ⟨J,j,k,s.sub t,n⟩

theorem refl (O : C.Obj) : Stack O O :=
  ⟨fixed Unit,inferInstance,inferInstance,.full _,⟨O.powUnit⟩⟩

theorem iso (v : Stack O V) (e : V ≃ₕ W) : Stack O W := v.epi e.surjective

theorem sector (v : Stack O V) (s : V.Sector) : Stack O s.obj :=
  (v.mono s.hi.inc_injective).epi s.proj_surjective

theorem power (v : Stack O V) (I : NSA.Obj.{0}) [ledgerD.Small I] [G.Small I] :
    Stack O (Πₕ _ : I, V) := by
  obtain ⟨J,j,k,s,⟨e⟩⟩ := v
  have h : Stack O (Πₕ _ : I, Πₕ _ : J, O) :=
    ⟨I ×ᵢ J,inferInstance,inferInstance,.full _,⟨O.powProd I J⟩⟩
  exact (h.mono (block_mono fun _ => s.hi.inc_injective)).epi
    (block_epi fun _ => e.surjective.comp s.proj_surjective)

theorem sectors (v : Stack O V) [ledgerD.Small I] (s : I → V.Sector)
    (hs : Legal s := by legal) :
    Stack O (Πₕ i, (s i).obj) :=
  ((v.power I).mono (block_mono fun i => (s i).hi.inc_injective)).epi
    (block_epi fun i => (s i).proj_surjective)

end Stack
