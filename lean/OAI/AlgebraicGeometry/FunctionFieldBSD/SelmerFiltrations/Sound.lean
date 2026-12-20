module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Disk
import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Periodic

/-! # Frobenius descent of the deep condition -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Family

open Depth La Sel

variable {p : ℕ} [Fact p.Prime] {I : Type} [Finite I]
    (f : Family (Line.win p)) (b : f.A.TanBasis I)

theorem deep_sound {j} (hj : ∀ v, 3*f.slack b v < j) : (f.deep b j).Sound where
  inj v x y h := by
    apply Subtype.ext
    apply agp_injective (cL p).injective _ (tip_map_cL p v)
    exact congrArg Subtype.val h
  exact v x := by
    rw [Condition.diff, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero]
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := disk_fixed (f.slack_spec b v) (hj v)
        (y := f.expandDisk v x.val) x.property (by
          rw [φdisk, ← expandDisk_frob, ← (f.deep b j).val_frob v x, ← h])
      refine ⟨⟨y,hy⟩, Subtype.ext (f.expandDisk_inj v ?_)⟩
      rw [Condition.val_base, expandDisk_base]
      exact e
    · rintro ⟨y,rfl⟩
      rw [Condition.frob_base]
  co v n hn := by
    let D := f.disk b (geo p v) (f.slack b v) j
    let φ : D →+ D :=
      ((f.φdisk v).comp D.subtype).codRestrict D (fun x => f.disk_map b (geo_φ p v) x.property)
    let i : (f.deep b j).geo v →+ D :=
      ((f.expandDisk v).comp ((f.deep b j).geo v).subtype).codRestrict D (fun x => x.property)
    have nat : Semiconj D.subtype φ (f.φdisk v) := fun _ => rfl
    refine coinv ((f.deep b j).frob v) φ i (fun x y h => Subtype.ext
      (f.expandDisk_inj v (congrArg Subtype.val h))) ?_
      (fun x => Subtype.ext (f.expandDisk_frob v x.val)) ?_ n hn
    · intro y
      constructor
      · intro h
        obtain ⟨x,hx⟩ := (f.returns_disk v _).mp (h.map D.subtype nat)
        exact ⟨⟨x, show f.expandDisk v x ∈ D from hx.symm ▸ y.property⟩,Subtype.ext hx⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨d,hd,e⟩ := (f.returns_disk v (i x).val).mpr ⟨_,rfl⟩
        exact ⟨d,hd,Subtype.ext ((nat.iterate_right d _).trans e)⟩
    · intro d hd y
      obtain ⟨x,hx,e⟩ := disk_lang (f.slack_spec b v).2 (hj v) d hd y y.property
      let x' : D := ⟨_,hx⟩
      refine ⟨x',Subtype.ext ?_⟩
      change D.subtype (_ - _) = _
      rw [map_sub,nat.iterate_right]
      exact e

theorem deep_geo_bij (v : Bool) {j} (hj : 3*f.slack b v < j)
    (n : ℕ) (hn : n.Coprime p) :
    Bijective fun x : (f.deep b j).geo v => n • x := by
  have hp := Fact.out (p := p.Prime)
  have hk : (n : k p) ≠ 0 := fun e =>
    (hp.coprime_iff_not_dvd.mp hn.symm) ((CharP.cast_eq_zero_iff _ p _).mp e)
  obtain ⟨_,hi,hs⟩ := disk_bij (f.slack_spec b v).2 hj n hk
  let D := f.disk b (geo p v) (f.slack b v) j
  constructor
  · intro x y h
    apply Subtype.ext
    apply f.expandDisk_inj v
    apply hi x.property y.property
    simpa [← map_nsmul] using congrArg (fun x : (f.deep b j).geo v => f.expandDisk v x) h
  · intro y
    have yr : Returns (f.φdisk v) (f.expandDisk v y) :=
      (f.returns_disk ..).mpr ⟨_,rfl⟩
    obtain ⟨x,hx,e : n • x = f.expandDisk v y⟩ := hs y.property
    have hφ : Set.MapsTo (f.φdisk v) D D :=
      fun _ hx => f.disk_map b (geo_φ p v) hx
    obtain ⟨d,hd,ed⟩ := yr
    obtain ⟨z,rfl⟩ := (f.returns_disk v x).mp ⟨d,hd,hi ((hφ.iterate d) hx) hx
      (by dsimp only; rw [← iterate_map_nsmul,e,ed])⟩
    exact ⟨⟨z,hx⟩,Subtype.ext (f.expandDisk_inj v ((map_nsmul ..).trans e))⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
