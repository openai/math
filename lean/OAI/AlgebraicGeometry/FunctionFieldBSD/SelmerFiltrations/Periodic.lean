module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Point
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Periodic points -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace La

lemma syncReturns {X I : Type*} [Finite I] {f : X → X} {x : I → X}
    (h : ∀ i, Returns f (x i)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, f^[n] (x i) = x i := by
  let := Fintype.ofFinite I
  choose n hn e using h
  exact ⟨_, Finset.prod_pos (s := Finset.univ) (fun i _ => hn i), fun i =>
    IsPeriodicPt.trans_dvd (e i) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩

lemma Returns.flip {X : Type*} {f g : X → X} (hi : LeftInverse g f)
    {x} (h : Returns f x) : Returns g x := by
  obtain ⟨n,hn,e⟩ := h
  exact ⟨n,hn, (congrArg _ e).symm.trans (hi.iterate n x)⟩

lemma returns_pt {S : Scheme.{0}} {G : AGp S} [Smooth G.alg.π]
    {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}
    (φ : R →+* R) [IsLocalHom φ] (e : s.map φ = s)
    (x : G.pt s) :
    Returns (G.map φ e) x ↔ ∀ z, Returns φ (x.val.eval z) := by
  have nat (z : G.alg.X.Raw) : Semiconj (fun y => y.val.eval z) (G.map φ e) φ :=
    fun y => y.val.eval_map φ z
  refine ⟨fun h z => h.map _ (nat z),fun h => ?_⟩
  classical
  have fin := (G.alg.π.smoothAt x.val.support).fpAt.essFiniteType
  let z (i : G.alg.X.Os x.val.support) : G.alg.X.Raw := Function.update 0 x.val.support i
  obtain ⟨n,hn,eh⟩ := syncReturns fun i : fin.finset => h (z i)
  refine ⟨n,hn, AGp.pt.ext ?_⟩
  let y := (G.map φ e)^[n] x
  have ey : y.val.support = x.val.support := by
    have nat : Semiconj (fun y => y.val.support) (G.map φ e) id :=
      fun y => y.val.support_map φ
    exact (nat.iterate_right n x).trans (iterate_fixed rfl n)
  apply Scheme.pt.eq_of_evalOs' y.val x.val _ ey rfl
  apply fin.ext
  · apply Scheme.ptOs_map_injective
    rw [← Scheme.pt.map_map, ← Scheme.pt.map_map, ← Scheme.pt_ptOs,
      ← Scheme.pt.pt_map, ← Scheme.pt.pt_map,
      Scheme.pt.ptOs_map_evalOs', Scheme.pt.ptOs_map_evalOs', x.property,y.property]
  · intro i hi
    have hz : y.val.eval (z i) = x.val.eval (z i) :=
      ((nat _).iterate_right n x).trans (eh ⟨i,hi⟩)
    rw [Scheme.pt.eval_def' _ _ ey, Scheme.pt.eval_def' _ _ rfl] at hz
    simpa [z] using hz

lemma returns_full (p : ℕ) [Fact p.Prime] (x : LaurentSeries (k p)) :
    Returns (Lmap (φk p)) x ↔ x ∈ lg p :=
  ⟨Returns.flip (Lequiv (ak p)).apply_symm_apply,
    Returns.flip (Lequiv (ak p)).symm_apply_apply⟩

end La

namespace Family

open La Depth Sel

variable {p : ℕ} [Fact p.Prime] (f : Family (Line.win p))

def φdisk (v : Bool) : f.A.pt (Sp.pt (geo p v).r) →+ f.A.pt (Sp.pt (geo p v).r) :=
  f.A.map _ (geo_φ p v).pt

lemma expandDisk_inj (v : Bool) : Injective (f.expandDisk v) :=
  agp_injective Subtype.val_injective _ _

lemma returns_disk (v : Bool) (x : f.A.pt (Sp.pt (geo p v).r)) :
    Returns (f.φdisk v) x ↔ ∃ y, f.expandDisk v y = x := by
  rw [φdisk, returns_pt]
  simp_rw [returns_full]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (Joint.of_one (f := fun _ => (lg p).subtype) ()
        Subtype.val_injective).glue_agp (fun _ => tipg_full p v)
      (fun _ => x) (fun _ => rfl) (fun z => ⟨⟨_,h z⟩,fun _ => rfl⟩)
    exact ⟨y,hy ()⟩
  · rintro ⟨y,rfl⟩ z
    change (y.val.map (lg p).subtype).eval z ∈ lg p
    rw [Scheme.pt.eval_map]
    exact (y.val.eval z).property

end OAI.AlgebraicGeometry.FunctionFieldBSD.Family
