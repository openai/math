module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.CurrentGram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Current.CurrentFlag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.PolarPure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Kahler.Polarize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Construction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace

/-!
# Polarization in the fibers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common.TruncPath Plate Plate.Sing Ad.Door VHS Filter _root_.Topology Topology Matrix

open CategoryTheory

noncomputable section

namespace Current

variable {L : Latch} {n : ℕ} {t : Tip L.U} {X : QP L.R} {d : X ⟶ X}
  (J : Current n t d)

open scoped Common.Analytic
variable {z : L.U}
local notation "C" => X.scene (L.param z)

open scoped ComplexOrder

include J in
private theorem invariant_metric :
    ∃ k : Kahler (C), (C).pull (C) (d.pt (L.param z)).hom k.ω = k.ω := by
  obtain ⟨k⟩ := X.nonempty_kahler (L.param z)
  refine (k.exists_invariant (d.hol_pt _) (fun x ↦ ?_)).imp (fun _ ↦ And.left)
  exact congrArg (fun g ↦ (g.pt (L.param z)).hom x) J.square

private theorem orth (a : Arc t.base z) (p : ℤ) {v w}
    (hv : v ∈ J.F ⟨_,a⟩ (1-p)) (hw : w ∈ J.F ⟨_,a⟩ p) :
    v ⬝ᵥ extendMat ℂ J.B *ᵥ w = 0 := by
  obtain ⟨r,hr,e⟩ := (J.mem_eval ..).mp hv
  obtain ⟨s,hs,f⟩ := (J.mem_eval ..).mp hw
  rw [J.pair ℂ a, X.pd_eq, ← e, ← f]
  erw [← Stage.per_dRCup,
    Scene.cup_zero hr hs (fun x ↦ by rw [J.dim.cdim]; omega),map_zero,map_zero,mul_zero]

section

variable [CompactSpace (X.space.pt (L.param z))]

private theorem primitive (a : Arc t.base z) (p : ℤ) {v}
    (hv : v ∈ J.F ⟨_,a⟩ p) (hw : star v ∈ J.F ⟨_,a⟩ (-p))
    (k : Kahler (C)) (hk : (C).pull (C) (d.pt (L.param z)).hom k.ω = k.ω) :
    ∃ u, (C).per u = (J.basis ℂ a).eval v ∧ k.Prim (n+p) (n-p) u := by
  obtain ⟨u,hu,e⟩ := (J.mem_eval ..).mp hv
  obtain ⟨r,hr,h⟩ := (J.mem_eval ..).mp hw
  have : r = (C).dRBar.H u :=
    (C).per_bijective.injective (h.trans (J.per_bar a e).symm)
  subst r
  have hm : ((n:ℤ)+p) + (n-p) = (↑(2*n : ℕ) : ℤ) := by omega
  rw [← sub_eq_add_neg] at hr
  refine ⟨u,e,k.prim_anti (fun x ↦ by rw [hm,J.dim.cdim])
    (by rw [hm]; push_cast; exact even_two_mul _) (d.hol_pt _).smooth hk ?_
    (hm.symm ▸ J.per_deg a e) (J.per_deck a e) hu hr⟩
  intro s ds hs
  exact ds.eq.symm.trans ((J.deck_deg hs).eq_zero (by omega))

include J in
private theorem trace_per (u) (h) :
    X.trace J.proj _ ℂ ((C).per ((C).dR.cl u h)) = (C).integral u.val := by
  rw [QP.trace_eq]
  exact (C).orientation.classic_per (J.dim.rdim _) h

private theorem value (a : Arc t.base z) (p : ℤ) (k : Kahler (C)) {u v}
    (e : (C).per u = (J.basis ℂ a).eval v) :
    (-1)^p * (star v ⬝ᵥ extendMat ℂ J.B *ᵥ v) =
      (-1)^(n+p) * (C).integral ((k.rep u).val * (C).bar (k.rep u).val) := by
  rw [J.pair_symm, J.pair ℂ a, ← J.per_bar a e, ←e, X.pd_eq]
  erw [← Stage.per_dRCup]
  have : X.trace J.proj _ ℂ ((C).per ((C).dRCup.H u ((C).dRBar.H u))) = _ :=
    k.trace_cup (fun x ↦ X.trace J.proj _ ℂ ((C).per x)) J.trace_per u u
  rw [zpow_add₀ (by simp : (-1:ℂ) ≠ 0), zpow_natCast, ← mul_assoc,
    mul_comm ((-1:ℂ)^p) ((-1:ℂ)^n)]
  exact congrArg (fun x : ℂ => (-1)^n * (-1)^p * x) this

theorem unit_primitive (a : Arc t.base z) (p : ℤ) {v}
    (hv : v ∈ J.F ⟨_,a⟩ p) (hw : star v ∈ J.F ⟨_,a⟩ (-p))
    (hn : star v ⬝ᵥ extendMat ℂ J.B *ᵥ v = (-1)^p)
    (k : Kahler (C)) (hk : (C).pull (C) (d.pt (L.param z)).hom k.ω = k.ω) :
    ∃ u, (C).per u = (J.basis ℂ a).eval v ∧ k.Prim (n+p) (n-p) u ∧ k.L2 (k.rep u).val = 1 := by
  obtain ⟨u,e,h⟩ := J.primitive a p hv hw k hk
  refine ⟨u,e,h,h.unit ?_⟩
  rw [← J.value a p k e, hn, ← mul_zpow]
  simp

end

theorem pure (a : Arc t.base z) : PurePol (extendMat ℂ J.B) (J.F ⟨_,a⟩) := by
  obtain ⟨k,hk⟩ := J.invariant_metric (z := z)
  have := J.proj
  refine ⟨J.herm, J.F_anti _, ⟨_,J.F_top _⟩, ⟨_,J.F_bot _⟩,
    J.decomp a k, fun p ↦ J.orth a p, ?_⟩
  intro p v hv hw hn
  obtain ⟨u,e,h⟩ := J.primitive a p hv hw k hk
  rw [J.value a p k e]
  refine h.pos ?_
  intro he
  apply hn
  apply (J.basis ℂ a).injective
  rw [← e,he,map_zero,map_zero]

end Current
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
