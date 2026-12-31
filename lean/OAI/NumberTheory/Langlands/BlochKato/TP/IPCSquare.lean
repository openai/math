module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Archway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Readway

/-!
# Shrinking the batch to a singleton section

Abstract rectangle calculation for TP IPC. We compare `X` directly with the
residue on a smaller rectangle where `Plumb` holds.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale DC Function

variable {R : Type} [Ring R]
variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Studio.Fabric.Spin
variable {F : Fabric R (HD I K)} (s : F.Spin) {d e : HD I K}

/-- Shrinking to a section. -/
structure Pin (s : F.Spin) (d e : HD I K) : Prop where
  le : e ≤ d
  mem (x) : x ∈ F.W e ↔ x ∈ F.W d ∧ (s.mix I.e).f x = x

abbrev carriesE : F.Carries F (s.mix I.e) 0 :=
  s.acts_all _ fun _ => Laid.e

theorem mixE_W {x} (h : x ∈ F.W d) :
    (s.mix I.e).f x ∈ F.W d :=
  (s.carriesE.Wmap (add_zero _).le ⟨x, h⟩).2

theorem cast_dot (p : F.Pos) (x : F.W d) :
    F.castH ∅ d x ∈ s.dot ∅ d 0 ↔ (s.mix I.e).f x.val = x.val := by
  have eq : (s.act I.e ∅ d : F.slot ∅ d ⟶d F.slot ∅ d) =
      s.carriesE.map ∅ (add_zero _).le := by
    ext y
    obtain ⟨y, rfl⟩ := F.rf_surj _ _ y
    rw [Carries.map_rf, act_rf _ .e .e]
  rw [mem_dot, eq, Carries.map_castH, (p.bij_castH_empty d).1.eq_iff, Subtype.ext_iff,
    Carries.Wmap_val]

variable {s}

theorem Pin.dotEq (q : s.Pin d e) (p : F.Pos) :
    Nonempty (F.W e ≃ₗ[R] s.dot ∅ d 0) := by
  have c := p.bij_castH_empty d
  refine ⟨LinearEquiv.ofBijective
    (((F.castH ∅ d).comp (F.Wup q.le)).codRestrict _
      (fun x => (s.cast_dot p _).mpr ((q.mem _).mp x.2).2)) ⟨?_, ?_⟩⟩
  · intro x y h
    have e' : F.Wup q.le x = F.Wup q.le y := c.1 (congrArg Subtype.val h)
    have := congrArg Subtype.val e'
    exact Subtype.ext this
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := c.2 z
    refine ⟨⟨x, (q.mem _).mpr ⟨x.2, (s.cast_dot p _).mp hz⟩⟩, ?_⟩
    rfl

end Studio.Fabric.Spin

namespace Scale.Dust
section

variable {D : Type} [PartialOrder D] {F : Fabric R D}
  {a : Dust F} {t : D}

namespace Lit

variable (l : a.Lit t)

/-- Head projection on sections agrees with passing through the bridge. -/
theorem light_pass (x : l.light.b topCut) :
    (l.lightWin.π x).val = l.toOK.pass.f (a.gate.f ⟨x.val.val, x.2⟩) := by
  change _ = l.toOK.pass.f ((a.axle.cut _).f _)
  erw [OK.pass_cut]
  rfl

theorem mem_X_W (y : a.X.A) :
    y ∈ a.X.W t ↔ ∃ x : a.post.A,
      a.prior.f x ∈ F.W t ∧ l.toOK.pass.f (a.gate.f x) = y := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := l.lightWin.surj ⟨y, h⟩
    refine ⟨⟨x.val.val, x.2⟩, x.val.2, ?_⟩
    rw [← light_pass, hx]
  · rintro ⟨x, hx, rfl⟩
    let z : l.light.b topCut := ⟨⟨_, hx⟩, x.2⟩
    have := (l.lightWin.π z).2
    rw [light_pass] at this
    exact this

end Lit

end

section
variable {D : Type} [PartialOrder D] {F : Fabric R D}
  {a : Dust F} {t : D}

/-- Plumb on a rectangle. -/
abbrev Aligned (a : Dust F) (t : D) :=
  Plumb a.hz (F.W t) (fun r => F.W t ⊓ (a.b r).space)

namespace Shadow

variable {V : Fabric R D} {f : F.A ⟶d V.A} {p : ℕ} (sh : a.Shadow p V f)
include sh

private theorem kill {x} (hx : x ∈ levelImage a.hz (F.W t) p) : f.f x = 0 := by
  have hz : x ∈ (a.zone p).space := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨v, sh.cover t hv.1, rfl⟩
  exact (sh.ker (sh.le (sh.toOK.elig_zone p) hz)).mpr hz

variable (al : a.Aligned t)
include al

private theorem ker_iff {x} (hx : x ∈ F.W t) (bx : x ∈ (a.b topCut).space) :
    f.f x = 0 ↔ x ∈ (a.b 1).space := by
  constructor
  · intro h
    have hz := (sh.ker (sh.cover t hx.1)).mp h
    apply sh.toOK.axle_le
    rw [sh.toOK.axle_eq sh.hp]
    exact ⟨bx, hz⟩
  · intro h
    exact sh.kill (al.low sh.hp ⟨hx, h⟩)

variable (epi : V.W t ≤ (F.W t).map f.f)
include epi

private theorem reach {y} (hy : y ∈ V.W t) :
    ∃ x ∈ F.W t, x ∈ (a.b topCut).space ∧ f.f x = y := by
  obtain ⟨w, hw, rfl⟩ := epi hy
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp (al.high sh.hp hw)
  exact ⟨x, hx.1, hx.2, by rw [map_add, sh.kill hz, add_zero]⟩

variable [AddCommGroup D]

/-- Comparison on Plumb sections. -/
theorem X_eq (l : a.Lit t) :
    Nonempty (a.X.W t ≃ₗ[R] V.W t) := by
  let g := (sh.reduction.carries.Wmap (add_zero t).le).comp
    (l.light.b topCut).subtype
  have hk : LinearMap.ker g = LinearMap.ker l.lightWin.π := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, l.lightWin.eq_zero, Subtype.ext_iff]
    exact sh.ker_iff al x.val.2 x.2
  have surj : Surjective g := by
    intro y
    obtain ⟨x, hx, bx, hy⟩ := sh.reach al epi y.2
    exact ⟨⟨⟨x, hx⟩, bx⟩, Subtype.ext hy⟩
  have e := g.quotKerEquivOfSurjective surj
  rw [hk] at e
  exact ⟨(l.lightWin.π.quotKerEquivOfSurjective l.lightWin.surj).symm.trans e⟩

variable [IsOrderedAddMonoid D]

/-- On the full Plumb rectangle, `bridge → V` is onto sections. -/
theorem seal_H_epi (pos : V.Pos) :
    Surjective ((sh.seal_goes.map ∅ t).H 0) := by
  intro z
  obtain ⟨y, rfl⟩ := (pos.bij_castH_empty t).2 z
  obtain ⟨x, hx, bx, h⟩ := sh.reach al epi y.2
  have hw : (⟨x, bx⟩ : a.post.A) ∈ a.post.W t := by
    obtain ⟨m, d⟩ := DC.mem_cycles.mp hx.2
    exact ⟨hx.1, DC.mem_cycles.mpr ⟨Subtype.ext m, Subtype.ext d⟩⟩
  refine ⟨a.bridge.castH ∅ t (a.gate_goes.carries.Wmap (add_zero t).le ⟨_, hw⟩), ?_⟩
  change (sh.seal_goes.carries.map ∅ (add_zero t).le).H 0 _ = _
  rw [Fabric.Carries.map_castH]
  congr 1
  apply Subtype.ext
  rw [Fabric.Carries.Wmap_val, Fabric.Carries.Wmap_val, sh.seal_gate]
  exact h

end Shadow
end

variable {F : Fabric R (HD I K)} {a : Dust F} {s : F.Spin}
  {d e : HD I K}

/-- Shrinking sections descends to `X`. -/
theorem Stir.pin (h : a.Stir s) (ld : a.Lit d) (le : a.Lit e) (q : s.Pin d e) :
    h.spinX.Pin d e where
  le := q.le
  mem y := by
    constructor
    · intro hy
      refine ⟨a.X.W_mono q.le hy, ?_⟩
      obtain ⟨x, hx, rfl⟩ := (le.mem_X_W _).mp hy
      have he : (h.spinPost.mix I.e).f x = x := by
        apply Subtype.ext
        change a.prior.f ((h.spinPost.mix I.e).f x) = a.prior.f x
        rw [h.prior]
        exact ((q.mem _).mp hx).2
      rw [← h.pass, ← h.gate, he]
    · rintro ⟨hy, ey⟩
      obtain ⟨x, hx, rfl⟩ := (ld.mem_X_W _).mp hy
      refine (le.mem_X_W _).mpr ⟨(h.spinPost.mix I.e).f x, ?_, ?_⟩
      · rw [h.prior]
        refine (q.mem _).mpr ⟨s.mixE_W hx, ?_⟩
        change ((s.mix I.e) * (s.mix I.e)).f _ = _
        rw [← map_mul, Batch.e_mul]
      · rw [h.gate, h.pass]
        exact ey

end Scale.Dust
end OAI.NumberTheory.Langlands.BlochKato.TP
