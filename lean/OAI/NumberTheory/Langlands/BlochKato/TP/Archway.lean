module

public import OAI.NumberTheory.Langlands.BlochKato.TP.IPCStir
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Wand.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Dock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded

/-!
# The mixing dock

The dock at the abstract dust level, with mixing and a shadow (the
right-exact coefficient-reduction comparison).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open DC Function

namespace Studio.Fabric.Carries
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H L : Fabric R D} {r s : D}

/-- If the ambient maps form a commuting square, so do the induced operators. -/
theorem square_op {f : F.A ⟶d G.A} {g : G.A ⟶d L.A}
    {i : F.A ⟶d H.A} {j : H.A ⟶d L.A}
    (hf : F.Carries G f r) (hg : G.Carries L g s)
    (hi : F.Carries H i s) (hj : H.Carries L j r)
    (e : ∀ x, g.f (f.f x) = j.f (i.f x)) (K) :
    (hg.op K).comp (hf.op K) =
      ((hj.op K).comp (hi.op K)).pay (add_comm ..).le := by
  refine Op.ext fun a b h => ?_
  simp only [Op.comp_map', Op.pay_map, op_map]
  ext x
  obtain ⟨x, rfl⟩ := F.rf_surj _ _ x
  simp only [Hom.comp_f, LinearMap.comp_apply, Carries.map_rf]
  congr 1
  exact Subtype.ext (e _)

end Studio.Fabric.Carries

namespace Scale.Dust
open Studio CX
variable {E : Point}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {F : Fabric E.R (HD I K)}
variable {a : Dust F} {s : F.Spin}
variable {c : Set (HD I K)} {t : HD I K}

abbrev Stir.raft (h : a.Stir s) : Hull E I K := ⟨a.bridge, h.spinBridge⟩

abbrev Stir.sky (h : a.Stir s) : Hull E I K := ⟨a.X, h.spinX⟩

namespace Shadow
variable {p : ℕ} {V : Fabric E.R (HD I K)} {f : F.A ⟶d V.A}
variable (sh : a.Shadow p V f) (h : a.Stir s)
variable {P : Hull E I K} {j : V.A ⟶d P.F.A} (g : V.Goes P.F j)

/-- The dust dock. -/
def dock : Dock h.raft P h.sky where
  p := (g.comp sh.seal_goes).carries.op ∅
  x := h.toOK.pass_goes.carries.op ∅

theorem p_every :
    (sh.dock h g).p.every c t =
      (g.map c t).comp (sh.seal_goes.map c t) := by
  change (((g.comp sh.seal_goes).carries.op _).restrict _).diag _ = _
  rw [Fabric.Carries.restrict_op]
  ext x; exact g.map_comp sh.seal_goes c t x

theorem x_every :
    (sh.dock h g).x.every c t = h.toOK.pass_goes.map c t := by
  change ((h.toOK.pass_goes.carries.op _).restrict _).diag _ = _
  rw [Fabric.Carries.restrict_op]
  rfl

theorem tip (m : I.Mix)
    (e : ∀ x, j.f (f.f ((s.mix m).f x)) = (P.spin.mix m).f (j.f (f.f x))) (x) :
    j.f (sh.seal.f ((h.spinBridge.mix m).f x)) =
      (P.spin.mix m).f (j.f (sh.seal.f x)) := by
  obtain ⟨y, rfl⟩ := a.gate_surj x
  rw [← h.gate, sh.seal_gate, sh.seal_gate, h.prior, e]

theorem p_stirs (m : I.Mix)
    (e : ∀ x, j.f (f.f ((s.mix m).f x)) = (P.spin.mix m).f (j.f (f.f x))) :
    (sh.dock h g).p.Stirs h.spinBridge P.spin m :=
  (g.comp sh.seal_goes).carries.stirs (fun x => (sh.tip h m e x).symm) _

theorem x_stirs (m : I.Mix) :
    (sh.dock h g).x.Stirs h.spinBridge h.spinX m :=
  h.toOK.pass_goes.carries.stirs (fun x => (h.pass m x).symm) _


variable {r : HD I K} {m : F.A.End} {n : P.F.A.End}
  (w : a.Wand m) (u : F.Carries F m r) (v : P.F.Carries P.F n r)

/-- Compatibility through the dock, as operators. -/
theorem p_square (e : ∀ x, j.f (f.f (m.f x)) = n.f (j.f (f.f x))) :
    (v.op ∅).comp (sh.dock h g).p =
      ((sh.dock h g).p.comp ((w.carriesBridge u).op ∅)).pay (add_comm ..).le := by
  let C := (g.comp sh.seal_goes).carries
  refine C.square_op v (w.carriesBridge u) C (fun x => ?_) ∅
  change n.f (j.f (sh.seal.f x)) = j.f (sh.seal.f (w.liftBridge.f x))
  obtain ⟨y, rfl⟩ := a.gate_surj x
  rw [← w.gate, sh.seal_gate, sh.seal_gate, w.prior, e]

theorem x_square :
    ((w.carriesX u).op ∅).comp (sh.dock h g).x =
      ((sh.dock h g).x.comp ((w.carriesBridge u).op ∅)).pay (add_comm ..).le :=
  h.toOK.pass_goes.carries.square_op _ _ h.toOK.pass_goes.carries
    (fun x => (w.pass x).symm) ∅

variable {Use : Fabric E.R (HD I K) → Prop}

theorem rocks (b : a.Boarded Use) (pUse : Use P.F)
    (st : ∀ m x, j.f (f.f ((s.mix m).f x)) = (P.spin.mix m).f (j.f (f.f x)))
    (mono : ∀ {c t i}, Pier Use c t i → Injective ((g.map c t).H i)) :
    (sh.dock h g).Rocks Use where
  uUse := b.bridge_use
  pUse := pUse
  xUse := b.X_use
  pStirs m := sh.p_stirs h g m (st m)
  xStirs m := sh.x_stirs h g m
  inj {c t i} k := by
    unfold Dock.pH
    rw [p_every, Hom.comp_H]
    exact (mono k).comp
      (sh.seal_mono (b.good (fun X u => (k.conc X u).1)) t i
        ((k.conc _ (b.noise_use p)).2 _ (by omega)))
  surj {c t i} k := by
    unfold Dock.xH
    rw [x_every]
    exact (b.good (fun X u => (k.conc X u).1)).pass_epi t i
      ((k.conc _ b.rx_use).2 _ (by omega))

end Shadow
end Scale.Dust
end OAI.NumberTheory.Langlands.BlochKato.TP
