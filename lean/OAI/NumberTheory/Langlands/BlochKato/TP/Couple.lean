module

public import OAI.NumberTheory.Langlands.BlochKato.TP.House
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Inflate
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapCut

/-!
# Caps along a seam

Both endpoint timers are cofinal here; both endpoint pins inflate
injectively.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open Studio Local

variable {R : Type} [Ring R]

namespace Studio.Fabric

theorem CoTimer.guard {D : Type} [AddCommGroup D] [PartialOrder D] {F : Fabric R D}
    {e f K} (h : F.CoTimer e f K) : F.CapGuard f [e] K := by
  intro t ht
  obtain ⟨a,ha,j⟩ := h.step t ht
  exact ⟨a,ha,(F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert ..))).trans j⟩

end Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K]
    {p : ℕ} [Fact p.Prime] {x y : ℕ}

namespace Studio.Fabric

structure Couple (F : Fabric R (Paint K)) (p : ℕ) [Fact p.Prime] (x y : ℕ)
    (C : Set (Paint K)) : Prop where
  silent : F.Silent C
  covered : F.Covered
  xy : F.CoTimer (timer p (tack K x)) (timer p (tack K y)) C
  yx : F.CoTimer (timer p (tack K y)) (timer p (tack K x)) C

namespace Couple

variable {F : Fabric R (Paint K)} {C} (k : F.Couple p x y C)
include k

local notation "tx" => timer p (tack K x)
local notation "ty" => timer p (tack K y)

theorem infl {c} (o : ENV.Oars x y c) (n : 0 ≤ c) : F.CapInfl [tx] C c :=
  k.covered.infl_oars (k.silent.radReg p _) (k.silent.radReg p _) k.xy.guard k.yx.guard o n

theorem guard {n} (a : n = x ∨ n = y) : F.CapGuard (timer p (tack K n)) [tx] C :=
  a.elim (fun h => h.symm ▸ F.capGuard_one _ _) (fun h => h.symm ▸ k.xy.guard)

theorem nearX {a : ℝ} (n : 0 ≤ a) : F.NearPin tx C (tx a) :=
  (F.capGuard_one _ _).near (k.silent.radReg p _) n

theorem nearY {a : ℝ} (n : 0 ≤ a) : F.NearPin tx C (ty a) :=
  k.yx.guard.near (k.silent.radReg p _) n

private theorem forward {J} (i : J = [tx] ∨ J = [ty]) (d) : F.CapTo [tx] C d J C d := by
  rcases i with rfl | rfl
  · exact (CoTimer.refl F _ _).capTo d
  · exact k.yx.capTo d

private theorem back {J} (i : J = [tx] ∨ J = [ty]) (d) : F.CapTo J C d [tx] C d := by
  rcases i with rfl | rfl
  · exact (CoTimer.refl F _ _).capTo d
  · exact k.xy.capTo d

theorem depth {L} (j : C ⊆ L) {J} (i : J = [tx] ∨ J = [ty]) (d) :
    F.CapTo [tx] C d J L d :=
  (k.forward i d).trans ((F.covers_subset j).capTo J d)

theorem depth_surj {L} (j : C ⊆ L) {J} (i : J = [tx] ∨ J = [ty]) (d) :
    Function.Surjective (k.depth j i d).map.f := by
  intro y
  obtain ⟨z,rfl⟩ := F.capRes_surj J j d y
  obtain ⟨w,rfl⟩ := ((k.forward i d).map_bij (k.back i d)).surjective z
  exact ⟨w,(CapTo.map_trans (k.forward i d) ((F.covers_subset j).capTo J d) w).symm⟩

end Couple
end Studio.Fabric

theorem ENV.House.couple {X : Warp R (Paint K)} {t} (k : House X p t)
    (ne : x ≠ y) {E : Seam K} (nn : 0 ≤ E) (cp : HasCompactSupport E) (m) :
    (X.F m).Couple p x y {seam x y E} :=
  ⟨k.edge ne nn cp m,(k.loom m).covered,(k.chord m).coTimerP p ne nn cp,
    (k.chord m).coTimerP' p ne nn cp⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
