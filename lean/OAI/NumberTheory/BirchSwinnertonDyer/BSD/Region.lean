module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.EpochBudget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Carrier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Region.Vacuum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Zones

/-!
# Zones, regions, carrier extension

* Zone `vac` (air on pure placements).
* Region supports, SplitZone joint tensor compatibility.
* `Grows`: spectator for external extension between schemes.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory P4 P6 P6.Motion

namespace P4.Context

/-- Support region at a zone. -/
@[instance_reducible]
def region (C : Context) (s : Finset ℝ) : Region C.R.W.arch :=
  ⟨C.RS s, C.RS_closed s⟩

lemma region_mono (C : Context) : Monotone C.region :=
  fun _ _ h => Region.le_def.mpr (C.RS_mono h)

end P4.Context

variable {C : Context} {s t z w : Finset ℝ}
variable {I J : Type}

namespace P4.Context.Zone

/-- Carrier vacuum. -/
@[instance_reducible]
def vac (hs : C.Zone s) (u : I → ℝ) (k : I → Docking) :
    (C.region s).Vacuum u where
  p i := C.p s (k i).dock
  mem _ := hs.p_mem _
  idem _ := hs.p_idem _
  weight := hs.p_weight ..

abbrev air (hs : C.Zone s) : (C.region s).Vacuum Place.cost :=
  hs.vac _ Docking.plate

lemma vac_congr (hs : C.Zone s) (u : I → ℝ) {k l : I → Docking}
    (h : ∀ i, Set.EqOn (k i).dock (l i).dock s) :
    hs.vac u k = hs.vac u l :=
  Region.Vacuum.ext (fun i => hs.p_congr (h i))

end P4.Context.Zone


namespace P6.SplitZone

variable (d : SplitZone s t z) (hz : C.Zone z)
include d

lemma zoneL (hz : C.Zone z) : C.Zone s := hz.mono d.sub_left

lemma zoneR (hz : C.Zone z) : C.Zone t := hz.mono d.sub_right

include hz

lemma joint : (C.region s).Joint (C.region t) (C.region z) where
  left := C.region_mono d.sub_left
  right := C.region_mono d.sub_right
  comm _ ha _ hb := (d.zoneL hz).RS_comm (d.zoneR hz) d.disjoint ha hb

lemma p_join (k : ℝ → Dock) : C.p s k * C.p t k = C.p z k := by
  rw [(d.zoneL hz).p_mul (d.zoneR hz), d.union_eq]

lemma vacJoin (u : I → ℝ) (k : I → Docking) :
    Region.VacJoin ((d.zoneL hz).vac u k) ((d.zoneR hz).vac u k) (hz.vac u k) :=
  ⟨d.joint hz, fun _ => d.p_join hz _⟩

lemma airJoin :
    Region.VacJoin (d.zoneL hz).air (d.zoneR hz).air hz.air :=
  d.vacJoin hz _ _

end P6.SplitZone

namespace P4.Context

/-- Context extension for short systems, with specified spectator idempotent. -/
structure Grows (C : Context)
    (s : Finset ℝ) (k : I → Docking) (q : ℝ → ℝ)
    (t : Finset ℝ) (l : I → Docking) (r : ℝ → ℝ)
    (p : I → End C.R.W.arch) : Prop where
  sub : s ⊆ t
  zone : C.Zone t
  agreeDock (i) : Set.EqOn (k i).dock (l i).dock s
  agreeCut : Set.EqOn q r s
  p_eq (i) : p i = C.p (t \ s) (l i).dock


namespace Grows

lemma incl (st : s ⊆ t) (ht : C.Zone t) (k : I → Docking) (q : ℝ → ℝ) :
    C.Grows s k q t k q (fun i => C.p (t \ s) (k i).dock) :=
  ⟨st, ht, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

lemma refl (hs : C.Zone s) (k : I → Docking) (q : ℝ → ℝ) :
    C.Grows s k q s k q (fun _ => 1) :=
  ⟨le_rfl, hs, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => by simp [p_empty]⟩

variable {k l m : I → Docking} {q r r' : ℝ → ℝ} {p p' p'' : I → End C.R.W.arch}
variable (g : C.Grows s k q t l r p)
include g

lemma pull (j : J → I) :
    C.Grows s (fun i => k (j i)) q t (fun i => l (j i)) r (fun i => p (j i)) :=
  ⟨g.sub, g.zone, fun _ => g.agreeDock _, g.agreeCut, fun _ => g.p_eq _⟩

lemma atIndex (i : I) :
    C.Grows s (fun _ : Unit => k i) q t (fun _ => l i) r (fun _ => p i) :=
  g.pull _

lemma source : C.Zone s := g.zone.mono g.sub

lemma short_le : Epoch.short s ≤ Epoch.short t := Epoch.short_mono g.sub

lemma unique (h : C.Grows s k q t l r p') (i : I) : p i = p' i :=
  (g.p_eq i).trans (h.p_eq i).symm

lemma p_same (e : s = t) (i : I) : p i = 1 := by
  rw [g.p_eq,e,Finset.sdiff_self,p_empty]


lemma p_split (d : SplitZone s w t) (i : I) : p i = C.p w (l i).dock := by
  rw [g.p_eq,d.sdiff_left]

variable (u : I → ℝ)

lemma adds (d : SplitZone s w t) :
    (C.region s).Adds ((d.zoneR g.zone).vac u l) (C.region t) p :=
  ⟨d.joint g.zone, g.p_split d⟩

lemma can :
    ((C.region s).base u).CanExtend ((C.region t).base u) p :=
  (g.adds u (.sdiff g.sub)).can

abbrev extend : PCat ((C.region s).base u) ⥤ PCat ((C.region t).base u) :=
  PCat.extend (g.can u)

lemma trans (h : C.Grows t l r z m r' p') :
    C.Grows s k q z m r' (fun i => p i * p' i) where
  sub := g.sub.trans h.sub
  zone := h.zone
  agreeDock i _ hx := (g.agreeDock i hx).trans (h.agreeDock i (g.sub hx))
  agreeCut _ hx := (g.agreeCut hx).trans (h.agreeCut (g.sub hx))
  p_eq i := by
    have e := SplitZone.sdiff g.sub
    rw [g.p_eq, h.p_eq, (e.zoneR g.zone).p_congr
      (Set.EqOn.mono (Finset.coe_subset.mpr e.sub_right) (h.agreeDock i))]
    exact (SplitZone.chain g.sub h.sub).p_join (h.zone.mono Finset.sdiff_subset) _

lemma extend_trans (h : C.Grows t l r z m r' p') (j : C.Grows s k q z m r' p'') :
    g.extend u ⋙ h.extend u = j.extend u :=
  (PCat.extend_comp ..).trans (PCat.extend_congr _ _ ((g.trans h).unique j))


lemma extend_point (i : I) :
    g.extend u ⋙ PCat.point _ i =
      PCat.point _ i ⋙ (g.atIndex i).extend (fun _ => 0) := rfl

omit g in
lemma extend_same (g : C.Grows s k q s l r p) :
    g.extend u = 𝟭 _ :=
  (PCat.extend_congr _ _ (g.p_same rfl)).trans (PCat.extend_one (PBase.can_id _))

end Grows

end P4.Context
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
