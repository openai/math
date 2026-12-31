module

public import OAI.NumberTheory.Langlands.Fidelity
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Marconi
import OAI.NumberTheory.Langlands.BatchStorage
import OAI.NumberTheory.Langlands.SupportDistance
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
# Recovering loyalty

At a complete target, fidelity upgrades to loyalty via
the support-distance lemma. Two approximate answers on disjoint
banks must themselves admit nearby corrections actually supported on
the empty region.

In particular a licensed tour to complete port systems is permitted.
This argument deliberately uses completeness only at the target
(useful when jumping out of chambers which might themselves lack
complete systems).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Porthole

variable {K C : Ac.{0}} [Tensor K] [Abel C] [Measured C]
    {F : AF K C} (p : Porthole F) [p.sys.Complete]
    {S : Store} (c : p.ten.Controller S)

theorem empty_correction {X} (x z : Sb (F X)) {r t}
    (hx : c.Supports r x) (hz : c.Supports t z) (h : Disjoint r t) :
    ∃ y, c.Supports ⊥ y ∧ dist (p.tag x) (p.tag y) ≤ 2 * dist (p.tag x) (p.tag z) := by
  obtain ⟨m,n,d,xm,zn⟩ := Storage.exists_apart hx hz h
  obtain ⟨y,s,le⟩ := p.near_empty_support c d x
  refine ⟨y,s,le.trans ?_⟩
  let E : p.sys.Emb p.sys :=
    { toHom := c.run n
      app_cyl := c.compat n
      rk_app := fun _ => congrArg (· / p.W) (c.sb_run _ _) }
  change (c.run m).wireSb x = x at xm
  change E (p.tag z) = p.tag z at zn
  rw [xm, two_mul]
  apply (dist_triangle _ (p.tag z) _).trans
  exact le_of_eq (congrArg (_ + ·) <| (dist_comm _ _).trans <|
    show dist (E (p.tag x)) (p.tag z) = _ by simpa only [zn] using E.dist_app (p.tag x) (p.tag z))

end Porthole

namespace LatticeModifications.Costume

open Filter

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {s : x.Spine} {v : x.View}
  {I : Type} {T : Theme I} {y : Costume.Yearly E T}
  {t : ∀ i, (y i).Spine} {w : ∀ i, (y i).View} {U : UFrame I}

namespace Spine.Wind

lemma Fidelity.loyal {h : s.Wind v t w} (hf : h.Fidelity U) (hv : h.Valid U)
    (hc : ∀ᶠ i in U.f, ((y i).a.port (w i)).sys.Complete) :
    h.Loyal U := by
  intro X p hp
  choose r b hr hb _ _ d using fun i => (y i).B.S.bank_top.split
  obtain ⟨x,hx,xr⟩ := hf r (.of_forall hr) X p hp
  obtain ⟨z,hz,zb⟩ := hf b (.of_forall hb) X p hp
  have ae : ∀ᶠ i in U.f, ∃ q, ((y i).a.ctrl (w i)).Supports ⊥ q ∧
      dist ((h.sees i).tag (x i)) ((h.sees i).tag q) ≤
        2 * dist ((h.sees i).tag (x i)) ((h.sees i).tag (z i)) := by
    filter_upwards [hc,xr,zb] with i hi hr hb
    exact ((y i).a.port (w i)).empty_correction _ _ _ hr hb (d i)
  obtain ⟨a,ha,ea⟩ := eventually_iff_exists_mem.mp ae
  choose! q hq using ea
  refine ⟨q,hv.close hx ?_, Filter.mem_of_superset ha (fun i hi => (hq i hi).1)⟩
  have hb := (hv.same hx hz).const_mul 2
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => dist_nonneg) (Filter.mem_of_superset ha (fun i hi => (hq i hi).2))

end Spine.Wind

lemma Tour.License.permit {g : x.Tour v y w} (h : g.License U)
    (hc : ∀ᶠ i in U.f, ((y i).a.port (w i)).sys.Complete) :
    g.Permit U :=
  ⟨h.valid,h.fidelity.loyal h.valid hc,h.seeds,h.works,h.reads,h.signs⟩

end LatticeModifications.Costume
end OAI.NumberTheory.Langlands

/-!
## Tours bound for complete ports

Complete ports turn licenses into permits; in particular readouts
to actually complete clouds.

-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications Costume

private theorem complete (A : Cloud) [Wires.ExtensionKit.{0,0}]
    [QLinear A.C] [LengthComplete A.C] (v : SpanWidth) :
    (A.armor.port v).sys.Complete := by
  constructor
  intro X
  obtain ⟨X,rfl⟩ := A.armorInner.bij.surjective X
  have := (A.R.port v.property).tag_complete
  have hi := Isometry.of_dist_eq ((A.armorCompare v).dist_app (X := X))
  let e : (A.armorPullback v).sys.pred X ≃ᵢ (A.R.port v.property).sys.pred X :=
    ⟨Equiv.ofBijective _ ⟨hi.injective,A.armorCompare_surjective v (X := X)⟩,hi⟩
  exact e.completeSpace_iff.mpr inferInstance

variable {B : Backdrop} {P Q : WireSys B.N} {Ω : Store.{0}}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop}

theorem Cruise.Fine.permit [Wires.ExtensionKit.{0,0}]
    {o : PortCall Ω Q.op} [LengthComplete o.A.C]
    {x : Ship Ω P.op} {v w} {b : U.Branch V} {d : Cruise x v o.ship w b}
    {i} (h : d.Fine s i) :
    (d.tour s i).Permit (b.over i) :=
  h.avail.toLicense.permit (.of_forall fun j => complete o.A (w j))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
