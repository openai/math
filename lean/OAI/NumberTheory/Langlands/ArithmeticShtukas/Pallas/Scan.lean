module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sway
public import OAI.NumberTheory.Langlands.Jetty
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gate.Fan
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Stay

/-!
# Inspection of flights

Plug the eye into the Pallas actual bank. Filling in the joint readings:

* regular: all visits literally;
* generic: via passage of exposure (strong form, `FeedsIff`).
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology WireSys Hall Supply Tender

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {S : Finset Nat.Primes} {s : Stage g.d.N}
  (W : Pallas g)
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable [VelocityKit.{0}]

open Gate

private def desk (d : Donor W.T.K) (hd : d.p ∉ g.S₀) : Bank g W.rsys where
  wire := (W.o d hd).sys
  turn := (W.visitEmb d hd).spec
  mint k X := Terrain.tender (W.o d hd) (g.plainLag (W.scope d hd) k X)

private def banks (d : Donor W.T.K) : Bank g W.rsys :=
  if hd : d.p ∉ g.S₀ then W.desk d hd else default

private def kit (S : Finset Nat.Primes) (s : Stage g.d.N) (τ : Fold W.T s.Axis) :
    Rig W.T.K s W.rsys (W.gsys S s) where
  weft := wspec (W.lock S)
  soar := τ.fspec (W.lock S)
  mul := τ.fspec_mul (W.lock S)

variable [ScopeAPI W.T]


private lemma collects (q) : Rig.Collects W.banks (W.tree.bureau q) := by
  intro I U c x h
  have s := h.mild.stable
  classical
  have H : ∀ᶠ i in U.f, ∀ v ∈ c.visits.toFinset, ∀ w m n,
      (W.banks v.d).mint (v.k i) ((v.foldRamp x).colors i) w n ((W.banks v.d).turn.sp m) →
      W.tree.assay (v.stop i) (x.colors i) w n m := by
    refine (eventually_all_finset _).mpr fun v hv => ?_
    let p : (County.long c).Port := .long v (List.mem_toFinset.mp hv)
    have hd : v.d.p ∉ g.S₀ := s.good p
    rw [banks, dite_eq_left hd]
    filter_upwards [W.bank_port s p x hd] with i a w m n hi
    exact (W.assay_iff _ _ (p.d_stop i) hd a w n m).mpr hi
  filter_upwards [H] with i Hi w m n hi single v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact Hi _ (List.mem_toFinset.mpr hu) _ _ _ (hi _ hu single)

variable [W.T.SecantLaws] [RankQuotients.{0}] {W} {trees : W.Forest}
  (h : W.LaneTest trees) (sway : W.Breeze)

include h sway

omit [ScopeAPI W.T] in
private lemma reveals (τ : Fold W.T s.Axis) (q) (good : g.S₀ ⊆ S) :
    (W.kit S s τ).Reveals W.banks ((trees S s τ).bureau q) S := by
  intro I J U V b e k x y he
  have hd : e.d.p ∉ g.S₀ := fun e => he.eligible.ok.prime (good e)
  rw [banks, dite_eq_left hd]
  exact ⟨(W.probe_real τ hd he).falls, (trees S s τ).purse x, rfl,
    h.exposure_test sway τ good hd he⟩

theorem passport_of_test [HasDonors g W.T.K] : W.Passport trees where
  flight τ := W.flight_real τ
  probe τ := W.probe_real τ
  arrives hd q := W.arrives hd q
  exposure := fun τ => fun hd => fun q => fun good => h.exposure sway τ good hd q
  inspected τ q good := ⟨micron, pullable, _,
    Rig.inspected (W.kit _ _ τ) W.banks _ _ (W.collects q) (reveals h sway τ q good)⟩
  upgrade := fun τ => fun q s good hx d => h.upgrade τ good (.id _) q s hx d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
