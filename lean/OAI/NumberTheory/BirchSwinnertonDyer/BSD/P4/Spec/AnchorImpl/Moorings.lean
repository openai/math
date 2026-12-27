module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Moorings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.AnchorsImpl

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.StarsAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Delivery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BlochAction.TwistImpl

/-!
# Anchoring the pantry of the Ports theorem

Use the Betti paths in AnchorsImpl, the default Bloch setup
and that its sequence is designated: use delivery for the open
port (star splitting) and readiness of the analytic pair
construction (lane splitting).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open BSDSpec BSDSpec.Abelian BSDSpec.Ports
open Common _root_.CategoryTheory CategoryTheory
open scoped TensorProduct

namespace AnchorImpl

public abbrev send {Y Z : Points ℚ} (y : pantry.valid Y) (z : pantry.valid Z) :
    (Y ⟶ Z) →+ ((pantry.input Y y).obj ⟶ (pantry.input Z z).obj) :=
  (GS.cofHom (Supply.Back y) (Supply.Back z)).comp
    (homLinearEquiv (Supply.Back y) (Supply.Back z)).toLinearMap.toAddMonoidHom

open OpenPort Relative

lemma splitWide (X : Machine) {U V W : X.D.Obj} {f : U ⟶ V} {g : V ⟶ W}
    (e : Wide.Splitting f g) : X.SplitPair f g :=
  ⟨e.zero, e.r, e.s, e.i_r, e.s_p, e.total⟩

lemma exactSequence (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (U V W : Entries S)
    (f : U.obj.obj ⟶ V.obj.obj) (g : V.obj.obj ⟶ W.obj.obj) (h : Coeff.Designated f g) :
    (machine B).ExactSequence S hs U V W f g := by
  constructor
  · intro a
    change (machine B).SplitPair ((act (starsView B S hs) U V (1 ⊗ₜ f)).app a)
      ((act (starsView B S hs) V W (1 ⊗ₜ g)).app a)
    rw [act_tmul, act_tmul, one_smul, one_smul, starsView_eq_system,
      system_map, system_map]
    obtain ⟨t⟩ := (inlet B S hs).delivery_star
      (includeMap U V f) (includeMap V W g) h ((route B).obj a)
    apply splitWide
    exact t.map (thaw B)
  · intro n
    change (machine B).SplitPair ((act (analytic B S hs) U V (1 ⊗ₜ f)).f n)
      ((act (analytic B S hs) V W (1 ⊗ₜ g)).f n)
    rw [act_tmul, act_tmul, one_smul, one_smul]
    let T := ShortComplex.mk (includeMap U V f) (includeMap V W g)
      (InducedCategory.hom_ext (InducedCategory.hom_ext h.zero))
    obtain ⟨hz, ⟨e⟩⟩ := (analytic_ready B S hs).splits T h n
    exact ⟨hz, e.r, e.s, e.f_r, e.s_g, e.id⟩

public def moorings (B : Basin) : pantry.Moorings (machine B) where
  betti _ y := betti (Supply.Back y)
  send := send
  send_id _ y := GS.NatHom.id_cof (Y := Supply.Back y)
  send_comp y z w f g := GS.NatHom.comp_cof
    (homLinearEquiv (Supply.Back y) (Supply.Back z) f)
    (homLinearEquiv (Supply.Back z) (Supply.Back w) g)
  path y z f := natural _ (homLinearEquiv (Supply.Back y) (Supply.Back z) f)
  action _ _ _ := rfl
  tor n := Supply.valid (GS.splitTorus ℚ (Fin n))
  tor_ready S n := BlochAction.tor_entry S n
  incl _ ha := incl ha.av
  proj _ ha := proj ha.av
  bloch _ ha := ⟨lifted ha.av,
    fun S hs _ _ => exactSequence B S hs _ _ _ _ _ (BlochAction.designated ha.av)⟩

variable (B : Basin)

public lemma moorings_betti (Y : Points ℚ) (y : pantry.valid Y) :
    (moorings B).betti Y y = betti (Supply.Back y) := by rfl

public lemma moorings_send {Y Z : Points ℚ} (y : pantry.valid Y) (z : pantry.valid Z) :
    (moorings B).send y z = send y z := by rfl

public lemma moorings_incl (Y : Points ℚ) (ha : Y.IsAV) :
    (moorings B).incl Y ha = incl ha.av := by rfl

public lemma moorings_proj (Y : Points ℚ) (ha : Y.IsAV) :
    (moorings B).proj Y ha = proj ha.av := by rfl

end AnchorImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
