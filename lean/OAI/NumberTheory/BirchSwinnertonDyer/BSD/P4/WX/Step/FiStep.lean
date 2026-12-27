module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tray.FiTrace

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.FiTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat

namespace Step

variable {C : Context} {W U : WX C} {p : Nat.Primes}
variable (s : W.Step U) {x y : W.Tray} {u v : U.Tray}
variable {hx : x.Solid} {hy : y.Solid} {hu : u.Solid} {hv : v.Solid}

lemma of_traceF (m : s.MatchTray x u) (r : s.MatchTray y v)
    {f : x.slotF p ⟶ y.slotF p} {f' : u.slotF p ⟶ v.slotF p}
    {g : Tray.Tip x y p} {g' : Tray.Tip u v p}
    {k : ℕ} (hk : k ≠ 0)
    (h : hx.TraceF hy (k • f) g)
    (h' : hu.TraceF hv (k • f') g')
    (c : ∀ i n,
      (s.probeSlotTxn hx hu m (probe% U p i n)).NatRel
      (s.probeSlotTxn hy hv r (probe% U p i n)) (g (s.r i) n) (g' i n)) :
    (s.slotTxnG (hx.blank.push (.towerPlus _ p)) (hu.blank.push _) m).NatRel
    (s.slotTxnG (hy.blank.push _) (hv.blank.push _) r) f f' := by
  exact of_traceF_impl s m r hk h h' c

end Step
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
