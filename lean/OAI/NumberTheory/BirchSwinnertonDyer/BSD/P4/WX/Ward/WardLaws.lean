module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Wind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WardReach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Peel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShortWorks


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory Log
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps qs : List (Cut W.T)} {x : W.I} {c : ℝ}

namespace Ward
variable (V : Primary) (p : Nat.Primes)
variable (h : W.Ward ps x c)
local notation "tg" => Glass.towerPlus C.R p

lemma voice_ok (h : W.Ward ps x c) (V : Primary) :
    W.Valid (W.voice V x c) :=
  W.voice_ok _ _ _ h.toHolster.light

lemma row_res (k : W.Ward qs x c) (r : W.station.Restr ps qs) (l : Module.Dual ℚ_[p] (V.dR p)) :
    (h.jet V p).row l ≫ QSlot.res _ _ _ (k.orderly.restrG r W.one_ok tg) =
      QSlot.res _ _ _ (k.orderly.restrG r (k.voice_ok V) tg) ≫ (k.jet V p).row l := by
  exact h.res_row p .solo V k r l

lemma cutoff_row {d : ℝ} (cd : c ≤ d) (l : Module.Dual ℚ_[p] (V.dR p)) :
    W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x c d) ≫ ((h.mono cd).jet V p).row l =
      (h.jet V p).row l := by
  exact h.solo_cutoff V p cd l

lemma cutoff_row_zero {a : ℝ} (hac : a ≤ c)
    (r : W.station.Restr [W.bandCut h.toHolster.light x hac] ps)
    (l : Module.Dual ℚ_[p] (V.dR p)) (hl : ∀ u ∈ V.fil p, l u = 0) :
    W.evalG0 tg ps (fun _ => WOp.cutoff (.plus V) x a c) ≫ (h.jet V p).row l = 0 := by
  exact h.cutoff_zero V p hac r l hl

lemma col_mapPlus (A : Primary) (f : V ⟶ A) (u : V.dR p) :
    (h.jet V p).col u ≫ W.evalG0 tg ps (fun _ => WOp.mapPlus V A f.hom x c) =
      (h.jet A p).col (Primary.dRMap p f u) := by
  exact h.col_geo V p A f u

lemma transport_row [Subsingleton W.α] {y : W.I} {d : ℝ} (k : W.Ward ps y d)
    (e : Cut W.S) (wf : (Gate.edge y x e).WF)
    (r : W.station.Restr ((Gate.edge y x e).cuts W.dial) ps)
    (v : W.T) (hv : 0 ≤ v)
    (f : ∀ i, WOp (W.voice V x c i) (W.voice V y d i)) (hf : W.station.Has ps v f)
    (keys : ∀ i, (f i).Single ((Gate.edge y x e).key i))
    (mat : ∀ i g, ((Gate.edge y x e).key i).Labels g →
      (f i).mat p g = V.obj.act p (g y / g x))
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    (W.evalG tg ps v f).append ((k.jet V p).row l) =
      (Sat.ofNat ((h.jet V p).row l)).relax hv := by
  exact h.tailwind p k e wf r v hv f hf keys mat l

lemma step_row {U : WX C} (s : W.Step U) {rs : List (Cut U.T)}
    (k : U.Ward rs (s.e x) c) (m : (ps.map s.tm.cut).Perm rs)
    (l : Module.Dual ℚ_[p] (V.dR p)) :
    (s.slotTxnG (h.orderly.blank (h.voice_ok V) tg)
          (k.orderly.blank (k.voice_ok V) tg) ⟨rfl, m⟩).NatRel
      (s.slotTxnG (h.orderly.blank W.one_ok tg) (k.orderly.blank U.one_ok tg) ⟨rfl, m⟩)
      ((h.jet V p).row l) ((k.jet V p).row l) := by
  exact h.step_rowRear s k m .solo V p l

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
