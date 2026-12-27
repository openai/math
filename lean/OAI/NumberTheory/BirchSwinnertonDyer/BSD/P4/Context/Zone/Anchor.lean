module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZoneLimb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Broad

/-!
# Anchor: a wide scalar twist
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 _root_.CategoryTheory CategoryTheory SharedCat P6 Motion

variable {C : Context}


namespace Context.Zone
variable {s : Finset ℝ} {I : Type} (h : C.Zone s) (u : I → ℝ) (k : I → ℝ → Dock)

theorem anchor_conc (g : Glass C.R) :
    Concentrated ((h.wx u).XG g (fun _ => 1)) (h.anchor u k) := by
  let hw := (show (h.wx u).Valid (fun _ => 1) from .one _ (h.wx u).allows)
  apply WX.broad_conc _ g hw
  simpa [anchor,(h.wx u).margins_one_zero hw] using (wide_baseline C.R _ s k)

theorem anchor_split (g : Glass C.R) :
    IsSplitMono ((Γ ((h.wx u).XG g (fun _ => 1))).map (homOfLE (h.anchor_le u k))) :=
  WX.split_level _ g (show (h.wx u).Valid (fun _ => 1) from .one _ (h.wx u).allows) _ rfl (h.anchor_conc u k g)

end Context.Zone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
