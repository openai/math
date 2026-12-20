module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Method
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Exchange
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Join

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

namespace Assign

variable {F : Frame} {X : Material F}

theorem add_claim (p : Assign X) (v : V F) (g : (letters F).Guard) (c)
    (h : p.probe v c ≤ p.panel v g) :
    p.panel v (g ∪ {c}) ≤ p.panel v g :=
  (p.panel_union v g {c}).le.trans (Test.add_le.mpr ⟨le_rfl,by simpa⟩)

end Assign

variable {z : Input} {a : Target (abc z)} {r : Sensor a}

namespace Firing

variable (ω : Oracle.Eye) (v : Mode z)

theorem close (hr : (stock z).sense r)
    {d} (hd : z.G.Tiny d) {x : Expr a} (hx : (stock z).Good x) :
    charge ω v {see r 0 x} ≤ charge ω v {see r d x} := by
  have h := Budget.see_ok hr z.G.mod_zero hx
  have k := Budget.see_ok hr hd.mod hx
  have hp := (free_back ω v h).ok
  refine le_trans ?_ (hp.le k)
  have t : z.G.Tiny (gap v |d|) := by trop
  have n : 0 ≤ gap v |d| := by standardize; exact δ_nn _ (abs_nonneg _)
  refine Song.tiny ω (good_panel _ _ hp.1 h) (good_panel _ _ hp.1 k) t n ?_
  standardize
  simp only [Assign.panel_single,Assign.probe,Test.pull_shift,← ping_shift]
  exact Test.pull_mono (ping_mono _ _ (by grind)) _

end Firing

namespace Lab

variable (L : Lab z)

/-- Market laws hold simultaneously, including integrated hot (linear inequalities). -/
def market : Market (stock z) where
  cost := L.cost
  legalCost := L.legal_cost
  cost_empty := by unfold cost; simp [Firing.empty,Method.zero]
  mono hh l := L.mono (hh.down l) hh fun _ => Firing.mono _ _ hh l
  null := by
    intro g hg a r hr d md
    apply L.compare (hg.sup (Budget.see_ok hr md ((stock z).good_zero))) hg
    standardize
    intro v x p; apply Assign.add_claim
    unfold Assign.probe; simp
    exact Test.pull_const ..
  diff := by
    intro g hg a r d x y i j
    obtain ⟨hr,md,hx⟩ := ((stock z).safe_see ..).mp (hg.2 _ i)
    obtain ⟨_,_,hy⟩ := ((stock z).safe_see ..).mp (hg.2 _ j)
    apply L.compare (hg.sup (Budget.see_ok hr md (hx.sub hy))) hg
    std_named [s := hr.2] with i j
    intro v u p; apply Assign.add_claim
    unfold Assign.probe; dsimp
    rw [map_sub]
    exact (s.additive v).sub (p.probe_le v g i) (p.probe_le v g j)
  earlier := by
    intro g hg a r d e x i me l
    obtain ⟨hr,_,hx⟩ := ((stock z).safe_see ..).mp (hg.2 _ i)
    apply L.compare (hg.sup (Budget.see_ok hr me hx)) hg
    standardize with i l
    intro v u p; apply Assign.add_claim
    exact (Test.pull_mono (ping_mono r _ l) _).trans (p.probe_le v g i)
  close := by
    intro a r hr d hd x hx
    exact L.mono (Budget.see_ok hr z.G.mod_zero hx) (Budget.see_ok hr hd.mod hx)
      (fun _ => Firing.close _ _ hr hd hx)
  triangle := by
    intro g h hg hh U i
    rw [cost_add L hg (hh.cut U)]
    apply Method.mono _ _ (legal_charge _ (hg.sup hh)) (fun _ => Firing.triangle _ _ hg hh i)
    have plus {f g : Mode z → z.G.R} (hf : Legal f) (hg : Legal g) :
        Legal (fun v => f v + g v) := by legal
    exact plus (legal_charge _ hg) (legal_charge _ (hh.cut U))
  separate := by
    intro g h hg hh U i j
    rw [L.cost_add hg hh]; unfold cost
    simp [Firing.separate _ _ hg hh i j]
  move := by
    intro g hg f d md
    unfold cost; simp [Firing.move _ _ _ hg md]
  shear := by
    intro g hg f i _ d md hd
    exact ⟨L.mono (Firing.ok_plus _ _ hg md) hg (fun _ => Firing.shear_plus _ _ f i hg md hd),
      L.mono (Firing.ok_minus _ _ hg md) hg (fun _ => Firing.shear_minus _ _ f i hg md hd)⟩

/-- Thus full Engine input. -/
abbrev motor : Motor (stock z) z.sig where
  toMarket := L.market
  toLayout := layout z
  wire := by
    intro a b f g hg x i
    obtain ⟨_,_,hx⟩ := ((stock z).safe_see ..).mp (hg.2 _ i)
    apply L.compare (hg.sup (Budget.see_ok ((layout z).sense_eye _) z.G.mod_zero
      (hx.map _ (fun _ _ _ => trivial)))) hg
    standardize with i
    intro v u p; apply Assign.add_claim
    unfold Assign.probe; dsimp
    rw [Assign.render_map]
    refine le_trans ?_ (p.probe_le v g i)
    have h := Test.pull_mono (ping_wire v (d:=0) f) (p.render x)
    rw [Test.pull_pull] at h; exact h
