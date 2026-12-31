module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Drum
public import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.CategoryTheory.Langlands.GenRedGap
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverAttained

/-! Visible FG sector and its active strike at any width. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology WireSys Display Showroom Low

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Cloud} [B.Central] [LengthComplete B.C] (r : Stage B)
variable {K : Ac.{0}} [Tensor K] (G : TFun K B.N)
variable {d : ℝ} {X : K}

/-- Visible passive system. -/
abbrev Wing := r.door.genSub.sys.pull G
/-- Passive at one width. -/
abbrev Deck (hd : 0 < d) := (r.door.sub hd).sys.pull G
/-- Active at one width. -/
abbrev Day (G : TFun K B.N) (hd : 0 < d) := (B.R.port hd).sys.pull G

def unveil : (Wing r G).Emb (Drum r G) := r.door.genSub.incl.pull G
def lower (hd : 0 < d) : (Wing r G).Spec (Deck r G hd) := (r.door.subSpec hd).onTF G
def bare (hd : 0 < d) : (Deck r G hd).Emb (Day G hd) := (r.door.openEmb hd).pull G
def raise (hd : 0 < d) : (Wing r G).Spec (Day G hd) := (r.door.openSpec hd).onTF G

def strike (hd : 0 < d) (p : (Drum r G).pred X) : (Day G hd).pred X :=
  r.door.cut hd (genRed d p)

@[simp] theorem strike_unveil (hd : 0 < d) (p : (Wing r G).pred X) :
    strike r G hd (unveil r G p) = (raise r G hd).sp p := rfl

def visible : (Drum r G).Sub := r.door.genSub.pull G

theorem visible_closed (h : r.door.genSub.AttainClosed) : (visible r G).AttainClosed :=
  ((genPort r.F).sys.pullEmb G).attainClosed_comap h

def enter (p : (Drum r G).pred X) (hp : (visible r G).mem p) : (Wing r G).pred X := ⟨p, hp⟩

theorem visible_all (h : r.Full) (p : (Drum r G).pred X) : (visible r G).mem p :=
  fun _ hd => h hd _

theorem dist_strike_le (hd : 0 < d) {p q : (Drum r G).pred X}
    (hp : (visible r G).mem p) (hq : (visible r G).mem q) :
    dist (strike r G hd p) (strike r G hd q) ≤ dist p q :=
  (raise r G hd).dist_sp_le (enter r G p hp) (enter r G q hq)

omit [LengthComplete B.C] in
private theorem dist_drum (p q : (Drum r G).pred X) :
    dist p q = rdist (show r.Gen (G X) from p) q := by
  have e : dist p q = dist (show r.Gen (G X) from p) q / 1 := (genPort r.F).dist_tag p q
  rw [e, div_one, dist_eq_rdist]

theorem strike_limit {J : Type*} {m : Filter J} {w : J → ℝ}
    (pos : ∀ j, 0 < w j) (top : Tendsto w m atTop)
    {p q : (Drum r G).pred X}
    (hp : (visible r G).mem p) (hq : (visible r G).mem q) :
    Tendsto (fun j => dist (strike r G (pos j) p) (strike r G (pos j) q)) m (𝓝 (dist p q)) := by
  rw [dist_drum]
  refine ((tendsto_rdist_genRed ..).comp top).congr (fun j => ?_)
  symm
  refine ((bare r G (pos j)).dist_app
    ((lower r G (pos j)).sp (enter r G p hp))
    ((lower r G (pos j)).sp (enter r G q hq))).trans ?_
  dsimp only [Function.comp_apply]
  rw [← dist_eq_rdist]
  exact (port r.F (pos j)).dist_tag ..

theorem le_of_strike {p q : (Drum r G).pred X}
    (hp : (visible r G).mem p) (hq : (visible r G).mem q)
    {s : ℝ} (h : ∀ {d} (hd : 0 < d), dist (strike r G hd p) (strike r G hd q) ≤ s) :
    dist p q ≤ s := by
  let w (j : ℝ) := max 1 j
  have pos (j) : 0 < w j := lt_of_lt_of_le one_pos (le_max_left ..)
  have hw : Tendsto w atTop atTop := tendsto_atTop_mono (fun _ => le_max_right ..) tendsto_id
  exact le_of_tendsto' (strike_limit r G pos hw hp hq) (fun j => h _)

variable {F : WireSys K} (e : F.Spec (Drum r G))
  (he : ∀ {X} (x : F.pred X), (visible r G).mem (e.sp x))

def catchWing : F.Spec (Wing r G) where
  sp x := enter r G (e.sp x) (he x)
  sp_top := (unveil r G).injective (e.sp_top.trans (unveil r G).app_top.symm)
  sp_bot := (unveil r G).injective (e.sp_bot.trans (unveil r G).app_bot.symm)
  rk_sp := e.rk_sp
  inc f _ _ h := e.inc f h
  sp_cyl Y _ x := (unveil r G).injective
    ((e.sp_cyl Y x).trans ((unveil r G).app_cyl Y (enter r G _ (he x))).symm)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
