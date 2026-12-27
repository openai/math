module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tray.Setup.Transfer

/-!
# Charging on an étale column
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]


open Module
variable {K : Base p} {w : K} {ι κ : Type}

lemma small_zero (K : Base p) : ‖(0 : K)‖ < 1 := by simp

variable (c : Coord V) (D : ColumnDisc K w)

@[reducible] def etTray : Tray D where
  disc := (c.et D.w D.small).liveTrio
  bot := (c.et 0 (small_zero K)).liveTrio
  top := (c.et w D.b_small).liveTrio
  low := c.etMap _ D.bot.cont _ _ D.bot_w
  high := c.etMap _ D.top.cont _ _ D.top_w

def rewriteEt : (c.trayOne D).Rewrite (etTray c D) :=
  Tray.ofQuasi _ _ (c.et_map _ _) (c.et_map _ _) (c.et_map _ _)
    (c.et_map_quasi ..) (c.et_map_quasi ..) (c.et_map_quasi ..)
    (c.et_map_natural ..) (c.et_map_natural ..)

lemma charge_et (x : Basis ι K (c.cube (1 : K) 0).H1)
    (y : Basis κ K (c.cube 1 w).H1) :
    c.charge D 1 x y = (etTray c D).gap (x.map (c.etEquiv 0 (small_zero K)))
      (y.map (c.etEquiv w D.b_small)) := by
  rw [← c.gap_trayOne]
  apply (rewriteEt c D).gap
  · intro i; rw [Basis.map_apply]; rfl
  · intro i; rw [Basis.map_apply]; rfl

variable {c} {hc : c.Integral} {s : Seed hc}

section
variable {bot : Model s (small_zero K)} {top : Model s D.b_small} {disc : Model s D.small}
variable (lo : disc.Align bot D.bot D.bot_w) (hi : disc.Align top D.top D.top_w)

@[reducible] def columnModel : Tray.Model D where
  I := s.tracks
  disc := disc.music
  bot := bot.music
  top := top.music
  low := lo.map
  high := hi.map

@[reducible] def columnSetup : (etTray c D).Setup where
  m := columnModel D lo hi
  e := Tray.ofQuasi _ _ disc.play bot.play top.play disc.quasi bot.quasi top.quasi
    lo.comm.symm hi.comm.symm


include lo hi

lemma column_gap (x : Basis ι K (etTray c D).bot.H1) (y : Basis κ K (etTray c D).top.H1)
    (hp : (etTray c D).bot.Pure) (hq : (etTray c D).top.Pure) :
    (etTray c D).gap x y = bot.bill x - top.bill y := by
  let m := columnSetup D lo hi
  rw [m.gap ⟨⟨m⟩,hp,hq⟩]
  exact m.balance_eq (bot.frame x) (top.frame y) (bot.eqv_frame x) (top.eqv_frame y)

end

lemma column_exists (x : Basis ι K (etTray c D).bot.H1) (y : Basis κ K (etTray c D).top.H1)
    (hp : (etTray c D).bot.Pure) (hq : (etTray c D).top.Pure) (bot : Model s (small_zero K)) :
    ∃ top : Model s D.b_small, (etTray c D).gap x y = bot.bill x - top.bill y := by
  obtain ⟨disc,lo⟩ := Model.lift_align D.bot D.bot_w (algebraMap K D.R)
    (continuous_algebraMap ..) D.bot_const (fun _ => (norm_algebraMap' ..).le)
    (spec_le _) bot D.small
  obtain ⟨top,hi⟩ := Model.exists_align D.top D.top_w (spec_le _) disc D.b_small
  exact ⟨top, column_gap D lo hi x y hp hq⟩


lemma column_bill [Fintype ι] (a : Model s (zeroBound p))
    (u : Basis ι ℚ_[p] V.H1)
    (x : Basis ι K (c.cube (1 : K) 0).H1)
    (y : Basis κ K (c.cube 1 w).H1)
    (hp : (c.cube (1 : K) 0).Pure)
    (hq : (c.cube 1 w).Pure)
    (hx : ∀ i, c.etEquiv 0 (small_zero K) (x i) = c.etLift K (u i)) :
    (c.et 0 (zeroBound p)).liveTrio.Pure ∧
    ∃ b : Model s D.b_small, c.charge D 1 x y =
      a.bill (u.map c.etHere) - b.bill (y.map (c.etEquiv w D.b_small)) := by
  let x' := x.map (c.etEquiv 0 (small_zero K))
  let y' := y.map (c.etEquiv w D.b_small)
  have hp' : (etTray c D).bot.Pure := (c.et_map_quasi _ _).pure_iff.mp hp
  have hq' : (etTray c D).top.Pure := (c.et_map_quasi _ _).pure_iff.mp hq
  obtain ⟨hp₀, bot, hbot⟩ := a.extend_home u hp' x' (fun i => by simp [x',hx])
  obtain ⟨top,htop⟩ := column_exists D x' y' hp' hq' bot
  refine ⟨hp₀, top, ?_⟩
  rw [charge_et, htop, hbot]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
