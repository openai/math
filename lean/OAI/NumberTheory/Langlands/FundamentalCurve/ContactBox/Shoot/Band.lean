module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Stage.Hop
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Fore

/-!
# Stage with one slot separated
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

variable {I C : Type} [Finite I] [Finite C]

variable (e : Sector m.μ) (i : I) (r : Line (Sector.rate (μ := m.μ)) (ExceptOne i) C)

local notation "U" => Reel.room m.reel r

def band (s : ℝ) : Stage L.K I C where
  L := Tint (L.unary.pred (U ⊗ₒ (m.hl e.tag).wire (e.width s)))
  lit g := rev (m.reel.project e s (m.reel.signal i r g))

def lash (j : ExceptOne i) (s : ℝ) (F : Light L.K) : (m.band e i r s).L :=
  rev (put m.reel.W L.unary.ten
    ((r.lane j).pair (.refl (.leaf (e.rate.slot s))))
    (L.unary.map (tBraid ..).hom (m.slit e (r.shade j) s (r.w j) F)))

omit [Projector] [T.Valid] in
lemma band_axis (s t) : (m.band e i r s).axis i t =
    rev (m.reel.project e s («U» := Reel.room m.reel r) (.inr t)) :=
  congrArg (fun x => rev (m.reel.project e s x)) (m.reel.signal_axis ..)

variable {s t : ℝ} (hs : 0 < s)

local notation "p" => m.portR e s (e.width t) U

include hs in
lemma gap_time (x y : L.unary.pred (U ⊗ₒ (m.hl e.tag).wire (e.width s))) :
    s * gap (rev x) (rev y) =
      gap y x / (L.unary.mass U * (m.tape e.tag).mult * e.σ) := by
  rw [gap_rev,gap_eq (⊤ : L.unary.pred _) _,sup_bot_eq,L.unary.rk_bot,sub_zero,L.unary.rk_top,
    L.unary.mass_tensor,m.mass,e.width_eq hs.le,
    ← mul_assoc (m.tape e.tag).mult,← mul_assoc (L.unary.mass U),
    ← mul_assoc, ← div_div]
  exact mul_div_cancel₀ _ hs.ne'

variable (k : s ≤ t)

def elevate : LatticeHom (m.band e i r s).L (m.band e i r t).L :=
  let f := (p).lift (m.portFits hs.le (e.width_mono k) _)
  { toFun := fun x => rev (f x)
    map_sup' := f.map_inf'
    map_inf' := f.map_sup' }

lemma elevate_top : m.elevate e i r hs k ⊤ = rev (p).den := by
  change rev ((p).up ⊥) = _
  rw [Plug.up,L.unary.map_bot,bot_sup_eq]

def hop (he : OnReel e) (j : ExceptOne i) (hd : OnReel (r.shade j)) :
    (m.band e i r s).Hop (m.band e i r t) i s t (m.lash e i r j s) (m.lash e i r j t) where
  lift := m.elevate e i r hs k
  zero := by rw [band_axis,m.project_zero (hs.trans_le k)]; rfl
  bot := congrArg rev (m.portFits hs.le (e.width_mono k) U).fills
  top := by rw [elevate_top, band_axis,m.project_span hs k]; rfl
  lit g := by
    rw [elevate_top]
    exact congrArg rev (m.fore_project hs k (m.reel.signal i r g))
  beam F := by
    rw [elevate_top]
    exact congrArg rev (m.fore_place (r.lane j) (m.fore_slit hs k he hd (r.w.pos j) F))
  gaps x y :=
    ((m.gap_time e i r (hs.trans_le k) ((p).up x) ((p).up y)).trans
      (congrArg (· / _) ((p).gap_up (m.portFits hs.le (e.width_mono k) U) y x))).trans
      (m.gap_time e i r hs x y).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
