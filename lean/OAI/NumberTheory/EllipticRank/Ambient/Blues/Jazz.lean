module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.AllCast
public import OAI.NumberTheory.RankCircuits.Frost.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

lemma wise : Frost.Wise z.cfg (X := z.X) z.res where
  legal_X := by legal
  legal_r := z.legal_res
  self hs := z.ev_self (z.lamp_live hs)
  trans hs e p := z.res_ev ((z.lamp_live hs).mono e) p (z.lamp_live hs).mu
  split hs h :=
    let k := z.lamp_live hs
    z.split_bijective k.mu (k.mono (Frost.Wise.fore_le ..)) (k.mono (Frost.Wise.aft_le ..))
      h.apart h.sum

/-- Splice cold operations into printing, retaining section data. -/
def jazz (p : Printing z.sheets) : Printing z.sheets :=
  { p with
    ev := z.ev
    br := z.br
    res := z.res
    rad := z.wise.dial
    legal_ev := z.legal_ev
    legal_br := z.legal_br
    legal_res := z.legal_res
    legal_rad := z.wise.legal }

/-- Plates with cold slots. -/
abbrev club (p : Printing z.sheets) := z.plates (z.jazz p)

variable (p : Printing z.sheets) (sec : SectionPage (z.plates p))
include sec

lemma kept_sections : SectionPage (z.club p) := by
  cases sec
  constructor <;> assumption

lemma club_ev_vx (hs : z.Lamp s) {B} (ok : z.cfg.Pass x y B) :
    (z.ev s y).comp ((z.club p).vx x y B) =
      (z.br s (z.cfg.vert B)).comp (z.ev s x) := by
  let := z.kept_sections p sec
  obtain ⟨d,e⟩ := (z.club p).vx_desc ok
  rw [e]
  exact z.ev_vx hs ok d

lemma club_cold : ColdPage (z.club p) where
  ev_self hs := z.ev_self (z.lamp_live hs)
  ev_pi_dim_mass hx lu h sep :=
    z.concert lu (fun i => z.lamp_live (h i)) sep hx.strip
  br_one hs := z.br_one (z.lamp_live hs)
  br_add hs a b := z.br_add (z.lamp_live hs)
    (z.cheap_handy z.v a) (z.cheap_handy z.v b) (z.cheap_handy z.v (a.add b))
  br_mul hs a b := z.br_mul (z.lamp_live hs)
    (z.cheap_handy z.v a) (z.cheap_handy z.v b) (z.cheap_handy z.v (a.mul b))
  br_full hs a f := z.br_full (z.lamp_live hs) (z.cheap_handy z.v a) f
  ev_vx hs ok := z.club_ev_vx p sec (z.lamp_live hs) ok
  res_ev hs e hx := z.res_ev (z.lamp_live hs) e hx.strip
  res_br hs e a := z.res_br (z.lamp_live hs) e (z.cheap_handy z.v a)
  rad_on hs := z.wise.dial_on hs
  rad_rank_mass hs c := z.wise.dial_rank hs _
    (fun _ e => z.sheet_dim ((z.lamp_live hs).mono e).mu) c
  res_rad hs e := z.wise.dial_res hs e

  rad_br {_ A} hs a := z.wise.dial_map z.wise hs (fun t => z.br t A)
    (fun _ e => z.res_br (z.lamp_live hs) e (z.cheap_handy z.v a))

lemma club_plus : PlusPage (z.club p) where
  plus_ev_self hs := z.ev_self (z.lamp_extra hs)
  plus_res hs e hx := z.res_ev (z.lamp_extra hs) e hx.strip
  plus_ev_one hs ok := by
    have k := z.lamp_extra hs
    simpa only [z.cfg.vert_one,z.br_one k,Hom.id_comp] using! z.club_ev_vx p sec k ok
