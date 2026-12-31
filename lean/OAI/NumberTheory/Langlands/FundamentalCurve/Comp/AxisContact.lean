module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.Weather
public import OAI.NumberTheory.Langlands.Shutter.Persist
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Audit.Fusion

/-! Single-axis hypotheses imply the contact axioms. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open Filter ArithmeticIntersections
open Arith (Excess Coherent Complete)

open Shutter Audit Toric

section
variable {C : Ac} [Abel C] {X : C} {b : BaseGeo X}

def Spool.sight (s : Spool b Station) (P : Station) (a : Bool) (x : ℝ) :=
  match a with
  | false => s.pkt P x
  | true => (s.pre P (s.span.hi-x)).dim

lemma Spool.sight_mono (s : Spool b Station) (P : Station) (a) :
    Monotone (s.sight P a) :=
  match a with
  | false => s.mono P
  | true => fun _ _ h => ((s.line P).mono (sub_le_sub_left h _)).2

namespace Reel
variable (r : Reel b Station)

def beamV (i : Strip) (u) (P : Station) (a) (y) :=
  r.v.sight P a y ⊓ b.age u ⊓ (b.band.bin i).lit

lemma beamV_mono (i u P a) : Monotone (r.beamV i u P a) :=
  fun _ _ h => inf_le_inf_right _ (inf_le_inf_right _ (r.v.sight_mono _ _ h))

lemma screen_eq (i u P a y z) :
    r.screen i u P a y z = r.beamV i u P a y ⊓ r.h.sight P a z := by
  cases a <;> simp only [screen,spot,rect_eq,beamV,Spool.sight] <;> ac_rfl

lemma spot_eq (i u P y z) :
    r.spot i u P y z = r.beamV i u P false y ⊓ r.h.sight P false z :=
  r.screen_eq i u P false y z

variable [Measured C] [LengthComplete C]

/-- Coarse vertical triangle, closed threshold. -/
def fan (i : Strip) (P : Station) (e) :=
  ⨆ u, ⨆ (_ : 0 ≤ u), ⨆ y, ⨆ (_ : u+b.L*y ≤ e), r.beamV i u P false y

lemma beam_fan (i P) {u y e} (hu : 0 ≤ u) (low : u + b.L*y ≤ e) :
    r.beamV i u P false y ≤ r.fan i P e :=
  le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le y (le_iSup_of_le low le_rfl)))

lemma fan_mono (i P) : Monotone (r.fan i P) :=
  fun _ _ h => iSup_le fun _ => iSup_le fun hu => iSup_le fun _ =>
    iSup_le fun l => r.beam_fan _ _ hu (l.trans h)

lemma fan_take (i P) {e z V g} (cov : r.Covered P g V) (low : e + z < g) :
    r.fan i P e ⊓ r.h.sight P false z ≤ V := by
  let h := r.h.pre P z
  refine le_trans (show _ ≤ h.castOn (r.fan i P e) from
    (inf_comm ..).le.trans (h.inf_cast _)) ?_
  simp only [fan,cast_iSup]
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun y => iSup_le fun l => ?_
  refine le_trans ?_ (cov u y z hu (by linarith only [l,low]))
  have k : h.Keeps (r.v.pkt P y ⊓ b.age u) :=
    (r.cross ..).symm.1.inf (r.h.keeps ..)
  refine le_trans (h.cast_mono inf_le_left) ?_
  rw [Spool.sight,k.cast_eq,rect_eq]
  exact le_inf (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
    (inf_le_right.trans inf_le_right)

end Reel
end

namespace Reel

variable {B : Base} [Coherent B.R] (A : B.R.Bundle) {b : BaseGeo A.gen}
  (r : Reel b Station) {F : LField} (v : FinPlace F)
  [∀ v : B.R.Place, v.canSpec.Good]

abbrev glass (l d) := (pt B v).canSpec.sp l d A

structure AxisContact : Prop where
  switch (P : Station) (o : P.Over F) (a z l d) (ld : l ≤ d) :
    ∃ h : Shutter A.gen, r.h.sight P a z = h.lit ∧
      h.Persists ((pt B v).canSpec.spMono l d A) ∧
      ∀ i u Q t y, h.Keeps (r.beamV i u Q t y)
  hor {Q P : Station} : Q.Over F → P.Over F → ∀ a,
    let c := Site.contact v Q.s (aim P a)
    0 < c → ∀ {z z'}, z ≤ z' → ∀ {l d}, l ≤ d → d-l ≤ (z'-z)*c →
      glass A v l d (r.h.sight Q false z) ≤ glass A v l d (r.h.sight P a z')
  tri {Q P : Station} : Q.Over F → P.Over F →
    let c := Site.contact v Q.s P.s
    0 < c → ∀ {i u} (y e), i ≤ b.freq → 0 ≤ u → ∀ {l d}, l ≤ d →
      d-l < (e-(u+b.L*y))* (i.lo*c/b.L) →
      glass A v l d (r.beamV i u Q false y) ≤ glass A v l d (r.fan i P e)

  full {i u} : i ≤ b.freq → 0 ≤ u → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Q P : Station}, Q.Over F → P.Over F → ∀ a,
    let c := Site.contact v Q.s (aim P a)
    0 < c → ∀ y y' {l d}, l ≤ d → d-l < i.lo*(y'-y)*c-C →
      glass A v l d (r.beamV i u Q false y) ≤ glass A v l d (r.beamV i u P a y')

namespace AxisContact
variable {A r v} (k : AxisContact A r v) {P Q : Station}
include k

lemma no_loss (o : P.Over F) {d} (pos : 0 ≤ d) (i u y z y' z') :
    loss A v d (r.spot i u P y z) (r.spot i u P y' z') = 0 := by
  let f y := r.beamV i u P false y
  let g z := r.h.sight P false z
  have split y z : sp A v d (f y ⊓ g z) = sp A v d (f y) ⊓ sp A v d (g z) := by
    obtain ⟨h,e,p,w⟩ := k.switch P o false z 0 d pos
    unfold g
    rw [e,inf_comm,inf_comm (sp ..)]
    exact p.map_inf (w ..)
  have m := (pt B v).canSpec.sp_mono 0 d A
  rw [loss,spot_eq,spot_eq]
  change rk (sp A v d (f y ⊓ g z) ⊓ sp A v d (f y' ⊓ g z')) -
    rk (sp A v d ((f y ⊓ g z) ⊓ (f y' ⊓ g z'))) = 0
  have mf : Monotone f := r.beamV_mono ..
  have mg : Monotone g := r.h.sight_mono ..
  have funmin (h : ℝ → A.Cut) (p : Monotone h) (x y) :
      sp A v d (h (min x y)) = sp A v d (h x) ⊓ sp A v d (h y) :=
    (m.comp p).map_inf x y
  rw [split,split,inf_inf_inf_comm,inf_inf_inf_comm (f y),
    ← mf.map_inf, ← mg.map_inf,split,funmin f mf,funmin g mg,sub_self]

variable [NeedleAPI] {i : Strip} {u y z : ℝ}

private lemma splice (q : Q.Over F) (o : P.Over F) (a)
    {ρ} (pos : 0 < ρ) (le : ρ ≤ Site.contact v Q.s (aim P a))
    (G : ℝ → A.Cut) (mono : Monotone G)
    (keep : ∀ h : Shutter A.gen, (∀ i u Q a y, h.Keeps (r.beamV i u Q a y)) →
      ∀ t, h.Keeps (G t))
    {l d} (ld : l ≤ d) {C} (cn : 0 ≤ C)
    {s} (low : d-l < s*ρ-C)
    (vert : ∀ t x, x ≤ d → d-x < t*ρ-C →
      glass A v x d (r.beamV i u Q false y) ≤ glass A v x d (G t))
    {V} (take : ∀ t t', 0 ≤ t → 0 ≤ t' → t+t' < s →
      G t ⊓ r.h.sight P a (z+t') ≤ V) :
    glass A v l d (r.spot i u Q y z) ≤ glass A v l d V := by
  obtain ⟨s',e,h⟩ := exists_between (show (d-l+C)/ρ < s by
    rwa [div_lt_iff₀ pos, ←lt_sub_iff_add_lt])
  rw [div_lt_iff₀ pos] at e
  let f x := (x-l)/ρ
  have eq x : f x * ρ = x-l := div_mul_cancel₀ _ pos.ne'
  have nn x (hx : l ≤ x) : 0 ≤ f x := div_nonneg (sub_nonneg.mpr hx) pos.le
  have mf : Monotone f := fun _ _ k =>
    div_le_div_of_nonneg_right (sub_le_sub_right k _) pos.le

  rw [spot_eq]
  refine fusion (pt B v).canSpec A ld _ _ (fun x => G (s'-f x))
    (fun x => r.h.sight P a (z+f x)) (fun _ _ g => mono (sub_le_sub_left (mf g) _))
    ((r.h.sight_mono _ _).comp (monotone_const.add mf)) (sub_pos.mpr e)
    ?_ ?_ ?_ ?_ ?_
  · intro x y' _ xy yd δ
    exact vert _ x (xy.trans yd) (by linarith only [eq y',δ])
  · intro x lx _
    refine k.hor q o a (pos.trans_le le) (le_add_of_nonneg_right (nn x lx)) lx ?_
    rw [add_sub_cancel_left,← eq]
    exact mul_le_mul_of_nonneg_left le (nn x lx)
  · intro x
    obtain ⟨h,i,p,w⟩ := k.switch Q q false z l d ld
    exact ⟨h,i,p,keep h w _⟩
  · intro x
    obtain ⟨h,i,p,w⟩ := k.switch P o a (z+f x) l d ld
    exact ⟨h,i,p,keep h w _⟩
  · intro x lx xd
    refine take _ _ (sub_nonneg.mpr ?_) (nn x lx) (by simpa)
    exact (div_le_iff₀ pos).mpr (by linarith only [xd,cn,e])

lemma sharp (hi : i ≤ b.freq) (hu : 0 ≤ u) :
    ∃ C, ∀ {Q P : Station}, Q.Over F → P.Over F → ∀ a,
    let c := Site.contact v Q.s (aim P a)
    0 < c → ∀ {y z s V}, 0 < s →
      (∀ y' z', y ≤ y' → z ≤ z' → i.lo*(y'-y)+(z'-z) < s →
        r.screen i u P a y' z' ≤ V) →
      ∀ l d, l ≤ d → d-l < s*c-C →
        glass A v l d (r.spot i u Q y z) ≤ glass A v l d V := by
  obtain ⟨C,n,w⟩ := k.full hi hu
  refine ⟨C,?_⟩
  intro Q P q o a c pos y z s V _ take l d ld low
  have ip := b.positive.trans_le hi.1
  refine k.splice q o a pos le_rfl (fun t => r.beamV i u P a (y+t/i.lo))
    (fun _ _ h => r.beamV_mono _ _ _ _ (add_le_add le_rfl (div_le_div_of_nonneg_right h ip.le)))
    (fun _ h _ => h ..) ld n low ?_ ?_
  · intro t x xd h
    apply w q o a pos y _ xd
    rwa [add_sub_cancel_left,mul_div_cancel₀ _ ip.ne']
  · intro t t' h h' lt
    rw [←screen_eq]
    refine take _ _ (le_add_of_nonneg_right (div_nonneg h ip.le))
      (le_add_of_nonneg_right h') ?_
    rwa [add_sub_cancel_left,add_sub_cancel_left,mul_div_cancel₀ _ ip.ne']

lemma coarse (q : Q.Over F) (o : P.Over F) (pos : 0 < Site.contact v Q.s P.s)
    (hi : i ≤ b.freq) (hu : 0 ≤ u) {s e} (hs : 0 < s)
    (low : u+(b.L*y + z)+s < e) {V} (cov : r.Covered P e V) :
    let d := (s/b.L*i.lo)*Site.contact v Q.s P.s
    sp A v d (r.spot i u Q y z) ≤ sp A v d V := by
  intro d
  have ip := b.positive.trans_le hi.1
  let ρ := i.lo * Site.contact v Q.s P.s / b.L
  have rp : 0 < ρ := div_pos (mul_pos ip pos) b.pos
  have rd : d = s*ρ := by unfold d ρ; ring
  have le : ρ ≤ Site.contact v Q.s P.s := (div_le_iff₀ b.pos).mpr (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (i.ok.trans hi.2) pos.le)
  have lt : d-0 < (e-(u+(b.L*y+z))) * ρ - 0 := by
    rw [rd,sub_zero,sub_zero,mul_lt_mul_iff_left₀ rp]; linarith only [low]
  refine k.splice q o false rp le (fun t => r.fan i P (u+b.L*y+t))
    ((r.fan_mono i P).comp (monotone_const.add monotone_id))
    (fun _ h _ => keeps_iSup fun _ => keeps_iSup fun _ => keeps_iSup fun _ =>
      keeps_iSup fun _ => h ..)
    ((mul_nonneg hs.le rp.le).trans rd.ge) le_rfl lt ?_ ?_
  · intro t x xd h
    apply k.tri q o pos y _ hi hu xd
    simpa only [add_sub_cancel_left,sub_zero] using h
  · intro t t' _ _ h
    exact r.fan_take _ _ cov (by linarith only [h])

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reel.AxisContact
