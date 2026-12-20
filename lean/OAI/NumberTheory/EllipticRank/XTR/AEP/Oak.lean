module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Pitch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Quartz
open NSA Growth ScaleSeq Igneous Leaf Radio XTR.AEP
open scoped Rack
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {V : A.Obj} {E : EC.Env}

/-- Negative indicator on complement. -/
abbrev shade (s : MaskBits E) := blue (XTR.oppSet s)

variable (h : Horn E V)

lemma red_box (s : MaskBits E) : InBox (red s) := by
  have b : 1 ≤ U := by trop
  standardize with b
  intro; dsimp only; split <;> norm_num <;> linarith

lemma blue_box (s : MaskBits E) : InBox (blue s) := by
  have b : 1 ≤ U := by trop
  standardize with b
  intro; dsimp only; split <;> norm_num <;> linarith

lemma shade_box (s : MaskBits E) : InBox (shade s) := blue_box _

lemma dot_on (s : MaskBits E) (x : ℝˢ) (v : Temp E) (y : ℝˢ)
    (a : ∀ i ∈ s, v i = y) :
    dot (XTR.indicator s x) v = x*y*rate s := by
  standardize with a
  simp only [tsum_fintype,ite_mul,zero_mul,← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_congr rfl (g:=fun _ => x*y) (fun i hi => by rw [a i hi]),
    Finset.sum_const,nsmul_eq_mul]
  ring

lemma dot_red (s : MaskBits E) :
    dot (red s) (red s) = rate s := by
  rw [show dot (red s) (red s) = _ from dot_on _ _ _ 1 (by standardize; simp)]
  ring

lemma dot_shade (s : MaskBits E) :
    dot (shade s) (shade s) = width E - rate s := by
  calc
    _ = _ := dot_on _ _ _ (-1) (by standardize; simp)
    _ = _ := by rw [rate_opp]; ring

/-- Positive ray. -/
def sun (c : Block E) := note h (ifst c) (red (isnd c))
/-- Negative ray (on complement). -/
def moon (c : Block E) := note h (ifst c) (shade (isnd c))

@[legal] lemma legal_sun : Legal (sun h) := by unfold sun; legal
@[legal] lemma legal_moon : Legal (moon h) := by unfold moon; legal

@[simp] lemma sun_ipair (g : Recoder E) (s : MaskBits E) :
    sun h (ipair g s) = note h g (red s) := by simp [sun]

@[simp] lemma moon_ipair (g : Recoder E) (s : MaskBits E) :
    moon h (ipair g s) = note h g (shade s) := by simp [moon]

/-- Mass at code's rate. -/
def gain (c : Block E) := mass (rate (isnd c))

lemma sun_self (c : Block E) :
    (sun h c).pair (sun h c) = gain c := by
  rw [sun,note_pair h _ (red_box _) (red_box _), dot_red,gain]

lemma moon_self (c : Block E) :
    (moon h c).pair (moon h c) = mass (info (Source E)) - gain c := by
  rw [moon,note_pair h _ (shade_box _) (shade_box _), dot_shade,gain]
  xrtrop +cash [width_close E]

/-- Pairing relations expected for nested code partitions. -/
structure Below (c d : Block E) : Prop where
  sun_pair : (sun h c).pair (sun h d) = (sun h c).pair (sun h c)
  moon_pair : (moon h d).pair (moon h c) = (moon h d).pair (moon h d)
  cross : (sun h c).pair (moon h d) = 0

lemma below_of {c d : Block E} {s t : MaskBits E}
    (k : ∀ i ∈ s, i ∈ t) {g : Recoder E}
    (cs : sun h c = note h g (red s))
    (cm : moon h c = note h g (shade s))
    (ds : sun h d = note h g (red t))
    (dm : moon h d = note h g (shade t)) : Below h c d := by
  constructor
  · rw [cs,ds,note_pair h _ (red_box _) (red_box _),
      note_pair h _ (red_box _) (red_box _), dot_red]
    congr 1
    calc
      _ = _ := dot_on _ _ _ 1 (by standardize with k; grind)
      _ = _ := by ring
  · rw [cm,dm,note_pair h _ (shade_box _) (shade_box _),
      note_pair h _ (shade_box _) (shade_box _), dot_shade]
    congr 1
    calc
      _ = _ := dot_on _ _ _ (-1) (by standardize with k; simp; grind)
      _ = _ := by rw [rate_opp]; ring
  · rw [cs,dm,note_pair h _ (red_box _) (shade_box _)]
    have e : dot (red s) (shade t) = 1*0*rate s :=
      dot_on _ _ _ _ (by standardize with k; simpa)
    rw [e,mul_zero,zero_mul,mass_zero]

lemma act_mul (a b : Recoder E) (x : V.Pt) :
    h.action (XTR.relay (a * b)) x =
      h.action (XTR.relay a) (h.action (XTR.relay b) x) := by
  have m : XTR.relay (a * b) (n:=replicas) = XTR.relay a * XTR.relay b := by
    standardize; ext <;> rfl
  rw [m,map_mul]; rfl

lemma note_eq {g b : Recoder E} {v w : Temp E}
    (e : h.action (XTR.relay (b * g⁻¹)) (h.air v) = h.air w) :
    note h g v = note h b w := by
  have u : h.action (XTR.relay g) (note h g v) = h.air v := by simp [note]
  rw [← u, ← act_mul, inv_mul_cancel_right] at e
  conv_rhs => rw [note, ← e]
  simp

/-- Repair-size pullback doesn't change either ray. -/
lemma stable (c : Block E) (p : Recoder E) (k : moved p ≤ hexp (-pad)) :
    sun h (pullback c p) = sun h c ∧ moon h (pullback c p) = moon h c := by
  rw [show pullback c p = ipair (ifst c * p) (isnd c) by standardize; rfl,
    sun_ipair,moon_ipair,sun,moon]
  exact ⟨(note_eq h (h.click (moved_tiny _ _ k) _)).symm,
    (note_eq h (h.click (moved_tiny _ _ k) _)).symm⟩

/-- Covariance. -/
lemma pull_both (c : Block E) (p : Recoder E) :
    h.action (XTR.relay p) (sun h (pullback c p)) = sun h c ∧
    h.action (XTR.relay p) (moon h (pullback c p)) = moon h c := by
  rw [show pullback c p = ipair (ifst c * p) (isnd c) by standardize; rfl,
    sun_ipair,moon_ipair,sun,moon]
  constructor <;> apply (h.action (XTR.relay (ifst c))).bijective.1 <;>
    rw [← act_mul] <;> simp [note]
