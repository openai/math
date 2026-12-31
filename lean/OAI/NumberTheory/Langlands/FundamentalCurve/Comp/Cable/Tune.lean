module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Gong.GongEcho
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Smooth.Sideband

/-! Reception of a whole tune (nonnegative slot levels) and saturation. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


def home : Box L := ⟨⟨0,L,t.law.pos,by simp⟩,1,zero_lt_one⟩

abbrev Tune := ℝ → t.Voice

variable [Venue B] {t} {U : t.Voice} {a b u w z ρ : ℝ}

lemma echo_base {H : t.Screen} {y} (f : Law H) (hz : 0 ≤ z) (e : Stops H z)
    (h : ∀ I, Echo H (octave H I) z (t.mass I) y) :
    y ≤ rk (H z) := by
  rw [←f.ends_size e hz le_rfl (show z ≤ z+1 by linarith)]
  exact (h t.home).bound f (t.mass_pos _).le (by linarith) (by linarith)

omit [Venue B] in
lemma ration {z} {x} (p : 0 ≤ z) (c : (t.T z).Clear x) : (t.T z).Rational x :=
  ((clear_iff (t.neutral p) x).mp c).rat

def Smooth.gong (f : Smooth U ρ) (p : 0 ≤ a) : Gong (tone U a) (a*ρ) where
  z := a
  pos := p
  field _ := U
  steady _ _ := f.toSteady
  fall _ _ _ _ _ _ _ _ := le_rfl
  mean K _ h := by rw [intervalIntegral.integral_const,smul_eq_mul,f.size K h]; linarith
  hits _ l hu k d := hear_tone U a _ _ hu k (d.longer (by linarith))


lemma Smooth.tone_size (f : Smooth U ρ) (p : 0 ≤ a) (l : a ≤ w) :
    rk (tone U a w) = a*ρ := by
  have e := ends U (a:=a) le_rfl
  rw [(f.law a).ends_size e p le_rfl l]
  exact le_antisymm (f.cap p) (echo_base (f.law a) p e fun I =>
    (f.gong p).echo I p e (fun _ h => ration h (free_tone U a h)))

def level (F : t.Tune) (a) := rk (F a t.home 0) / t.mass t.home

structure Melodic (F : t.Tune) (z : ℝ) : Prop where
  pos : 0 ≤ z
  anti {a b : ℝ} : a ≤ b → ∀ I w, 0 ≤ w → F b I w ≤ F a I w
  bound {a : ℝ} : z < a → ∀ I w, 0 ≤ w → F a I w = ⊥
  notes (a : ℝ) : ∃ r, Smooth (F a) r

def play (F : t.Tune) : t.Screen := fun w => ⨆ a, tone (F a) a w

lemma clear_play (F : t.Tune) (h : 0 ≤ w) : (t.T w).Clear (play F w) :=
  clear_iSup (t.neutral h) fun a => free_tone (F a) a h

lemma plays (F : t.Tune) (a) : Emits (play F) (F a) a :=
  fun s I _ _ hu k d => (hear_tone (F a) a s I hu k d).trans
    (s.mono _ (le_iSup (fun b => tone (F b) b _) a))

namespace Melodic
variable {F : t.Tune} (f : Melodic F z)
include f


section
omit [Venue B]
lemma smooth (a) : Smooth (F a) (level F a) := by
  obtain ⟨r,h⟩ := f.notes a
  rwa [level,h.size _ le_rfl,mul_div_cancel_left₀ _ (t.mass_pos _).ne']

lemma size (a I) (hw : 0 ≤ w) : rk (F a I w) = t.mass I * level F a :=
  (f.smooth a).size I hw

lemma fall : Falling (level F) :=
  fun _ _ _ _ h => div_le_div_of_nonneg_right (rk_mono (f.anti h _ _ le_rfl)) (t.mass_pos _).le

end

lemma law : Law (play F) where
  pre hu k := by
    rw [play,(t.head _ _).gc.l_iSup]
    exact iSup_congr fun a => ((f.smooth a).law a).pre hu k
  post hu k := by
    rw [play,(t.tail _ _).gc.l_iSup]
    exact iSup_mono fun a => ((f.smooth a).law a).post hu k

lemma stops : Stops (play F) z := by
  intro u w p l b
  apply iSup_le
  intro a
  rcases le_or_gt a z with k|k
  · exact ends _ k p l b
  · rw [tone_bot (f.bound k) a (p.trans l)]
    exact bot_le

def gong (f : Melodic F z) : Gong (play F) (∫ t in 0..z, level F t) where
  z := z
  pos := f.pos
  field := F
  steady _ _ := (f.smooth _).toSteady
  fall K _ hw _ _ _ _ h := rk_mono (f.anti h K _ hw)
  mean K w hw := by simp [f.size _ K hw,intervalIntegral.integral_const_mul]
  hits _ _ hu k d := plays F _ _ _ hu k d


lemma echo (I) : Echo (play F) (octave (play F) I) z (t.mass I) (∫ t in 0..z, level F t) :=
  f.gong.echo I f.pos f.stops (fun _ p => ration p (clear_play F p))

def part (F : t.Tune) (w a) := ⨆ b, ⨆ (_ : b ≤ a), tone (F b) b w

lemma part_peak (hw : 0 ≤ w) : part F w z = play F w := by
  apply le_antisymm
  · exact iSup_le fun a => iSup_le fun _ => le_iSup (fun r => tone (F r) r w) a
  apply iSup_le
  intro a
  rcases le_or_gt a z with h|h
  · exact le_iSup₂_of_le a h le_rfl
  · rw [tone_bot (f.bound h) a hw]; exact bot_le

lemma step (p : 0 ≤ a) (l : a ≤ b) (h : b ≤ w) :
    rk (part F w b) - rk (part F w a) ≤ (b-a) * level F a := by
  have hw := (p.trans l).trans h
  let x := tone (F a) a w
  let y := tone (F a) b w
  have s : part F w b ≤ part F w a ⊔ y := by
    apply iSup_le
    intro r
    apply iSup_le
    intro k
    rcases le_total r a with c|c
    · exact le_sup_of_le_left (le_iSup₂_of_le r c le_rfl)
    · exact le_sup_of_le_right (tone_mono (f.anti c) k hw)
  have i : x ≤ part F w a ⊓ y :=
    le_inf (le_iSup₂_of_le a le_rfl le_rfl) (tone_mono (fun _ _ _ => le_rfl) l hw)

  have ex : rk x = a * level F a := (f.smooth a).tone_size p (l.trans h)
  have ey : rk y = b * level F a := (f.smooth a).tone_size (p.trans l) h
  linarith only [rk_mono s,rk_mono i,ex,ey,rk_sup_add_rk_inf (part F w a) y]

lemma exact_size (h : z ≤ w) : rk (play F w) = ∫ t in 0..z, level F t := by
  have hw := f.pos.trans h
  apply le_antisymm
  · have zero : part F w 0 = ⊥ := by
      apply bot_unique
      exact iSup_le fun _ => iSup_le fun p => (fade _ p hw).le
    have b := trap (f:=level F) (F:=fun a => rk (part F w a))
      (G:=fun a => ∫ t in 0..a, level F t) f.pos
      (fun _ _ p l k => f.step p l (k.trans h))
      (fun _ _ p l _ => (f.fall.integral p l).1)
    simpa [zero,f.part_peak hw] using b
  · rw [f.law.ends_size f.stops f.pos le_rfl h]
    exact echo_base f.law f.pos f.stops f.echo

lemma saturated : Tight (play F) :=
  tight f.law f.echo fun _ p =>
    (f.law.ends_le f.stops p f.pos).trans (f.exact_size le_rfl).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Melodic
