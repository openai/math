module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Pallet
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Fuel

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

abbrev Port (t : Theater) := t.stock.slot × t.Row

abbrev site {t : Theater} (p : Port t) := t.site p.2 (t.stock.color p.1)

def unit (p : Port t) (r : Shard) :=
  t.base * (Nat.card r.label * (site p).mass)

lemma total (t : Theater) (r) :
    (∑ᶠ p : Port t, unit p r) = t.E r := by
  unfold unit site
  rw [←mul_finsum,←mul_finsum,FSum.prod]
  simp_rw [t.rows_mass]
  rw [←mul_finsum,Stage.E,t.sizeLab,Theater.base, Stage.W, FSum.prod]
  simp_rw [FSum.const]
  rw [←mul_finsum]
  ring

structure Pool (A : t.Item) where
  r : Port t → Shard
  w : Shard
  link (p) : (r p).Lift w
  P (p) : Pallet A (site p) (r p) (room t) (cut t)
  cost (p) : (P p).desk.ht ≤ A.h * t.n * unit p (r p)
  rate (p) : (A.e - slack t) * unit p (r p) ≤ (P p).desk.e

namespace Pool
variable (B : Pool A)

abbrev I := Σ p, (B.link p).I

local instance : Fintype (Port t) := Fintype.ofFinite _

abbrev Ω := ∀ i : B.I, (B.P i.1).Ω
abbrev tray (i : B.I) := Kit.st (B.P i.1).desk
abbrev desk : Desk t.P B.Ω := t.kit.box (piSt B.tray)

lemma weight :
    (∑ i : B.I, unit i.1 (B.r i.1)) = t.E B.w := by
  rw [←total, finsum_eq_sum_of_fintype,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold unit
  rw [Nat.card_congr (B.link p).coord, Nat.card_prod, Nat.cast_mul,
    ←Nat.card_eq_fintype_card]
  ring

lemma cost_total : B.desk.ht ≤ A.h * t.Z B.w := by
  rw [Stage.Z,mul_comm _ (t.n:ℝ),←mul_assoc,←B.weight,Finset.mul_sum,Kit.ht_eq]
  apply (Reel.ht_pi (fun i => (B.tray i).ready)).trans
  exact Finset.sum_le_sum fun i _ =>
    (Kit.ht_eq (B.P i.1).desk).ge.trans (B.cost _)

lemma rate_total : (A.e - slack t) * t.E B.w ≤ B.desk.e := by
  rw [←B.weight,Finset.mul_sum,Kit.e_eq]
  have eq := Reel.H_tuple (fun i => (B.tray i).ready.roll) (fun _ => id)
  apply le_trans _ eq.ge
  exact Finset.sum_le_sum fun i _ => (B.rate i.1).trans (Kit.e_eq _).le

def letter (u : B.Ω) (p : Port t) (j : B.w.label) : t.Lane → ℤ :=
  (B.P p).x (u ⟨p,((B.link p).coord j).1⟩) ((B.link p).coord j).2

def signal (u : B.Ω) : (t.Pair B.w).Label :=
  fun i => (t.Pair B.w).coord.symm fun
    | .inl (l,a) => B.letter u (l,i.2) i.1 (.inl a)
    | .inr (l,a) => B.letter u (l,i.2) i.1 (.inr a)

lemma pitch (u : B.Ω) (i l a) :
    t.pitch B.w (a := t.Pair B.w) i (t.line B.w l a) (B.signal u) =
      B.letter u (l,i.2) i.1 a := by
  unfold Stage.pitch signal
  rw [AddEquiv.apply_symm_apply]
  cases a <;> rfl

lemma inj : Function.Injective B.signal := by
  intro u v e
  funext ⟨p,x⟩
  apply (B.P p).inj
  funext y a
  obtain ⟨j,k⟩ := (B.link p).coord.surjective (x,y)
  have eq : (B.letter u p j a : t.R) = (B.letter v p j a : t.R) := by
    rw [← B.pitch u (j,p.2) p.1,← B.pitch v (j,p.2) p.1,e]
  unfold letter at eq
  rw [k] at eq
  exact eq

lemma tone_letter (p j a) :
    Hue t.frame (Kit.st B.desk) (site p) (fun u => (B.letter u p j a : t.R)) := by
  let v := (B.link p).coord j
  exact (hue_pi t.frame B.tray ⟨p,v.1⟩ (fun u => ((B.P p).x u v.2 a : t.R))).mpr
    ((B.P p).hue v.2 a)

lemma tone (i l a) :
    Hue t.frame (Kit.st B.desk)
      (t.site i.2 ((t.Pair B.w).cell (t.line B.w l a)))
      (t.pitch B.w (a := t.Pair B.w) i (t.line B.w l a) ∘ B.signal) := by
  let p : Port t := (l,i.2)
  rw [show (t.Pair B.w).cell (t.line B.w l a) = t.stock.color l by cases a <;> rfl]
  exact Eq.mpr (congrArg _ (funext (fun u => B.pitch u i l a))) (B.tone_letter p i.1 a)

abbrev pile : Pile t B.w (t.Pair B.w) where
  packet := ⟨B.desk.bundle, B.signal, B.inj⟩
  tone := by
    rintro i (⟨l,a⟩|⟨l,a⟩)
    · exact B.tone i l (.inl a)
    · exact B.tone i l (.inr a)

lemma starts [WAPI] (tr : t.kit.Traffic) : A.Starts B.pile where
  cost := ((div_le_iff₀ (t.Z_pos B.w)).mpr B.cost_total).trans (le_add_of_nonneg_right (by positivity))
  rate := sub_le_iff_le_add.mp ((le_div_iff₀ (t.E_pos B.w)).mpr B.rate_total)
  tag i l := by
    let p : Port t := (l,i.2)
    let v := (B.link p).coord i.1
    have c : Costume t.frame (site p) A.sku (room t) (cut t) B.desk
        (fun u => B.letter u p i.1) :=
      ((B.P p).costume v.2).carry _ (carry_pi tr B.tray ⟨p,v.1⟩)
    rwa [show t.lineLift B.w i l ∘ B.pile.packet.signal = (fun u => B.letter u p i.1) by
      funext u a
      change (t.pitch _ _ _ (B.signal u)).valMinAbs = _
      rw [pitch]
      exact recover le_rfl (c.fit.1 u) a]

end Pool

lemma pool [WAPI] (tr : t.kit.Traffic) (h : ∀ p, InStock A (site p)) : A.Initial := by
  choose r P k using h
  obtain ⟨w,l⟩ := Shard.common r
  let B : Pool A := ⟨r,w,fun p => (l p).some,P,fun p => (k p).1,fun p => (k p).2⟩
  exact ⟨B.w, B.pile, B.starts tr⟩

end Mask
end OAI.NumberTheory.EllipticRank.ANG
