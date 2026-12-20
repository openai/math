module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Lit
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Zone
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Defs

/-! # Places from twists

Canonical places, no extended specialization. Use `zonePlace` for a
nonempty zone over the ground, `sectorPlace` for a sector of a field
within the ground; `rpPlace` is unconditional.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {r q : RP}

lemma Zone.top_ne_bot (r : RP) : (⊤ : Zone r) ≠ ⊥ :=
  fun e => by simpa using congrArg Zone.weight e

lemma AV.zone_ne_bot {F : NF} (s : Sector F r) : s.zone ≠ ⊥ := by
  intro e
  have : s.lift ∈ s.zone := by simp
  rwa [e] at this

namespace Coh.Twist
open Sheet

variable {W : Coh} {g : Ground} (T : W.Twist g)

def goodPlace (S : Zone r) (hs : S.Over g) (ne : S ≠ ⊥) : W.Place :=
  .basic S.weight (fun t => T.line (t • S.bill)) (Zone.weight_pos ne)
    (by simp)
    (fun s t => by rw [add_smul, T.line_add (hs.bill.smul s) (hs.bill.smul t)])
    (fun t => T.isLine (hs.bill.smul t))
    (fun {s t} h => T.monotone (hs.bill.smul s) (hs.bill.smul t)
      (smul_le_smul_of_nonneg_right h (Zone.bill_nonneg S)))
    (fun t => by rw [T.d_line (hs.bill.smul t), Bill.deg_smul, Zone.deg_bill, mul_comm])

def rpPlace (r : RP) : W.Place :=
  T.goodPlace (⊤ : Zone r) Zone.over_top (Zone.top_ne_bot r)

@[simp] lemma rpPlace_weight (r : RP) : (T.rpPlace r).weight = 1 :=
  Zone.weight_top

lemma rpPlace_line (r : RP) (t : ℝ) :
    (T.rpPlace r).line t = T.line (t • Bill.atRP r) := by
  change T.line (t • (⊤ : Zone r).bill) = _
  rw [Zone.bill_top]

open Classical in
def zonePlace (S : Zone r) : W.Place :=
  if h : S.Over g ∧ S ≠ ⊥ then T.goodPlace S h.1 h.2 else T.rpPlace r

lemma zonePlace_weight {S : Zone r} (hs : S.Over g) (ne : S ≠ ⊥) :
    (T.zonePlace S).weight = S.weight := by
  rw [zonePlace, dite_eq_left ⟨hs, ne⟩]; rfl

lemma zonePlace_line {S : Zone r} (hs : S.Over g) (ne : S ≠ ⊥) (t : ℝ) :
    (T.zonePlace S).line t = T.line (t • S.bill) := by
  rw [zonePlace, dite_eq_left ⟨hs, ne⟩]; rfl

lemma zonePlace_top (r : RP) :
    T.zonePlace (⊤ : Zone r) = T.rpPlace r := by
  rw [zonePlace, dite_eq_left ⟨Zone.over_top, Zone.top_ne_bot r⟩]; rfl

variable {F : NF}

def sectorPlace (s : Sector F r) : W.Place := T.zonePlace s.zone

lemma sectorPlace_weight (s : Sector F r) (hf : ↑F ≤ g) :
    (T.sectorPlace s).weight = s.weight := by
  rw [sectorPlace, T.zonePlace_weight (s.over_zone.mono hf) s.zone_ne_bot, AV.weight_zone]

lemma sectorPlace_line (s : Sector F r) (hf : ↑F ≤ g) (t : ℝ) :
    (T.sectorPlace s).line t = T.line (t • s.zone.bill) :=
  T.zonePlace_line (s.over_zone.mono hf) s.zone_ne_bot t

lemma coprime_of_line {S : Zone r} {R : Zone q} (hs : S.Over g) (hr : R.Over g)
    (dis : ∀ ⦃p : RP⦄ (v : Abs p), S.Has v → ¬ R.Has v)
    (x y : W.Place)
    (hx : ∀ t, x.line t = T.line (t • S.bill))
    (hy : ∀ t, y.line t = T.line (t • R.bill)) :
    x.Coprime y := by
  intro h k hh hk
  simp only [Place.power, Place.incoming, Tensor.id_one, mul_one, hx, hy]
  refine T.cover (hs.bill.smul _) (hr.bill.smul _) ?_
  ext p v
  by_cases a : S.Has v
  · simp [Zone.bill_apply, a, dis v a, hh]
  · by_cases b : R.Has v <;> simp [Zone.bill_apply, a, b, hk]

lemma zonePlace_coprime {S R : Zone r}
    (hs : S.Over g) (hr : R.Over g) (nes : S ≠ ⊥) (ner : R ≠ ⊥)
    (dis : Disjoint S R) :
    (T.zonePlace S).Coprime (T.zonePlace R) := by
  refine T.coprime_of_line hs hr ?_ _ _ (T.zonePlace_line hs nes) (T.zonePlace_line hr ner)
  intro p v a b
  cases a.eq
  exact Zone.disjoint_iff.mp dis (Zone.has_iff.mp a) (Zone.has_iff.mp b)

lemma zonePlace_coprime_ne {S : Zone r} {R : Zone q}
    (hs : S.Over g) (hr : R.Over g) (nes : S ≠ ⊥) (ner : R ≠ ⊥)
    (ne : r ≠ q) :
    (T.zonePlace S).Coprime (T.zonePlace R) :=
  T.coprime_of_line hs hr (fun _ _ a b => ne (a.eq.symm.trans b.eq))
    _ _ (T.zonePlace_line hs nes) (T.zonePlace_line hr ner)

lemma rpPlace_coprime (ne : r ≠ q) : (T.rpPlace r).Coprime (T.rpPlace q) := by
  rw [← zonePlace_top, ← zonePlace_top]
  exact T.zonePlace_coprime_ne Zone.over_top Zone.over_top
    (Zone.top_ne_bot r) (Zone.top_ne_bot q) ne

lemma sectorPlace_coprime (hf : ↑F ≤ g) {s t : Sector F r} (ne : s ≠ t) :
    (T.sectorPlace s).Coprime (T.sectorPlace t) :=
  T.zonePlace_coprime (s.over_zone.mono hf) (t.over_zone.mono hf)
    s.zone_ne_bot t.zone_ne_bot (AV.zone_disjoint ne)

lemma sectorPlace_coprime_ne (hf : ↑F ≤ g) (s : Sector F r) (t : Sector F q)
    (ne : r ≠ q) :
    (T.sectorPlace s).Coprime (T.sectorPlace t) :=
  T.zonePlace_coprime_ne (s.over_zone.mono hf) (t.over_zone.mono hf)
    s.zone_ne_bot t.zone_ne_bot ne

end Coh.Twist
end OAI.NumberTheory.BSD.RADCOM
