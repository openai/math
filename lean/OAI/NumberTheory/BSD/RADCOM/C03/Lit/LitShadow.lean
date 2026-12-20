module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LitOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LocalOps
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.ZoneOps

/-! # Specialization of global matrices at their local budget -/

public section
namespace OAI.NumberTheory.BSD.RADCOM

lemma Budget.Paid.at_place {s : ℕ → Set KB} {g : Ground} {r : RP} {d : Bill}
    (hp : Paid s) (hb : Based g s) (hd : d.Over g)
    (hl : ∀ v : Abs r, Low v (d v) s) :
    ∃ e : Bill, e.Over g ∧ 0 ≤ e ∧ (∀ v : Abs r, e v = 0) ∧ Pays (e+d) s := by
  obtain ⟨a,ha,-,p⟩ := hp.exists_over g
  let b := (a-d) ⊔ 0
  let S : Zone r := ⊤
  let e := b - b.restrict S
  have h : b.Over g := (ha.sub hd).sup Bill.over_zero
  have z (v : Abs r) : e v = 0 := by simp [e,S,Bill.restrict_apply]
  refine ⟨e,h.sub (h.restrict Zone.over_top),
    sub_nonneg.mpr (Bill.restrict_le_self le_sup_right S),z, hp.pays hb ?_⟩
  intro q v
  by_cases eq : q = r
  · subst q
    simpa [z] using hl v
  · apply (p.low hb v).mono
    rw [Bill.add_apply, ← sub_le_iff_le_add]
    unfold e
    rw [Bill.sub_apply, Bill.restrict_away _ _ _ eq, sub_zero]
    exact le_sup_left

namespace Coh
open Sheet

variable {W : Coh} {g : Ground} {v : W.Place} {r : RP}

/-- Twist away from r is a shift at a coprime place. -/
lemma Twist.away (T : W.Twist g)
    (hv : ∀ t : ℝ, v.line t = T.line (t • Bill.atRP r))
    {e : Bill} (he : e.Over g) (pos : 0 < e) (z : ∀ v : Abs r, e v = 0) :
    ∃ w : W.Place, v.Coprime w ∧ w.line 1 = T.line e := by
  let w : W.Place :=
    .basic e.deg (fun t => T.line (t • e)) (by simpa using Bill.deg_strictMono pos)
      (by simp) (fun s t => by rw [add_smul, T.line_add (he.smul s) (he.smul t)])
      (fun s => T.isLine (he.smul s))
      (fun h => T.monotone (he.smul _) (he.smul _)
        (smul_le_smul_of_nonneg_right h pos.le))
      (fun s => by rw [T.d_line (he.smul _), Bill.deg_smul, mul_comm])
  have hw (t : ℝ) : w.line t = T.line (t • e) := rfl
  refine ⟨w,?_,by rw [hw,one_smul]⟩
  intro h k hh hk
  simp only [Place.power, Place.incoming, Tensor.id_one, mul_one, hv, hw]

  apply T.cover ((Bill.over_atRP r).smul _) (he.smul _)
  ext q x
  by_cases eq : q = r
  · subst q
    simp [z,hh]
  · have : 0 ≤ e x := pos.le x
    simpa [Bill.atRP_apply,eq] using mul_nonneg hk this

open Mold Budget
variable {X Y : Mold} {A : X.Mat Y} {d : Bill} {h : ℝ}

lemma Lit.specializable [W.Strict] (L : W.Lit g)
    (hv : ∀ t : ℝ, v.line t = L.line (t • Bill.atRP r))
    (ext : v.Extended) (p : 0 ≤ h)
    (ha : A.Global g) (hd : d.Over g)
    (hl : ∀ v : Abs r, Low v (d v) (entries A)) :
    v.Specializable h (L.obj X) (L.line d * L.obj Y) (L.map A) := by
  obtain ⟨e,he,nn,z,k⟩ := ha.bounded.at_place ha.based hd hl
  have i := L.integral ha.toGood (he.add hd) k
  rcases nn.eq_or_lt with eq|pos
  · rw [← eq,zero_add] at i
    exact (i.specializes v p).specializable
  · obtain ⟨w,c,hw⟩ := L.away hv he pos z
    rw [L.line_add he hd,mul_assoc,← hw,← Place.shift] at i
    exact i.specializable_of_shift c ext p

variable (W) [W.Coords]

lemma lit_specializable_bill (p : 0 ≤ h) (ha : A.Global ⊤)
    (hl : ∀ v : Abs r, Low v (d v) (entries A)) :
    (W.place r).Specializable h (W.lit.obj X) (W.lit.line d * W.lit.obj Y)
      (W.lit.map A) :=
  W.lit.specializable (fun _ => (W.lit_line ..).symm) (W.extended r) p ha (by simp) hl

lemma lit_specializable {c : ℝ} (p : 0 ≤ h) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) c) :
    (W.place r).Specializable h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map A) := by
  rw [Place.shift, ← W.lit_line]
  exact W.lit_specializable_bill p ha (fun v => by simpa using hl.low_all v)

lemma lit_specializable_zero (p : 0 ≤ h) (ha : A.Global ⊤)
    (hl : A.Local (⊤ : Zone r) 0) :
    (W.place r).Specializable h (W.lit.obj X) (W.lit.obj Y) (W.lit.map A) := by
  simpa using W.lit_specializable p ha hl

end Coh
end OAI.NumberTheory.BSD.RADCOM
