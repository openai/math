module

public import OAI.NumberTheory.HeckeWeil.Prism.Mask.Gap
public import OAI.NumberTheory.HeckeWeil.Prism.Shot.Read

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
variable {Y : Type} [Fintype Y]

namespace Bank

/-- Main taps only. -/
def hats (b : Bank Site) : Bank Site :=
  ⟨b.n, fun i => Mask.tap (b.mask i).main⟩

lemma hats_good (b : Bank Site) : b.hats.Good := fun _ => Mask.good_tap _

lemma hats_profile (b : Bank Site) (i : Fin b.n) :
    (b.hats.mask i).profile = (b.mask i).main.pl := Mask.profile_tap _

lemma hats_low {b : Bank Site} {r} (h : b.Below r) : b.hats.Below r := h

lemma hats_stable (b : Bank Site) (f) : b.hats.raise (b.raise f) = b.hats.raise f := by
  apply le_antisymm
  · refine b.hats.raise_le (b.raise_le (b.hats.le_raise _) fun i => ?_) (b.hats.mask_le f)
    exact (b.mask i).le_main.trans ((b.hats_profile i).ge.trans (b.hats.mask_le f i))
  · exact b.hats.raise_le ((b.le_raise f).trans (b.hats.le_raise _)) (b.hats.mask_le _)

/-- Main taps with extra endpoint. -/
def roof (b : Bank Site) (a : Pair Site) : Tile :=
  ⟨Option (Fin b.n), fun i => i.elim a fun i => (b.mask i).main⟩

variable {b : Bank Site} {a : Pair Site}

lemma Below.roof (h : b.Below a.b) : (b.roof a).Top a := by
  refine ⟨⟨none, rfl⟩, ?_⟩
  rintro (_ | i)
  · exact .refl _
  · exact .inr (h i)

lemma page_roof : (b.roof a).page = b.hats.raise a.pl := by
  refine congrArg finSup (funext ?_)
  rintro (_ | i)
  · rfl
  · exact (b.hats_profile i).symm

lemma rate_roof : (b.roof a).rate a = gap 0 (b.hats.raise a.pl) a.pl := by
  rw [Tile.rate, page_roof]; rfl

variable [SaleAPI]

lemma play_roof (y : A) :
    (b.roof a).play P y = tap P y a * b.hats.packet P y := by
  rw [packet_prod]
  let k (i : Option (Fin b.n)) := tap P y ((b.roof a).pairs i)
  exact (Fintype.prod_option k).trans (congrArg (k none * ·)
    (Finset.prod_congr rfl fun _ _ => (Mask.packet_tap _ _).symm))

private lemma packet_send_aux (b : Bank Site) (y : A) (g : A →ₐ[K] B) :
    (b.packet P y).send g = b.packet P (g y) := by
  simp [packet_prod, send_prod, Mask.packet_send]

variable [WidthRules] [Price.ScoreRules] [KernelAPI]

namespace Good

variable {x : Bell P A} {y : A} {f : PL Site}

lemma ge (good : b.Good) (y : A) : 1 ≤ b.packet P y := by
  rw [packet_prod]
  exact Finset.one_le_prod fun i _ => (good i).ge _

lemma read (good : b.Good) (h : x.Read y f) :
    (x * b.packet P y).Read y (b.raise f) := by
  induction b using Bank.induct with
  | nil => rwa [raise_nil, packet_nil, mul_one]
  | cons b m ih =>
    rw [good_cons] at good
    rw [raise_cons, packet_cons, ← mul_assoc]
    exact ((ih good.2).stay _).sup ((packet_read good.1 y).right _)

lemma free (good : b.Good) (h : ∀ i, x.Read y (b.mask i).profile) :
    x * b.packet P y = x := by
  induction b using Bank.induct with
  | nil => rw [packet_nil, mul_one]
  | cons b m ih =>
    rw [good_cons] at good
    have k := (b.cons_all m (fun m => x.Read y m.profile)).mp h
    rw [packet_cons, ← mul_assoc, ih good.2 k.2]
    exact k.1.sound.free good.1

lemma add (good : b.Good) (h : x.Read y f) (low : b.Below (f 0)) :
    x * b.packet P y ≤ x * cash (gap 0 (b.raise f) f) := by
  induction b using Bank.induct with
  | nil => rw [packet_nil, raise_nil, gap_self, cash_zero]
  | cons b m ih =>
    rw [good_cons] at good
    obtain ⟨lt, lo⟩ := (b.below_cons _ _).mp low
    rw [packet_cons, ← mul_assoc]
    refine ((good.2.read h).sound.add good.1 (lt.trans_le (b.le_raise f 0))).trans
      ((mul_le_mul_left (ih good.2 lo) _).trans ?_)
    rw [mul_assoc, ← cash_add, add_comm, excess_gap, ← raise_cons,
      gap_trans 0 (low.near.trans lo.near.symm) lo.near]

end Good

lemma Good.total (good : b.Good) (low : b.Below (a.pl 0)) (y : A) :
    (b.roof a).play P y ≤
      tap P y a * b.packet P y * cash (gap 0 (b.hats.raise a.pl) (b.raise a.pl)) := by
  rw [play_roof, ← hats_stable]
  refine le_trans ?_ (b.hats_good.add (good.read (tap_read a y))
    ((hats_low low).mono (b.le_raise a.pl 0)))
  exact mul_le_mul_left ((mul_one (tap P y a)).ge.trans (mul_le_mul_right (good.ge y) _)) _

lemma Good.bill (good : b.Good) (hb : b.Below a.b) :
    bill (fun _ : Unit => a) (b.packet P (X (R := A) ())) = cash (excess (b.raise a.pl) a.pl) := by
  have low : b.Below (a.pl 0) := by simpa using hb
  rw [excess_eq_gap (b.le_raise _)]
  apply le_antisymm
  · have k := bill_mono (fun _ : Unit => a) (good.add (tap_read (P := P) a (X (R := A) ())) low)
    rwa [bill_cash, ← one_mul (tap _ _ _), bill_tap, bill_one, one_mul, one_mul,
      mul_comm (tap _ _ _), bill_tap] at k
  · have k := bill_mono (fun _ : Unit => a) (good.total (P := P) low (X (R := A) ()))
    rw [hb.roof.bill, rate_roof, bill_cash, mul_comm (tap _ _ _), bill_tap] at k
    rw [← pay_le_pay_iff (gap 0 (b.hats.raise a.pl) (b.raise a.pl)),
      ← cash_add, add_comm, gap_trans 0 ((hats_low low).near.trans low.near.symm) low.near]
    exact k

lemma bill_many (r : Y → Pair Site) {banks : Y → Bank Site}
    (good : ∀ i, (banks i).Good) (low : ∀ i, (banks i).Below (r i).b) :
    bill r (∏ i, (banks i).packet P (X (R := A) i)) =
      cash (∑ i, excess ((banks i).raise (r i).pl) (r i).pl) := by
  have e := bill_diagonal r (fun i => (banks i).packet P (X (R := A) ()))
  simp_rw [packet_send_aux, plant_X] at e
  rw [e, cash_sum]
  exact Finset.prod_congr rfl fun i _ => (good i).bill (low i)

end Bank

end OAI.NumberTheory.HeckeWeil.Prism
