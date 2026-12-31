module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysMint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.StampCalc

/-!
# Balanced price reduction by interpolation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Normalization at balanced powers

ADS jbelt. Consider only the balanced contributions on a side
(see `Book.foil`). Wages required on just that side. Show these
contributions are unchanged by cutting the opposite side's input,
and also by changing strikes at fixed powers.

* This will allow us to work on a specific affine slice of
  inputs with fixed negative-orientation strikes.
* For the cutting argument we have the support information on
  every contributing reading. Thus we only have to preserve the
  grade occurrences of pace and reset when they are on that side.
* For strikes we have exact homogeneity indexed by the signed ink.
  We also get that the portion's payment vanishes at zero power.
-/

section

open ZoomCalc Soft Pod
open scoped ZoomCalc.Tablet FastAdd

/-! ## Cancellation pairs -/

variable {A : Type}

theorem peel {m : Ink A} (bal : m.word = 0) (hn : m ≠ 0) :
    ∃ i n, m = Ink.duo i + n ∧ n.word = 0 := by
  classical
  obtain ⟨⟨u,i⟩,hm⟩ := Multiset.exists_mem_of_ne_zero hn
  have c (v : ℤˣ) : 0 < m.count (v,i) := by
    have w := m.word_apply i
    rw [bal, Finsupp.zero_apply] at w
    have := Multiset.count_pos.mpr hm
    rcases Int.units_eq_one_or u with rfl|rfl <;> rcases Int.units_eq_one_or v with rfl|rfl <;> omega
  have l : Ink.duo i ≤ m := by
    apply Multiset.le_iff_count.mpr
    rintro ⟨v,j⟩
    by_cases e : j = i
    · subst j
      exact (Multiset.nodup_iff_count_le_one.mp (Ink.nodup_duo i) _).trans (c v)
    rw [Multiset.count_eq_zero.mpr (mt Ink.mem_duo.mp e)]
    exact Nat.zero_le _
  obtain ⟨n,rfl⟩ := exists_add_of_le l
  exact ⟨_,_,rfl,by simpa using bal⟩

@[elab_as_elim] theorem balanced {P : Ink A → Prop} {m : Ink A} (bal : m.word = 0)
    (zero : P 0)
    (step : ∀ i n, n.word = 0 → P n → P (Ink.duo i + n)) :
    P m := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    by_cases n : m = 0
    · subst m; exact zero
    obtain ⟨i,k,rfl,e⟩ := peel bal n
    exact step i k e (ih k (lt_of_le_of_ne le_add_self (fun h => by
      have := congrArg Multiset.card h; simp at this)) e)

variable [Zoom]
variable {b : Book} {r : Row b}

def onset (r : Row b) (m : Ink b.Wave) : KC :=
  (m.map (fun a => r.strike a 0)).prod

theorem onset_add (r : Row b) (m n) :
    onset r (m+n) = onset r m * onset r n := by simp [onset]

theorem onset_duo (r : Row b) (i) :
    onset r (Ink.duo i) = r.power i := by
  simp [onset, Ink.duo, Multiset.insert_eq_cons, Row.power]

variable {m : Ink b.Wave} {a : Atom b}

theorem onset_ne (bal : m.word = 0) (h : onset r m ≠ 0) (ha : a ∈ m) :
    r.power a.2 ≠ 0 := by
  revert h ha
  refine balanced bal (fun _ ha => by simp at ha) ?_
  intro i n _ ih hn ha
  rw [onset_add, onset_duo, mul_ne_zero_iff] at hn
  rw [Multiset.mem_add, Ink.mem_duo] at ha
  exact ha.elim (fun e => e.symm ▸ hn.1) (ih hn.2)

theorem onset_eq (bal : m.word = 0) {q : Row b} (e : r.power = q.power) :
    onset r m = onset q m :=
  balanced bal (by simp [onset]) fun i n _ ih => by
    rw [onset_add, onset_add, onset_duo, onset_duo, ih, e]

/-! ## Strike homogeneity -/

def set (r : Row b) (f : Atom b → KC) : Row b :=
  { r with strike := fun a i => if i = 0 then f a else 0 }

variable {f : Atom b → KC}

theorem dc_set (dc : r.DC) : (set r f).DC :=
  ⟨by simp [set], dc.pace, dc.thru, dc.needle⟩

theorem power_set (r : Row b) (f i) :
    (set r f).power i = f (1,i) * f (-1,i) := by simp [Row.power, set]

variable [Request] [Design] [Forecast]
variable {s : Stage} {π : Prism s b} {G : Rest} {w : ℝ}
variable {d : Degree Empty} {x : Path b}

theorem valid_set (hr : r.Valid s w) (lf : Lifts f) : (set r f).Valid s w :=
  { hr with
    lifts_strike := (LiftsOn.id.snd.eq (.const 0)).if_then_else (LiftsOn.id.fst.post lf) (.const 0)
    strike := by
      intro a i h
      by_cases z : i = 0
      · subst i
        exact ⟨s.allows_zero,rfl⟩
      simp [set,z] at h
  }

section
variable [ColdTheory]

theorem strikes (h : π.Valid) (hr : r.Valid s w) (dc : r.DC)
    (hd : d.size ≤ s.shelves) (i) :
    Proportional s (π.brew (set r 1)) (π.brew r) d m i (onset r m) := by
  let k : Scale b := ⟨fun a => r.strike a 0,1,1,1,1⟩
  have hq : (set r 1).Valid s w := valid_set hr (.const 1)
  have o := ((h.sound hq).natural d m i hd).scale k
    ((LiftsOn.id.pair (.const 0)).post hr.lifts_strike)
  have e : k.act (set r 1) = r := by
    apply Row.ext
    · funext y j
      simp only [Scale.act,k,set,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
      split
      · subst j; rw [mul_one]
      · rw [mul_zero]
        exact (not_not.mp (mt (dc.strike _ _) ‹_›)).symm
    all_goals simp [Scale.act,k,set]
  have t (a) : k.token a = 1 := by cases a <;> rfl
  rw [e] at o
  simp only [Scale.prod,t,one_pow,Finset.prod_const_one,mul_one] at o
  exact o

theorem read_set (h : π.Valid) (hr : r.Valid s w) (dc : r.DC)
    (hd : d.size ≤ s.shelves) (bal : m.word = 0)
    (lf : Lifts f) (e : (set r f).power = r.power) (i) (hx : x.Allowed s) :
    (π.brew (set r f)).read d m i x = (π.brew r).read d m i x := by
  rw [(strikes h (valid_set hr lf) (dc_set dc) hd i).read x hx,
      (strikes h hr dc hd i).read x hx, onset_eq bal e]
  rfl

theorem power_hit (h : π.Valid) (hr : r.Valid s w) (dc : r.DC)
    (hd : d.size ≤ s.shelves) (bal : m.word = 0)
    (i) (ne : (π.brew r).pay d m i a ≠ 0) : r.power a.2 ≠ 0 := by
  apply onset_ne bal _ (((h.sound hr).harvest hd).pay _ _ _ ne).1
  rw [(strikes h hr dc hd i).pay] at ne
  exact left_ne_zero_of_mul ne

end

/-! ## Cutting sides -/

section
omit [Request] [Design] [Forecast]

def veil (b : Book) (e : ℤˣ) : Scale b where
  strike a := if b.side a.2 = e then 1 else 0
  pace u := if u = e then 1 else 0
  reset := if e = -1 then 1 else 0
  thru := 1
  needle := 1

variable {e : ℤˣ}

theorem veil_product (h : Private b e d m) :
    (veil b e).prod d m = 1 := by
  have k : (m.map (veil b e).strike).prod = 1 := by
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hy
    exact ite_eq_left (h.atom a ha)
  rw [Scale.prod,k,one_mul]
  refine Finset.prod_eq_one fun t _ => ?_
  by_cases ht : d.grade t = 0
  · rw [ht,pow_zero]
  have : (veil b e).token t = 1 := by
    cases t <;> try rfl
    · exact ite_eq_left (h.pace _ ht).1
    · exact ite_eq_left (h.reset ht)
  rw [this, one_pow]

def crop (r : Row b) (e : ℤˣ) : Row b := (veil b e).act r

theorem crop_power (i) :
    (crop r e).power i = if b.side i = e then r.power i else 0 := by
  simp only [Row.power,crop,veil,Scale.act,Pi.smul_apply,smul_eq_mul]
  split <;> simp

theorem crop_pace (i) :
    (crop r e).pace i = if b.side i = e then r.pace i else 0 := by
  simp only [crop,veil,Scale.act]
  split <;> simp

theorem crop_reset :
    (crop r e).reset = if e = -1 then r.reset else 0 := by
  simp only [crop,veil,Scale.act]
  split <;> simp

theorem crop_thru : (crop r e).thru = r.thru := one_smul _ _

theorem crop_needle : (crop r e).needle = r.needle := one_smul _ _

theorem dc_crop (dc : r.DC) : (crop r e).DC where
  strike a i ne := dc.strike _ _ (right_ne_zero_of_mul ne)
  pace k i ne := dc.pace _ _ (right_ne_zero_of_mul ne)
  thru := by rw [crop_thru]; exact dc.thru
  needle := by rw [crop_needle]; exact dc.needle

structure Lot (b : Book) (e : ℤˣ) (d : Degree Empty) (m : Ink b.Wave) : Prop where
  shift : d.grade .shift = 0
  ne : m ≠ 0
  bal : m.word = 0
  side (a : Atom b) : a ∈ m → b.side a.2 = e

theorem lot (h : b.foil e d m ≠ 0) : Lot b e d m := by
  unfold Book.foil at h
  split at h
  next k => exact ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩
  contradiction

theorem Lot.foil (h : Lot b e d m) : b.foil e d m = 1 := by
  rw [Book.foil,ite_eq_left ⟨h.shift,h.ne,h.bal,h.side⟩]

end

variable {e : ℤˣ}

theorem Lot.private_side (h : Lot b e d m) {i} (f : Fruit s r w d m i) : Private b e d m := by
  obtain ⟨u,hu⟩ := f.private_side (Degree.dry_empty _)
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero h.ne
  rw [← h.side a ha, hu.atom a ha]
  exact hu

theorem lifts_veil (hb : b.Valid s) : Lifts (veil b e).strike :=
  ((LiftsOn.id.snd.post hb.lifts_side).eq (.const _)).if_then_else (.const 1) (.const 0)

theorem read_crop [ColdTheory] (h : π.Valid) (hr : r.Valid s w)
    (hd : d.size ≤ s.shelves) (hl : Lot b e d m) (i) (hx : x.Allowed s) :
    (π.brew (crop r e)).read d m i x = (π.brew r).read d m i x := by
  rw [crop, (((h.sound hr).natural _ _ _ hd).scale _ (lifts_veil h.book)).read x hx]
  by_cases n : (π.brew r).read d m i x = 0
  · rw [n,mul_zero]
  rw [veil_product (hl.private_side (((h.sound hr).harvest hd).support _ _ _ hx n)),one_mul]

/-! ## A convenient slice -/

open Mint (Range purse speed Move)

def scale (s : Stage) (e : ℤˣ) : KC := mon (purse s e / 2)

theorem scale_ne : scale s e ≠ 0 :=
  (ExactPrice.mon _).low.ofK.ne_zero

structure Fund (s : Stage) (e : ℤˣ) (r : Row b) : Prop extends Range s e r where
  anchor (i) : r.strike (-1,i) 0 = scale s e
  off_power (i) : b.side i ≠ e → r.power i = 0
  off_pace (i) : b.side i ≠ e → r.pace i 0 = 0
  off_reset : e ≠ -1 → r.reset = 0

def ticket (s : Stage) (e : ℤˣ) (r : Row b) (a : Atom b) :=
  if a.1 = 1 then r.power a.2 / scale s e else scale s e

theorem ticket_neg (i) : (set r (ticket s e r)).strike (-1,i) 0 = scale s e := by
  simp [set,ticket]

theorem ticket_power : (set r (ticket s e r)).power = r.power := by
  funext i
  simp [power_set,ticket,scale_ne]

theorem lifts_ticket (hr : r.Valid s w) : Lifts (ticket s e r) :=
  (LiftsOn.id.fst.eq (.const _)).if_then_else
    (((((LiftsOn.const 1).pair LiftsOn.id.snd).pair (.const 0)).post hr.lifts_strike).mul
        ((((LiftsOn.const (-1)).pair LiftsOn.id.snd).pair (.const 0)).post hr.lifts_strike)
      |>.div (.const _) (fun _ _ => scale_ne))
    (.const _)

def normalize (s : Stage) (e : ℤˣ) (r : Row b) : Row b :=
  set (crop r e) (ticket s e (crop r e))

theorem norm_thru : (normalize s e r).thru = r.thru := crop_thru

theorem norm_needle : (normalize s e r).needle = r.needle := crop_needle

theorem norm_power {i} (hi : b.side i = e) :
    (normalize s e r).power i = r.power i := by
  rw [normalize,ticket_power,crop_power,ite_eq_left hi]

theorem norm_pace {i} (hi : b.side i = e) :
    (normalize s e r).pace i = r.pace i :=
  crop_pace i |>.trans (ite_eq_left hi)

theorem norm_reset (he : e = -1) :
    (normalize s e r).reset = r.reset :=
  crop_reset.trans (ite_eq_left he)

theorem move_norm {q : Row b} {z} (g : Move s e r q z) :
    Move s e (normalize s e r) (normalize s e q) z where
  power i hi := by rw [norm_power hi,norm_power hi]; exact g.power i hi
  pace i hi := by rw [norm_pace hi,norm_pace hi]; exact g.pace i hi
  core X he := by rw [norm_reset he,norm_reset he]; exact g.core X he
  global he := by rw [norm_reset he,norm_reset he]; exact g.global he
  needle := by rw [norm_needle,norm_needle]; exact g.needle

variable [ColdTheory]

theorem valid_crop (hs : s.Valid) (hb : b.Valid s) (hr : r.Valid s w) :
    (crop r e).Valid s w :=
  (ColdTheory.handbook hs hb).scale hr _ (lifts_veil hb)

theorem fund (hs : s.Valid) (hb : b.Valid s) (g : Range s e r) :
    Fund s e (normalize s e r) where
  valid := by
    obtain ⟨w,hr⟩ := g.valid
    have v := valid_crop (e := e) hs hb hr
    exact ⟨w,valid_set v (lifts_ticket v)⟩
  dc := dc_set (dc_crop g.dc)
  thru := norm_thru.trans g.thru
  power i hi := by rw [norm_power hi]; exact g.power i hi
  pace i hi := by rw [norm_pace hi]; exact g.pace i hi
  core X he := by rw [norm_reset he]; exact g.core X he
  global he := by rw [norm_reset he]; exact g.global he
  needle := by rw [norm_needle]; exact g.needle
  anchor := ticket_neg
  off_power i hi := by rw [normalize,ticket_power,crop_power,ite_eq_right hi]
  off_pace i hi := congrFun ((crop_pace i).trans (ite_eq_right hi)) 0
  off_reset he := crop_reset.trans (ite_eq_right he)

variable {cap : ℕ} (h : (b.scene s G).Valid)
include h

theorem norm_read (hc : cap ≤ s.shelves) (g : Range s e r)
    (i) (hx : x.Allowed s) :
    b.portion s G e cap (normalize s e r) i x = b.portion s G e cap r i x := by
  obtain ⟨_,hr⟩ := g.valid
  have vc := valid_crop (e := e) h.stage h.book hr
  apply settle_congr
  intro d hd m _
  by_cases n : b.foil e d m = 0
  · rw [n, zero_mul, zero_mul]
  rw [normalize, read_set h vc (dc_crop g.dc) (hd.trans hc) (lot n).bal
    (lifts_ticket vc) ticket_power _ hx, read_crop h hr (hd.trans hc) (lot n) _ hx]

theorem pay_zero (hc : cap ≤ s.shelves) (g : Range s e r) (p : r.power a.2 = 0) :
    (b.portion s G e cap r).pay 0 a = 0 := by
  obtain ⟨_,hr⟩ := g.valid
  refine (settle_congr ?_).trans (settle_zero ..)
  intro d hd m _
  rw [mul_eq_zero]
  exact or_iff_not_imp_left.mpr fun nm =>
    not_not.mp fun ne => power_hit h hr g.dc (hd.trans hc) (lot nm).bal _ ne p

end

/-!
# Balanced power interpolation

Pass from uniform estimates for observables on the affine slice
to Lipschitz estimates, with variation measured in particular in
the **powers**. Also estimates for pay-related quotients (when that
power is real). For these we can polynomially remove division along
one coordinate line.
-/

section

open ZoomCalc Soft Pod Mint
open Det (LowDegree)
open scoped ZoomCalc.Tablet Classical ComplexConjugate FastAdd

/-! ## Straight lines -/

variable [Zoom]
variable {b : Book} {r q : Row b}

def bridge (r q : Row b) (x : K) : Row b := q + x • (r - q)

theorem bridge_strike (x : K) :
    (bridge r q x).strike = q.strike + x • (r.strike - q.strike) := rfl

theorem bridge_pace (x : K) :
    (bridge r q x).pace = q.pace + x • (r.pace - q.pace) := rfl

theorem bridge_reset (x : K) :
    (bridge r q x).reset = q.reset + x • (r.reset - q.reset) := rfl

theorem bridge_thru (x : K) :
    (bridge r q x).thru = q.thru + x • (r.thru - q.thru) := rfl

theorem bridge_needle (x : K) :
    (bridge r q x).needle = q.needle + x • (r.needle - q.needle) := rfl

theorem bridge_zero : bridge r q 0 = q := by
  apply Row.ext
  all_goals simp [bridge_strike, bridge_pace, bridge_reset, bridge_thru, bridge_needle]

theorem bridge_one : bridge r q 1 = r := by
  apply Row.ext
  all_goals simp [bridge_strike, bridge_pace, bridge_reset, bridge_thru, bridge_needle]

theorem dc_bridge (hr : r.DC) (hq : q.DC) (x : K) : (bridge r q x).DC where
  strike j i := by
    contrapose!
    intro ne
    simp [bridge_strike, not_not.mp (mt (hr.strike j i) ne), not_not.mp (mt (hq.strike j i) ne)]
  pace j i := by
    contrapose!
    intro ne
    simp [bridge_pace, not_not.mp (mt (hr.pace j i) ne), not_not.mp (mt (hq.pace j i) ne)]
  thru j i := by
    contrapose!
    intro ne
    simp [bridge_thru, not_not.mp (mt (hr.thru j i) ne), not_not.mp (mt (hq.thru j i) ne)]
  needle i := by
    contrapose!
    intro ne
    simp [bridge_needle, not_not.mp (mt (hr.needle i) ne), not_not.mp (mt (hq.needle i) ne)]

variable {x y : K} {p z : ℝ}

private theorem rate {E : Type} [AddCommGroup E] [Prices E] [PriceGroup E]
    [Module K E] [PriceSMul K E] {a b : E} (hx : Price (-z) x)
    (h : Price p b) (m : Price (p+z) (a-b)) :
    Price p (b + x • (a-b)) :=
  h.add ((hx.smul m).mono (by linarith))

variable [Request] [Design] [Forecast]
variable {s : Stage} {e : ℤˣ}

namespace Fund
variable (hr : Fund s e r) (hq : Fund s e q)
include hr hq

theorem bridge_anchor (x i) : (bridge r q x).strike (-1,i) 0 = scale s e := by
  simp [bridge_strike, hr.anchor, hq.anchor]

theorem bridge_power (x i) : (bridge r q x).power i = q.power i + x • (r.power i - q.power i) := by
  rw [Row.power, hr.bridge_anchor hq, Row.power, Row.power, hr.anchor, hq.anchor,
    ← sub_mul, ← smul_mul_assoc, ← add_mul]
  rfl

omit hq in
theorem wide (hand : Cold.Handbook s b) : r.Valid s (2*s.fy s.b') := by
  obtain ⟨_,v⟩ := hr.valid
  exact hand.mono v ⟨v.width.1.trans v.width.2, le_rfl⟩ v.width.2

theorem valid_bridge (hand : Cold.Handbook s b) (x) :
    (bridge r q x).Valid s (2*s.fy s.b') :=
  hand.add (hq.wide hand) (hand.smulK (hand.sub (hr.wide hand) (hq.wide hand)) _)

theorem on_bridge (hand : Cold.Handbook s b) (m : Move s e r q z) (hx : Price (-z) x) :
    Fund s e (bridge r q x) where
  valid := ⟨_,hr.valid_bridge hq hand x⟩
  dc := dc_bridge hr.dc hq.dc x
  thru := by simp [bridge_thru,hr.thru,hq.thru]
  power i hi := by
    rw [hr.bridge_power hq]
    exact rate hx (hq.power _ hi) (m.power _ hi)
  pace i hi := rate hx (hq.pace _ hi) (m.pace _ hi)
  core X he hc := rate hx (hq.core _ he hc) (m.core _ he hc)
  global he := rate hx (hq.global he) (m.global he)
  needle := rate hx hq.needle m.needle
  anchor := hr.bridge_anchor hq x
  off_power i hi := by rw [hr.bridge_power hq, hr.off_power i hi, hq.off_power i hi]; simp
  off_pace i hi := by simp [bridge_pace, hr.off_pace i hi, hq.off_pace i hi]
  off_reset he := by simp [bridge_reset, hr.off_reset he, hq.off_reset he]
end Fund

/-- Observable regularity needed at a side. -/
structure Meter (s : Stage) (e : ℤˣ) (d : ℕ) (f : Row b → KC) : Prop where
  normalize {r : Row b} : Range s e r → f (Office.normalize s e r) = f r
  degree {r q : Row b} : Fund s e r → Fund s e q → LowDegree d (fun x => f (bridge r q x))

structure Safe (s : Stage) (e : ℤˣ) (d : ℕ) (p : ℝ) (f : Row b → KC) : Prop
    extends Meter s e d f where
  stage : s.Valid
  book : b.Valid s
  bound {r : Row b} : Fund s e r → Price p (f r)

variable {d : ℕ} {f : Row b → KC}

namespace Safe
variable [ColdTheory]
variable (h : Safe s e d p f)
include h

theorem price (hr : Range s e r) : Price p (f r) :=
  h.normalize hr ▸ h.bound (fund h.stage h.book hr)

theorem fund_lip (hr : Fund s e r) (hq : Fund s e q)
    (m : Move s e r q z) :
    Price (p+z) (f r - f q) := by
  rcases le_total z 0 with hz|hz
  · exact ((h.bound hr).sub (h.bound hq)).mono (by linarith)
  have k := ((h.degree hr hq).affine (mon z)⁻¹ 0).lip (p := p)
    (fun x hx => h.bound (hr.on_bridge hq (ColdTheory.handbook h.stage h.book) m
      ((((ExactPrice.mon z).low.inv.mul hx).mono (add_zero _).ge).add .zero)))
    ((Price.mon z).mono hz) Price.zero (show Price z _ by rw [sub_zero]; exact .mon _)
  rw [inv_mul_cancel₀ (mon_pos z).ne', add_zero, bridge_one,
    mul_zero, add_zero, bridge_zero, add_comm z] at k
  exact k

theorem lip (hr : Range s e r) (hq : Range s e q) (m : Move s e r q z) :
    Price (p+z) (f r - f q) := by
  rw [← h.normalize hr, ← h.normalize hq]
  exact h.fund_lip (fund h.stage h.book hr) (fund h.stage h.book hq) (move_norm m)

end Safe

/-! ## Vary one power -/

def dial (s : Stage) (e : ℤˣ) (r : Row b) (i : b.Wave) (x : K) : Row b :=
  set r (fun a => if a = (1,i) then (↑(x * mon (purse s e)) : KC) / scale s e else r.strike a 0)

theorem bridge_dial (s : Stage) (e : ℤˣ) (r : Row b) (i : b.Wave) (x : K) :
    bridge (dial s e r i 1) (dial s e r i 0) x = dial s e r i x := by
  apply Row.ext
  · funext a j
    simp [bridge_strike, dial, set]
    split
    · split
      · rw [sub_zero, zero_add, KC.smul_def, mul_div_assoc]
      · simp
    · simp
  · simp [bridge_pace,dial,set]
  · simp [bridge_reset,dial,set]
  · simp [bridge_thru,dial,set]
  · simp [bridge_needle,dial,set]

variable {i : b.Wave}

namespace Fund
variable (hr : Fund s e r)
include hr

theorem dial_power (x i j) :
    (dial s e r i x).power j = if j = i then ↑(x * mon (purse s e)) else r.power j := by
  by_cases h : j = i <;> simp [dial,power_set,h,hr.anchor,scale_ne,Row.power]

theorem dial_reset (h : r.power i = ↑(x * mon (purse s e))) :
    dial s e r i x = r := by
  apply Row.ext
  · funext a j
    unfold dial set
    dsimp only
    split
    · subst j
      split
      · subst a
        rw [← h,Row.power,hr.anchor,mul_div_cancel_right₀ _ scale_ne]
      · rfl
    · exact (not_not.mp (mt (hr.dc.strike a j) ‹_›)).symm
  all_goals rfl

theorem fund_dial (hi : b.side i = e) (hx : Price 0 x) : Fund s e (dial s e r i x) :=
  { hr with
    valid := by
      obtain ⟨w,v⟩ := hr.valid
      exact ⟨_, valid_set v ((LiftsOn.id.eq (.const _)).if_then_else
        (.const _) ((LiftsOn.id.pair (.const 0)).post v.lifts_strike))⟩
    dc := dc_set hr.dc
    power := by
      intro j hj
      rw [hr.dial_power]
      split
      · exact (hx.mul (Price.mon _)).ofK.mono (zero_add _).ge
      · exact hr.power _ hj
    anchor := fun j => by simp [dial,set,hr.anchor]
    off_power := fun j hj => by
      rw [hr.dial_power, ite_eq_right (fun eq : j = i => hj (eq ▸ hi))]
      exact hr.off_power j hj
  }

theorem move_dial (hq : Fund s e q) (m : Move s e r q z) (i x) :
    Move s e (dial s e r i x) (dial s e q i x) z :=
  { m with
    power := by
      intro j hj
      rw [hr.dial_power,hq.dial_power]
      split
      · rw [sub_self]; exact .zero
      · exact m.power j hj
  }

theorem point (hi : b.side i = e) (real : conj (r.power i) = r.power i) :
    ∃ x : K, Price 0 x ∧ r.power i = ↑(x * mon (purse s e)) := by
  refine ⟨_, ((hr.power _ hi).re.div (ExactPrice.mon (purse s e)).low).mono
    (sub_self _).ge, ?_⟩
  rw [div_mul_cancel₀ _ (mon_pos _).ne']
  exact KC.ext (KC.ofK_re _).symm ((neg_eq_self.mp
    ((KC.conj_im _).symm.trans (congrArg KC.im real))).trans (KC.ofK_im _).symm)

end Fund

/-! ## Quotient polynomial and Lipschitz estimates -/

section
omit [Request] [Design] [Forecast]

open Det.LowDegree

def tail (d : ℕ) (g : K → KC) (x : K) : KC :=
  ∑ j ∈ Finset.range d, x^j • cut d (j+1) g

variable {g k : K → KC}

theorem tail_eq (h : LowDegree d g) (zero : g 0 = 0) (x) : g x = x • tail d g x := by
  rw [tail, h.expand x, Finset.sum_range_succ',h.cut_zero,zero,smul_zero,add_zero,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ',mul_smul]

theorem tail_price (h : ∀ t, Price 0 t → Price p (g t)) (hx : Price 0 x) :
    Price p (tail d g x) :=
  Price.sum fun j _ => ((hx.pow _).smul (cut_price h _ _)).mono (by rw [mul_zero, zero_add])

theorem tail_lip (h : ∀ t, Price 0 t → Price p (g t))
    (m : ∀ t, Price 0 t → Price (p+z) (g t - k t))
    (hx : Price 0 x) (hy : Price 0 y) (e : Price z (x-y)) :
    Price (p+z) (tail d g x - tail d k y) := by
  have deg : LowDegree d (tail d g) :=
    .sum fun _ hj => .monomial (Finset.mem_range.mp hj).le _
  apply Price.sub_trans ((deg.lip (fun _ => tail_price h) hx hy e).mono (add_comm _ _).ge)
  rw [show tail d g y - tail d k y = tail d (g - k) y by simp [tail,smul_sub,Finset.sum_sub_distrib]]
  exact tail_price m hy

end

section
variable [ColdTheory]

def curve (s : Stage) (e : ℤˣ) (f : Row b → KC) (i : b.Wave) (r : Row b) (x : K) : KC :=
  f (dial s e (normalize s e r) i x)

namespace Safe
variable (h : Safe s e d p f) (hi : b.side i = e)
include h hi

theorem price_curve (hr : Range s e r) :
    ∀ x, Price 0 x → Price p (curve s e f i r x) :=
  fun _ hx => h.bound ((fund h.stage h.book hr).fund_dial hi hx)

theorem deg_curve (hr : Range s e r) : LowDegree d (curve s e f i r) := by
  have fr := fund h.stage h.book hr
  unfold curve
  simpa only [bridge_dial] using h.degree (fr.fund_dial hi .one) (fr.fund_dial hi .zero)

variable (van : ∀ q, Fund s e q → q.power i = 0 → f q = 0)
include van

theorem factor (hr : Range s e r)
    (ne : r.power i ≠ 0) (real : conj (r.power i) = r.power i) :
    ∃ x : K, Price 0 x ∧ r.power i = ↑(x * mon (purse s e)) ∧
      f r / r.power i = tail d (curve s e f i r) x / (mon (purse s e) : KC) := by
  have fr := fund h.stage h.book hr
  obtain ⟨x,hx,k⟩ := fr.point hi (by rw [norm_power hi]; exact real)
  have kp := k
  rw [norm_power hi] at kp
  refine ⟨_,hx,kp,?_⟩

  have zero : curve s e f i r 0 = 0 :=
    van _ (fr.fund_dial hi .zero) (by rw [fr.dial_power, ite_eq_left rfl, zero_mul, KC.ofK_zero])
  have eq : f r = curve s e f i r x := by rw [curve, fr.dial_reset k, h.normalize hr]
  rw [kp, KC.ofK_mul] at ne ⊢
  rw [eq,tail_eq (h.deg_curve hi hr) zero x, KC.smul_def, mul_div_mul_left _ _ (left_ne_zero_of_mul ne)]

theorem price_div (hr : Range s e r)
    (ne : r.power i ≠ 0) (real : conj (r.power i) = r.power i) :
    Price (p - purse s e) (f r / r.power i) := by
  obtain ⟨_,hx,_,eq⟩ := h.factor hi van hr ne real
  rw [eq]
  exact (tail_price (h.price_curve hi hr) hx).div (ExactPrice.mon _).low.ofK

theorem lip_div (hr : Range s e r) (hq : Range s e q) (m : Move s e r q z)
    (ne : r.power i ≠ 0) (real : conj (r.power i) = r.power i)
    (ne' : q.power i ≠ 0) (real' : conj (q.power i) = q.power i) :
    Price (p - purse s e + z) (f r / r.power i - f q / q.power i) := by
  obtain ⟨x,hx,k,eq⟩ := h.factor hi van hr ne real
  obtain ⟨y,hy,k',eq'⟩ := h.factor hi van hq ne' real'
  have g : Price z (x-y) := by
    have a := (m.power _ hi).re.div (ExactPrice.mon (purse s e)).low

    rw [k,k',← KC.ofK_sub, KC.ofK_re, ← sub_mul, mul_div_cancel_right₀ _ (mon_pos _).ne'] at a
    exact a.mono (by linarith)
  rw [eq,eq',← sub_div]
  refine ((tail_lip (h.price_curve hi hr) ?_ hx hy g).div (ExactPrice.mon _).low.ofK).mono
    (by linarith)
  intro t ht
  have fr := fund h.stage h.book hr
  have fq := fund h.stage h.book hq
  exact h.fund_lip (fr.fund_dial hi ht) (fq.fund_dial hi ht) (fr.move_dial fq (move_norm m) _ _)

end Safe
end
end

/-!
# Polynomial observables to balanced prices

ADS jbelt. Projections are polynomial along lines: not only
individual readings but also the combinations that include
integrals and pairings. We use this and normalization to
reduce to static bounds on the preferred slice.
-/

open ZoomCalc Soft Pod Mint
open Det (LowDegree Eligible Sized Temper)
open scoped ZoomCalc.Tablet FastAdd

variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {e : ℤˣ} {b : Book} {n : ℕ}

namespace Meter
variable {f g : Row b → KC} {m : ℕ}

theorem const (z : KC) : Meter s e n (fun _ : Row b => z) :=
  ⟨fun _ => rfl,fun _ _ => .const z⟩

theorem mono (h : Meter s e n f) (le : n ≤ m) : Meter s e m f :=
  ⟨h.normalize,fun hr hq => (h.degree hr hq).mono le⟩

theorem add (h : Meter s e n f) (k : Meter s e n g) :
    Meter s e n (fun r => f r + g r) where
  normalize hr := by rw [h.normalize hr,k.normalize hr]
  degree hr hq := (h.degree hr hq).add (k.degree hr hq)

theorem sub (h : Meter s e n f) (k : Meter s e n g) :
    Meter s e n (fun r => f r - g r) where
  normalize hr := by rw [h.normalize hr,k.normalize hr]
  degree hr hq := (h.degree hr hq).sub (k.degree hr hq)

theorem mul (h : Meter s e n f) (k : Meter s e m g) :
    Meter s e (n+m) (fun r => f r * g r) where
  normalize hr := by rw [h.normalize hr,k.normalize hr]
  degree hr hq := (h.degree hr hq).mul (k.degree hr hq)

theorem mul_const (h : Meter s e n f) (z : KC) :
    Meter s e n (fun r => f r * z) where
  normalize hr := by rw [h.normalize hr]
  degree hr hq := (h.degree hr hq).mul_const z

theorem const_mul (h : Meter s e n f) (z : KC) :
    Meter s e n (fun r => z * f r) where
  normalize hr := by rw [h.normalize hr]
  degree hr hq := (h.degree hr hq).const_mul z

theorem const_smul (h : Meter s e n f) (z : K) :
    Meter s e n (fun r => z • f r) where
  normalize hr := by rw [h.normalize hr]
  degree hr hq := (h.degree hr hq).const_smul z

omit [Request] [Design] [Forecast] in
theorem degree_integral {A : Type} {μ : MeasureZ A} {F : K → A → KC}
    (h : ∀ a, LowDegree n (fun x => F x a)) :
    LowDegree n (fun x => integralZ μ (F x)) :=
  (LowDegree.pi h).map' _ (fun _ _ => integralZ_add ..) (fun _ _ => integralZ_smul ..)

theorem tab {A R : Type} [Reps A R] [Tabular A] {F : Row b → A → KC}
    (h : ∀ i, Meter s e n (fun r => F r i)) :
    Meter s e n (fun r => integralZ (tabZ A) (F r)) where
  normalize hr := tabInt_congr fun i => (h i).normalize hr
  degree hr hq := degree_integral fun i => (h i).degree hr hq

theorem power {i} (hi : b.side i = e) : Meter s e 1 (fun r : Row b => r.power i) where
  normalize _ := norm_power hi
  degree hr hq := by
    simp only [hr.bridge_power hq]
    exact (LowDegree.const _).add (LowDegree.X.smul_const _)

theorem pace {i} (hi : b.side i = e) : Meter s e 1 (fun r : Row b => r.pace i 0) where
  normalize _ := congrFun (norm_pace hi) _
  degree _ _ := (LowDegree.const _).add (LowDegree.X.smul_const _)

omit [Request] [Design] [Forecast] in
theorem degree_settle {cap : ℕ} {p : K → Degree Empty → Ink b.Wave → KC}
    (h : ∀ d, d.size ≤ cap → ∀ m, LowDegree n (fun x => p x d m)) :
    LowDegree n (fun x => settle b cap (p x)) := by
  have k : LowDegree n (fun x d m => if d.size ≤ cap then p x d m else 0) := by
    refine .pi fun d => .pi fun m => ?_
    split
    · exact h d ‹_› m
    · exact .const _
  exact (k.map' (settle b cap) (fun _ _ => settle_add ..) (fun _ _ => settle_smul ..)).congr
    (fun _ => settle_congr fun _ hd _ _ => ite_eq_left hd)
end Meter

/-! ## Regularity -/

theorem foil_cell {cap} (h : b.Valid s) : Cellwise b cap (b.foil e) := by
  classical
  intro d _
  unfold Book.foil
  refine LiftsOn.if_then_else ?_ (.const _) (.const _)
  exact (LiftsOn.const _).and ((LiftsOn.id.eq (.const 0)).not.and
    ((LiftsOn.id.ink_word.eq (.const 0)).and
      (LiftsOn.id.ms_all ((LiftsOn.id.snd.snd.post h.lifts_side).eq (.const _)))))

structure Venue (S : Seats) (s : Stage) (G : Rest) (cap : ℕ) : Prop where
  scene : (S.scene s G).Valid
  min : 10 ≤ cap
  max : cap ≤ s.shelves

def remainder (S : Seats) (s : Stage) (G : Rest) (e : ℤˣ) (cap : ℕ)
    (r : Row S.toBook) (a : Atom S.toBook) : KC :=
  (S.portion s G e cap r).pay 0 a - r.power a.2 *
    ((S.bias s G a.2 : KC) + r.pace a.2 0 +
      S.swapRate s G a.2 • r.power (S.bond a.2))

variable {S : Seats} {G : Rest} {cap : ℕ}
variable {r : Row S.toBook} {a : Atom S.toBook}

theorem quotient (ne : r.power a.2 ≠ 0) :
    S.payError s G e cap r a = remainder S s G e cap r a / r.power a.2 := by
  rw [remainder,sub_div,mul_div_cancel_left₀ _ ne]
  rfl

namespace Venue

variable (h : Venue S s G cap)
include h

theorem book : S.toBook.Valid s := h.scene.book

variable [ColdTheory]

theorem hand : Cold.Handbook s S.toBook :=
  ColdTheory.handbook h.scene.stage h.book

theorem receipt {w} (v : r.Valid s w) :
    ((S.scene s G).brew r).Ticket s r w cap :=
  ⟨h.scene.stage,h.book,fun _ hd => (h.scene.sound v).harvest (hd.trans h.max)⟩

theorem read {x : Path S.toBook} (hx : x.Allowed s) :
    Meter s e cap (fun r => S.portion s G e cap r 0 x) where
  normalize g := norm_read h.scene h.max g 0 hx
  degree hr hq := Meter.degree_settle fun d hd _ =>
    ((((h.scene.sound (hq.wide h.hand)).natural d _ _ (hd.trans h.max)).polynomial
      (h.hand.sub (hr.wide h.hand) (hq.wide h.hand)) x hx).mono hd).const_mul _

theorem jump (a) : Meter s e cap (fun r => (S.portion s G e cap r).jump 0 a) :=
  h.read trivial

theorem pay (a) : Meter s e cap (fun r => (S.portion s G e cap r).pay 0 a) :=
  h.read trivial

omit [ColdTheory] in
theorem powers (f : S.Wave → KC) :
    Meter s e cap (fun r : Row S.toBook =>
      ∫ᶻ i, if S.side i = e then r.power i * f i else 0 ∂tabZ S.Wave) := by
  refine Meter.tab fun i => ?_
  split
  · exact ((Meter.power ‹_›).mul_const _).mono (le_trans (by decide) h.min)
  · exact .const _

theorem flux {l} (hl : Rot s S.toBook l) : Meter s e cap (fun r => S.fluxError s G e cap r l) :=
  (h.read (x := .ww l) hl).sub (h.powers _)

omit [ColdTheory] in
theorem bond {i} (hi : S.side i = e) : S.side (S.bond i) = e :=
  (congrArg Weight.side (h.book.weight_bond i)).trans hi

theorem rest (ha : S.side a.2 = e) :
    Meter s e cap (fun r => remainder S s G e cap r a) :=
  (h.pay _).sub <| ((Meter.power ha).mul
      (((Meter.const _).add (Meter.pace ha)).add ((Meter.power (h.bond ha)).const_smul _))).mono
    (le_trans (by decide) h.min)

theorem van (hr : Fund s e r) (hp : r.power a.2 = 0) :
    remainder S s G e cap r a = 0 := by
  rw [remainder,pay_zero h.scene h.max hr.toRange hp,hp,zero_mul,sub_self]

variable [GenericTheory] [RoundKit] {v : Ribbon}

theorem pair (pv : Padded v) : Meter s e cap (fun r => omega ((S.portion s G e cap r).jump 0) v) where
  normalize hr := congrArg (omega · v) (funext fun a => (h.jump a).normalize hr)
  degree {r q} hr hq := by
    obtain ⟨z,hz⟩ := exists_cover s.bandN
    have p (x) : Pad s.bandN ((S.portion s G e cap (bridge r q x)).jump 0) :=
      ((h.receipt (hr.valid_bridge hq h.hand x)).smooth (foil_cell h.book)).jump _
    simp_rw [omega,(p _).dot_eq pv.spin hz]
    exact Meter.degree_integral fun a => ((h.jump a.val).degree hr hq).mul_const _

theorem omega_error (hv : Eligible s 0 v) :
    Meter s e cap (fun r => S.omegaError s G e cap r v) :=
  (h.pair hv.pad.padded).sub (h.powers _)

theorem test_error (hv : Eligible s 0 v) :
    Meter s e cap (fun r => S.testError s G e cap r v) := by
  simp only [Seats.testError, Book.tested, Book.counter, Prod.fst_zero, ↓reduceIte, div_eq_mul_inv]
  refine ((h.pair hv.pad.padded).add (Meter.tab fun _ => ((h.pay _).add (h.pay _)).const_mul _)).sub
    (Meter.tab fun i => ?_)
  split
  next hi =>
    exact ((Meter.power hi).mul ((Meter.const _).add
      ((((Meter.power (h.bond hi)).mul_const _).mul_const _).const_smul _))).mono
      (le_trans (by decide) h.min)
  exact .const _

end Venue

/-! ## It suffices to have static bounds -/

abbrev coarse (s : Stage) (e : ℤˣ) := 2 * s.reward e - s.fy (s.v 210)
abbrev fine (s : Stage) (e : ℤˣ) := 2 * s.reward e - s.ny (s.v 230.48)
abbrev ask (s : Stage) (e : ℤˣ) := s.reward e - s.ny (s.v 230.469)

variable [Temper]

structure Tags (S : Seats) (s : Stage) (G : Rest) (e : ℤˣ) (cap : ℕ)
    (r : Row S.toBook) : Prop where
  jump : Price (ask s e) ((S.portion s G e cap r).jump 0)
  high (c) : c ∉ LowMark s → Price (coarse s e) ((S.portion s G e cap r).jump 0 c)
  flux (l) : Rot s S.toBook l → Price (coarse s e) (S.fluxError s G e cap r l)
  omega (v) : Eligible s 0 v → Price 0 v →
    Price (coarse s e) (S.omegaError s G e cap r v)
  pay (x) : S.side x.2 = e → Price (fine s e) (remainder S s G e cap r x)
  test (v) : Eligible s 0 v → Sized s G 0 v →
    Price (fine s e) (S.testError s G e cap r v)

structure Static (S : Seats) (s : Stage) (G : Rest) (e : ℤˣ) (cap : ℕ) : Prop
    extends Venue S s G cap where
  tags {r : Row S.toBook} : Fund s e r → Tags S s G e cap r

namespace Static
open scoped Stamp
variable (h : Static S s G e cap)
include h

theorem safe {p f} (m : Meter s e cap f)
    (bound : ∀ r, Tags S s G e cap r → Price p (f r)) :
    Safe s e cap p f :=
  ⟨m,h.scene.stage,h.book,fun hr => bound _ (h.tags hr)⟩

variable [ColdTheory]

theorem jump (c) :
    Safe s e cap (ask s e) (fun r => (S.portion s G e cap r).jump 0 c) :=
  h.safe (h.toVenue.jump c) (fun _ g => g.jump c)

theorem high (c) (hc : c ∉ LowMark s) :
    Safe s e cap (coarse s e) (fun r => (S.portion s G e cap r).jump 0 c) :=
  h.safe (h.toVenue.jump c) (fun _ g => g.high c hc)

theorem flux (l) (hl : Rot s S.toBook l) :
    Safe s e cap (coarse s e) (fun r => S.fluxError s G e cap r l) :=
  h.safe (h.toVenue.flux hl) (fun _ g => g.flux l hl)

theorem rest (ha : S.side a.2 = e) :
    Safe s e cap (fine s e) (fun r => remainder S s G e cap r a) :=
  h.safe (h.toVenue.rest ha) (fun _ g => g.pay _ ha)

variable [GenericTheory] [RoundKit]

theorem symplectic (v) (hv : Eligible s 0 v) (pv : Price 0 v) :
    Safe s e cap (coarse s e) (fun r => S.omegaError s G e cap r v) :=
  h.safe (h.omega_error hv) (fun _ g => g.omega v hv pv)

theorem tested (v) (hv : Eligible s 0 v) (tv : Sized s G 0 v) :
    Safe s e cap (fine s e) (fun r => S.testError s G e cap r v) :=
  h.safe (h.test_error hv) (fun _ g => g.test v hv tv)

theorem prices (hr : Range s e r) : S.Prices s G e cap r where
  jump c := (h.jump c).price hr
  high c hc := (h.high c hc).price hr
  flux l hl := (h.flux l hl).price hr
  omega v hv pv := (h.symplectic v hv pv).price hr
  pay a ha ne real := by
    rw [quotient ne]
    exact ((h.rest ha).price_div ha (fun _ => h.van) hr ne real).mono
      (by stamp_price s.weight_pos)
  test v hv tv := (h.tested v hv tv).price hr

theorem lip {q z} (hr : Range s e r) (hq : Range s e q) (m : Move s e r q z) :
    S.Lipschitz s G e cap r q z where
  jump c := (h.jump c).lip hr hq m
  high c hc := (h.high c hc).lip hr hq m
  flux l hl := (h.flux l hl).lip hr hq m
  omega v hv pv := (h.symplectic v hv pv).lip hr hq m
  pay a ha ne real ne' real' := by
    rw [quotient ne, quotient ne']
    exact ((h.rest ha).lip_div ha (fun _ => h.van) hr hq m ne real ne' real').mono
      (add_le_add_left (by stamp_price s.weight_pos) _)
  test v hv tv := (h.tested v hv tv).lip hr hq m

end Static

theorem priceList [ColdTheory] [GenericTheory] [RoundKit]
    (h : ∀ e k, 10 ≤ k → k ≤ s.shelves → Static S s G e k) : S.PriceList s G where
  prices lo hi := (h _ _ lo hi).prices
  lip lo hi := (h _ _ lo hi).lip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Office
