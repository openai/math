module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.TotalAdd

/-!
Availability: single-token criterion and menu algebra.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L L' : Type}

variable [Finite L] [Finite L']

/-- A stamp has been paid for in the local kit if we can pair it onto
any legal transaction without increasing total cost. Not robust. -/
structure Paid (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L)
    (A : Stamp c.s p N L) : Prop where
  good : K.Good
  legal : A.Legal K.osc
  le {T : Stamp c.s p N L} (ht : T.Legal K.osc) :
    total c P K (A.pair T) ≤ total c P K T

/-- Every item of a menu is robustly available. -/
structure ReadyTray (c : LocalScene p N) (P : Probe c.D.data L) (K : Kit c.s p N L)
    (x : Book N) (A : Tray c.s p L) : Prop where
  good : K.Good
  available : ∀ i, Available c P K (A.item x i)

variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {S : Set (Offer c.s p N L)} {a : Offer c.s p N L}
variable {T U : Stamp c.s p N L}
variable {A B : Tray c.s p L} {x : Book N}
variable {v w : Waves c.s p L} {b d : ℝ}

theorem Available.paid (h : Available c P K a) : Paid c P K a.token :=
  ⟨h.good, (a.token_legal _).mpr h.proper, h.token_le⟩

namespace ReadyTray

theorem legal (h : ReadyTray c P K x A) : A.Legal K.osc :=
  fun i => (h.available i).proper

theorem context (h : ReadyTray c P K x A) (g : L' → L)
    {H} (hH : Kit.Good H) (hs : (K.pull g).Sub H) :
    ReadyTray c (P.pull g) H x (A.pull g) :=
  ⟨hH, fun i => (h.available i).context g hH hs⟩

end ReadyTray

variable [Process] [Helpers]

/-- One-token absorption criterion. -/
theorem Available.of_token (hK : K.Good) (ha : Proper K.osc a.val)
    (h : ∀ {M : Type} [Finite M] (g : M → L)
      {H} (_ : Kit.Good H) (_ : (K.pull g).Sub H)
      {T : Stamp c.s p N M}, T.Legal H.osc →
        total c (P.pull g) H ((a.pull g).token.pair T) ≤ total c (P.pull g) H T) :
    Available c P K a where
  good := hK
  legal := Kit.legal_singleton.mpr ha
  bound g _ hg hs _ ht := by
    rw [EReal.coe_zero,Probe.shift_zero,total_add_absorbed hg
      (((Kit.legal_singleton.mpr ha).pull g).extend hs (hK.pull g) hg) _ ht]
    rintro _ ⟨_,rfl,rfl⟩ _
    exact h g hg hs

theorem Available.of_paid (hK : K.Good)
    (h : ∀ {M : Type} [Finite M] (g : M → L)
      {H} (_ : Kit.Good H) (_ : (K.pull g).Sub H),
        Paid c (P.pull g) H (a.pull g).token) :
    Available c P K a := by
  refine .of_token hK ?_ (fun g _ hg hs _ ht => (h g hg hs).le ht)
  have hh := (h id hK (by simp)).legal
  exact (a.token_legal _).mp hh

namespace Paid

theorem one (hK : K.Good) : Paid c P K .one :=
  ⟨hK,Stamp.legal_one,fun ht => (total_one_pair hK ht).le⟩

theorem pair (h : Paid c P K T) (h' : Paid c P K U) :
    Paid c P K (T.pair U) := by
  refine ⟨h.good,h.legal.pair h'.legal,fun hv => ?_⟩
  rw [total_assoc h.good h.legal h'.legal hv]
  exact (h.le (h'.legal.pair hv)).trans (h'.le hv)

theorem thin (h : Paid c P K T) (hu : U.Legal K.osc) (he : T.Thin U 0) :
    Paid c P K U :=
  ⟨h.good,hu,fun hv => (total_thin_zero h.good (h.legal.pair hv) (hu.pair hv)
    (he.pair_right _)).trans (h.le hv)⟩

theorem tray_pair (h : Paid c P K (A.stamp x)) (h' : Paid c P K (B.stamp x)) :
    Paid c P K ((A.pair B).stamp x) := by
  rw [Tray.pair_stamp]
  exact h.pair h'

theorem makes (h : Paid c P K (A.stamp x)) (hb : B.Legal K.osc)
    (he : ∀ j, A.Makes c.frame (B.score j) (B.val j)) :
    Paid c P K (B.stamp x) :=
  ⟨h.good,hb.stamp _,fun hv =>
    (total_makes h.good ((Tray.legal_stamp ..).mp h.legal) hb hv he).trans (h.le hv)⟩

theorem covers (h : Paid c P K (A.stamp x)) (hb : B.Legal K.osc) (he : A.Covers B) :
    Paid c P K (B.stamp x) :=
  h.makes hb he.makes

end Paid

omit [Process] [Helpers] in
/-- An available offer gives a paid optional menu. -/
theorem Available.option (h : Available c P K ⟨x,b,v⟩) :
    Paid c P K ((Tray.option b v).stamp x) := by
  have hh := h.paid
  rw [Offer.token_tray] at hh
  exact hh

theorem ReadyTray.paid (h : ReadyTray c P K x A) :
    Paid c P K (A.stamp x) := by
  obtain ⟨T,ht,he⟩ := Tray.finite_cover (A := A)
    (ok := fun T => Paid c P K (T.stamp x))
    (by rw [Tray.one_stamp]; exact Paid.one h.good)
    (fun h₁ h₂ => Paid.tray_pair h₁ h₂) (fun i => (h.available i).option)
  exact ht.covers h.legal he

theorem total_tray_le (hK : K.Good) (ht : T.Legal K.osc)
    (h : ∀ i, Available c P K (A.item x i)) :
    total c P K ((A.stamp x).pair T) ≤ total c P K T :=
  (ReadyTray.paid ⟨hK,h⟩).le ht

omit [Process] [Helpers] [Finite L] [Finite L'] in
theorem Proper.context (hv : Proper K.osc v) (hK : K.Good)
    (g : L' → L) {H} (hH : Kit.Good H) (hs : (K.pull g).Sub H) :
    Proper H.osc (v ∘ g) :=
  (hv.pull g).extend hs.osc (hK.pull _).toValid hH.toValid

namespace Available

/-- In every context, produce some paid menu making a trivial unit
as well as the target item. -/
theorem of_made (hK : K.Good) (hv : Proper K.osc v)
    (h : ∀ {M : Type} [Finite M] (g : M → L)
      {H} (_ : Kit.Good H) (_ : (K.pull g).Sub H),
      ∃ A : Tray c.s p M, Paid c (P.pull g) H (A.stamp x) ∧
        A.Makes c.frame 0 1 ∧ A.Makes c.frame b (v ∘ g)) :
    Available c P K ⟨x,b,v⟩ := by
  refine .of_paid hK fun g H hg hs => ?_
  obtain ⟨A,ha,h0,hv'⟩ := h g hg hs
  rw [Offer.token_tray]
  refine ha.makes (Tray.legal_option.mpr (hv.context hK g hg hs)) ?_
  intro i
  cases i
  · exact h0
  · exact hv'

/-- Trivial item: linear consequence of 1. -/
theorem basic (hK : K.Good) (hv : Proper K.osc v) (h : Tray.one.Makes c.frame b v) :
    Available c P K ⟨x,b,v⟩ := by
  refine .of_made hK hv fun g _ hg _ =>
    ⟨Tray.one, ?_, Tray.makes_item (), h.pull g⟩
  rw [Tray.one_stamp]
  exact Paid.one hg

theorem zero (hK : K.Good) : Available c P K ⟨x,b,0⟩ :=
  .basic hK proper_zero Tray.makes_zero

theorem one (hK : K.Good) : Available c P K ⟨x,0,1⟩ :=
  .basic hK proper_one (Tray.makes_item (A := Tray.one) ())

theorem map (h : Available c P K ⟨x,b,v⟩)
    (hw : Proper K.osc w) (he : (Tray.option b v).Makes c.frame d w) :
    Available c P K ⟨x,d,w⟩ :=
  .of_made h.good hw fun g _ hg hs =>
    ⟨Tray.option b (v ∘ g), (h.context g hg hs).option,
      Tray.makes_item (A := Tray.option ..) false, he.pull g⟩

theorem weaker (h : Available c P K ⟨x,b,v⟩)
    (hw : Proper K.osc w) (hd : d ≤ b) (he : ∀ l, v l =ᶠ[c.s.U] w l) :
    Available c P K ⟨x,d,w⟩ :=
  h.map hw (((Tray.makes_item (A := Tray.option b v) true).mono hd).congr he)

theorem lower (h : Available c P K ⟨x,b,v⟩) (hd : d ≤ b) :
    Available c P K ⟨x,d,v⟩ :=
  h.weaker h.proper hd (fun _ => .rfl)

theorem mul (h : Available c P K ⟨x,b,v⟩)
    (h' : Available c P K ⟨x,d,w⟩) :
    Available c P K ⟨x,b+d,v*w⟩ := by
  refine .of_made h.good (h.proper.mul h'.proper) fun g _ hg hs =>
    ⟨_, ((h.context g hg hs).option).tray_pair ((h'.context g hg hs).option),
     (Tray.pointed_option.pair Tray.pointed_option).covers_one.makes (), ?_⟩
  exact Tray.makes_item (A := (Tray.option ..).pair (Tray.option ..)) (true,true)

theorem pow (h : Available c P K ⟨x,b,v⟩) (n : ℕ) :
    Available c P K ⟨x,n*b,v^n⟩ := by
  induction n with
  | zero => simpa using one (P := P) (x := x) h.good
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h

theorem ready (h : Available c P K ⟨x,b,v⟩) :
    ReadyTray c P K x (Tray.option b v) :=
  ⟨h.good, by rintro (_|_); exact one h.good; exact h⟩

end Available

namespace ReadyTray

theorem one (hK : K.Good) : ReadyTray c P K x Tray.one :=
  ⟨hK,fun _ => .one hK⟩

theorem pair (h : ReadyTray c P K x A) (h' : ReadyTray c P K x B) :
    ReadyTray c P K x (A.pair B) :=
  ⟨h.good,fun i => (h.available i.1).mul (h'.available i.2)⟩

/-- Linear consequence of a ready menu which makes the trivial option. -/
theorem makes (h : ReadyTray c P K x A) (h1 : A.Makes c.frame 0 1)
    (hv : Proper K.osc v) (hv' : A.Makes c.frame b v) :
    Available c P K ⟨x,b,v⟩ :=
  .of_made h.good hv fun g _ hg hs => ⟨_, (h.context g hg hs).paid, h1.pull g, hv'.pull g⟩

theorem pointed (h : ReadyTray c P K x A) (ha : A.Pointed)
    (hv : Proper K.osc v) (hv' : A.Makes c.frame b v) :
    Available c P K ⟨x,b,v⟩ :=
  h.makes (ha.covers_one.makes ()) hv hv'

end ReadyTray

namespace Available

theorem combine (h : Available c P K ⟨x,b,v⟩) (h' : Available c P K ⟨x,d,w⟩)
    {z : Waves c.s p L} {e} (hz : Proper K.osc z)
    (hm : ((Tray.option b v).pair (Tray.option d w)).Makes c.frame e z) :
    Available c P K ⟨x,e,z⟩ :=
  (h.ready.pair h'.ready).pointed (Tray.pointed_option.pair Tray.pointed_option) hz hm

theorem add (h : Available c P K ⟨x,b,v⟩) (h' : Available c P K ⟨x,b,w⟩)
    (hz : Proper K.osc (v + w)) :
    Available c P K ⟨x,b,v+w⟩ :=
  h.combine h' hz (Tray.Makes.add
    (Tray.pointed_option.covers_left.makes (B := Tray.option b v) true)
    (Tray.pointed_option.covers_right.makes (B := Tray.option b w) true))

theorem sub (h : Available c P K ⟨x,b,v⟩) (h' : Available c P K ⟨x,b,w⟩)
    (hz : Proper K.osc (v - w)) :
    Available c P K ⟨x,b,v-w⟩ :=
  h.combine h' hz (Tray.Makes.sub
    (Tray.pointed_option.covers_left.makes (B := Tray.option b v) true)
    (Tray.pointed_option.covers_right.makes (B := Tray.option b w) true))

theorem powers (h : Available c P K a) (n : ℕ) :
    ReadyTray c P K a.site (Tray.powers a.score a.val n) :=
  ⟨h.good, fun i => h.pow i.val⟩

theorem powers_le (h : Available c P K a) (n : ℕ) (ht : T.Legal K.osc) :
    total c P K ((a.powers n).pair T) ≤ total c P K T := by
  rw [Offer.powers_tray]
  exact (h.powers n).paid.le ht

end Available

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
