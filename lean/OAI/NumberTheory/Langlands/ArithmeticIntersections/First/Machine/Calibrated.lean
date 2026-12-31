module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Shunt
public import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Internal interface after recovering slots from the roller

Before amplification, pricing and lower rank bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame Mixed Filter
open scoped Ac

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {R : Roller M.toEngine} {E : Set Nat.Primes}
  {F : GField} {m : o.Axes} {U W : o.Width} {n : ℕ} {p : Nat.Primes}
  {f g : Profile F.G}


namespace Machine

variable (M R)

/-- The slot assignment interpolates the roller. -/
structure Calibrated : Prop where
  works : R.Works M.shift Set.univ
  narrow (c : Case o) : c.Narrow → R.Shot Set.univ M.C c
  sep : Separates o
  route {F : GField} {m : o.Axes} {f : Profile F.G} : f.Step →
    R.Route f (fun W => M.slot F m W f)

/-- Slot assignment type without the machine fields. -/
abbrev SlotsOf (G : Engine o T) :=
  ∀ F m W, Profile F.G → G.Slab F m W

/-- Update the slot assignment. -/
@[instance_reducible] def load (f : SlotsOf M.toEngine) : Machine o T :=
  {M with slot := f}

lemma exists_calibrated (L : R.Works M.shift Set.univ)
    (narrow : ∀ c : Case o, c.Narrow → R.Shot Set.univ M.C c)
    (hs : Separates o) :
    ∃ s, (M.load s).Calibrated R := by
  have H (F : GField) (m : o.Axes) (f : Profile F.G) :
      ∃ x : ∀ W, M.Slab F m W, f.Step → R.Route f x := by
    by_cases h : f.Step
    · obtain ⟨x,hx⟩ := Roller.exists_route (m := m) L narrow hs h
      exact ⟨x,fun _ => hx⟩
    exact ⟨fun _ => ⊥, fun e => (h e).elim⟩
  choose x hx using H
  exact ⟨fun F m W f => x F m f W,L,narrow,hs,hx _ _ _⟩

/-- Rank theorem. -/
def MDS : Prop :=
  ∀ ⦃F : GField⦄ ⦃m : o.Axes⦄ ⦃W : o.Width⦄ ⦃f : Profile F.G⦄, f.Step →
    rk (M.slot F m W f) = m.r F * min W.w f.mass

/-- Amplification. -/
def Amp : Prop :=
  ∀ ⦃F K : GField⦄ (h : F ≤ K), Nonempty (M.Album h)

variable {M R}

namespace Calibrated

variable (cal : M.Calibrated R)
include cal

lemma mono (hf : f.Step) (hg : g.Step) (hle : f ≤ g) :
    M.slot F m W f ≤ M.slot F m W g :=
  (cal.route hf).mono cal.works hf (cal.route hg) hg hle

lemma sup (hf : f.Step) (hg : g.Step) :
    M.slot F m W (f ⊔ g) = M.slot F m W f ⊔ M.slot F m W g :=
  congrFun ((cal.route (hf.sup hg)).unique cal.works (hf.sup hg)
    ((cal.route hf).sup cal.works hf (cal.route hg) hg cal.sep)) W

lemma finite (hf : f.Step) : M.h (M.slot F m W f) < ⊤ :=
  (cal.route hf).finite W

lemma rank_le (hf : f.Step) : rk (M.slot F m W f) ≤ m.r F * f.mass :=
  (cal.route hf).rank_le W

lemma rank (hf : f.Step) (ha : Active p f W.w) :
    rk (M.slot F m W f) = m.r F * f.mass :=
  (cal.route hf).active_rank cal.works hf ha

lemma rad_slot {i} (hop : Hop U.w W.w i) (hf : f.Step) :
    (M.gen.map (rad F m U W i)).push (M.slot F m U f) = M.slot F m W f :=
  (cal.route hf).radial cal.works hf hop.nn (by rw [← hop.sub_degree, sub_add_cancel])

lemma cost (b : Bin F) (hr : rk (M.slot F m W b.profile) = m.r F * b.profile.mass) :
    M.h (M.slot F m W b.profile) ≤ ↑(b.bill M.C m W.w) := by
  obtain ⟨V,hv⟩ := (far_ge (o := o) (max W.w (b.active two + 1))).exists
  obtain ⟨hw,hv⟩ := max_le_iff.mp hv
  have hb := (lt_add_one _).trans_le hv
  have ha := b.active_of hb.le
  have hs := (cal.route (m := m) b.step).shadow two V
  refine shunt cal.works trivial b hb.le hs ?_
    ⟨hop_p _ hw,cal.rad_slot (hop_p _ hw) b.step,(cal.rank b.step ha).trans hr.symm⟩
  obtain ⟨x,hx,h⟩ := (cal.narrow ⟨F,b,m,V⟩ ((Case.narrow_iff _).mpr hb)).unpack
  exact (hs.unique cal.works trivial b.step ha (h two trivial)).symm ▸ hx

lemma slots (md : M.MDS) (amp : M.Amp) : M.Slots where
  slot_rank hf := md hf
  slot_sup := cal.sup
  slot_fin := cal.finite
  slot_cost b hb := cal.cost b (by rw [md b.step,min_eq_right hb])
  rad_slot := cal.rad_slot
  row_slot hb hf := (cal.route hf).row_le cal.works hf (cal.route hf) hb
  amp h := amp h

section
variable (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)

lemma law : R.Law M.shift h v :=
  cal.works trivial h v

lemma covered (hf : f.Step) {a b} (hab : a ≤ b) :
    R.image h v m W f a b ≤ M.sp n v.1 (M.slot F m W f) a b :=
  (cal.route hf).covered W trivial h v hab

lemma sp_eq (hf : f.Step) (fit : R.Fits h v m W f) {a b} (hab : a ≤ b) :
    M.sp n v.1 (M.slot F m W f) a b = R.image h v m W f a b :=
  ((cal.route hf).shadow p W).full h v fit hab

lemma sp_active (hf : f.Step) (ha : Active p f W.w) {a b} (hab : a ≤ b) :
    M.sp n v.1 (M.slot F m W f) a b = R.image h v m W f a b :=
  cal.sp_eq h v hf ((cal.law h v).active hf ha) hab

/-- Local comparison with any slot, if the source is active. -/
lemma send (hf : f.Step) (hg : g.Step) (ha : Active p f W.w) {a b} (hab : a ≤ b)
    (hs : Sees o (through T h v) f g (b-a)) :
    M.sp n v.1 (M.slot F m W f) a b ≤ M.sp n v.1 (M.slot F m W g) a b := by
  rw [cal.sp_active h v hf ha hab]
  exact ((cal.law h v).cross hf hg hab hs).trans (cal.covered h v hg hab)

lemma tests (Q : ℝ → Profile F.G → Prop)
    (down : ∀ ⦃w f g⦄, f ≤ g → Q w g → Q w f)
    (fit : ∀ ⦃m W f⦄, f.Step → Q W.w f → R.Fits h v m W f) :
    M.Tests h v Q where
  printValid := (cal.law h v).printValid
  cross hf hg q _ hab hs := by
    rw [cal.sp_eq h v hf (fit hf q) hab]
    exact ((cal.law h v).cross hf hg hab hs).trans (cal.covered h v hg hab)
  meet hf hg q hab := by
    rw [cal.sp_eq h v hf (fit hf (down le_sup_left q)) hab,
      cal.sp_eq h v hg (fit hg (down le_sup_right q)) hab]
    exact (cal.law h v).meet hf hg hab (fit (hf.sup hg) q)

lemma activated :
    M.Tests h v (fun w f => Active p f w) :=
  cal.tests h v _ (fun _ _ _ h a => a.mono h le_rfl)
    (fun _ _ _ hf ha => (cal.law h v).active hf ha)

include h

lemma increment (B : Cover p f) {t a b} (hf : f.Step) (ht : B.charge ≤ t) (hw : t ≤ W.w)
    (hab : a ≤ b) (hd : b-a ≤ (t-B.charge) * Real.exp B.x) :
    M.sp n v.1 (M.slot F m W f) a b ≤
      M.sp n v.1 (M.index F m W (Finsupp.single p t)) a b := by
  rw [cal.sp_active h v hf ⟨B,ht.trans hw⟩ hab]
  exact (cal.law h v).increment B hf ht hw hab hd

lemma loss_ge (hf : f.Step) (ha : Active p f W.w)
    {i : Ix} (hi : 0 ≤ i) (hw : i.degree ≤ W.w) :
    ∀ᶠ H in atTop, m.r F * f.moment * i p ≤ M.loss m W n v.1 f i H :=
  shadow_charge cal.works trivial hf ha ((cal.route hf).shadow p W) h v hi hw

end

lemma medium (md : M.MDS) (amp : M.Amp) : M.Medium where
  toSlots := cal.slots md amp
  activated := cal.activated
  increment h v _ B := cal.increment h v B
  loss_ge h v _ _ hf ha hi hw := cal.loss_ge h v hf ha hi hw

end Calibrated
end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
