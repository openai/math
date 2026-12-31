module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Route
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Debit

/-!
# Shunting from wide to narrow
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

def Bin.bill (b : Bin F) (C : GField → ℝ) (m : o.Axes) (w : ℝ) :=
  m.ρ * b.ω * b.fee (C F) w

lemma Bin.active_of (b : Bin F) {w : ℝ} (hb : b.active p ≤ w) : Active p b.profile w :=
  ⟨b.cover p,(b.cover_charge p).le.trans hb⟩

namespace Machine

variable (L : R.Works M.shift E)
include L

lemma shadow_charge (hp : p ∈ E) (hf : f.Step) (ha : Active p f U.w)
    {x : M.Slab F m U} (hx : R.Shadow p f x)
    (h : F ≤ T.K n) (v : AbovePrime (T.K n) p)
    {i : Ix} (hi : 0 ≤ i) (hu : i.degree ≤ U.w) :
    ∀ᶠ H in atTop, m.r F * f.moment * i p ≤ M.debit x i v.1 0 H := by
  have K := L hp h v
  filter_upwards [K.loss_ge (m := m) hf (K.active hf ha) hi hu, eventually_ge_atTop 0]
    with H hge hH
  rw [debit,hx.sp h v L hp hf ha hH]
  exact hge

lemma shunt (hp : p ∈ E) (b : Bin F) (ha : b.active p ≤ U.w)
    {x : M.Slab F m U} (hx : R.Shadow p b.profile x)
    (hb : M.h x ≤ ↑(b.bill M.C m U.w))
    {y : M.Slab F m W}
    (j : M.Journal x (Finsupp.single p (U.w-W.w)) y) :
    M.h y ≤ ↑(b.bill M.C m W.w) := by
  obtain ⟨n,hn⟩ := T.cofinal F
  have k : M.h y + ↑(m.r F * b.profile.moment * (U.w-W.w)) ≤ M.h x := by
    refine j.claim (n := n) p (fun v => ?_)
    obtain ⟨H,h⟩ := (shadow_charge L hp b.step (b.active_of ha) hx hn v j.hop.nn
      j.hop.degree_le).exists
    rw [Finsupp.single_eq_same] at h
    exact ⟨H,h⟩
  have he : b.bill M.C m U.w = b.bill M.C m W.w + (m.r F * b.profile.moment * (U.w-W.w)) := by
    rw [Bin.bill,Bin.bill,← b.moment,Bin.fee,Bin.fee]
    change _ = _ + (m.ρ * (F.d:ℝ) * _ * _)
    ring
  rw [he,EReal.coe_add] at hb
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (k.trans hb)

end Machine

abbrev three : Nat.Primes := ⟨3,Nat.prime_three⟩

lemma hop_p (p : Nat.Primes) (hw : W.w ≤ U.w) :
    Hop U.w W.w (Finsupp.single p (U.w-W.w)) :=
  ⟨Finsupp.single_nonneg.mpr (by linarith), W.nonneg, by rw [Finsupp.degree_single]; ring⟩

lemma Case.narrow_iff (c : Case o) : c.Narrow ↔ c.b.active two < c.W.w := by
  simp [Case.Narrow,Bin.active]

namespace Roller

lemma Shot.unpack {b : Bin F} (H : R.Shot E M.C ⟨F,b,m,U⟩) :
    ∃ x : M.Slab F m U, M.h x ≤ ↑(b.bill M.C m U.w) ∧
      ∀ p ∈ E, R.Shadow p b.profile x := by
  obtain ⟨x,hx,hb,h⟩ := H
  refine ⟨x,hb, fun p hp => ⟨hb.trans_lt (EReal.coe_lt_top _),hx.le,?_⟩⟩
  exact fun _ v _ _ hab => h hp _ v hab

variable (L : R.Works M.shift E)
include L

lemma shunt_narrow (hE : E.Finite) (h2 : two ∈ E) (h3 : three ∈ E)
    (wide : ∀ c : Case o, c.Wide E → R.Shot E M.C c)
    (c : Case o) (hc : c.Narrow) :
    R.Shot E M.C c := by
  rw [c.narrow_iff] at hc
  rcases c with ⟨F,b,m,W⟩
  obtain ⟨U,hw,hu⟩ := exists_wide ⟨F,b,m,W⟩ hE W.w
  obtain ⟨x,hb,hx⟩ := (wide ⟨F,b,m,U⟩ hu).unpack
  have hy (p) (hp : p ∈ E) := (hx _ hp).zoom L hp b.step hw.le
  have ha := b.active_of hc.le
  have ry := (hy _ h2).rank L h2 b.step ha
  refine ⟨M.zoom x W,ry,?_,fun p hp _ h v _ _ hab => (hy p hp).covered h v hab⟩
  refine Machine.shunt L h3 b (hu three h3).1.le (hx _ h3) hb ⟨hop_p _ hw.le,?_,?_⟩
  · refine Shadow.unique ?_ L h2 b.step ha (hy _ h2)
    refine (hx _ h2).rad L h2 b.step (hop_p _ hw.le).nn ?_ ?_
    · exact Finsupp.single_eq_of_ne (by decide)
    rw [Finsupp.degree_single]; linarith
  rw [ry]
  exact (hx _ h2).rank L h2 b.step (ha.mono le_rfl hw.le)

end Roller
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
