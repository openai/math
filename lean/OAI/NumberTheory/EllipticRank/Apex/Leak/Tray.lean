module
public import OAI.NumberTheory.EllipticRank.Apex.Leak.Exchange

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX.Env LEX.Env.Trace
open ANG hiding tap
open Gate Drum

variable {ι : Type} [Fintype ι] {E : Studio ι} {A : Problem ι}
variable {τ : E.lex.Trace} {G : Exact E.Ω}

namespace Ping
variable {f g : A.Wire → E.Ω → Dig} {d ρ a : ℝ}

variable {α β : Type}
variable {p p₁ p₂ : A.Wire → ℝ} {q q₁ q₂ : A.Z → ℝ}
variable {V : A.Z → E.Ω → α}
variable {x y : ℝ}

def cost (E : Studio ι) (p : A.Wire → ℝ) :=
  ∑ᶠ i, p i * fee E i

/-- Buy all of: foot at zero, taps at `p` on input bits, `q` on per-output signals.
`x` tracks budget in excess of capacity toll to read these input bits. -/
def Tray (τ : E.lex.Trace) (G : Exact E.Ω) (f : A.Wire → E.Ω → Dig)
    (V : A.Z → E.Ω → α) (p : A.Wire → ℝ) (q : A.Z → ℝ) (x : ℝ) :=
  τ.Bid none (G.stamp 0 + (∑ᶠ i, tap (f i) (p i)) + ∑ᶠ z, tap (V z) (q z)) (x + cost E p)

private lemma pass {B C : Exact E.Ω} (h : τ.Bid none B x)
    (e : ∀ S : Realm E, S.Has B → S.Has C) :
    τ.Bid none C x :=
  (h.free (may e) le_rfl).down Test.snd_le

namespace Tray

/-- Baseline by paying for input taps. -/
lemma serve (hf : Typed f) (live : τ.Live G (wire f)) (good : τ.Good G)
    (pos : ∀ i, 0 ≤ p i) (out : ∀ S : Realm E,
      (∀ i, S.Held (f i) (p i)) → ∀ z, S.Held (V z) (q z)) :
    Tray τ G f V p q 0 := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,cost,finsum_eq_sum_of_fintype]
  have fill := (good.stamp 0).bid
  rw [good.zero] at fill
  have charge i : τ.May (tap (f i) (p i)) (G.stamp 0) (p i * fee E i) := by
    simpa using ((hf.cheap i).climb τ (pos i)).trans ((live.map (· i)).at_depth 0)
  apply pass (fill.use (May.sum fun i _ => charge i) le_rfl)
  simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun S h => ⟨h,out S h.2⟩

/-- Initialize by reading a live signal (input depths zero). -/
lemma toast (live : τ.Live G (wire f)) (good : τ.Good G)
    {F : E.Ω → β} (meal : τ.Live G F)
    (out : ∀ S : Realm E, S.Held F 1 → ∀ z, S.Held (V z) (q z)) :
    Tray τ G f V (fun _ => 0) q (τ.H G F) := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,cost,finsum_eq_sum_of_fintype,zero_mul,Finset.sum_const_zero,add_zero]
  apply pass ((good.H_bid meal).free (live.at_depth 0) Test.fst_le)
  simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun S h => ⟨⟨h.1.1,fun i => h.2.map (· i)⟩,out S h.1.2⟩

lemma replace {W : A.Z → E.Ω → β} (h : Tray τ G f V p q x)
    (out : ∀ S : Realm E, (∀ i, S.Held (f i) (p i)) →
      ∀ z, S.Held (V z) (q z) → S.Held (W z) (q z)) :
    Tray τ G f W p q x := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,finsum_eq_sum_of_fintype] at *
  apply pass h
  simp only [tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun S s => ⟨s.1,fun z => out S s.1.2 z (s.2 z)⟩

/-- Stitch offsets into taps. -/
lemma carry (h : Tray τ G f V p₁ q₁ x) (k : Tray τ G f V p₂ q₂ 0)
    (e : ∀ i, p i = p₁ i + p₂ i) (l : ∀ z, q z ≤ q₁ z + q₂ z) :
    Tray τ G f V p q x := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  simp only [Tray,finsum_eq_sum_of_fintype] at *
  rw [show cost E p = cost E p₁ + (0 + cost E p₂) by
    simp [cost,finsum_eq_sum_of_fintype,e,add_mul,Finset.sum_add_distrib], ← add_assoc]
  refine h.stitch k (.add (.add (.retain_plain (by skim) (by rw [Test.stamp_stamp]; skim))
    (.sum fun i _ => .tap _ _ ?_ ?_ (e i).le)) (.sum fun z _ => .tap _ _ ?_ ?_ (l z)))
  · exact (Test.le_total (fun i => tap (f i) (p₁ i)) i).trans (by skim)
  · exact (Test.le_total (fun i => tap (f i) (p₂ i)) i).trans (by skim)
  · exact (Test.le_total (fun z => tap (V z) (q₁ z)) z).trans (by skim)
  · exact (Test.le_total (fun z => tap (V z) (q₂ z)) z).trans (by skim)

lemma settle (h : Tray τ G f (sum f) (fun _ => d) (fun _ => d+ρ) x) :
    τ.Bid none (strike G f d ρ) (x + d * cap E A) := by
  let := Fintype.ofFinite A.Wire
  let := Fintype.ofFinite A.Z
  unfold Tray at h
  simp only [finsum_eq_sum_of_fintype] at h
  rw [show d * cap E A = cost E (A := A) (fun _ => d) by rw [cap,cost,mul_finsum]; rfl]
  apply pass h
  simp only [strike,tap,Realm.has_add,Realm.has_sum,Realm.has_tap,
    Finset.mem_univ,true_implies]
  exact fun _ s => ⟨⟨s.1.1,.pi s.1.2⟩,.pi s.2⟩

end Tray
end Ping
end OAI.NumberTheory.EllipticRank.Apex
