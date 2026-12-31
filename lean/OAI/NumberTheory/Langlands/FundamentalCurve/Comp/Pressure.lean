module

public import OAI.NumberTheory.Langlands.Shutter.Complete
public import OAI.NumberTheory.Langlands.Shutter.Strip
import Mathlib.Tactic.Linarith

/-!
# Pressure from scaled lattices along complementary flags

Here we work abstractly with the limiting lengths of intersections
with synthetic prefix lattices. The hypotheses are elementary increment
bounds, with two-sided bounds from the flags themselves at fixed cuts.

Main consequences: pressure gain on a fixed cut ≤ 0, equality iff the cut
splits along a left-continuous complementary family. Also, localization
upper bound on a varying cut.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] {X : C}

variable [Measured C] [LengthComplete C]

open Filter _root_.Topology
open scoped RankMetric

abbrev atHigh : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

lemma atHigh_top : atHigh ≤ atTop := Ultrafilter.of_le _

lemma limitHigh {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ᶠ n in atHigh, a ≤ f n ∧ f n ≤ b) :
    Tendsto f atHigh (𝓝 (limUnder atHigh f)) := by
  obtain ⟨x, -, hx⟩ := isCompact_Icc (a:=a) (b:=b) |>.ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

def steady {α : Type*} (x : α) : ℕ → α := fun _ => x

def bulk (U : ℕ → Sb X) : ℝ := limUnder atHigh fun n => rk (U n)

lemma bulk_lim (U : ℕ → Sb X) : Tendsto (fun n => rk (U n)) atHigh (𝓝 (bulk U)) :=
  limitHigh (b:=rk (⊤ : Sb X)) (.of_forall fun _ => ⟨rk_nonneg _,rk_mono le_top⟩)

@[simp] lemma bulk_steady (u : Sb X) : bulk (steady u) = rk u :=
  tendsto_nhds_unique (bulk_lim _) tendsto_const_nhds

lemma bulk_mono : Monotone (bulk (X:=X)) :=
  fun _ _ h => le_of_tendsto_of_tendsto' (bulk_lim _) (bulk_lim _) (fun n => rk_mono (h n))

lemma bulk_split (U V : ℕ → Sb X) :
    bulk (U ⊔ V) + bulk (U ⊓ V) = bulk U + bulk V :=
  tendsto_nhds_unique_of_eventuallyEq ((bulk_lim _).add (bulk_lim _))
    ((bulk_lim _).add (bulk_lim _)) (.of_forall fun _ => rk_sup_add_rk_inf ..)

variable {T : ℝ}

/-- One pressure for a decreasing flag on [0,T]. Function `f U t` of a
varying cut and a prefix duration. -/
structure Pressure (T : ℝ) (E : ℝ → Sb X) where
  f : (ℕ → Sb X) → ℝ → ℝ
  zero (U) : f U 0 = 0
  lipschitz {U V} : U ≤ V → ∀ {t}, 0 ≤ t → t ≤ T →
    f V t - f U t ≤ t * (bulk V - bulk U)
  increment {U V} : U ≤ V → ∀ {x y}, 0 ≤ x → x ≤ y → y ≤ T →
    f U y - f U x ≤ f V y - f V x
  fixed {x y} : 0 ≤ x → x ≤ y → y ≤ T → ∀ u,
    f (steady u) y - f (steady u) x ∈
      Set.Icc ((y-x) * rk (E y ⊓ u)) ((y-x) * rk (E x ⊓ u))


namespace Pressure

lemma localized {E : ℝ → Sb X} (p : Pressure T E)
    {U V : ℕ → Sb X} (h : U ≤ V) {v : Sb X} (h' : V ≤ steady v)
    {t} (ht : 0 ≤ t) (ht' : t ≤ T) (hs : E t ⊓ v = ⊥) :
    p.f V T - p.f U T ≤ t * (bulk V - bulk U) := by
  have lo := (p.fixed ht ht' le_rfl ⊥).1
  have hi := (p.fixed ht ht' le_rfl v).2
  simp [hs] at lo hi
  linarith only [lo,hi,p.increment (U:=steady ⊥) (V:=U) (fun _ => bot_le) ht ht' le_rfl,
    p.increment h' ht ht' le_rfl,p.lipschitz h ht ht']

private lemma secant (D B : ℝ → ℝ) (hm : Monotone B)
    (hg : ∀ {x y}, 0 ≤ x → x ≤ y → y ≤ T →
      D y - D x ≤ (y-x) * (B y - B x))
    {x y} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ T) : D y ≤ D x := by
  have aux {ε : ℝ} (he : 0 < ε) : D y - D x ≤ ε * (B y - B x) := by
    refine Strip.bisect ⟨x,y,b⟩ he (fun s _ => D s.hi - D s.lo ≤ ε * (B s.hi - B s.lo)) ?_ ?_
    · intro s h w
      exact (hg (a.trans h.1) s.ok (h.2.trans c)).trans
        (mul_le_mul_of_nonneg_right w.le (sub_nonneg.mpr (hm s.ok)))
    · intro s _ p q
      simp only [Strip.left_lo,Strip.left_hi,Strip.right_lo,Strip.right_hi] at p q
      linarith only [p,q]
  have z : D y - D x ≤ 0 * (B y - B x) :=
    ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
      tendsto_id).mul_const _) ((eventually_mem_nhdsWithin).mono fun _ e => aux e)
  simpa using z

end Pressure

/-- Pair along complementary monotone thresholds: duration t sees weight
below T−t resp. above t. -/
structure Taper (T : ℝ) (E : ℝ → Shutter X) where
  nonneg : 0 ≤ T
  mono : Monotone E
  p : Pressure T (fun x => (E (T-x)).lit)
  q : Pressure T (fun x => (E x).dim)

namespace Taper

variable {E : ℝ → Shutter X} (w : Taper T E) (u : Sb X)

/-- Net pressure gain. -/
def gain (U) := w.p.f U T + w.q.f U T - T * bulk U

private def flux (t : ℝ) := w.q.f (steady u) t - w.p.f (steady u) (T - t) - t * rk u

private lemma flux_eq : w.flux u T - w.flux u 0 = w.gain (steady u) := by
  simp [flux,gain,Pressure.zero]
  ring

omit [LengthComplete C] in
private lemma growth {x y} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ T) :
    w.flux u y - w.flux u x ∈
      Set.Icc
       ((y-x) * (rk ((E x).lit ⊓ u) + rk ((E y).dim ⊓ u) - rk u))
       ((y-x) * (rk ((E y).lit ⊓ u) + rk ((E x).dim ⊓ u) - rk u)) := by
  obtain ⟨lo,hi⟩ := w.q.fixed a b c u
  obtain ⟨lo',hi'⟩ := w.p.fixed (sub_nonneg.mpr c) (sub_le_sub_left b T) (sub_le_self _ a) u
  rw [sub_sub_cancel] at lo' hi'
  unfold flux
  constructor
  · linarith only [lo,lo']
  · linarith only [hi,hi']

private lemma halves (s : Shutter X) :
    rk (s.lit ⊓ u) + rk (s.dim ⊓ u) = rk (s.lit ⊓ u ⊔ s.dim ⊓ u) := by
  rw [← rk_sup_add_rk_inf, inf_inf_inf_comm,lit_inf_dim]
  simp

private lemma down {x y} (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ T) :
    w.flux u y ≤ w.flux u x := by
  refine Pressure.secant _ (fun t => rk ((E t).lit ⊓ u))
    (fun _ _ h => rk_mono (inf_le_inf_right _ (w.mono h).1)) ?_ a b c
  intro i j a b c
  refine (w.growth u a b c).2.trans
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr b))
  have h := (halves u (E i)).le.trans
    (rk_mono (sup_le inf_le_right inf_le_right))
  linarith only [h]

lemma fixed_nonpos : w.gain (steady u) ≤ 0 := by
  rw [← flux_eq]
  exact sub_nonpos.mpr (w.down _ le_rfl w.nonneg le_rfl)

lemma fixed_zero (h : ∀ t, (E t).Keeps u) : w.gain (steady u) = 0 := by
  refine (w.fixed_nonpos u).antisymm ?_
  rw [← flux_eq,sub_nonneg,← neg_le_neg_iff]
  refine Pressure.secant (fun t => -w.flux u t) (fun t => rk ((E t).lit ⊓ u))
    (fun _ _ k => rk_mono (inf_le_inf_right _ (w.mono k).1)) ?_ le_rfl w.nonneg le_rfl
  intro i j a b c
  have eq := halves u (E j)
  rw [(h j).split] at eq
  have g := (w.growth u a b c).1
  linarith only [congrArg ((j-i) * ·) eq,g]

lemma keeps_of_gain (hg : 0 ≤ w.gain (steady u)) {y}
    (a : 0 < y) (c : y ≤ T)
    (hl : (E y).lit = ⨆ z : {z // z < y}, (E z).lit) :
    (E y).Keeps u := by
  have near {x} (b : 0 ≤ x) (l : x < y) :
      rk u ≤ rk ((E y).lit ⊓ u) + rk ((E x).dim ⊓ u) := by
    have d := w.down u le_rfl b (l.le.trans c)
    have e := w.down u a.le c le_rfl
    have p : 0 ≤ w.flux u y - w.flux u x := by
      linarith only [w.flux_eq u,d,e,hg]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (p.trans (w.growth u b l.le c).2) (sub_pos.mpr l))
  have tot (t) : rk (E t).lit + rk (E t).dim = rk (⊤ : Sb X) := by
    rw [← rk_sup_add_rk_inf]
    simp
  let A := {x // x < y}
  let z : A := ⟨0,a⟩
  let : Nonempty A := ⟨z⟩
  have lim : Tendsto (fun x : A => rk (E x).lit) atTop (𝓝 (rk (E y).lit)) := by
    rw [hl]
    exact (continuous_rk.tendsto _).comp (tendsto_atTop_iSup (fun _ _ h => (w.mono h).1))
  apply keeps_of_split
  apply le_of_eq
  symm
  refine eq_of_le_of_rk_ge (sup_le inf_le_right inf_le_right) ?_
  rw [← halves]
  let d := rk u - (rk ((E y).lit ⊓ u) + rk ((E y).dim ⊓ u))
  suffices rk (E y).lit ≤ rk (E y).lit - d by unfold d at this; linarith only [this]
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop z] with x h
  have j := (w.mono x.2.le).2
  have k := rk_mono (sup_le_sup j (le_refl u))
  unfold d
  linarith only [near (show 0 ≤ x.1 from h) x.2,k,tot x.1,tot y,
    rk_sup_add_rk_inf (E x).dim u,rk_sup_add_rk_inf (E y).dim u]

omit [LengthComplete C] in
lemma diff_lower {U V : ℕ → Sb X} (h : U ≤ V) :
    w.gain U - w.gain V ≤ T * (bulk V - bulk U) := by
  have k := w.p.increment h le_rfl w.nonneg le_rfl
  have l := w.q.increment h le_rfl w.nonneg le_rfl
  rw [w.p.zero,w.p.zero] at k
  rw [w.q.zero,w.q.zero] at l
  unfold gain
  linarith only [k,l]

omit [LengthComplete C] in
lemma diff_upper {U V : ℕ → Sb X} (h : U ≤ V) :
    w.gain V - w.gain U ≤ T * (bulk V - bulk U) := by
  unfold gain
  linarith only [w.p.lipschitz h w.nonneg le_rfl,w.q.lipschitz h w.nonneg le_rfl]

lemma localized {U V : ℕ → Sb X} (h : U ≤ V) {lo hi}
    (alo : 0 ≤ lo) (blo : lo ≤ T) (ahi : 0 ≤ hi)
    (hl : V ≤ steady (E lo).dim)
    (hh : ∀ t > hi, V ≤ steady (E t).lit) :
    w.gain V - w.gain U ≤ (hi - lo) * (bulk V - bulk U) := by
  have k := w.p.localized h hl (sub_nonneg.mpr blo) (sub_le_self _ alo)
    (by rw [sub_sub_cancel,lit_inf_dim])
  have q : w.q.f V T - w.q.f U T ≤ hi * (bulk V - bulk U) := by
    refine ge_of_tendsto ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi hi) tendsto_id)
      |>.mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change hi < t at ht
    rcases le_total t T with c|c
    · exact w.q.localized h (hh t ht) (ahi.trans ht.le) c (by rw [inf_comm,id_eq,lit_inf_dim])
    · exact (w.q.lipschitz h w.nonneg le_rfl).trans
        (mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (bulk_mono h)))
  unfold gain
  linarith only [k,q]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Taper
