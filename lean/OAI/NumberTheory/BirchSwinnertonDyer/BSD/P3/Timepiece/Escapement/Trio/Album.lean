module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot

/-!
# From low boxes to high bands
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open SharedCat FM BSDSpec.Timepiece.Comb

namespace Trio

variable {C : Type*} [Category* C] [Abelian C] {I : Type} {W : C}

/-- Integral boxes (base cell, counts) and their common Laurent module. -/
structure Album (I : Type) (W : C) where
  page : Cell I → (I → ℕ) → C
  crop (b d) : Series I W →ₗ[R C] El (page b d)
  detect {b} {v} : v.Above b → (∀ d, ∃ d' ≥ d, crop b d' v = 0) → v = 0

variable (M : Album I W)

abbrev Album.Folio := ∀ b d, Subobject (M.page b d)

namespace Album

/-- Pass the tests of an ideal-and-kernel at one base. -/
structure Fits (K : M.Folio) (b : Cell I) (v : Series I W) : Prop where
  above : v.Above b
  mem : ∀ d, M.crop b d v ∈ K b d

/-- Eventual ideal. -/
def Joins (K : M.Folio) (v : Series I W) : Prop :=
  ∃ a, ∀ b ≤ a, M.Fits K b v

variable {M} {K L : M.Folio} {x y : Series I W}

theorem Fits.sub {b} (hx : M.Fits K b x) (hy : M.Fits K b y) : M.Fits K b (x-y) :=
  ⟨hx.above.sub hy.above, fun d => by rw [map_sub]; exact Subobject.sub_mem _ (hx.mem d) (hy.mem d)⟩

theorem Fits.mono {b} (h : M.Fits K b x) (k : K ≤ L) : M.Fits L b x :=
  ⟨h.above, fun d => mem_of_le (k b d) (h.mem d)⟩

theorem Joins.sub (hx : M.Joins K x) (hy : M.Joins K y) : M.Joins K (x-y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a ⊓ b, fun c hc => (ha c (le_inf_iff.mp hc).1).sub (hb c (le_inf_iff.mp hc).2)⟩

theorem Joins.mono (h : M.Joins K x) (k : K ≤ L) : M.Joins L x :=
  h.imp fun _a ha b hb => (ha b hb).mono k

theorem joins_zero (M : Album I W) (K) : M.Joins K 0 :=
  ⟨0, fun _ _ => ⟨Series.above_zero _, fun d => by rw [map_zero]; exact Subobject.zero_mem _⟩⟩

theorem Joins.symm (h : M.Joins K (x-y)) : M.Joins K (y-x) := by
  simpa using (M.joins_zero K).sub h

theorem Joins.trans {z} (h : M.Joins K (x-y)) (k : M.Joins K (y-z)) :
    M.Joins K (x-z) := by simpa using h.sub k.symm

end Album

/-- One slot and its finite-window kernel and low band. -/
structure Tape where
  run : ℝ → LM I (End W)
  strip : ℝ → LM I (End W)
  common (a a') : run a * run a' = run a
  range (a) : strip a * run a = run a
  fix (a) : run a * strip a = strip a
  base : Cell I → ℝ
  above {b} {v : Series I W} : v.Above b → ((run (base b)).act v).Above b
  kernel : M.Folio
  band : M.Folio
  fit {b} {v : Series I W} (a) : v.Above b → (run a).act v = 0 →
    ∀ d, M.crop b d v ∈ kernel b d
  hits {b} {v : Series I W} : (strip (base b)).act v = v →
    ∀ d, M.crop b d v ∈ band b d


variable {M}
namespace Tape

variable (S : Tape M)

def Within (a : ℝ) (x : Series I W) : Prop := (S.strip a).act x = x

variable {x y : Series I W} {a : ℝ}

theorem within (a) (x : Series I W) : S.Within a ((S.run a).act x) := by
  rw [Within, ← LM.act_mul, range]

theorem keep (hx : S.Within a x) : (S.run a).act x = x :=
  calc (S.run a).act x = (S.run a).act ((S.strip a).act x) := congrArg _ hx.symm
       _ = x := by rw [← LM.act_mul, fix]; exact hx

theorem pull (hx : S.Within a x) (b) (h : (S.run b).act x = 0) : x = 0 :=
  calc x = (S.run a).act ((S.run b).act x) := by rw [← LM.act_mul, common, S.keep hx]
       _ = 0 := by rw [h, map_zero]

theorem diff_zero (a) (x : Series I W) : (S.run a).act (x - (S.run a).act x) = 0 := by
  rw [map_sub, ← LM.act_mul, common, sub_self]

theorem diff (a) (x : Series I W) : M.Joins S.kernel (x - (S.run a).act x) := by
  obtain ⟨b, h⟩ := (x - (S.run a).act x).exists_above
  exact ⟨b, fun _ k => ⟨h.mono k, S.fit a (h.mono k) (S.diff_zero ..)⟩⟩

theorem lower {K} (h : S.kernel ≤ K) {b} (hx : M.Fits K b x) :
    M.Fits K b ((S.run (S.base b)).act x) := by
  have h₁ := hx.above.sub (S.above hx.above)
  have h₂ : M.Fits S.kernel b _ := ⟨h₁, S.fit (S.base b) h₁ (S.diff_zero ..)⟩
  simpa only [sub_sub_cancel] using hx.sub (h₂.mono h)

variable {S}

theorem Within.sub (hx : S.Within a x) (hy : S.Within a y) : S.Within a (x-y) := by
  unfold Within at *
  rw [map_sub, hx, hy]

theorem Within.run {T : Tape M} {b} (hx : S.Within a x) (h : Commute (T.run b) (S.strip a)) :
    S.Within a ((T.run b).act x) := by
  unfold Within at *
  rw [← LM.act_mul, ← h.eq, LM.act_mul, hx]

end Tape

/-- Box-corner criterion for a pair of slots on the same cube. -/
structure Matches (S T : Tape M) : Prop where
  st (a c) : Commute (S.run a) (T.strip c)
  ts (a c) : Commute (T.run c) (S.strip a)
  corner (b d) : ∃ d' ≥ d,
    S.band b d' ⊓ T.band b d' ⊓ (S.kernel b d' ⊔ T.kernel b d') = ⊥

namespace Matches

variable {S T : Tape M} (h : Matches S T)
variable {x : Series I W} {a c : ℝ}

include h

/-- Uniqueness at low bands. -/
theorem vanishes_low {b} (hx : M.Fits (S.kernel ⊔ T.kernel) b x)
    (s : S.Within (S.base b) x) (t : T.Within (T.base b) x) : x = 0 := by
  apply M.detect hx.above
  intro d
  obtain ⟨d', le, e⟩ := h.corner b d
  refine ⟨d', le, (mem_bot _).mp ?_⟩
  rw [← e, mem_inf, mem_inf]
  exact ⟨⟨S.hits s _, T.hits t _⟩, hx.mem _⟩

/-- Uniqueness at arbitrary bands by lowering both leaves. -/
theorem vanishes (hx : M.Joins (S.kernel ⊔ T.kernel) x)
    (s : S.Within a x) (t : T.Within c x) : x = 0 := by
  obtain ⟨b, hb⟩ := hx
  apply S.pull s (S.base b)
  apply T.pull (t.run (h.st ..)) (T.base b)
  exact h.vanishes_low (T.lower le_sup_right (S.lower le_sup_left (hb b le_rfl)))
    ((S.within ..).run (h.ts ..)) (T.within ..)

theorem commutes (a c) : Commute (S.run a) (T.run c) := by
  apply LM.act_ext
  intro x
  rw [LM.act_mul, LM.act_mul, ← sub_eq_zero]
  exact h.vanishes
    ((((T.diff c x).mono le_sup_right).trans ((S.diff ..).mono le_sup_left)).symm.trans
      (((S.diff a x).mono le_sup_left).trans ((T.diff ..).mono le_sup_right)))
    ((S.within ..).sub ((S.within ..).run (h.ts ..)))
    (((T.within ..).run (h.st ..)).sub (T.within ..))

theorem kills (hx : M.Joins (S.kernel ⊔ T.kernel) x) (a c) :
    (S.run a * T.run c).act x = 0 := by
  rw [LM.act_mul]
  refine h.vanishes ?_ (S.within ..) ((T.within ..).run (h.st ..))
  simpa using hx.sub (((T.diff c x).mono le_sup_right).trans ((S.diff a _).mono le_sup_left))

theorem triangle (U : Tape M) (le : U.kernel ≤ S.kernel ⊔ T.kernel) (a c e) :
    S.run a * T.run c * U.run e = S.run a * T.run c := by
  apply LM.act_ext
  intro x
  rw [LM.act_mul]
  exact (sub_eq_zero.mp ((map_sub _ x _).symm.trans (h.kills ((U.diff e x).mono le) a c))).symm

end Matches

namespace Tape

private def idle (M : Album I W) : Tape M where
  run _ := 1
  strip _ := 1
  common _ _ := mul_one _
  range _ := mul_one _
  fix _ := mul_one _
  base _ := 0
  above h := by rwa [LM.act_one]
  kernel := ⊥
  band := ⊤
  fit _ _ h d := by
    rw [LM.act_one] at h
    rw [h, map_zero]
    exact Subobject.zero_mem _
  hits _ _ := mem_top _

theorem restricts (S T : Tape M)
    (corner : ∀ b d, ∃ d' ≥ d, S.band b d' ⊓ S.kernel b d' = ⊥)
    (le : T.kernel ≤ S.kernel) (a c) :
    S.run a * T.run c = S.run a := by
  have h : Matches S (idle M) := by
    refine ⟨fun _ _ => Commute.one_right _, fun _ _ => Commute.one_left _, fun b d => ?_⟩
    obtain ⟨d', k, q⟩ := corner b d
    refine ⟨d', k, ?_⟩
    change _ ⊓ ⊤ ⊓ (_ ⊔ ⊥) = _
    rw [inf_top_eq, sup_bot_eq, q]
  simpa only [idle, mul_one] using h.triangle T (le.trans le_sup_left) a 0 c

end Tape
end Trio

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
