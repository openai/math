module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Whistle
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Curl
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fret

/-!
# CRT local support for contacts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter

/-- Resonant places. -/
def shore (Δ : ℝ) := {v | 2 ≤ Δ ∧ Pixel.Resonant Δ v}

lemma shore_finite (Δ : ℝ) : (shore Δ).Finite := by
  obtain ⟨n,gn⟩ := exists_nat_gt (Real.exp (Δ+1))
  refine (((FinPlace.finite_q_le (K:=ℚ) n).image Place.finite).union
    (Set.finite_range Place.infinite)).subset ?_
  intro v hv
  cases v with
  | infinite v => exact .inr ⟨_,rfl⟩
  | finite v =>
    have p := Place.finite_period_pos v
    obtain ⟨d,m|⟨k,h⟩⟩ := hv
    · exact (p.ne' m).elim
    obtain ⟨l,r⟩ := abs_le.mp h
    have t : (0:ℝ) < k := pos_of_mul_pos_left (by linarith) p.le
    have i : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from Int.add_one_le_iff.mpr (by exact_mod_cast t))
    have log : Real.log v.q ≤ Δ+1 :=
      le_trans (le_mul_of_one_le_left p.le i)
        (show (k:ℝ) * (Place.finite v).period ≤ _ by linarith)
    refine .inl ⟨v,?_,rfl⟩
    have z : (0:ℝ) < v.q := by exact_mod_cast (lt_trans Nat.zero_lt_one v.one_lt_q)
    have le := ((Real.log_le_iff_le_exp z).mp log).trans gn.le
    change v.q ≤ n
    exact_mod_cast le

instance (Δ : ℝ) : Fintype (shore Δ) := (shore_finite Δ).fintype

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

namespace Whistle
variable {S : Finset (Place ℚ)} {k c : ℝ} {f : Flint K} {g : Gauge K} {l h H : ℝ}
    (w : Whistle S k c f g l h H)
    {x y : ℕ}

abbrev Shore (_w : Whistle S k c f g l h H) := (shore (gap f l h) : Type)

abbrev reef (x : ℕ) (v : w.Shore) : Paint K :=
  mark x (freshPole K v.val (depth f l h H))

lemma reef_nn (x v) : 0 ≤ w.reef x v :=
  mark_nonneg.mpr (fresh_nn _ w.depth_pos.le)

def shorePin (_w : Whistle S k c f g l h H) :=
  ∑ v : shore (gap f l h), depth f l h H • Pin.base v.val

lemma reef_sum (x) : ∑ v, w.reef x v = mark x (Pole.pin K w.shorePin) := by
  rw [shorePin,map_sum,map_sum]
  rfl

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {R : Type} [Ring R] {A : Fabric R (Paint K)}

lemma eligible (era : Pixel.EraAPI K) (n : x ≠ y) :
    Eligible (f.mark x y) (g.tip x y) (mark x (Pole.pin K w.shorePin)) := by
  refine era.wind n
    (c:=(f.l+f.h)/2) (d:=(l+h)/2)
    ⟨by linarith,f.pos.le,f.sash.nonneg,f.sash.le,?_⟩
    ⟨by linarith,w.high.le,w.sash.nonneg,w.sash.le,?_⟩ w.far ?_ ?_
  · intro z e
    obtain ⟨_,_⟩ := f.sash.span z e.ne'; constructor <;> linarith [w.f_span]
  · intro z e
    obtain ⟨_,_⟩ := w.sash.span z e.ne'; constructor <;> linarith [w.g_span]
  · exact Finset.sum_nonneg fun _ _ => smul_nonneg w.depth_pos.le (Pin.base_nonneg _)
  · intro z r
    let v : w.Shore := ⟨z.rational,w.far,r⟩
    have le : depth f l h H • Pin.base v.val ≤ w.shorePin :=
      Finset.single_le_sum (f:=fun i : w.Shore => depth f l h H • Pin.base i.val)
        (fun _ _ => smul_nonneg w.depth_pos.le (Pin.base_nonneg _))
        (Finset.mem_univ v)
    exact le_trans (by simp [v,depth,gap]) (le z)

include w
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma secure (n : x ≠ y) : Secure (f.mark x y) (g.tip x y) :=
  .apart n f.sash.nonneg w.sash.nonneg f.sash.compact w.sash.compact w.apart

lemma prism (era : Pixel.EraAPI K) (n : x ≠ y)
    (cov : A.Covered) (a : A.Weft) :
    Prism A (Curl.cuts x y f g) (w.reef x) where
  nn := w.reef_nn x
  waive {v z} ne :=
    (cov x (fresh_disjoint
      (show z.val ≠ v.val from fun e => ne (Subtype.ext e.symm))
      w.depth_pos.le w.depth_pos.le)).waive.restrict
      (A.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert ..)))
  guard := by
    rw [w.reef_sum]
    simpa [Curl.cuts,Gauge.cuts] using
      a.guard (w.secure n) (w.eligible era n)

lemma pierce (n : x ≠ y) (a : A.Weft) (d) :
    Pierce A (Curl.tgt x y g) (f.mark x y) (d + f.mark x y) d := by
  refine ⟨?_,rfl⟩
  simpa [Curl.tgt,Gauge.cuts] using a.monic (w.secure n)

end Whistle

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
