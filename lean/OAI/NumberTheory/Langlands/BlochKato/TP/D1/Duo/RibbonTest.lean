module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Woven

/-!
# Finding a common Rack test

After fixing the width family and obtaining exceptional set,
we fit both primes' two-place tests: cutoffs avoiding the exceptional
set, then depths restricted to integers, with price passages.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo

open Studio CMP FIN ENV Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

open scoped NNReal

variable {A : Stage K} {S : Finset VPlace} {y p p' : ℕ}
  [Fact p.Prime] [Fact p'.Prime] {T : Tier A p} {T' : Tier A p'}
  {Z : Zoom A.E} {R : Rungs K y}

namespace Covered

variable {J : Finset ℕ}

lemma single (out : y ∉ J) (w : VPlace) (n : ℕ) :
    Covered R J (Finsupp.single w (↑(n : ℝ≥0) : ℝ)) := by
  intro x
  apply R.widths.neg_mem
  have ne : (x : ℕ) ≠ y := fun e => out (e ▸ x.prop)
  rw [drip_single, NNReal.coe_natCast, Nat.cast_smul_eq_nsmul, map_nsmul]
  exact R.post_mem ne n w

lemma sub {d d'} (h : Covered R J d) (h' : Covered R J d') : Covered R J (d-d') := by
  intro x
  rw [map_sub]
  exact R.widths.neg_mem (R.widths.sub_mem (neg_mem_iff.mp (h x)) (neg_mem_iff.mp (h' x)))

lemma cold (u : Route) (out : y ∉ u.J) (n : ℕ) (hn : u.D = n) : Covered R u.J u.cold := by
  intro x
  rw [Route.cold, blanket, hn, map_sum, ← Finset.sum_neg_distrib]
  exact R.widths.sum_mem (fun w _ => single out w n x)

end Covered

lemma buffered (u : Route) (out : y ∉ u.J) (n : ℕ) (hn : u.D = n)
    (w : VPlace) (m : ℕ) : Buffered R u w m := by
  have c := Covered.cold (R := R) u out n hn
  have d : Covered R u.J u.day := c.sub (by rw [hn]; exact .single out _ _)
  have hot : Covered R u.J (u.hot m) := d.sub (.single out _ _)
  exact ⟨hot.sub (.single out _ _), hot, c.sub (.single out _ _)⟩

private lemma chooseNat {P : ℝ≥0 → Prop} (h : ∀ᶠ d in atTop, P d) :
    ∃ n : ℕ, P n :=
  (tendsto_natCast_atTop_atTop.eventually h).exists

private lemma finite_place (safe : Armor.Safe p S) : ∃ w ∈ S, w ≠ arch := by
  let p₀ : Nat.Primes := ⟨p, Fact.out⟩
  refine ⟨_, safe.prime (FinPlace.ratEquiv.symm p₀) ?_, fun h => by cases h⟩
  exact congrArg Subtype.val (FinPlace.ratEquiv.apply_symm_apply p₀)

theorem Duet.compare (g : Duet Z S R T T') (safe : Armor.Safe p S)
    {J : Finset ℕ} (j : J.card = 4) (out : y ∉ J)
    {r r' : ℝ} (h : Reading A S J T r) (h' : Reading A S J T' r') :
    r = 0 ↔ r' = 0 := by
  unfold Reading at h h'
  obtain ⟨b, ⟨ha,hc,hb⟩, n, ed, n', ed'⟩ :=
    ((boards_often g.bad g.countable).and_eventually
      ((Board.nimble p).and (h.and ((Board.nimble p').and h')))).exists
  have a : arch ∈ S := safe.arch _
  obtain ⟨d, test, pavement, test', pavement'⟩ :=
    chooseNat (ed.and ((n.asphalt g.left.coat j a g.left.sturdy).and
      (ed'.and (n'.asphalt g.right.coat j a g.right.sturdy))))
  let u : Route := ⟨J,S,b,d⟩
  have f : Passage u g := ⟨out, n, ha, hc, hb, pavement.cold, pavement'.cold⟩
  obtain ⟨w,wS,ne⟩ := finite_place safe
  obtain ⟨m, tm, tm'⟩ := chooseNat ((test w wS ne).and (test' w wS ne))
  obtain ⟨m', det, trips, det', trips', le⟩ :=
    chooseNat (tm.and ((pavement.trips w wS ne m).and (tm'.and
      ((pavement'.trips w wS ne m).and (eventually_ge_atTop (m : ℝ≥0))))))
  have pay : LongTrip u (Paid u g) w m m' :=
    ⟨⟨trips.hot,trips'.hot⟩, ⟨trips.stake,trips'.stake⟩, trips.wide,trips'.wide⟩
  exact f.test (buffered u out d rfl w m) (buffered u out d rfl w m') pay le (det le) (det' le)

end OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo
