module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Spectator

/-!
# Sharpness

Sharpness criterion via approximate competitor.
Reductions: general case to matrix kernels with nonzero probe.
* When probe nonzero, use flat (no old crosses) spectator with
  large probe-spectator cross. The cheap-tail result then allows
  transferring sharpness through the two reduction steps.
* When probe zero prove directly, without spectators.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

open scoped Classical

variable {s : Finset ℕ} {l : Loc} {F : Face} {d e : Drum}

namespace Patch


lemma first_glass :
    (P.glass F).h (d.pencil W l).fst =
      P.h (d.pencil W (l.withFace F)).fst := by
  dsimp only [h, Drum.pencil, Triple.fst, Triple.fork]
  rw [seg_glass, seg_glass_pair]
  simp [glass, Loc.jump, Loc.withFace, Loc.wall, wall, Loc.read, Carrier.grid_freeze]

omit [C.Length] in
lemma dup_glass :
    (P.glass F).dup = P.dup.glass F := by
  unfold dup glass doubled
  rw [Carrier.plus_freeze, Carrier.X_freeze]
  rfl

lemma spin_shift :
    (P.shift B).h (d.pencil W l).snd =
      P.h (d.pencil W (l.jump B)).snd := by
  simp [h, seg, Shot.cut, shift, Carrier.X_shift, Drum.pencil, Triple.fork, Triple.snd,
    Loc.jump, Loc.read, Loc.wall, wall, Carrier.grid_shift, add_left_comm B]

end Patch

namespace Patch
variable [T.BasicLaws] [C.Linear KB] [C.Compatible KB] [C.Biexact] [hW : W.Good]
include hW

lemma raise_aux (p : P.Valid l.t) (k : l.Valid W l.t)
    (vd : d.Valid W.k l.t) (ve : e.Valid W.k l.t) :
    P.h (d.pencil W l).snd ≤
      2 * P.h (e.pencil W (l.jump d.w)).fst + P.dup.h (d.pencil W (l.jump e.w)).snd := by
  have v := (vd.pencil k).snd
  have m := ve.map_α p
  have j := k.jump vd.w
  rw [← Drum.pinhole_wt, two_mul, ← (ve.pinhole p).wt_pair j j, ← spin_shift, ← shift_dup]
  rw [Drum.pinhole, m.wt_kernel (e := .pair _ _) ⟨j,j⟩]
  exact (m.square v).h_le

/-- Increase base width of a pencil using both walls of another pencil. -/
lemma raise (p : P.Valid s) (k : l.Valid W s)
    (vd : d.Valid W.k l.t) (ve : e.Valid W.k l.t) :
    P.h (d.pencil W l).snd ≤
      2 * P.h (e.pencil W (l.jump d.w)).fst + P.dup.h (d.pencil W (l.jump e.w)).snd := by
  let l' : Loc := ⟨l.t, ∅, l.A⟩
  have k' : l'.Valid W l'.t := World.On.base k.axes.has k.valid
  have h := raise_aux (l := l') (p.glass (World.On.withWidth k .zero)) k' vd ve
  rw [spin_glass, first_glass, dup_glass, spin_glass] at h
  simpa [l', Loc.withFace, Loc.jump] using h

end Patch

namespace Experiment

variable {E : Experiment W G}
variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

lemma chi_zero (hz : E.q = 0) (w : W.Valid E.r A) (nn : 0 ≤ A.quad E.x)
    (vd : d.Valid W.k E.r) (gain : 0 ≤ d.w.quad E.x)
    (h : P.Valid i.axes) :
    (d.pencil W (E.start i A)).chi P = 0 := by
  have r := vd.w.add w
  apply (mul_eq_zero.mp (show E.norm i * _ = 0 from ?_)).resolve_left (E.pos_norm i).ne'
  dsimp only [Triple.chi, Drum.pencil, Triple.fork]
  rw [E.jump, E.jump, h.wt_pair (E.valid_start i r) (E.valid_start i r),
    mul_add, mul_sub, mul_add]
  rw [← raw, ← raw, ← raw, E.raw_zero h w hz, E.raw_zero h r hz,
    E.raw_zero h (vd.w.add r) hz]
  simp only [HMat.add_quad, max_eq_left nn, max_eq_left (add_nonneg gain nn),
    max_eq_left (add_nonneg gain (add_nonneg gain nn))]
  ring

lemma exact_base (hz : E.q = 0) (p : P.Valid i.axes)
    (w : W.Valid E.r A) (nn : 0 ≤ A.quad E.x) (n : ℕ) :
    P.co (E.spin i A n) = 0 ∧ P.h (E.spin i A n) = P.wt (.single (E.start i A)) := by
  have g : 0 ≤ (E.drum n).w.quad E.x := by
    rw [E.drum_w, HMat.smul_quad]
    exact mul_nonneg (by positivity) E.gain.le
  have z : ∀ ⦃Q : Patch W⦄, Q.Valid i.axes → ((E.drum n).pencil W (E.start i A)).chi Q = 0 :=
    fun _ => chi_zero hz w nn (E.valid_drum n) g
  have v := E.pencil i w n
  refine ⟨v.zero_co p z, sub_eq_zero.mp ((v.snd_sub p).trans ?_)⟩
  rw [v.zero_co p z, z p, sub_self]

lemma h_null (hz : E.q = 0) (p : P.Valid i.axes)
    (w : W.Valid E.r A) (z : A.quad E.x = 0) (n : ℕ) :
    P.h (E.spin i A n) = 0 := by
  rw [(exact_base hz p w z.ge n).2]
  have l := E.raw_zero p w hz
  rw [z, max_self, zero_mul, raw] at l
  exact (mul_eq_zero.mp l).resolve_left (E.pos_norm i).ne'

lemma h_negative (hz : E.q = 0) (p : P.Valid i.axes)
    (w : W.Valid E.r A) (neg : A.quad E.x < 0) :
    ∀ᶠ n in atTop, P.h (E.spin i A n) = 0 := by
  let d := E.lift (-A.quad E.x / E.dir.sq.quad E.x)
  have vd : d.Valid W.k E.r :=
    ⟨E.ray,div_nonneg (neg_nonneg.mpr neg.le) E.gain.le⟩
  have v := vd.mono (Finset.subset_union_right (s₁ := i.axes))
  have eq : d.w.quad E.x = -A.quad E.x := by
    rw [Drum.w_eq, HMat.smul_quad]
    exact div_mul_cancel₀ _ E.gain.ne'
  filter_upwards [E.grow_inf.eventually (eventually_ge_atTop (-A.quad E.x))] with n hn
  have wn := E.valid_bump w n
  have nn : 0 ≤ (E.bump A n).quad E.x := by rw [E.bump_quad]; linarith
  have fst := (v.pencil (E.valid_start i wn)).zero_h p
    (fun _ => chi_zero hz wn nn vd (by rw [eq]; linarith))
  have snd := h_null hz p.dup (vd.w.add w) (by rw [HMat.add_quad, eq, neg_add_cancel]) n
  have le := Patch.raise p (E.valid_start i w)
    ((E.valid_drum n).mono Finset.subset_union_right) v
  rw [E.jump, E.jump, ← bump, fst] at le
  rw [spin] at snd
  rw [snd, mul_zero, add_zero] at le
  exact le_antisymm le (p.h_nonneg (E.valid_spin i w n))

end Experiment

namespace Experiment

/-- Sharpness at a width. Any prescribed tolerance is met eventually
by a single competitor, possibly at a further stabilization. -/
def Sharp (E : Experiment W G) (A : HMat ℕ) (i : G.Tree W) (P : Patch W) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ j ≥ i, ∃ u, P.Sub j.axes u ∧ ∀ᶠ n in atTop, E.miss j P u A n < ε

variable {E : Experiment W G}

lemma miss_lo (n) : E.miss i P P.lo A n = E.h i P A n := by
  rw [miss_eq, eu]
  simp [Patch.euler, Patch.wt, Patch.seg, Seg.w, Patch.upto]

lemma sharp_bottom (p : P.Valid i.axes) (z : ∀ᶠ n in atTop, E.h i P A n = 0) :
    E.Sharp A i P := by
  intro ε pos
  refine ⟨i, le_rfl, _, p.bottom, ?_⟩
  filter_upwards [z] with n hn
  rwa [miss_lo, hn]

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

lemma sharp_zero (hz : E.q = 0) (p : P.Valid i.axes) (w : W.Valid E.r A) :
    E.Sharp A i P := by
  rcases lt_or_ge (A.quad E.x) 0 with neg|nn
  · apply sharp_bottom p
    filter_upwards [h_negative hz p w neg] with n hn
    rw [h, hn, mul_zero]
  · intro ε pos
    refine ⟨i, le_rfl, _, p.top, Eventually.of_forall fun n => ?_⟩
    rwa [miss_eq, show P.upto P.hi = P from rfl, E.h_eq p w, co, (exact_base hz p w nn n).1,
      mul_zero, add_zero, sub_self]

lemma sharp_reduction (nz : E.q ≠ 0) (w : W.Valid E.r A) {R}
    (r : P.Reduction i.axes R)
    (ih : ∀ ⦃j : G.Tree W⦄ ⦃c z⦄, R j.axes c z → E.Sharp A j (Patch.term W c z)) :
    E.Sharp A i P := by
  obtain ⟨X,Y,x,y,red⟩ := r
  intro ε pos
  have third : 0 < ε/3 := by positivity
  obtain ⟨b,S,cheap⟩ := Spectator.cheap nz y w third
  have vd := S.valid_drum zero_le_one
  obtain ⟨c,z,hz,tr⟩ := red S.above vd
  obtain ⟨j,le,v,hv,found⟩ := ih (j := S.next) hz third
  obtain ⟨u,hu,cost⟩ := tr (E.above le) hv
  refine ⟨j, S.le.trans le, u, hu, ?_⟩
  filter_upwards [cheap, found, (S.pinhole x w).eventually (gt_mem_nhds third)]
    with n hc hf he
  let K := (S.drum 1).pinhole X
  have bound : E.miss j P u A n ≤ E.miss j (Patch.term W c z) v A n +
      E.co j (S.slide Y 1) A n + E.err j K A n := by
    unfold miss co err
    rw [← mul_add, ← mul_add, ← add_assoc]
    exact mul_le_mul_of_nonneg_left (cost (E.valid_spin j w n)) (E.pos_norm j).le
  rw [E.stable_co le (S.valid y 1) w,
      E.stable_err le (vd.pinhole (x.mono S.above)) w] at bound
  exact bound.trans_lt ((add_lt_add (add_lt_add hf hc) he).trans_eq (by ring))

lemma sharp_of_kernel (w : W.Valid E.r A)
    (ih : E.q ≠ 0 → ∀ ⦃j : G.Tree W⦄ ⦃c z⦄,
      Kernel W j.axes c z → E.Sharp A j (Patch.term W c z))
    (p : P.Valid i.axes) :
    E.Sharp A i P := by
  by_cases hz : E.q = 0
  · exact sharp_zero hz p w
  · exact sharp_reduction hz w (Patch.reduce_interval p)
      (fun _ _ _ h => sharp_reduction hz w (Patch.reduce_term h) (ih hz))

lemma criterion (w : W.Valid E.r A) {c u} (k : Kernel W i.axes c u)
    (find : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ j ≥ i, ∃ v,
      (Patch.term W c u).Sub j.axes v ∧
      E.raw i (Patch.term W c u) A - E.price j (Patch.term W c v) A < ε) :
    E.Sharp A i (Patch.term W c u) := by
  intro ε pos
  obtain ⟨j,le,v,hv,h⟩ := find pos
  refine ⟨j, le, v, hv, ?_⟩
  filter_upwards [((E.eu_inf (Patch.term_valid hv.term) w).const_sub _).eventually
    (gt_mem_nhds h)] with n hn
  rw [miss_eq, E.stable_h le (Patch.term_valid k.term) w, E.kernel k w]
  exact hn

end Experiment
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
