module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Lace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Walk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Projector

/-!
# Realizing blurred frames

Use exponentially accurate ink samples on a fine sheet. Splice in
the desired center frame using small-column-variation, and choose
larger halos at the anchors to absorb the disturbance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter Reel

variable {p : ℕ} [Fact p.Prime] {s : Scale}

open ArithmeticIntersections.Literal (Sheet SheetDom stageImage SheetTheory)
open scoped Topology

variable {S : Reel.StudyOf p} {A : S.Star} {l : Lot A}

namespace Splicing

open BlockPad

variable (r : Request p)

abbrev Coeff (n : ℕ) := Matrix (r.Y.idx n) (r.X.idx n) (QpBar p)

abbrev entry (x : r.f.Space) : ShearInk r := (r.f.entry x).pull

/-- Resemblance of a matrix coefficient to entries on a disk. -/
def InDisk (η : ℝ) (x : r.f.Space) {n} (M : Coeff r n) : Prop :=
  ∃ y ∈ r.f.blue, r.f.sep y x ≤ η ∧ Tally n (M - entry r y n) (-r.gain)

variable {r}

private lemma estimates (hc : r.f.Clean)
    {B : HaloInk r} {η : ℝ} {x} (hx : x ∈ r.f.blue)
    (wrap : r.f.Wraps B η (-r.gain) x) (zero : ∀ n, Tally n (B n) 0) :
    ∀ᶠ n in atTop, ∀ (M : Coeff r n), InDisk r η x M →
      Tally n (M - entry r x n) r.f.cost ∧
      Tally n ((1 - B n) * (M - entry r x n)) (-r.gain) := by
  filter_upwards [hc.bound, wrap] with n bound nearby M k
  obtain ⟨y, hy, sep, err⟩ := k
  rw [← sub_add_sub_cancel M (entry r y n), Matrix.mul_add]
  have size (z) (hz : z ∈ r.f.blue) : Tally n (entry r z n) r.f.cost := by
    rw [← Tally.algebraMap_iff (Cp p), entry, (hc.blue z hz).map_pull_eq]
    exact bound z (hc.subset hz)
  exact ⟨(err.mono ((neg_nonpos.mpr (Request.gain_nonneg hc)).trans hc.nonneg)).add
      ((size y hy).sub (size x hx)),
    (((Tally.one.sub (zero n)).mul err).mono (zero_add _).le).add (nearby y hy sep)⟩

lemma lace_samples (s : Scale) (hc : r.f.Clean)
    {δ η : ℝ} {x} {t} (ht : r.f.Traces l.atPt δ x η l.L t)
    (hr : r.f.Realized l.L t) :
    ∃ d, ∀ᶠ w in tight l s,
      (∀ j, t (w.anchor j) ∈ r.f.blue) ∧
      ∃ M : Lace w.c r.X r.Y, M.Fast d ∧
        ∀ᶠ n in atTop, ∀ i k,
          InDisk r η x (M i k none n) ∧
          ∀ j b, InDisk r η (t (w.anchor j)) (M i k (some (j, b)) n) := by
  obtain ⟨ρ, hp, near⟩ := ht.respects
  obtain ⟨R⟩ := l.good.repair r.gain
  have le : r.f.cost ≤ r.gain := by
    unfold Request.gain Request.cost
    have u : 0 ≤ max |r.r| |r.s| := by positivity
    linarith [hc.nonneg]
  use R.d
  filter_upwards [tight_le l s hp] with w kw
  let f (n y x) (v) := r.f.entry (t v) n y x
  let M : Lace w.c r.X r.Y := fun _ k a n =>
    Matrix.of fun y x => descend (R.op n (f n y x) (w.visit k a))
  have over : ∀ᶠ E in stages p,
      (∀ j, t (w.anchor j) ∈ r.f.blue) ∧
      ∀ (i : s.ι) (k : Seat i) a, t (w.visit k a) ∈ r.f.blue ∧
      ∀ n y x, R.op n (f n y x) (w.visit k a) ∈ stageImage E := by
    filter_upwards [eventually_map.mp hr.over, eventually_map.mp R.over,
      w.anchor_over, w.over] with E g h e b
    exact ⟨fun j => (g _ (e j)).1, fun i k a =>
      ⟨(g _ (b k a)).1, fun n y x =>
        h _ (f := f n y x) (fun _ l => (g _ l).2 n y x) (b k a)⟩⟩
  obtain ⟨E, anchor, a⟩ := over.exists
  have eq (i k b n y x) : algebraMap _ _ (M i k b n y x) =
      R.op n (f n y x) (w.visit k b) :=
    descend_eq ((a _ k b).2 ..)
  refine ⟨anchor, M, ⟨?_, fun n i k y x =>
    w.band k (R.mem n (f n y x)) (fun _ => eq ..)⟩, ?_⟩
  · filter_upwards [over] with E k
    exact .of_forall fun _ i h b _ _ => descend_mem ((k.2 i h b).2 ..)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hc.bound] with n np bound i k
    have radius b := near _ _ (kw k b)
    have err b : Tally n (M i k b n - entry r (t (w.visit k b)) n) (-r.gain) := by
      intro y x
      rw [Matrix.sub_apply, ← norm_algebraMap' (Cp p), map_sub, eq, entry,
        (hc.blue _ (a i k b).1).map_pull, ← dist_eq_norm]
      exact R.bound np (hr.reg ..)
        (fun v => (bound _ (ht.valid v)).mono le y x) (w.core_mem k b)
    exact ⟨⟨_, (a i k none).1, (hc.triangle ..).trans
        (max_le (radius none) ht.center), err none⟩,
      fun j u => ⟨_, (a i k (some (j, u))).1, radius _, err _⟩⟩

/-- Propagation from every chosen center blur to some blur at each anchor.
Pads make the samples low frequency with the prescribed center. -/
theorem propagate (s : Scale) {U : Region p} (hr : r.Good S U)
    (sub : A.dom.set ⊆ U) (ready : ∀ g ∈ r.f.germs, A.Approx g)
    {δ : ℝ} (hd : 0 < δ) (le : δ ≤ r.f.radius)
    {z : SheetDom A} {G} (hg : G ∈ r.blur δ z) :
    ∀ᶠ l in fine A, l.atPt = z →
      ∃ d, ∀ᶠ w in tight l s, ∃ N : w.c.J → Twist p r.block r.block,
        (∀ j, N j ∈ r.blur δ (w.anchor j)) ∧
          ∃ π : Pads w.c (r.wire s).space,
            π.Work d (G.hom.stretch s r.a) (fun j => (N j).hom.stretch s r.a) := by
  obtain ⟨x, hx, sep, P, halo, rfl⟩ := hg
  have hc := hr.info.toClean
  obtain ⟨η, he, wider⟩ := hc.wrapping (-r.gain) halo
  filter_upwards [fine_of_sheet
    (hr.info.realizable A sub ready z δ hd le x hx sep η he)] with l k eq
  obtain ⟨t, ht, trace⟩ := k
  subst z
  obtain ⟨d, k⟩ := lace_samples s hc ht trace
  use d * ⌈(r.a : ℝ)⌉₊
  filter_upwards [k] with w samples
  obtain ⟨blue, M, fast, near⟩ := samples
  let y j := t (w.anchor j)
  choose B larger zero hits center remote using fun j => wider x hx (y j) (blue j)
  let N j := negativeFilm r (B j) (entry r (y j))
  have mem j : N j ∈ r.blur δ (w.anchor j) :=
    ⟨y j, blue j, ht.close _, B j, larger j, rfl⟩
  refine ⟨N, mem, ?_⟩
  let K := M.snap (entry r x)
  let F : Lace w.c r.block r.block :=
    fun i k a => (negativeFilm r P (K i k a)).hom
  suffices F.Lands d (negativeFilm r P (entry r x)).hom N by
    exact this.pad _
  refine ⟨(fast.snap (hc.entry_small hx).fixed).film halo, ?_,
    fun j => Request.good_blur hc (mem j), ?_⟩
  · intro i k
    simp [F, K, Lace.snap]
  · intro j ε hp
    filter_upwards [near, hits j, estimates hc hx (center j) (zero j),
      estimates hc (blue j) (remote j) (zero j), cost r hc halo hp] with
      n near hit c e u i k b
    obtain ⟨c, c'⟩ := c _ (near i k).1
    obtain ⟨e, e'⟩ := e _ ((near i k).2 j b)
    have diff : K i k (some (j, b)) n - entry r (y j) n =
        (M i k (some (j, b)) n - entry r (y j) n) - (M i k none n - entry r x n) :=
      sub_right_comm ..
    refine u _ _ _ (zero j n) hit ?_ ?_
    · rw [diff]
      exact e.sub c
    · rw [diff, Matrix.mul_sub]
      exact e'.sub c'

end Splicing

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
