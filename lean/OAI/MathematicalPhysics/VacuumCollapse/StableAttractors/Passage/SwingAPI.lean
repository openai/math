module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Swing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingGeomAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingRun -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.RoundCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits

-- internal

/-!
# Escapes on swinging perturbations

Conclude Swing. The number of patches is chosen first in the round
geometry. The late outer piece is a single full-rank patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

noncomputable section

open Set

open Cyl

-- begin internal

section
open Ray Filter Topology SwingGeom

/-! ### Finite patches on compact intervals -/

lemma Patches.append {p : ℝ → ℝ → Prop} {a b c : ℝ} {n : ℕ}
    (h : Patches p n a b) (hab : a ≤ b) (hbc : b ≤ c) (hp : p b c) :
    Patches p (n + 1) a c := by
  induction n generalizing a with
  | zero => exact (one hp _).prepend hab hbc h
  | succ n ih =>
    rcases h with h | ⟨d, hd, had, h⟩
    · exact (one hp _).prepend hab hbc h
    exact (ih h hd.2).prepend hd.1 (hd.2.trans hbc) had

namespace Tour
variable {g : Pair} {h : Side → Horizon} {z : Phase 3} {u : ℝ} {s : Side}
  (p : Tour g h u z)
include p

lemma dot_patch {t : ℝ} (ht : Window g s u t z) :
    Clear g h u z s t t := by
  have ev := (isLag_vertPlane _).eventually_projects (p.exits.good p.good ht)
  obtain ⟨v, hv, proj⟩ : ∃ v, Window g s u v z ∧
      Projects 2 (prop (g s) t v (through g s u t z) vertPlane) := by
    cases s
    · have hm := ev.filter_mono (nhdsLT_le_nhdsNE _)
      obtain ⟨v, hv, h⟩ := (eventually_mem_nhdsWithin.and hm).exists
      exact ⟨v, (mem_Iio.mp hv).le.trans ht, h⟩
    · have hm := ev.filter_mono (nhdsGT_le_nhdsNE _)
      obtain ⟨v, hv, h⟩ := (eventually_mem_nhdsWithin.and hm).exists
      exact ⟨v, le_trans ht (mem_Ioi.mp hv).le, h⟩
  refine Or.inr ⟨v, hv, fun r hr => ?_⟩
  rw [le_antisymm hr.2 hr.1, ← p.exits.flow_change p.good ht hv]
  exact vert_symm (p.exits.change p.good ht hv).flows proj

/-- Compactness gives finitely many patches: improve upon the infimum
of usable left endpoints, using just one more point's local anchor. -/
lemma patch (hp : Projects 2 (fastI g h u z)) {a b : ℝ}
    (ha : Window g s u a z) (hb : Window g s u b z) (hab : a ≤ b) :
    ∃ n, Patches (Clear g h u z s) n a b := by
  let S := {x ∈ Icc a b | ∃ n, Patches (Clear g h u z s) n x b}
  have top : b ∈ S := ⟨⟨hab, le_rfl⟩, 0, p.dot_patch hb⟩
  have low : a ∈ lowerBounds S := fun _ h => h.1.1
  let c := sInf S
  have gl : IsGLB S c := isGLB_csInf ⟨b, top⟩ ⟨a, low⟩
  -- Bridge y back to max a x by a point patch at c. Both endpoints
  -- infinitesimally close to c, y reached from b, x strictly below c.
  obtain ⟨y, cy, hy⟩ := exists_follows (mem_closure_iff_frequently.mp (gl.mem_closure ⟨b, top⟩))
  obtain ⟨x, cx, hx⟩ := exists_follows (frequently_lt_nhds c)
  have cm : Cv (max a x) c := by simpa only [max_eq_right (gl.2 low)] using (Cv.constC a).max cx
  have wm : Ev (Window g s u (max a x) z) := by
    evt [hx] with hx
    exact window_between ha hb ⟨le_max_left .., max_le hab (hx.le.trans (gl.1 top))⟩
  have self : Shadow g h g h (fun _ => Corr.id) 0 univ u z u z :=
    ⟨p.world.fixed, p.exits, hp, fun _ _ => mem_univ _, by simp, cv_const, .all p.ne⟩
  have o : center s 0 = 0 := by cases s <;> simp [center]
  have ext := self.clear s (by simpa only [o, sub_zero] using cm)
    (by simpa only [o, sub_zero] using cy) wm (hy.mono fun m => window_between ha hb m.1)
    (p.dot_patch (window_between ha hb ⟨gl.2 low, gl.1 top⟩))
  apply Ev.const_iff.mp
  evt [ext, hy, hx] with ext hy hx
  have le := max_le hy.1.1 (hx.le.trans (gl.1 hy))
  obtain ⟨⟨-, yb⟩, _, patches⟩ := hy
  have m : max a x ∈ S := ⟨⟨le_max_left .., le.trans yb⟩, _, patches.prepend le yb ext⟩
  rcases max_choice a x with e | e
  · rw [e] at m
    exact m.2
  · exact (hx.not_ge ((gl.1 m).trans_eq e)).elim

end Tour

/-! ### The escape test -/

/-- Final leg begins at `T`, by which time the reference has locked
full rank. Allow an extra separator there. -/
structure Itinerary (g₀ : Pair) (z₀ : Phase 3) (N target drift : X 3)
    (T : ℝ) (n : ℕ) : Prop extends Target g₀ z₀ N target drift where
  inner : EntryTests g₀ both 0 z₀ (n + 1) 0 (fastI g₀ both 0 z₀)
  after : birth g₀ 0 z₀ < T
  outer : Patches (Clear g₀ both 0 z₀ .outer) n (birth g₀ 0 z₀) T
  terminal (t : ℝ) : T ≤ t → Projects 2 (fan g₀ both z₀ .outer t)

variable {g₀ : Pair} {z₀ : Phase 3} {N target drift : X 3}

lemma itinerary (b : Target g₀ z₀ N target drift)
    (r : Tour g₀ both 0 z₀) (tail : ∀ t ≤ 0, Projects 2 (fan g₀ both z₀ .inner t)) :
    ∃ T n, Itinerary g₀ z₀ N target drift T n := by
  have hp : Projects 2 (fastI g₀ both 0 z₀) := Tour.self_fast ▸ tail 0 le_rfl
  have later := r.exits.lt
  obtain ⟨n₁, hiP⟩ := r.patch (s := .inner) hp later.le le_rfl later.le
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop (birth g₀ 0 z₀)).and b.full)
  have h := (hT T le_rfl).1
  obtain ⟨n₂, hoP⟩ := r.patch (s := .outer) hp le_rfl h.le h.le
  exact ⟨T, n₁ + n₂, b,
    ⟨r.exits, later, tail, hiP.mono (by omega), fun t ht => b.rank _ _ ht.2⟩,
    h, hoP.mono (by omega), fun t ht => (hT t ht).2⟩

namespace Itinerary

variable {T : ℝ} {n : ℕ}
  {g : ℋ Pair} {h : ℋ (Side → Horizon)} {pole : ℋ (ℝ → Phase 3)}
  {z : ℋ (Phase 3)} {μ : ℋ ℝ}
  (b : Itinerary g₀ z₀ N target drift T n)
  (p : Flyby g₀ z₀ g h z)
include b p

/-- On the perturbed passage: check outer ranks given the unlimited-time test.
Use finite-time stability right up to the leg and beyond;
at unlimited times, use the long-flight test instead. -/
lemma check {e : ℋ ℝ} (hlate : ∀ {t : ℋ ℝ}, Follows t atTop → Ev (t ≤ e) →
      Ev (Projects 2 (fan g h z .outer t))) :
    Ev (∀ t ∈ Icc (birth g 0 z) e, 0.2 < len (tail g z t).1 ∧
      Projects 1 (fan g h z .outer t) ∧
      (gapOut g h 0 z t ≤ 0 ∨ T ≤ t → Projects 2 (fan g h z .outer t))) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hr => ?_
  have hw := hr.mono fun h => h.1
  rcases (time_after p.shade.cv_birth hw).symm with ht | ⟨t₀, ct⟩
  · have ht : Follows t atTop := by simpa [center] using ht
    obtain ⟨θ, m, c⟩ := p.align ht
    have r := p.shade.ref.world.hor .outer
    have norm := c.fstC.lenC.gt_constC (y₀ := 0.2)
      (lt_trans (by norm_num) (r.len_lift (mem_univ 0) (ne_zero_of_mem_shell m)).1)
    evt [norm, hlate ht (hr.mono fun h => h.2)] with norm proj
    exact ⟨norm, proj.mono (by decide), fun _ => proj⟩
  · have w := p.shade.window .outer ct hw
    have pos := b.gap _ w
    have off : 0.2 < len (tail g₀ z₀ t₀).1 :=
      lt_trans (by norm_num : (0.2 : ℝ) < 0.25) (sub_pos.mp pos)
    have proj := p.shade.projects_fast .outer ct hw (b.rank _ _ w)
    refine Ev.and_iff.mpr ⟨(p.shade.cv_pos _ ct hw).lenC.gt_constC off,
      Ev.and_iff.mpr ⟨proj, Ev.imp_iff.mpr fun h => ?_⟩⟩
    rcases Ev.or_iff.mp h with hg | ht
    · exact (pos.not_ge (p.shade.gap_nonpos ct hw hg)).elim
    · have c : Cv t t₀ := by simpa [center] using ct
      exact p.shade.projects_fast _ ct hw (b.terminal _ ((Cv.constC T).leC c ht))

lemma tested (i : SwingInput g₀ N target drift g h pole μ) :
    Ev (∃ e, Travels g h 0 z (n + 1) 0 e (fastI g h 0 z)) := by
  obtain ⟨e, he, gap, full⟩ := b.late i p.testing
  have hT := p.start.lt_constC b.after
  have hw := hT.mono fun h => h.le
  have first := p.shade.patches .outer p.shade.cv_birth (by simp [center])
    (.all le_rfl) hw hw b.outer
  evt [b.check p full, hT, he.ev (eventually_ge_atTop T), gap, first,
    p.shade.entry p.shade.time p.shade.lifts_fast b.inner] with C hT he gap first entry
  refine ⟨e, entry, hT.trans_le he, gap, first.append hT.le he (.inl fun t ht =>
    (C t ⟨hT.le.trans ht.1, ht.2⟩).2.2 (Or.inr ht.1)), fun t ht => ?_⟩
  obtain ⟨away, rank, proj⟩ := C t ht
  exact ⟨away, rank, fun hg => proj (Or.inl hg)⟩

end Itinerary

lemma prescription {pole₀ : ℝ → Phase 3} (a : Still g₀ both N pole₀)
    (plan : ∀ z, Run g₀ both z → pastLabel g₀ both 0 z = N →
      ∃ target drift, Target g₀ z N target drift) :
    ∃ target drift n, Swing g₀ N target drift n := by
  obtain ⟨x, f, p, exit, tail⟩ := a.short
  obtain ⟨target, drift, b⟩ := plan (f 1) (a.run p exit) (a.label_path p right_line)
  obtain ⟨T, n, c⟩ := itinerary b ⟨a.world, exit⟩ tail
  refine ⟨target, drift, n + 1, b.target_shell, b.drift_shell, b.tangent, ?_⟩
  intro g h pole μ i
  obtain ⟨F, hF, q⟩ := i.fly a p exit
  evt [hF, c.tested q i] with hF test
  obtain ⟨e, testing⟩ := test
  exact ⟨0, x, F, e, hF, testing⟩

lemma still_round {a : Profile} (r : Round a g₀) (hn : N ∈ shell 3) :
    Still g₀ both N (fun _ => throne both N) := by
  let M := r.on .inner
  have kn := ne_zero_of_mem_shell hn
  have seat : throne both N = M.pole N :=
    (M.lift 0 kn).trans (congrArg _ (ang_of_mem hn))
  have d := dir_of_freq (M.pole_freq hn)
  rw [seat]
  refine ⟨r.both, hn, r.periodic, d.trans seat.symm, fun t => ?_⟩
  rw [seat]
  change dir (M.ray 0 t (M.pole N)) = _
  rw [M.pole_ray hn, dir_dil (Real.exp_pos _), d]

end

-- end internal

/-- Choose a sphere from a path with arbitrarily small inner rate;
prescribe a first-order generator drift at a target, securing an escape
in small perturbations (under the hypotheses in `SwingInput`). -/
public theorem ProfilePath.swing {a : ℝ → Profile} {g : ℝ → Pair}
    (ha : ProfilePath a) (hg : ∀ t, Round (a t) (g t))
    (small : ∀ ε > (0 : ℝ), ∃ t, (a t).rate .inner < ε)
    {north} (hn : north ∈ shell 3) :
    ∃ t target drift n, Swing (g t) north target drift n := /-impl-/ by
  obtain ⟨t, plan⟩ := ha.target hg small hn
  exact ⟨t, prescription (still_round (hg t) hn) plan⟩

public theorem Escape.mono {n m} {g h pole}
    (e : Escape n g h pole) (le : n ≤ m) : Escape m g h pole := /-impl-/ by
  obtain ⟨u, x, f, t, p, a⟩ := e
  exact ⟨u, x, f, t, p, { a with
    innerPatches := a.innerPatches.mono le
    outerPatches := a.outerPatches.mono le }⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
