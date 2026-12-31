module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Realized
import OAI.NumberTheory.Langlands.ContactChartReverse
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.ObsBasic

/-!
# An upper prefix bound on the y-active strip (§20 slit coordinates)
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set _root_.Filter _root_.Topology
open ArithmeticIntersections Arith Tower.Level Contact
open scoped Ac NNReal

private lemma cast_mono {K : Type} [TopologicalSpace K] [MeasurableSpace K]
    {I C : Type} {U : UFrame ℕ} {X : ℕ → Stage K I C} (z : Stage.Cast U X)
    {x y : ∀ n, (X n).L} (h : ∀ᶠ n in U.f, x n ≤ y n) : z.map x ≤ z.map y := by
  rw [← sup_eq_right]
  refine (eq_of_le_of_rk_ge le_sup_right ?_).symm
  rw [z.sup_map]
  refine le_of_tendsto_of_tendsto (z.rank _) (z.rank _) ?_
  exact h.mono fun _ hn => rk_mono (sup_le hn le_rfl)

namespace Shoot

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)

variable {A F Y : Light L.K} {s d t : ℝ}

section
variable {e : ℕ → Sector m.μ}

lemma Zoom.uniform_lower (h : m.Zoom e) (ha : s < m.site.toll A) :
    ∀ᶠ n in atTop, (e n).span s ≤ (m.patch (e n) A).fiber m.χ := by
  have b : ∀ᶠ n in atTop, ∀ x ∈ (e n).area, s ≤ A.pr.fiber m.χ x := by
    apply Reel.choose_bound _ (fun n => m.sector_nonempty (e n))
    intro x hx
    obtain ⟨z,a,b⟩ := h.lift x hx
    have t := ((A.pr.fiber_smul_continuous m.χ A.continuous).tendsto _).comp a
    rw [one_smul] at t
    rw [Site.toll,m.fee_vol] at ha
    filter_upwards [t.eventually (le_mem_nhds ha)] with n hn
    rw [b]
    exact hn
  filter_upwards [b] with n hn
  rw [patch, Profile.fiber_restrict _ _ (e n).meas]
  intro x
  by_cases hx : x ∈ (e n).area
  · rw [Sector.span,Arc.spot,indicator_of_mem hx,indicator_of_mem hx]; exact hn x hx
  · rw [Sector.span,Arc.spot,indicator_of_notMem hx,indicator_of_notMem hx]

lemma Zoom.prefix_bound (h : m.Zoom e) (hs : 0 < s) (hd : s ≤ d) (ht : 0 < t)
    (ha : s < m.site.toll A) (hy : t ≤ m.site.toll Y.back) (clear : A.Clears F Y)
    (fit : m.site.Covers d t A) (fit' : m.site.Covers d t F) :
    ∀ᶠ n in atTop, (m.χ.read t).sp (m.cutout (e n) d F) ≤
      (m.χ.read t).sp (m.reel.dial (e n) d s) := by
  filter_upwards [h.uniform_lower m ha] with n hn
  have hd0 := hs.trans_le hd
  have a := m.fits (h.on n) hd0 ht fit
  have a' := m.fits (h.on n) hd0 ht fit'
  refine (m.patch_reverse (e n).tag _ clear a a' ht hy).trans (((drift m.χ).tan.good _).obs.mono ?_)
  rw [((m.hl (e n).tag).arcLaws _).kernel a rfl]
  change _ ≤ (m.arc (e n).tag).kernel _ ((e n).atTime d s)
  rw [Sector.atTime,max_eq_left hs.le,min_eq_left hd]
  apply (((m.hl (e n).tag).arcLaws _).shows (m.χ.endDate a)).kernel_le
  exact ⟨((e n).date hs.le).nonneg, ((e n).date hs.le).measurable,hn⟩

end

variable {m} {I C : Type} [Fintype I] [Fintype C]
    {e : ℕ → I → Sector m.μ} {U : UFrame ℕ} {E : Engine m.site} {w : Shape I} {v : Magazine C} {j : I}

/-- The x-prefix lies in the slit on a broad strip. -/
lemma Strip.prefix_bound (z : m.Strip w v j e U E)
    (r : m.Realized e U E) (i : ExceptOne j) (hs : 0 < s) (hd : s ≤ w i)
    (ha : s < m.site.toll A) (hy : w j ≤ m.site.toll Y.back) (clear : A.Clears F Y)
    (fit : m.site.Covers (w i) (w j) A) (fit' : m.site.Covers (w i) (w j) F) :
    z.axis i s ≤ (z.eye i).slit F := by
  rw [Stage.axis,z.plays,z.real]
  refine cast_mono z.toCast (Filter.Eventually.filter_mono r.fine ?_)
  filter_upwards [(r.zoom i).prefix_bound m hs hd (w.pos j) ha hy clear fit fit'] with n hn
  let l : Line m.reel.σ I C := ⟨w,v,e n⟩
  change (m.reel.play j (l.erase j) _).axis i s ≤ _
  rw [Reel.play_lane _ _ _ ((drift m.χ).tan.good _) i]
  exact OrderHomClass.monotone
    (put m.reel.W (m.χ.read (w j)).ten ((l.erase j).lane i)) hn

variable [HasRoll] [U.CI] [HaveTiltTrick] [RectangleTheory] [JetLevelAPI]
    {ι : Type} {P : UFrame ι} [P.CI] {V : ι → Tray L.K I}
    {M : (E.street P V).Mark} {i : I}

lemma Realized.broad_bound (r : m.Realized e U E)
    (h : E.IsSlit i j F M) (ne : i ≠ j) (hs : 0 < s) (hd : s ≤ w i)
    (ha : s < m.site.toll A) (hy : w j ≤ m.site.toll Y.back) (clear : A.Clears F Y)
    (fit : m.site.Covers (w i) (w j) A) (fit' : m.site.Covers (w i) (w j) F) :
    ((E.street P V).axis i s).val w ≤ M.val w := by
  let z (n) := (r.strip w (V n).v j).some
  let Z := stripLens P z ⟨i,ne⟩
  change (E.film P V w).axis i s ≤ M.val w
  erw [← Z.le,h w fit',Film.Lens.pad,Film.pad_axis]
  simp only [Function.Embedding.refl_apply, Pi.one_apply, TimeGroup.scale_one, one_mul]
  exact Z.Y.mono (.of_forall fun n =>
    Circuit.Clean.cut_mono _ _ ((z n).prefix_bound r ⟨i,ne⟩ hs hd ha hy clear fit fit'))

lemma Realized.bound (r : m.Realized e U E)
    (h : E.IsSlit i j F M) (ne : i ≠ j)
    (ha : w i < m.site.toll A) (hy : w j ≤ m.site.toll Y.back) (clear : A.Clears F Y) :
    M.val w = ⊤ := by
  obtain ⟨d,fd,fd',hd⟩ := ((m.site.eventually_covers (w j) A).and
    ((m.site.eventually_covers (w j) F).and (eventually_ge_atTop (w i)))).exists
  apply top_unique
  rw [← Frame.axis_width ((E.street P V).b w).toFrame i]
  refine ((E.street P V).axis i (w i)).le_widen M i d hd
    (r.broad_bound h ne (w.pos i) ?_ ha ?_ clear ?_ ?_)
  · rwa [Shape.set_self]
  · rwa [Shape.set_other _ _ _ ne.symm]
  · rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm]
  · rwa [Shape.set_self,Shape.set_other _ _ _ ne.symm]

end Shoot
end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
