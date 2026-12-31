module

public import OAI.NumberTheory.Langlands.BlochKato.Movie.Projected
public import OAI.NumberTheory.Langlands.BlochKato.Theater.Dew
public import OAI.NumberTheory.Langlands.BlochKato.SR.Reprise
public import OAI.NumberTheory.Langlands.BlochKato.SR.WordRack
import OAI.NumberTheory.Langlands.BlochKato.Cal.Restrict
import OAI.NumberTheory.Langlands.BlochKato.PermitTurn
import Mathlib.Tactic.Positivity

/-!
# Schedule SR leases
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {R : Theater B.C S}

/-- Forget the constraint on a supply. -/
lemma SupplyOn.forget {On} (h : SupplyOn B S On) : Supply B S := by
  obtain ⟨C,hC,a⟩ := h
  refine ⟨C,hC,fun ζ e l => ?_⟩
  obtain ⟨T,s,p,w,r,_⟩ := a ζ e l
  exact ⟨T,s,p,w,r⟩

private lemma tiny_lease (B : Movie K n m) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ L : ℝ, 0 < L ∧ 100 * overhang B * L ≤ 1 ∧ 2 * mass n m * L ≤ ζ := by
  obtain ⟨u, hu, au⟩ := exists_gt (max 0 (100 * overhang B)) |>.imp fun u h =>
    And.intro (lt_of_le_of_lt (le_max_left ..) h) (lt_of_le_of_lt (le_max_right ..) h)
  have : 0 < mass n m := by unfold mass; positivity
  let L := min (1/u) (ζ/(2*mass n m))
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right au.le hL.le).trans
      ((le_div_iff₀' hu).mp (min_le_left ..))
  · exact (le_div_iff₀' (by positivity : 0 < 2 * mass n m)).mp (min_le_right ..)

/-- Using calibration at positive widths and reflection of grants, schedule a lease task. -/
lemma schedule (c : Cast B)
    (proj : B.Projected S R (speed n))
    (dew : R.Dew) (split : ∀ k, (R k).SplitOK) :
    SupplyOn B S (fun T => ∀ i, T.E i = R (T.k i)) := by
  obtain ⟨r, permit⟩ := proj.permit
  have radius := (permit 0).1.radius_pos
  let price := 100 / r B.d
  have price_pos : 0 < price := div_pos (by norm_num) (radius _)
  refine ⟨price, price_pos, ?_⟩
  intro ζ hζ l
  let w := min 1 ζ
  have hw : 0 < w := lt_min one_pos hζ
  obtain ⟨L, hL, small, fee⟩ := tiny_lease B hw
  let t := max B.d l
  obtain ⟨I,U,k,pick,a,tests,pos⟩ :=
    (proj.acquire (c.pattern_valid t)).eventually (Filter.eventually_gt_atTop 0)
  choose q grant using fun i => (permit _).1.grants (pos i) hL (hidden_free B (k i))
  let T : Screen B S := {
    cast := c
    top := t
    I := I
    U := U
    k := k
    E := fun i => R (k i)
    pick := pick
    loom := a
    rig := q
    d := r t * L / 2
    price := price
    ζ := w
  }
  refine ⟨T, ?_, le_rfl, min_le_right .., le_max_right .., fun _ => rfl⟩
  have fine (o) (i) : (T.view o i).Fine := by
    cases o
    · exact proj.fine _
    · exact proj.flip _
  have run : T.Running := {
    pat := tests
    positive := pos
    rate := fun i => proj.rate (pos i)
    split := fun i => (proj.fine (k i)).split
    sound := fun o i => (fine o i).toSound
    rel := fun o i => ⟨(fine o i).law_rel, (fine o i).prism_rel⟩
    axis := fun o i b _ hp => ⟨(fine o i).law_axis b hp, (fine o i).prism_axis b hp⟩
    ray := fun o i _ _ hp ht => ⟨(fine o i).law_ray hp ht, (fine o i).prism_ray hp ht⟩
    rich := ⟨k, tests.wide⟩
    colors := le_max_left ..
    d_pos := half_pos (mul_pos (radius _) hL)
    price_pos := price_pos
    ζ_nonneg := hw.le
  }
  have lease : T.Lease r L := {
    toRunning := run
    fresh := by
      rintro (_|_) i
      · exact dew.fresh (k i)
      · exact dew.flip_fresh (k i)
    permit := by
      rintro (_|_) i
      · exact (permit (k i)).1
      · exact (permit (k i)).2
    grant := by
      rintro (_|_) i
      · exact grant i
      · exact (grant i).flip (B.C.score_valid S _).toSound
    small := small
    fee := fee
    thick := le_of_eq (mul_div_cancel₀ (r t * L) (by norm_num : (2:ℝ) ≠ 0))
    cheap := le_rfl
    white := min_le_left ..
    pos := hL
  }
  refine ⟨⟨_,_,lease⟩, ?_, ?_⟩
  · rintro (_|_) i
    · exact dew.hyd (k i)
    · exact dew.flip (k i)
  · rintro (_|_) i
    · exact split (k i)
    · exact (split (k i)).flip

/-- SR book with mounted chambers on the actual Theater engines. -/
theorem cast_repertory (re : Reprise)
    (c : Cast B) (proj : B.Projected S R (speed n))
    (dew : R.Dew) (split : ∀ k, (R k).SplitOK)
    {b : ℝ} (sr : B.SR S b) :
    Repertory (R := c.music S) Device.Ripe ((m : ℝ)/n)
      (Mounted (fun T : Screen B S => ∀ i, T.E i = R (T.k i))) :=
  re B S c _ sr (schedule c proj dew split)

end OAI.NumberTheory.Langlands.BlochKato.SR
