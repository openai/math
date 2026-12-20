module
public import OAI.NumberTheory.BSD.C04.First.Detection.Patch
public import OAI.NumberTheory.BSD.C04.First.Geometry.Gateway

/-!
# Matrix comparison of raw cuts

This is where we use the analytic input. All claims are for an individual
component and matrix. The source width includes a surcharge r to pay
for the matrix; so we're acting on raw tests at width w+r. In particular
we don't have to fit the raw test into any budget narrower than the target
tape. The raw test at this width maps to the one at width w under the
identity matrix.

* `cast_le`: pointwise upper bound suffices, independently for each point
  and band.
* `le_cast`: a target lower bound using a full grid of tests. The target
  is a single cut for the *original* (pre-spread) box. On each band
  of the spread we will make use of all the source points together,
  i.e. we're bounding a join from below.

Each is proved by the representation calculus for a component. This
lets us calculate annihilators exactly at the internal stages, not
worrying about rank discrepancies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04.First
open C02 Label GeoInj

variable {E : Geo} {b : GRW} {pr : Set Nat.Primes} {K : NF}
variable {ξ : TIndex (Fin b.g) pr} {c : Chart (Fin b.g)} {j : ℕ}
  {A : Tbl (b.coord K) (c.coord K) ℂ} {r w : ℝ}

/-- Raw matrix comparison hypotheses at one component. -/
def Crossing (E : Geo) (ξ : TIndex (Fin b.g) pr) (c : Chart (Fin b.g))
    (j : ℕ) (A : Tbl (b.coord K) (c.coord K) ℂ) (r : ℝ) : Prop :=
  ∃ d : ℝ, r = d / (L j : ℝ)^2 ∧ Bridge E c ξ.1.support ξ.1 d j K A

lemma Crossing.price (hb : Crossing E ξ c j A r) : A.Price K r := by
  obtain ⟨_, rfl, h⟩ := hb
  exact h.price

private lemma Crossing.price' (hb : Crossing E ξ c j A r) (w : ℝ) : A.Price K (w + r - w) := by
  simpa using hb.price

private lemma Crossing.le (hb : Crossing E ξ c j A r) (w : ℝ) :
    w ≤ w + r := le_add_of_nonneg_right hb.price.nonneg

variable {C : ℝ} {B : Box} {z : Tint} {e : ℝ}
variable (H : Hub C (b.scale K) K)

/-- Raw cut at the higher width mapped to the residual tape. -/
def castRaw (E : Geo) (A : Tbl (b.coord K) (c.coord K) ℂ) (r w : ℝ)
    (s : Script (Fin b.g) B) (z : Tint) (e : ℝ) :
    (H.T (c.coord K) w).Cut :=
  (H.act (w + r) w A).map (s.raw E H (w + r) z e)

variable [Hub.RepAPI] [Hub.VDownAPI]
  (hb : Crossing E ξ c j A r)
  {s : Script (Fin b.g) B} (ho : s.Over E z K) (hs : s.Pos)
  (hβ : c.M = 1 ∨ ∀ i k, s.β i = s.β k) (hw : s.spread.Fits w)
  {D : LowerSet (Age (Fin b.g))}
include hb ho hs hβ hw

/-- Upper comparison by the pointwise tests at the image points,
in boxes of the extended thickness. -/
theorem cast_le (hu : s.Upper ξ j e D) {X}
    (hX : ∀ J ∈ s.spread.bands, ∀ x ∈ s.points,
      (H.vdown E (c.layout K) w (s.spread.box J) z (c.act x)).cut D ≤ X) :
    castRaw H E A r w s z e ≤ X := by
  obtain ⟨_, _, hbr⟩ := id hb
  obtain ⟨lo, hi, ε, hlo, -, hε, hmin, hmax, hu⟩ := hu
  simp_rw [castRaw, Script.raw, Script.rawOn, (H.act ..).gc.l_iSup]
  refine iSup₂_le fun J hJ => iSup₂_le fun x hx => le_trans ?_ (hX J hJ x hx)
  have hp := ho.points x hx
  refine ((H.vdown_repr (b.layout K) ((hw J hJ).trans (hb.le w)) ho.field hp _).map
    (hw J hJ) (hb.price' w)).le
    (H.vdown_repr (c.layout K) (hw J hJ) ho.field (c.act_mem _ hp) D) ?_
  intro u h
  obtain ⟨t, hD, hbill⟩ := hu u h.1
  filter_upwards [hbr.steps s.β hβ lo hi hlo hmin hmax ε hε] with n hstep v hv k hk
  exact hstep.lower x hp t v (fun k' hlt =>
    hv k' (hD _ (fun i => ((c.layout K).y_mem _ _ i).1.le) hlt)) k
      ((hs.mem.mp hk).trans_le (hbill x hx))

/-- Lower comparison by a clipped test at a point with all lifts in the script. -/
private theorem point_le_cast
    {S : Finset (Fin b.g)} {m : ℕ} (hl : s.Lower ξ j e D S c.spans m)
    (hu : B.m ≤ w) {p} (hp : ∀ i, p i ∈ Defined E K.field)
    (lift : ∀ x, c.act x = p → x ∈ s.points) :
    (H.vdown E (c.layout K) w B z p).cut (D ⊓ Age.gridClip S c.spans m) ≤
      castRaw H E A r w s z e := by
  obtain ⟨lo, hi, ε, hlo, -, hε, hmin, hmax, hl⟩ := hl
  rw [H.vdown_parts (c.layout K) hu ho.field s.spread.parts hp]
  refine iSup₂_le fun J hJ => ?_
  -- Compare to one band of the raw test
  have hb' : (⟨J, B.h, B.pos⟩ : Box) ≤ s.spread.box J := ⟨le_rfl, s.spread.thick⟩
  have hw' := (Box.m_mono hb').trans (hw J hJ)
  have hc : (H.act (w + r) w A).map (s.rawOn E H (w + r) z J e) ≤
      castRaw H E A r w s z e :=
    (H.act ..).gc.monotone_l (le_iSup₂_of_le J hJ le_rfl)
  refine le_trans ((H.vdown_repr (c.layout K) hw' ho.field hp _).le_of
    ((Script.represents_rawOn H ho ((hw J hJ).trans (hb.le w)) e).map (hw J hJ) (hb.price' w))
    hb' (by exact fun _ h => h) ?_) hc
  -- Annihilator comparison at any relevant age
  intro u h
  obtain ⟨_, _, hbr⟩ := hb
  obtain ⟨t, hD, hbill⟩ := hl u h
  filter_upwards [hbr.steps s.β hβ lo hi hlo hmin hmax ε hε] with n hstep v hv k hk
  refine hstep.upper p hp (fun x hx => ho.points x (lift x hx)) t v ?_ k (hD _ hk.1 hk.2)
  intro x he k' hlt
  exact hv x (lift x he) k' (hs.mem.mpr (hlt.trans_le (hbill x (lift x he))))

/-- Lower comparison by a test at given marked labels. -/
theorem le_cast {S : Finset (Fin b.g)} {m : ℕ}
    (hl : s.Lower ξ j e D S c.spans m)
    (hD : Age.DependsOn D S) (hu : B.m ≤ w) (hm : 0 < m)
    {G} (hf : Fills S m G) (hg : AllIn G (Defined E K.field))
    (lift : lifts c G ⊆ s.points)
    {p} (hp : ∀ i, p i ∈ Defined E K.field) (hpg : ∀ i ∈ S, p i ∈ G i) :
    (H.vdown E (c.layout K) w B z p).cut D ≤ castRaw H E A r w s z e := by
  rw [grid_fill H (c.layout K) hu ho.field hg hp hD hm hf hpg]
  refine iSup_le fun y => ?_
  have hy := y.point_mem hpg
  exact point_le_cast H hb ho hs hβ hw hl hu (fun i => hg i _ (hy i))
    (fun x hx => lift (mem_lifts.mpr (hx.symm ▸ hy)))

/-- With an unmodified box and common target test at all image points. -/
theorem cast_le_same (h : s.Upper ξ j e D) (hsame : s.spread = Spread.same B)
    {S} (hD : Age.DependsOn D S)
    {p} (hp : ∀ i, p i ∈ Defined E K.field)
    (hloc : ∀ x ∈ s.points, ∀ i ∈ S, c.act x i = p i) :
    castRaw H E A r w s z e ≤ (H.vdown E (c.layout K) w B z p).cut D := by
  refine cast_le H hb ho hs hβ hw h fun J hJ x hx => ?_
  have he : s.spread.box J = B := by
    rw [hsame] at hJ ⊢
    obtain rfl : J = B.band := Finset.mem_singleton.mp hJ
    rfl
  rw [(H.vdown_congr _ (hw J hJ) ho.field (c.act_mem _ (ho.points x hx)) hp (hloc x hx) hD), he]

theorem patch_le_cast {S : Finset (Fin b.g)} {T : ℝ}
    (hl : s.Lower ξ j e (patchTest S j T) S c.spans (L j ^ 3))
    (hu : B.m ≤ w)
    {G} (hf : Fills S (L j ^ 3) G) (hg : AllIn G (Defined E K.field))
    (lift : lifts c G ⊆ s.points) :
    patch H (c.layout K) E w B z S G j T ≤ castRaw H E A r w s z e :=
  iSup_le fun x => le_cast H hb ho hs hβ hw hl (patchTest_dep ..)
    hu (pow_pos (L_pos j) _) hf hg lift (hg.point x) x.point_mem

end OAI.NumberTheory.BSD.C04.First
