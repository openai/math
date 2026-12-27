module
public import OAI.NumberTheory.BirchSwinnertonDyer.Tx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Mast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Template
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ambient.ConvOn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core

/-! CAT lemmas for the recentering calculation. Restoring the old bottom gives
the distance comparison used to prove nonnegativity of the Busemann function on
capped states (Ad H.2). -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Ad.World.RC

open CAT _root_.Filter Filter

variable {X Y Z : Type*} [MetricSpace X] [CAT0 X] [MetricSpace Y] [CAT0 Y]
    [MetricSpace Z] [CAT0 Z] [CompleteSpace Z]
    {p : X → Y → Z}

/-- Product flow on an isometrically embedded product goes by a direction
in the whole space. -/
theorem jointly (hp : IsTensor p) (D : Direction X) (E : Direction Y) (x : X) (y : Y) :
    ∃ P, D.Pairing E P x y (p x y) p := by
  let o := WithLp.toLp 2 (x,y)
  have := (⟨o⟩ : Nonempty _)
  exact ⟨(D.prod E).push hp.isometry, fun _ _ _ _ => hp.dist_sq .., fun s _ =>
    ((D.prod E).push_flow hp.isometry o s).symm⟩

/-- Abstract signed swap argument. We have a state `x` on the left
and an independent register on the right. The isometries `g` and `v`
on the joint register have certain invariance properties when pairing
`x` respectively with a hot or a cold reference, and exchange
cooling directions as specified below. If `x` has nonnegative Busemann,
then its Busemann is zero and both isometries fix the state resulting
from simultaneous cooling. -/
theorem swap (hp : IsTensor p) {D : Direction X} {E : Direction Y} {a : X} {b : Y}
    {x : X} {t : ℝ} (ht : 0 ≤ t) {g v : Z → Z} (hg : Isometry g) (hv : Isometry v)
    (hb : 0 ≤ D.bus a x)
    (hgx : g (p x b) = p x b)
    (hvx : v (p x (E.flow b t)) = p x (E.flow b t))
    (diag : ∀ s ≥ 0, g (p (D.flow a s) (E.flow b s)) = p (D.flow a s) (E.flow b s))
    (sw : ∀ s ≥ 0, v (g (p a (E.flow b s))) = p (D.flow a s) b) :
    let z := p (D.flow x t) (E.flow b t)
    D.bus a x = 0 ∧ g z = z ∧ v z = z := by
  intro z
  have gz : g z = z := by
    obtain ⟨F,hF⟩ := jointly hp D E a b
    have hM : F.Matches F (p a b) (p a b) g :=
      ⟨hg.dist_eq, fun s hs => by rw [← hF.ray s hs, diag s hs]⟩
    rw [show z = F.flow (p x b) t from (hF.flow _ _ ht).symm, ← hM.flow _ ht, hgx]
  obtain ⟨L,hL⟩ := jointly hp D 0 a b
  obtain ⟨R,hR⟩ := jointly hp 0 E a b
  have hM : R.Matches L (p a b) (p a b) (v ∘ g) :=
    ⟨(hv.comp hg).dist_eq, fun s hs => by
      simp only [← hR.ray s hs, ← hL.ray s hs, Direction.zero_flow, Function.comp_apply, sw s hs]⟩
  let z₀ := p x (E.flow b t)
  have cz : L.bus (p a b) (v z) = -(t * L.speed ^ 2) := by
    rw [show v z = (v ∘ g) z by rw [Function.comp_apply, gz],
      hM.bus, hM.speed_eq, hR.bus, Direction.zero_bus, zero_add, E.bus_flow_self b ht,
      hR.speed_sq, Direction.zero_speed]
    ring
  have cb : L.bus (p a b) z₀ = D.bus a x := by rw [hL.bus, Direction.zero_bus, add_zero]
  have fz : L.flow z₀ t = z := by rw [hL.flow _ _ ht, Direction.zero_flow]
  have fv : L.flow z₀ t = v z :=
    L.saturate_sq (p a b) _ _ ht (by rw [cz, cb]; linarith)
      (by rw [← show v z₀ = z₀ from hvx, hv.dist_eq, ← fz, L.dist_flow z₀ ht, mul_pow])
  rw [← fv, L.bus_flow _ _ ht, cb] at cz
  exact ⟨by linarith, gz, fv.symm.trans fz⟩

/-- Bottom restoration. `r` extends the bottom in the right-hand
register. Use the direction it defines for simultaneous restoration.
A crossing pair `a,a'` has a specified distance profile before resp.
after the crossing time `M`. Then it too is related by bottom
restoration, so we get the desired distance comparison. -/
theorem restore [CompleteSpace Y] (hp : IsTensor p) {r : ℝ → Y} {L : ℝ} (hL : 0 ≤ L)
    (hr : ∀ s ≥ 0, ∀ t ≥ 0, dist (r s) (r t)^2 = (s-t)^2 * L)
    (o : X) (a a' : Z) {M : ℝ} (hM : 0 < M) (k : ℝ)
    (h₁ : dist a a'^2 = M^2 * L)
    (h₂ : ∀ s, 0 ≤ s → s ≤ M → dist a (p o (r s))^2 = k + s^2 * L)
    (h₃ : ∀ s, M ≤ s → dist a' (p o (r s))^2 = k + (s-M)^2 * L)
    (x : X) :
    dist (p x (r M)) a' ≤ dist (p x (r 0)) a := by
  have hy : Ray r (Real.sqrt L) := by
    intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt hL, hr _ hs _ ht]
  obtain ⟨F,hF⟩ := jointly hp 0 hy.dir o (r 0)
  have flow (w : X) {s : ℝ} (hs : 0 ≤ s) : F.flow (p w (r 0)) s = p w (r s) := by
    rw [hF.flow _ _ hs, Direction.zero_flow, hy.dir_flow hs]
  have fsq : F.speed ^ 2 = L := by simp [hF.speed_sq, Real.sq_sqrt hL]
  have ha : 0 ≤ F.bus (p o (r 0)) a := by
    apply F.bus_nonneg_of_sq _ _ hM
    rw [flow o hM.le, h₂ _ le_rfl hM.le, h₂ _ hM.le le_rfl, fsq]
    simp
  have ha' : F.bus (p o (r 0)) a' = -(M * L) := by
    apply F.bus_of_sq _ _ (k + M^2 * L)
    filter_upwards [eventually_ge_atTop M] with s hs
    rw [flow o (hM.le.trans hs), h₃ s hs, fsq]
    ring
  have h : F.flow a M = a' :=
    F.saturate_sq _ _ _ hM.le (by rw [ha', fsq]; linarith) (by rw [fsq, h₁])
  rw [← h, ← flow x hM.le]
  exact F.short ..

end BSD.Ad.World.RC

/-!
# Bottom restoration

Only needed for a distance comparison to a point on the cooling ray.
This step goes down to cloud representatives in order to change
the fresh register to the old bottom.

After restoration, changing to difference coordinates splits the squared
distance into a term for the old state and a term for motion along the ray (Ad
H.2).
-/

noncomputable section
namespace BSD.Ad.World.RC

open H.Row CAT _root_.Filter Filter

variable {A : Slot} [Live A]

/-- Abstract coordinate systems on the square-register:
`r` reads from (X,P), `j` reads from (P,Y), into (X,Y). -/
structure Charts (r j : Reindex (A*A) (A*A)) : Prop where
  left : ∀ i p, (r i p).1 = p.1
  right : ∀ i p, (j i p).2 = p.2
  compat : ∀ i p, ((j i).symm (r i p)).1 = p.2

section
variable (a : Ambient) {r j : Reindex (A*A) (A*A)}
    (h : Charts r j) (ha : a.Rated A)
    {M t c : ℝ} (ht : 0 ≤ t) (hM : 0 < M) (hc : -M ≤ c) (hct : c ≤ t)

include h ha hc hct

private theorem far (s : ℝ) (hs : M ≤ s) :
    dist
        (a.ghz A (-M) c ⊗ₛ a.ghz A (-M) t)
        (r ◂ₛ (a.ghz A (-M) t ⊗ₛ a.ghz A (-s) t))^2 =
      a.rate A / 2 * ((-M - -s)^2 + (c-t)^2) := by
  have hl := a.control_ghzL ha ha le_rfl hc hct j h.right
  have hr : r ◂ₛ (a.ghz A (-M) t ⊗ₛ a.ghz A (-s) t) =
      j ◂ₛ (a.ghz A (-s) t ⊗ₛ a.ghz A (-M) t) := by
    apply (Core.isometry_perm j.symm).injective
    rw [Core.perm_symm_perm, ← Core.ten_swap (a.ghz A (-s) t) (a.ghz A (-M) t),
      ← Core.perm_trans, ← Core.perm_trans]
    exact a.control_ghz ha ha (neg_le_neg hs) (hc.trans hct) le_rfl _
      (fun i p => h.compat i (p.2,p.1))
  rw [← hl, hr, Core.dist_perm, Core.dist_ten_right,
    a.dist_ghz_sq _ hc ((neg_le_neg hs).trans (hc.trans hct))]

include ht hM

omit h ha hc hct ht hM in
/-- Pairing from registers X (with spectator) and P. -/
private def pad {B : Slot} [Live B] (r : Reindex (A*A) (A*A))
    (x : Core a.env (A*B)) (p : Core a.env A) : Core a.env (A*A*B) :=
  r.mul (.refl B) ◂ₛ rotate A B A ◂ₛ (x ⊗ₛ p)

private theorem crossing {B : Slot} [Live B]
    (x : Core a.env (A*B)) (w : Core a.env B) :
    dist (pad a r x (a.ghz A (-M) t)) (a.ghz A (-M) c ⊗ₛ a.ghz A (-M) t ⊗ₛ w) ≤
      dist (pad a r x (a.ghz A 0 t)) (a.ghz A (-M) c ⊗ₛ a.ghz A 0 t ⊗ₛ w) := by
  have hp : IsTensor (pad (B := B) a r) := ⟨fun _ _ _ _ => by
    rw [pad, pad, Core.dist_perm, Core.dist_perm, Core.dist_sq_ten]⟩
  have aux (u p : Core a.env A) :
      pad a r (u ⊗ₛ w) p = r ◂ₛ (u ⊗ₛ p) ⊗ₛ w := by
    unfold pad
    dance
    intros; rfl
  rw [show a.ghz A 0 t = a.ghz A (-0) t by rw [neg_zero]]
  refine restore hp (r := fun s => a.ghz A (-s) t) (L := a.rate A / 2)
    (div_nonneg (a.rate_nonneg _) (by norm_num)) ?_
    (a.ghz A (-M) t ⊗ₛ w) _ _ hM (a.rate A / 2 * (c-t)^2) ?_ ?_ ?_ x
  · intro s hs u hu
    rw [a.dist_ghz_sq _ (by linarith) (by linarith)]
    ring
  · rw [neg_zero, Core.dist_ten_right, Core.dist_ten_left, a.dist_ghz_sq _ ht (hc.trans hct)]
    ring
  · intro s hs hs'
    have hst : -s ≤ t := by linarith
    rw [aux, neg_zero, Core.dist_ten_right,
      a.control_ghz ha ha (neg_le_neg hs') hst le_rfl r h.left,
      Core.dist_sq_ten, a.dist_ghz_sq _ hc (hc.trans hct), a.dist_ghz_sq _ ht hst]
    ring
  · intro s hs
    rw [aux, Core.dist_ten_right, far a h ha hc hct _ hs]
    ring

end

theorem restore_edist {S : World} {r j : Reindex (A*A) (A*A)} (h : Charts r j)
    (ha : S.a.Rated A) {t c : ℝ} (ht : 0 ≤ t) (hc : c ≤ t) (x : S.Space A) :
    let y := S.bare fun _ => S.a.ghz A 0 (S.k * t)
    edist (r ◂ₛ (x ⊗ₛ S.mast A t)) (S.mast A c ⊗ₛ S.mast A t) ≤
      edist (r ◂ₛ (x ⊗ₛ y)) (S.mast A c ⊗ₛ y) := by
  obtain ⟨w,a,hx⟩ := x.represented
  simp only [mast_eq, ten_bare]
  apply le_of_tendsto_of_tendsto
    (((hx.ten_bare _).perm r).edist_lim (S.bare_rep _ w))
    (((hx.ten_bare _).perm r).edist_lim (S.bare_rep _ w))
  filter_upwards [S.eventually_above c, (eventually_gt_atTop 0).filter_mono deep_le] with m hm hm0
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ S.μ_pos.le
  simp only [foot, mul_neg]
  rw [mul_neg] at hm
  exact crossing S.a h ha (mul_nonneg S.k_pos.le ht) (mul_pos S.k_pos (by exact_mod_cast hm0))
    hm (mul_le_mul_of_nonneg_left hc S.k_pos.le) (a m) (w.seat m)

end BSD.Ad.World.RC

end
end OAI.NumberTheory.BirchSwinnertonDyer
