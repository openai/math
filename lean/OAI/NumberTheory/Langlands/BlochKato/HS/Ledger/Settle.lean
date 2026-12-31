module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger
public import OAI.NumberTheory.Langlands.GridAPI
import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load.Shift
import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Pack.Shield

/-!
# Ledger theorem

Completion from regular flags with separate degree recovery. Images are
characterized by balls at all loads and centers (Trace miss bound). The
radii can be made arbitrarily small, since at weights (t,t) and coincident
center the square radius is controlled by products of Moreau gains.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

open _root_.Filter Topology

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]

private def radius (R : Ledger L H) (a b : ℝ) (x y) :=
  4 * miss R.pair a b x y *
    (above R.pair R.c a b x + miss R.pair a b x y / (a*b))

private lemma small_limit (R : Ledger L H) {y} (hy : y ∈ R.pair.dom) :
    Tendsto (fun t => radius R t t y y) (𝓝[>] 0) (𝓝 0) := by
  let f := R.pair.mix 1 1
  have j := f.tendsto_M_zero hy
  have p := R.pair.h.tendsto_M_zero hy.1
  have q := R.pair.v.tendsto_M_zero hy.2
  have u : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have g := j.sub_const (f y)
  have h := (g.const_mul 4).mul ((((j.sub p).sub q).sub (u.mul_const R.c)).add g)
  rw [sub_self, mul_zero,zero_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [f,radius,miss,above,DegreePair.surplus]
  have e := R.pair.M_mix_scale ht one_pos one_pos y
  rw [mul_one] at e
  rw [e, R.pair.mix_apply ht ht, R.pair.mix_apply one_pos one_pos, dist_self]
  field_simp
  ring

private lemma small (R : Ledger L H) {y} (hy : y ∈ R.pair.dom) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ radius R t t y y < (ε/2)^2 := by
  have h := (small_limit R hy).eventually
    (gt_mem_nhds (show (0:ℝ)<(ε/2)^2 by positivity))
  exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and h).exists

private lemma tendsto_radius {R : Ledger L H} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x)
    {ι : Type} {u : ι → Score2 L} {l : Filter ι} {y}
    (hu : Tendsto u l (𝓝 y))
    (hh : Tendsto (fun i => R.pair.h (u i)) l (𝓝 (R.pair.h y)))
    (hv : Tendsto (fun i => R.pair.v (u i)) l (𝓝 (R.pair.v y))) :
    Tendsto (fun i => radius R a b x (u i)) l (𝓝 (radius R a b x y)) := by
  have m : Tendsto (fun i => miss R.pair a b x (u i)) l (𝓝 (miss R.pair a b x y)) := by
    simp only [miss,R.pair.mix_apply ha hb]
    exact (tendsto_const_nhds.sub ((hh.const_mul _).add (hv.const_mul _))).add
      (((tendsto_const_nhds.dist hu).pow 2).div_const 2)
  exact (m.const_mul 4).mul ((m.div_const _).const_add _)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def Settles (R : Ledger L H) (y : Score2 L) (v : H) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ x,
    dist v (layer R.d (joint R.pair a b x))^2 ≤ radius R a b x y

private lemma Settles.dist {R : Ledger L H} {y z} {v w}
    (h : Settles R y v) (k : Settles R z w)
    {ε} (he : 0 < ε) {t} (ht : 0 < t) {x}
    (hy : radius R t t x y < (ε/2)^2) (hz : radius R t t x z < (ε/2)^2) :
    dist v w < ε := by
  have a := lt_of_pow_lt_pow_left₀ 2 (half_pos he).le ((h t t ht ht x).trans_lt hy)
  have b := lt_of_pow_lt_pow_left₀ 2 (half_pos he).le ((k t t ht ht x).trans_lt hz)
  exact (dist_triangle_right v w _).trans_lt ((add_lt_add a b).trans_eq (add_halves _))

private lemma Settles.unique {R : Ledger L H} {y} {v w}
    (h : Settles R y v) (k : Settles R y w) (hy : y ∈ R.pair.dom) : v = w := by
  apply dist_eq_zero.mp
  by_contra! e
  have p := dist_nonneg.lt_of_ne (Ne.symm e)
  obtain ⟨_,ht,r⟩ := small R hy p
  exact lt_irrefl _ (h.dist k p ht r r)


variable [CompleteSpace H] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

private lemma regular {R : Ledger L H} (hR : R.Valid)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {y} (hy : (R.pair.mix a b).Regular y) :
    Settles R y (layer R.d y) := by
  intro c d hc hd x
  let P : Load L H := ⟨R,⟨c,hc.le⟩,⟨d,hd.le⟩,hc,hd,hR⟩
  have h := hR.reserve.error
  exact P.gap x y ((h.regular_iff hc hd).mpr ((h.regular_iff ha hb).mp hy))

private lemma exists_payment {R : Ledger L H} (hR : R.Valid)
    {y} (hy : y ∈ R.pair.dom) : ∃ v, Settles R y v := by
  let f := R.pair.mix 1 1
  let l := 𝓝[>] (0:ℝ)
  have e : ∀ᶠ i in l, Settles R (f.prox i y) (layer R.d (f.prox i y)) := by
    filter_upwards [self_mem_nhdsWithin] with i hi
    exact regular hR one_pos one_pos (f.regular_prox hi y)
  have h := hR.reserve.error
  have r := fun a b ha hb x => tendsto_radius (R := R) (a := a) (b := b) ha hb x
    (f.tendsto_prox_zero hy)
    (h.tendsto_h one_pos one_pos (subset_closure hy) hy.1)
    (h.tendsto_v one_pos one_pos (subset_closure hy) hy.2)

  have c : Cauchy (map (fun i => layer R.d (f.prox i y)) l) := by
    rw [Metric.cauchy_iff]
    refine ⟨by infer_instance, fun ε he => ?_⟩
    obtain ⟨t,ht,b⟩ := small R hy he
    have q := (r t t ht ht y).eventually (gt_mem_nhds b)
    refine ⟨_, image_mem_map (e.and q), ?_⟩
    rintro _ ⟨i,⟨hi,bi⟩,rfl⟩ _ ⟨j,⟨hj,bj⟩,rfl⟩
    exact hi.dist hj he ht bi bj
  have hv : Tendsto (fun i => layer R.d (f.prox i y)) l (𝓝 _) := c.le_nhds_lim
  refine ⟨(map (fun i => layer R.d (f.prox i y)) l).lim, fun a b ha hb x => ?_⟩
  exact le_of_tendsto_of_tendsto ((hv.dist tendsto_const_nhds).pow 2) (r a b ha hb x)
    (e.mono fun _ hi => hi a b ha hb x)


private lemma finish (R : Ledger L H) (hR : R.Valid) : ∃ w, R.Extension w := by
  have pay (x) : ∃ v, x ∈ R.pair.dom → Settles R x v := by
    by_cases h : x ∈ R.pair.dom
    · obtain ⟨_,e⟩ := exists_payment hR h; exact ⟨_,fun _ => e⟩
    exact ⟨0,fun hx => (h hx).elim⟩
  choose w hw using pay
  have eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x)
      (hx : (R.pair.mix a b).Regular x) : w x = layer R.d x :=
    (hw x hx.choose_spec.mem).unique (regular hR ha hb hx) hx.choose_spec.mem
  have ej (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x) :
      w (joint R.pair a b x) = layer R.d (joint R.pair a b x) :=
    eq a b ha hb _ ((R.pair.mix a b).regular_prox one_pos x)
  refine ⟨w, ?_, ?_, ⟨hR.reserve, ?_, ?_⟩, Pack.shield R hR w eq⟩
  · intro n C hc s hs
    let P : Load L H := ⟨R,1,1,one_pos,one_pos,hR⟩
    rw [eq P.a P.b P.ap P.bp _ (P.point_regular C hc hs)]
    exact layer_point C hs hR.d_bot
  · intro ι u l x hx he hu hh hv
    refine Metric.tendsto_nhds.mpr fun ε heps => ?_
    obtain ⟨t,ht,k⟩ := small R hx heps
    filter_upwards [he, (tendsto_radius ht ht x hu hh hv).eventually (gt_mem_nhds k)]
      with i hi ki
    exact (hw _ hi).dist (hw _ hx) heps ht ki k
  · intro a b ha hb x y hy
    rw [ej a b ha hb]
    exact hw y hy a b ha hb x
  · intro a b ha hb
    let P : Load L H := ⟨R,⟨a,ha.le⟩,⟨b,hb.le⟩,ha,hb,hR⟩
    rw [show w ∘ joint R.pair a b = layer R.d ∘ joint R.pair a b from
      funext (ej a b ha hb)]
    intro n
    exact P.energy

end OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

public theorem theorem_of_gridAPI
    [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}] : Theorem :=
  fun R hR => finish R hR
