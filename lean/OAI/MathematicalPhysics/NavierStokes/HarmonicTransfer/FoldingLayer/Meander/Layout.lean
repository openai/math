module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Strip
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Patch


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

open Long Function

def Z : 𝓡 := 3.8

lemma Z_fat : Fat Z := by
  have l : 3 ≤ Z := by norm_num [Z]
  have u : Z ≤ 4 := by norm_num [Z]
  refine ⟨?_, ?_, ?_⟩ <;> ctrop [l, u]

namespace Slot

variable {p : Pillow} {d o i ν : 𝓡} (s : Slot p d o i)
variable (hν : Aspect s.τ ν) {x y c : Plane} {U V : Zone}

/-! ## Sizes -/

section
include s

lemma J : Fat p.J := ⟨s.good.J_pos, s.good.J_bdd, s.good.J_fat⟩

lemma size : Fat d := ⟨s.d_pos, by ctrop [s.d_pos, s.d_small], s.d_fat⟩

lemma inner_norm : ‖i‖ = 1 := by
  refine le_antisymm (Limited.norm (by actrop [s.inner_small])) ?_
  simpa using VScale.le.norm (v := .poly) s.inner_poly

lemma sep (j k : Node) (n : j ≠ k) : 1/4 + 1/4 ≤ rad (j.pin-k.pin) := by
  have ne : j.pin ≠ k.pin := fun e =>
    n ((j.pinBox s.width).unique (e.symm ▸ k.pinBox s.width) s.width)
  exact le_trans (by norm_num) ((j.center.sub k.center).rad (sub_ne_zero.mpr ne))

lemma board_small (m : Mark o i x) : cmag (d • p.proj x) ≤ 1/4 := by
  have l := s.good.inside (m.not_deck s.outer_pos)
  have lt := le_of_sq_le_sq (a := rad (p.proj x)) (by simpa [sq_rad] using l.le) zero_le_one
  apply (cmag_le_rad _).trans
  rw [rad_smul, abs_of_pos s.d_pos]
  exact (mul_le_of_le_one_right s.d_pos.le lt).trans (s.d_small.trans (by norm_num))

end

/-! ## Representatives -/

lemma noDeck (hx : U.Box s.τ (screen s.t x)) : ¬ Deck x := by
  rw [← s.iterate.deck]
  exact (hx.strip s.width).noDeck

/-- Clearance from all centers (at scale r). -/
def ClearOf (r : 𝓡) (x : Plane) := ∀ c, Center c → r ≼ₐ rad (x-c)

lemma screen_clear {r} (h : ClearOf r x) : ClearOf r (screen s.t x) := by
  intro z cz
  obtain ⟨y, rfl⟩ := s.iterate.bij.2 z
  rw [← map_sub]
  ctrop [h y ((s.iterate.center y).mp cz), (s.iterate.size (x-y)).2]

lemma rep (m : Mark o i x) :
    ∃ y, ∃ U : Zone, U.Box s.τ (screen s.t y) ∧ Orb x y ∧ ClearOf i y := by
  obtain ⟨y, n, e, U, u⟩ := s.representative ((s.marked m).trans s.le)
  have r : Orb x y := (s.good.fiber (m.not_deck s.outer_pos) n).mp e.symm
  refine ⟨_, _, u, r, fun c hc => ?_⟩
  obtain ⟨z, h, eq⟩ := r.shift c
  rw [rad_sub_rev, ← eq, rad_sub_rev]
  ctrop [s.inner_pos, m.center (h.center hc)]

lemma signed (h : Orb x y) :
    ∃ σ : 𝓡, |σ| = 1 ∧ ∀ v, Orb v (y + σ • (v-x)) := by
  rcases h with h | h
  · exact ⟨1, abs_one, fun v => .inl (by rw [one_smul]; convert h using 1; abel)⟩
  · exact ⟨-1, by simp, fun v => .inr (by rw [neg_one_smul]; convert h using 1; abel)⟩

/-! ## The raw layout -/

def graph (ν : 𝓡) (y z : Plane) : Prop :=
  ∃ x, ∃ U : Zone, U.Box s.τ (screen s.t x) ∧ p.proj x = y ∧ z = U.map ν (screen s.t x)

/-- Before smoothings and physical scaling. On the part covered by
our atlas, this is prescribed (`raw_eq`); no constraints elsewhere. -/
def raw (ν) (y) := Classical.epsilon (s.graph ν y)

include hν

lemma fiber (hx : U.Box s.τ (screen s.t x)) (hy : V.Box s.τ (screen s.t y)) :
    U.map ν (screen s.t x) = V.map ν (screen s.t y) ↔ p.proj x = p.proj y := by
  rw [hx.fiber hy hν, ← map_sub, ← map_add, s.iterate.deck, s.iterate.deck,
    s.good.fiber (s.noDeck hx) (s.noDeck hy)]

lemma raw_eq (hx : U.Box s.τ (screen s.t x)) :
    s.raw ν (p.proj x) = U.map ν (screen s.t x) := by
  have w : ∃ z, s.graph ν (p.proj x) z := ⟨_, x, U, hx, rfl, rfl⟩
  obtain ⟨y, V, hy, e, v⟩ := Classical.epsilon_spec w
  exact v.trans ((s.fiber hν hy hx).mpr e)

lemma inj : InjOn (s.raw ν) (region s.b) := by
  intro x hx y hy e
  obtain ⟨x, -, rfl, U, l⟩ := s.representative hx
  obtain ⟨y, -, rfl, V, r⟩ := s.representative hy
  rw [s.raw_eq hν l, s.raw_eq hν r] at e
  exact (s.fiber hν l r).mp e

lemma raw_clear {r} (hx : U.Box s.τ (screen s.t x))
    (h : ClearOf r x) (l : Limited r) :
    ClearOf r (s.raw ν (p.proj x)) := by
  intro z cz
  rw [s.raw_eq hν hx]
  ptrop [hx.clearance hν cz l (by ptrop [s.screen_clear h z cz])]

lemma raw_regular (hx : U.Box s.τ (screen s.t x)) (cx : Clear x) :
    Chart (s.raw ν) (p.proj x) (-p.J⁻¹) := by
  have l : Limited x := by ptrop [(hx.strip s.width).limited, (s.iterate.size x).2]
  have a := s.iterate.chart l
  have b := a.then (hx.chart hν (s.screen_clear cx))
  have c : Chart p.proj x p.J := ⟨s.good.avr cx, s.good.area cx.not_center⟩
  refine c.descend s.J.unit ((b.congJac (by field_simp [s.J.ne])).congr ?_)
  filter_upwards [a.av.tendsto.eventually hx.eventually] using fun _ => s.raw_eq hν

omit hν

/-! ## At a branch point

Local model from bud coordinates to screen coordinates. We pinch the
bud horizontally by a factor of −1/2. Now the pinched-bud map and
the other map (corner after linear screen map) have the same signed
area factor off the center, and the same fibers.
-/

def pinch := diag (-1/2) 1

lemma pinch_bij : Bijective pinch :=
  (diag_action (a := -1/2) (b := 1) (by simp) (by simp)).bij

lemma pinch_chart (hx : Limited x) : Chart pinch x (-1/2) :=
  (diag_chart (by actrop) limited_one hx).congJac (mul_one _)

def seed (x) := pinch (bud x)

lemma seed_onto : Surjective seed := pinch_bij.2.comp bud_onto

lemma seed_fiber : seed x = seed y ↔ x = y ∨ x = -y :=
  ⟨fun h => bud_fiber (pinch_bij.1 h),
    by rintro (rfl|rfl) <;> simp [seed, bud_neg]⟩

lemma seed_fat (hx : Fat (rad (seed x))) : Fat (rad x) := by
  rw [← rad_bud]
  unfold seed pinch diag at hx
  generalize bud x = z at *
  cases z
  refine ⟨?_, ?_, ?_⟩ <;> ptrop [hx.pos, hx.2]

lemma seed_chart (hx : Fat (rad x)) : Chart seed x (-1) :=
  let a := AvRegAt.id ((limited_iff_rad x).mpr hx.2.1)
  let c : Chart bud x 2 :=
    ⟨((Asymptotic.AvRegAt.rad a hx.unit).div (Asymptotic.AvRegAt.rsq a)
      (by ptrop [hx.unit])).smul (Asymptotic.AvRegAt.cmul a a), jac_bud (rad_pos.mp hx.pos)⟩
  (c.then (pinch_chart c.limited)).congJac (by norm_num)

lemma seed_hom {r : 𝓡} (hr : 0 < r) (x) : seed (r • x) = r • seed x := by
  simp [seed, bud_smul hr, pinch, diag, mul_left_comm]

/-- Transfer map from pinched bud to screen. -/
def cone (ν) (j : Node) (z : Plane) :=
  edgeCore j.side ν (screen s.t (invFun seed z))

lemma cone_eq (ν j x) :
    s.cone ν j (seed x) = edgeCore j.side ν (screen s.t x) := by
  unfold cone
  rcases seed_fiber.mp (rightInverse_invFun seed_onto (seed x)) with e | e
  · rw [e]
  · rw [e, map_neg, edgeCore_neg]

include hν

lemma cone_ok (j) : Cone (s.cone ν j) where
  inj := by
    intro x y
    obtain ⟨x, rfl⟩ := seed_onto x
    obtain ⟨y, rfl⟩ := seed_onto y
    rw [cone_eq, cone_eq, seed_fiber]
    exact fun e => (edgeCore_inj hν.aspect.pos e).imp (fun g => s.iterate.bij.1 g)
      (fun g => s.iterate.bij.1 (by rwa [map_neg]))
  hom hr x := by
    rcases hr.eq_or_lt with rfl | l
    · simpa [seed, pinch, diag, bud_zero, edgeCore, Corner.zero] using! s.cone_eq ν j 0
    obtain ⟨x, rfl⟩ := seed_onto x
    rw [← seed_hom l, cone_eq, cone_eq, map_smul]
    rw [edgeCore, edgeCore, Corner.homogeneous l, smul_comm]
  chart {x} hx := by
    obtain ⟨x, rfl⟩ := seed_onto x
    have f := seed_fat hx
    have a := s.iterate.chart ((limited_iff_rad x).mpr f.2.1)
    refine (seed_chart f).descend (by ctrop) ?_
    simp_rw [cone_eq]
    exact a.then (edgeCore_chart j.side hν.aspect a.limited (by ptrop [f.unit, s.iterate.size x]))

omit hν in
lemma bud_near {c} {P : Plane → Prop} (ev : ∀ᶠ x in aNhd c, P (bud (x-c))) :
    ∀ᶠ z in aNhd 0, P z := by
  obtain ⟨r, hr, h⟩ := (rad_basis c).eventually_iff.mp ev
  filter_upwards [rad_basis_zero.mem_of_mem hr] with z hz
  obtain ⟨y, rfl⟩ := bud_onto z
  have l : rad ((y+c)-c) < r := by rw [add_sub_cancel_right, ← rad_bud]; exact hz
  simpa using h l

/-- Exact raw formula in a bud chart. -/
lemma raw_cone {k} {j : Node} (dk : Deck (c - pin k)) (e : screen s.t c = j.pin) :
    ∀ᶠ z in aNhd 0, s.raw ν (p.budChart k z) = j.pin + s.cone ν j (pinch z) := by
  apply bud_near (c := c)
  have lc : Limited c := by ptrop [e, j.pin_lim, s.iterate.size c]
  have a := (s.iterate.chart lc).av.tendsto
  rw [e] at a
  filter_upwards [a.eventually (j.pinBox s.width).eventually,
    (rad_basis c).mem_of_mem s.good.size_above] with x b l
  rw [← s.good.chart_bud dk l, s.raw_eq hν (U := .turn j) b, ← seed, s.cone_eq, map_sub, e]
  rfl

/-! ## Regularity after patching -/

variable {K T : Plane → Plane}

lemma patched_chart (w : Patchwork Node.pin (s.cone ν) Finset.univ (i^2) K T)
    {y} (hy : y ∈ region s.b) :
    Chart (fun z => K (s.raw ν z)) y (-p.J⁻¹) := by
  obtain ⟨x, -, rfl, U, hx⟩ := s.representative hy
  by_cases cx : Clear x
  · have f := s.raw_regular hν hx cx
    have g := w.away _ f.limited fun j _ => s.raw_clear hν hx cx limited_one _ j.center
    exact (f.then g).congJac (one_mul _)

  -- Identify the branch point and corresponding turn.
  obtain ⟨c, cc, n⟩ := near_of_not_clear cx
  have near : screen s.t x ≈ₛ screen s.t c := by
    rw [anear_iff_rad, ← map_sub]; ptrop [n, s.iterate.size (x-c)]
  have b := near.symm.mem hx.eventually
  obtain ⟨k, dk⟩ := cc.cases.resolve_left (s.noDeck b)
  obtain ⟨j, -, e⟩ := b.center s.width ((s.iterate.center c).mpr cc)

  -- Descend via the bud chart.
  have r := n.mem ((rad_basis c).mem_of_mem s.good.size_above)
  rw [s.good.chart_bud dk r]
  let z := bud (x-c)
  have rz : rad z < p.size := (rad_bud _).trans_lt r
  have nz : z ≈ₛ 0 := by
    rw [anear_iff_rad, sub_zero, rad_bud]
    rwa [← anear_iff_rad]
  have budChart : Chart (p.budChart k) z (p.J/2) :=
    ⟨s.good.bud_avr k rz, s.good.bud_area k rz⟩
  apply budChart.descend (s.J.div fat_two).unit
  have np : pinch z ≈ₛ 0 := by unfold pinch diag; ptrop [nz]
  have a := (pinch_chart (show Limited z by ptrop [nz])).then
    (w.cone j (Finset.mem_univ _) _ np)
  refine (a.congJac (by field_simp [s.J.ne])).congr ?_
  rw [nz.aNhd_eq]
  filter_upwards [s.raw_cone hν dk e] using fun _ => congrArg K

/-! ## Reading the map on markings -/

/-- Read the germ from a single zone, even at a seam.
The entering tangent becomes nearly vertical. -/
lemma inspect (m : Mark o i x) {b : 𝓡} (hb : |b| ≤ 1/4) :
    ∃ (U : Zone) (X : Plane → Plane) (k w : 𝓡), U.Box s.τ (X x) ∧ ClearOf i (X x) ∧
      Fat |k| ∧ |w| ≤ 1 ∧ HasRegularDerivAlongAt x (eu + b • ev) X (k • (w, 1)) ∧
      ∀ᶠ v in 𝓝 x, s.raw ν (p.proj v) = U.map ν (X v) := by
  obtain ⟨y, U, hy, r, c⟩ := s.rep m
  obtain ⟨σ, hσ, g⟩ := signed r
  let X v := screen s.t (y + σ • (v-x))
  have e : X x = screen s.t y := by simp [X]
  let a := screen s.t (eu + b • ev)
  obtain ⟨f, l⟩ : Fat a.2 ∧ |a.1| ≤ a.2 := s.iterate.tangent hb
  have j : HasRegularDerivAlongAt x (eu + b • ev) X ((σ*a.2) • (a.1/a.2, 1)) := by
    refine (((HasRegularDerivAlongAt.const y).add
      ((HasRegularDerivAlongAt.id.sub (.const x)).const_smul σ)).clm (screen s.t)).of_eq ?_
    rw [sub_zero, zero_add, map_smul, mul_smul]
    congr 1
    exact Prod.ext (mul_div_cancel₀ _ f.ne).symm (mul_one _).symm
  refine ⟨U, _, _, _, by rwa [e], e.symm ▸ s.screen_clear c,
    by rwa [abs_mul, hσ, one_mul, abs_of_pos f.pos],
    by rwa [abs_div, abs_of_pos f.pos, div_le_one f.pos], j, ?_⟩
  have t := j.reg.diff.continuousAt.tendsto.mono_right (nhds_le_aNhd _)
  rw [e] at t
  filter_upwards [t.eventually hy.eventually] with v b
  rw [(g v).map s.good.toLocal]
  exact s.raw_eq hν b

/-- Fine smoothing radius squarely in the vacancy. -/
lemma vacancy (m : Mark o i x) (j : Node) :
    i^2 ≤ rad (s.raw ν (p.proj x) - j.pin) := by
  obtain ⟨y, U, hy, r, c⟩ := s.rep m
  rw [r.map s.good.toLocal]
  have l := s.raw_clear hν hy c (by actrop [s.inner_small]) _ j.center
  ptrop [l, s.inner_pos, s.inner_small]

/-! ## Implementation -/

variable {C : Plane → Plane}

/-- Unit scale. Paint with diagonal factors `(-u,v)`, chosen to
recover area. Allow an arbitrary compact correction C to screen geometry.
The raw map is first regularized by postcomposition with K to allow
ordinary disk extension; postcomposition with T returns to raw on marks. -/
lemma extend_raw {u v} (hu : Fat u) (hv : Fat v) (e : u*v = p.J)
    (a : Act C) (k : Small C) :
    ∃ F, Act F ∧ Small F ∧ ∀ x, Mark o i x →
      F (p.proj x) = diag (-u) v (C (s.raw ν (p.proj x))) := by
  obtain ⟨K, T, w⟩ := patchwork Node.pin_lim (s.cone_ok hν)
    (fat_one.div (fat_num 4)) s.sep (pow_pos s.inner_pos 2)
    (by rw [norm_pow, s.inner_norm, one_pow]) (by ctrop [s.inner_small]) Finset.univ
  have un := (norm_neg u).trans (norm_fat hu)
  have vn := norm_fat hv
  have emb : InjOn (fun y => diag (-u) v (K (s.raw ν y))) (region s.b) :=
    fun _ hx _ hy t => s.inj hν hx hy (w.injective ((diag_action un vn).bij.1 t))
  have chart y (hy : y ∈ region s.b) :
      Chart (fun z => diag (-u) v (K (s.raw ν z))) y 1 :=
    let h := s.patched_chart hν w hy
    (h.then (diag_chart hu.limited.neg hv.limited h.limited)).congJac
      (by rw [neg_mul, e, neg_mul_neg, mul_inv_cancel₀ s.J.ne])
  obtain ⟨G, g, j, eq⟩ := extend s.a_fat s.gap emb chart
  obtain ⟨Q, aq, kq, q⟩ := diag_change un vn hu.limited.neg hv.limited
    (w.act.then a) (k.comp w.small)
  refine ⟨_, (g.act j).then aq, kq.comp g.small, fun x m => ?_⟩
  rw [eq (show p.proj x ∈ region s.a from s.marked m), q,
    w.finer _ (fun j _ => s.vacancy hν m j)]

/-- Scale to actual disk size; choose the factors to attain the vertical
scale Z, letting the horizontal magnitude H be determined. -/
lemma extend_scaled (a : Act C) (k : Small C) :
    ∃ H F, Fat H ∧ Act F ∧ Small F ∧ ∀ x, Mark o i x →
      F (d • p.proj x) = diag (-H) Z (C (s.raw ν (p.proj x))) := by
  have v := Z_fat.div s.size
  have u := s.J.div v
  obtain ⟨G, ag, kg, g⟩ := s.extend_raw hν u v (div_mul_cancel₀ _ v.ne) a k
  have n := norm_fat s.size
  obtain ⟨F, af, kf, f⟩ := diag_change n n s.size.limited s.size.limited ag kg
  refine ⟨_, _, s.size.mul u, af, kf, fun x m => (f _).trans ?_⟩
  rw [g x m]
  simp [diag, ← mul_assoc, mul_div_cancel₀ _ s.size.ne]

/-- Painting formula on marks, after physical placement. -/
def Display (C : Plane → Plane) (ν H B : 𝓡) (M : Plane → Plane) : Prop :=
  ∀ x, Mark o i x → Geo.finalMap p d M x =
    (B, -0.95) + diag (-H) Z (C (s.raw ν (p.proj x)))

lemma display {L : 𝓡} (l : Limited L) (a : Act C) (k : Small C) :
    ∃ H B M, Fat H ∧ Limited B ∧ 1 + L*H ≤ B ∧ Geo.Finish M ∧ s.Display C ν H B M := by
  obtain ⟨H, F, h, af, kf, f⟩ := s.extend_scaled hν a k
  have z : Limited (-0.95 : 𝓡) := by actrop [show |(-0.95 : 𝓡)| ≤ 1 by norm_num]
  obtain ⟨B, b, r, M, am, km, left, right⟩ := rightward af kf
    (limited_one.add (l.mul h.limited)) z (by norm_num)
  refine ⟨_, _, M, h, b, r, ⟨am.reg, am.jac_eq, fun x => (am.jet x).toMap, ?_⟩, ?_⟩
  · intro x n
    exact ⟨km.limited n, lt_of_not_ge (mt (left x) n)⟩
  · intro x m
    change M ((1, 1) + d • p.proj x) = _
    rw [right _ (s.board_small m), f x m]

end Slot
end HarmonicTransfer.FoldingLayer.Meander

end

end OAI.MathematicalPhysics.NavierStokes
