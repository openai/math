module

public import OAI.NumberTheory.BSD.C04.D.Finish.Above
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C02.Launch.Defs
public import OAI.NumberTheory.BSD.C04.Canon.Stage
public import OAI.NumberTheory.BSD.Central.Arith.Projects
import OAI.NumberTheory.BSD.Central.Arith.Split
import OAI.NumberTheory.BSD.C03.Strict

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual Function Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.C04

open C02

variable {K : NF} {A : AC} [A.Tensor]

/-- Realization with scaling, on all sectors of the component field. -/
structure Engine (v : Sector → A.Place) (T : CA K) (k s : ℝ) where
  B : A.Bundle
  neutral : B.Neutral
  send : T.L → B.DCut
  bot : send ⊥ = ⊥
  top : send ⊤ = ⊤
  inf (x y) : send (x ⊓ y) = send x ⊓ send y
  sup (x y) : send (x ⊔ y) = send x ⊔ send y
  len_send (x) : len (send x) = k * len x
  cost (x) : B.cost (send x) ≤ (↑(k * s) : WithTop ℝ) * T.ht x
  overlap (g : Sector) (h : g.F ≤ K) (d : ℝ) (x y : T.L) :
    (v g).dualOverlap d B (send x) (send y) =
      k * s * T.sectorOverlap g (d / s) x y

namespace Engine

variable {v : Sector → A.Place} {T : CA K} {k s : ℝ}
variable (R : Engine v T k s) {c : T.L}

lemma mono : Monotone R.send :=
  fun _ _ h => inf_eq_left.mp (by rw [← inf, inf_eq_left.mpr h])

lemma dgood (hc : T.ht c ≠ ⊤) : R.B.DGood (R.send c) := by
  rw [← R.B.cost_ne_top, ← lt_top_iff_ne_top]
  apply (R.cost c).trans_lt
  lift T.ht c to ℝ using hc with t
  rw [← WithTop.coe_mul]
  exact WithTop.coe_lt_top _

variable (hc : T.ht c ≠ ⊤)

/-- Bundle realizing the window — saturated quotient by the image
of the window cut. -/
abbrev window (hc : T.ht c ≠ ⊤) :=
  R.B.quot (ofDual (R.send c)) (R.dgood hc).good

def view (x : Set.Iic c) : (R.window hc).DCut :=
  (ofDual (R.send c)).proj.dcomap (R.send x.val)

lemma proj_view (x : Set.Iic c) : (ofDual (R.send c)).proj.dmap (R.view hc x) = R.send x := by
  rw [view, Hom.dmap_dcomap, Cut.drange_proj, toDual_ofDual,
      inf_eq_right.mpr (R.mono x.prop)]

lemma view_bot : R.view hc ⊥ = ⊥ := by
  change (ofDual (R.send c)).proj.dcomap (R.send ⊥) = _
  rw [R.bot, Hom.dcomap_bot, Hom.dker_eq_bot, Hom.injective_dapply]
  exact Cut.proj_surjective _

lemma view_top : R.view hc ⊤ = ⊤ := by
  rw [view, Hom.dcomap_eq_top, Cut.drange_proj]
  exact le_rfl

lemma view_inf (x y : Set.Iic c) : R.view hc (x ⊓ y) = R.view hc x ⊓ R.view hc y := by
  rw [view, view, view, ← Hom.dcomap_inf, ← inf]
  rfl

lemma view_sup (x y : Set.Iic c) : R.view hc (x ⊔ y) = R.view hc x ⊔ R.view hc y := by
  rw [view, view, ← Hom.dcomap_sup_dmap, proj_view, ← sup]
  rfl

lemma len_view (x : Set.Iic c) : len (R.view hc x) = k * len x := by
  have hp := Hom.injective_dapply.mpr (Cut.proj_surjective (ofDual (R.send c)))
  rw [← Hom.len_dmap_of_injective hp, proj_view, len_send, len_Iic]

lemma rank_window : (R.window hc).rank = k * len c := by
  have h := R.len_view hc ⊤
  rw [view_top, DCut.len_top] at h
  exact h

lemma mass_window : ((R.window hc).mass : WithTop ℝ) = R.B.cost (R.send c) := by
  rw [(R.dgood hc).cost_eq, R.B.mass_quot, AC.Bundle.fee]

lemma cost_view (x : Set.Iic c) :
    (R.window hc).cost (R.view hc x) ≤ (↑(k * s) : WithTop ℝ) * T.ht x := by
  refine le_trans ?_ (R.cost x)
  by_cases hd : R.B.DGood (R.send x)
  · have he : (R.window hc).DGood (R.view hc x) :=
      hd.good.map (R.B.proj _ (R.dgood hc).good)
    rw [he.cost_eq, hd.cost_eq, AC.Bundle.fee, AC.Bundle.fee, view,
      Hom.ofDual_dcomap, R.B.price_proj_map _ hd.good, R.B.mass_quot,
      sup_eq_right.mpr (show ofDual (R.send c) ≤ ofDual (R.send x)
        from R.mono x.prop),
      sub_sub_sub_cancel_right]
  · rw [(R.B.cost_eq_top _).mpr hd]
    exact le_top

lemma overlap_view (g : Sector) (hg : g.F ≤ K) (d : ℝ) (x y : Set.Iic c) :
    (v g).dualOverlap d (R.window hc) (R.view hc x) (R.view hc y) =
      k * s * T.sectorOverlap g (d / s) x y :=
  ((v g).dualOverlap_proj d (R.dgood hc) (R.mono x.prop) (R.mono y.prop)).trans
    (R.overlap g hg d x y)

end Engine

section

variable {ι : Type} {u : Ultrafilter ι} {K : ι → NF} {T : ∀ i, CA (K i)}
  {A : ι → AC} [∀ i, (A i).Tensor]
  {v : ∀ i, Sector → (A i).Place}
  {k s : ι → ℝ} {C : ∀ i, (T i).L}
  (M : AmbientModel u T k s C)
  (R : ∀ i, Engine (v i) (T i) (k i) (s i)) (hC : ∀ i, (T i).ht (C i) ≠ ⊤)

lemma window_rank_lim :
    Tendsto (fun i => ((R i).window (hC i)).rank) u (𝓝 (total M.a.L)) :=
  M.total_lim.congr (fun i => ((R i).rank_window (hC i)).symm)

include M in
lemma window_mass_lim :
    Tendsto (fun i => ((R i).window (hC i)).mass) u (𝓝 (0:ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    refine Eventually.of_forall fun i => hb.trans_le ?_
    rw [← WithTop.coe_le_coe, WithTop.coe_zero, Engine.mass_window]
    exact (R i).neutral.cost_nonneg _
  · intro b hb
    have hb' : 0 < (b : WithTop ℝ) := WithTop.coe_lt_coe.mpr hb
    refine (M.small.eventually (gt_mem_nhds hb')).mono fun i hi => ?_
    rw [← WithTop.coe_lt_coe, Engine.mass_window]
    exact ((R i).cost _).trans_lt hi

lemma window_overlap_lim (g : Sector) (d : ℝ) (x y : ∀ i, Set.Iic (C i)) :
    Tendsto (fun i =>
      (v i g).dualOverlap d ((R i).window (hC i))
        ((R i).view (hC i) (x i)) ((R i).view (hC i) (y i))) u
      (𝓝 (M.a.overlap g d (M.r.lim x) (M.r.lim y))) :=
  (M.tendsto_overlap g d x y).congr'
    ((M.exhausts g.F).mono fun i hi => ((R i).overlap_view (hC i) g hi d _ _).symm)

end

end OAI.NumberTheory.BSD.C04

end
end

/-!
## A launch badge gives an engine

* Launch the **reversed** stage. Hence generic cuts are dual cuts, and
  overlaps are dual overlaps.
* Use sector splitting of the AC places. Each required spot splits over
  ALL measured embeddings inducing it: we ask that the corresponding
  places project and have correct weight. The other conditions follow
  automatically.
* All bundle data (in particular, rank units) from the badge, scaled
  before the ambient limit.
-/

open OAI.NumberTheory.HeckeWeil AR G OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

namespace AC.Place

variable {A : AC} [A.Tensor]

private theorem wt_dualOverlap (v : A.Place) (t : ℝ) (B : A.Bundle) (U V : B.DCut) :
    v.n * v.dualOverlap t B U V = v.n * max t 0 * B.rank -
      A.dlen (v.spec t B (ofDual U) ⊔ v.spec t B (ofDual V)) := by
  rw [dualOverlap, v.degree_R, mul_div_cancel₀ _ v.n_pos.ne']

private theorem dualOverlap_splits {v : A.Place}
    {ι : Type} [Fintype ι] {w : ι → A.Place}
    (hp : ∀ i, v.Projects (w i))
    (hs : v.Splits (fun i => (w i).toBarePlace))
    (t : ℝ) (B : A.Bundle) (U V : B.DCut) :
    v.n * v.dualOverlap t B U V =
      ∑ i, (w i).n * (w i).dualOverlap t B U V := by
  simp_rw [wt_dualOverlap]
  rw [hs.dlen, Finset.sum_sub_distrib, ← hs.wt, Finset.sum_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ShaFiniteness.Stage.Obj.Hom.map_sup, (hp i).spec, (hp i).spec]

private theorem dualOverlap_nonpos (v : A.Place) {t : ℝ} (ht : t ≤ 0)
    (B : A.Bundle) (U V : B.DCut) : v.dualOverlap t B U V = 0 := by
  rw [dualOverlap_eq_len]
  refine le_antisymm ((ValLat.len_mono inf_le_left).trans ?_) (ShaFiniteness.Stage.Obj.DCut.len_nonneg _)
  rw [len_dspec, max_eq_right ht, zero_mul]

end AC.Place

namespace C02.Launch.Badge

variable {P : Type} {ν : P → ℝ} {T : Stage ν}
    {A : AC} [A.Tensor] {s : ℝ} {place : P → A.Place}
    {B : A.Bundle} {b : T.F} {p : Pixel T b B.fiber}
variable (bp : Badge s place B p)
include bp

private theorem dlen_sup_spec (w : P) {t : ℝ} (ht : 0 ≤ t)
    (x y : Obj (T.X b)) :
    A.dlen ((place w).spec (s * t) B (p x) ⊔ (place w).spec (s * t) B (p y)) =
      ν w * (s * B.rank) *
        len (T.R w (dil t (ind x)) ⊔ T.R w (dil t (ind y))) := by
  have h (z : Obj (T.X b)) :
      A.dlen ((place w).spec (s * t) B (p z)) =
      ν w * (s * B.rank) * len (T.R w (dil t (ind z))) := by
    simpa only [inf_idem] using bp.dlen_inf_spec w ht z z
  rw [← add_left_inj (A.dlen ((place w).spec (s * t) B (p x) ⊓
    (place w).spec (s * t) B (p y))), A.dlen_mod, h, h, bp.dlen_inf_spec w ht,
    ← mul_add, ← mul_add, add_comm (len (_ ⊔ _)), ValLat.len_val]

private theorem cost_le (x : Obj (T.X b)) :
    B.cost (toDual (p x)) ≤ (↑(s * B.rank) : WithTop ℝ) * T.h (ind x) := by
  cases h : (↑(s * B.rank) : WithTop ℝ) * T.h (ind x) with
  | top => exact le_top
  | coe z =>
    rw [AC.Bundle.cost_le_iff, ofDual_toDual, bp.deg, h, negTop_coe,
      bp.neutral.1, zero_mul, zero_sub]

private theorem dualOverlap (w : P) (hw : (place w).n = ν w)
    (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) (x y : Obj (T.X b)) :
    (place w).dualOverlap (s * t) B (toDual (p x)) (toDual (p y)) =
      B.rank * s * (t - len (T.R w (dil t (ind x)) ⊔ T.R w (dil t (ind y)))) := by
  apply mul_left_cancel₀ (place w).n_pos.ne'
  rw [AC.Place.wt_dualOverlap, ofDual_toDual, ofDual_toDual, bp.dlen_sup_spec w ht,
    hw, max_eq_left (mul_nonneg hs.le ht)]
  ring

end C02.Launch.Badge

namespace C02.Launch

open C04

variable {K : NF} {S T : Stage K.wt}
    {A : AC} [A.Tensor] {s : ℝ}
    (L : Launch T s A)

private theorem sector_dualOverlap (g : Sector) (hg : g.F ≤ K)
    (v : A.Place) (hn : v.n = g.weight)
    (hp : ∀ w ∈ g.group K, v.Projects (L.place w))
    (d : ℝ) (B : A.Bundle) (U V : B.DCut) :
    v.dualOverlap d B U V = g.avg K (fun w => (L.place w).dualOverlap d B U V) := by
  have hp' (i : g.group K) : v.Projects (L.place i) := hp i i.prop
  have hs : v.Splits (fun i : g.group K => (L.place i).toBarePlace) := {
    each := fun i => (hp' i).each
    pairwise := fun _ _ h => L.coprime fun e => h (Subtype.ext e)
    wt := by
      simp_rw [L.weight]
      rw [hn, ← g.sum_wt_group hg]
      exact Finset.sum_attach _ _
  }
  apply mul_left_cancel₀ v.n_pos.ne'
  rw [AC.Place.dualOverlap_splits hp' hs, hn, mul_comm g.weight, g.avg_mul]
  simp_rw [L.weight]
  exact Finset.sum_attach _ (fun w => K.wt w * (L.place w).dualOverlap d B U V)

/-- Source stage `S`, launched stage `T`. Assume reversal formulas for one
pair of registers, and projection from every sector in the field. -/
public theorem engine {a : S.F} {b : T.F}
    (r : (Obj (S.X a))ᵒᵈ ≃o Obj (T.X b))
    (hrlen : ∀ x, len (r (toDual x)) = 1 - len x)
    (hrht : ∀ x, T.h (ind (r (toDual x))) = S.h (ind x))
    (hro : ∀ w {t : ℝ}, 0 ≤ t → ∀ x y,
      t - len (T.R w (dil t (ind (r (toDual x)))) ⊔
            T.R w (dil t (ind (r (toDual y))))) =
        len (S.R w (dil t (ind x)) ⊓ S.R w (dil t (ind y))))
    (v : Sector → A.Place)
    (hn : ∀ g : Sector, g.F ≤ K → (v g).n = g.weight)
    (hp : ∀ g : Sector, g.F ≤ K → ∀ w ∈ g.group K, (v g).Projects (L.place w))
    (k : ℝ) (hk : 0 < k) :
    Nonempty (Engine v (S.ca a) k s) := by
  obtain ⟨B, p, rfl, bp⟩ := L.scale b k hk
  let f (x : Obj (S.X a)) : B.DCut := toDual (p (r (toDual x)))
  have ov (w) (d : ℝ) (x y : Obj (S.X a)) :
      (L.place w).dualOverlap d B (f x) (f y) =
        B.rank * s * len ((S.ca a).spec w x (d / s) ⊓ (S.ca a).spec w y (d / s)) := by
    rcases le_total 0 d with hd|hd
    · have ht : 0 ≤ d / s := div_nonneg hd L.pos.le
      conv_lhs => rw [← mul_div_cancel₀ d L.pos.ne']
      unfold f
      rw [bp.dualOverlap w (L.weight w) L.pos ht, hro w ht, S.ca_spec, S.ca_spec]
      rfl
    · have ht : d / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd L.pos.le
      rw [AC.Place.dualOverlap_nonpos _ hd, ((S.ca a).isSpec w).nonpos x ht,
        ((S.ca a).isSpec w).nonpos y ht, inf_idem]
      simp
  refine ⟨⟨B, bp.neutral, f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change f ⊥ = ⊥
    simp [f]
  · change f ⊤ = ⊤
    simp [f]
  · intro x y
    change f ((x : Obj (S.X a)) ⊓ y) = _
    simp [f, p.map_sup]
  · intro x y
    change f ((x : Obj (S.X a)) ⊔ y) = _
    simp [f, p.map_inf]
  · intro x
    rw [ShaFiniteness.Stage.Obj.DCut.len_def, show ofDual (f x) = p (r (toDual x)) from rfl,
      p.len_cut, hrlen, mul_sub, mul_one, sub_sub_cancel]
    rfl
  · intro x
    apply (bp.cost_le _).trans_eq
    rw [hrht, S.ca_ht, mul_comm s]
  · intro g hg d x y
    rw [L.sector_dualOverlap g hg (v g) (hn g hg) (hp g hg)]
    simp_rw [ov]
    exact (map_smul (g.avg K) (B.rank * s)
      (fun w => len ((S.ca a).spec w x (d / s) ⊓ (S.ca a).spec w y (d / s))))

end C02.Launch
end OAI.NumberTheory.BSD
