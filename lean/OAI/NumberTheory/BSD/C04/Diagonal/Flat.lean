module

public import OAI.NumberTheory.BSD.C04.Diagonal.Tools
import OAI.NumberTheory.BSD.C14.Dual.Segment
import OAI.NumberTheory.BSD.C14.Dual.Sat
import OAI.NumberTheory.RankCircuits.Cash

/-!
# The slope estimate

* Bounds for collecting submodularity gains, and use of duration segments.
* Pay the three-label gain with the three cut costs up to an additive
  constant, first per short age interval, then reassembling.
* The flatness conclusion along high paths, including return to a
  full vertical band.
-/

noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped Topology OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.Diagonal

/-! ## Chargeable gains -/

@[expose] public section
variable {A : AC} [A.Tensor] {v : A.Place} {B : A.Bundle} {x y : B.DCut}

def Charge (v : A.Place) (B : A.Bundle) (x y : B.DCut) (g : ℝ) : Prop :=
  ∃ t, g ≤ excess v t B x y

lemma Charge.nonpos {g : ℝ} (h : g ≤ 0) : Charge v B x y g :=
  ⟨0, h.trans (sub_nonneg.mpr (v.gap_dspec_le ..))⟩

lemma Charge.of_le {t} (ht : 0 ≤ t) (h : v.dspec t B x ≤ v.dspec t B y) :
    Charge v B x y (t * gap x y) :=
  ⟨t, by rw [excess, gap_eq_zero.mpr h, max_eq_left ht, sub_zero]⟩

end

section
variable {A : AC} [A.Tensor] (v : A.Place) (B : A.Bundle) {x y : B.DCut}

private lemma charge_inf {g t : ℝ} (ht : 0 ≤ t)
    (h : t * len (x ⊓ y) + g ≤ len (v.dspec t B x ⊓ v.dspec t B y)) :
    Charge v B x y g := by
  refine ⟨t, ?_⟩
  rw [excess, gap_eq, gap_eq, v.len_dspec, max_eq_left ht]
  cash only [h]

private lemma prefix_len {s t} (hs : 0 ≤ s) (h : s ≤ t) (x) :
    len (v.dspec t B x ⊓ v.first t s B) = s * len x := by
  rw [← v.len_dcomap_shorterL h, v.dcomap_shorterL_dspec, v.len_dspec, max_eq_left hs]

private lemma segment {s t r} (hs : 0 ≤ s) (h : s ≤ t) (k : t ≤ r)
    (l : v.dspec (t-s) B x ≤ v.dspec (t-s) B y) :
    v.dspec r B x ⊓ v.first r t B ≤ v.first r s B ⊔ v.dspec r B y := by
  have g := v.advance_mono hs (sub_nonneg.mpr h) (add_sub_cancel s t).symm B l
  rw [v.advance_dspec, v.advance_dspec] at g
  have f := (v.shorterL k B.obj).dmap_mono (le_sup_left.trans g)
  rw [Hom.dmap_sup, v.dmap_shorterL_first, min_eq_left h, v.dmap_shorterL_dspec,
    v.dmap_shorterL_dspec, v.drange_shorterL, sup_comm] at f
  exact f.trans (sup_le_sup le_rfl inf_le_left)
end

variable {S : ArithSys} {E : Geo} {a b c h : ℝ}

namespace Palette.Trial

variable {W : Palette S E a b c h} {w : Step a}
  (T : Trial W w) (I : Slice W) (small : I.u - I.l ≤ w.η)

/-! ## First overlap -/

section
variable (v : S.A.Place) {μ : ℝ}

private lemma density (hm : 0 ≤ μ) (P : Algebraic E) :
    Density a (μ * len I.lo) (μ * I.k)
      (fun u => v.first (a*μ) (u*μ) W.bundle)
      (fun d => v.dspec (a*μ) W.bundle (I.part (W.pkt P d))) where
  mono := (v.dspec_mono ..).comp (I.mono.comp (W.pkt_mono P))
  len hu hd := by
    rw [prefix_len _ _ (mul_nonneg hu.1 hm) (mul_le_mul_of_nonneg_right hu.2 hm),
      I.len_pkt, clip, posPart_eq_self.mpr hd]
    cash only
end

include small in
private lemma first_gain (v : T.C.Site) :
    Charge (v.place S) W.bundle (I.part T.X) (I.part T.Y)
      (v.L T.P T.Q * w.first b I.k (T.x I)) := by
  rcases (v.nonneg T.P T.Q).eq_or_lt with e|hc
  · exact .nonpos (by rw [← e, zero_mul])
  let μ := b * v.L T.P T.Q
  have hm := mul_nonneg W.b_pos.le hc.le
  let V := v.place S
  let r u := V.first (a*μ) (u*μ) W.bundle
  have hr : Monotone r := fun _ _ l => V.first_mono _ _ (mul_le_mul_of_nonneg_right l hm)
  let sp := V.dspec (a*μ) W.bundle
  have close {u u'} (hu : 0 ≤ u) (l : u < u') (hi : u' ≤ a) :
      sp (I.part (W.pkt T.Q (a-u'))) ⊓ r u' ≤ r u ⊔ sp (I.part (W.pkt T.P (a-u+w.η))) :=
    segment _ _ (mul_nonneg hu hm) (mul_le_mul_of_nonneg_right l.le hm)
      (mul_le_mul_of_nonneg_right hi hm)
      (I.transfer_part T.ok v T.hq T.hp (by rwa [v.L_comm]) (sub_pos.mpr l)
        (by rw [sub_mul, v.L_comm T.Q]) (by cash only [small]))
  have m := (V.dspec_mono (a*μ) W.bundle).comp I.mono
  have raw := overlap (hr.monotoneOn _) (density I V hm T.P) (density I V hm T.Q)
    (by simp [r]) (mul_nonneg hm I.k_nonneg) w.he.le w.hy w.lt.le w.ht.le
    (m T.le_X) (m T.X_le) close
  have raw' :
      len (sp (I.part T.X) ⊓ V.first (a*μ) (w.z*μ) W.bundle) + w.t * (μ * len I.lo)
        - μ * I.k * (w.s^2/2 + a*w.η) ≤ len (sp (I.part T.X) ⊓ sp (I.part T.Y)) := raw
  refine charge_inf V _ (mul_nonneg W.a_pos.le hm) ?_
  unfold sp at raw'
  rw [prefix_len _ _ (mul_nonneg w.hz.le hm) (mul_le_mul_of_nonneg_right w.z_lt.le hm),
    T.len_X] at raw'
  rw [T.bottoms]
  cash only [raw'] unfold [Step.first, Step.z]

/-! ## Adding third last -/

include small in
private lemma third_one (v : T.C.Site) {P} (hp : T.C.Holds P) {d}
    (le : I.part (W.pkt P d) ≤ I.part T.X ⊔ I.part T.Y) :
    Charge (v.place S) W.bundle (I.part T.Z) (I.part T.X ⊔ I.part T.Y)
      (v.L P T.R * w.third d b I.k (T.x I)) := by
  rcases (v.nonneg P T.R).eq_or_lt with e|hc
  · exact .nonpos (by rw [← e, zero_mul])
  let δ := d - w.s - w.η
  have eq : v.L P T.R * w.third d b I.k (T.x I) =
      δ * (b * v.L P T.R) * gap (I.part T.Z) (I.part T.X ⊔ I.part T.Y) := by
    rw [T.third_gap]
    cash only unfold [Step.third]
  rw [eq]
  have hm := mul_nonneg W.b_pos.le hc.le
  rcases le_or_gt δ 0 with hδ|hδ
  · exact .nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hδ hm) (gap_nonneg ..))
  apply Charge.of_le (mul_nonneg hδ.le hm)
  refine le_trans ?_ ((v.place S).dspec_mono _ _ le)
  rw [v.L_comm] at hc ⊢
  exact I.transfer_part T.ok v T.hr hp hc hδ rfl (by cash only [small])

include small in
private lemma third_gain (v : T.C.Site) :
    Charge (v.place S) W.bundle (I.part T.Z) (I.part T.X ⊔ I.part T.Y)
      (v.L T.P T.R * w.third w.y b I.k (T.x I) +
        v.L T.Q T.R * w.third w.z b I.k (T.x I)) := by
  rcases T.sep v with e|e
  · rw [e,zero_mul,zero_add]
    exact T.third_one I small v T.hq le_sup_right
  · rw [e,zero_mul,add_zero]
    exact T.third_one I small v T.hp ((I.mono T.le_X).trans le_sup_left)

end Palette.Trial

public lemma weighted {C : Climate E} {P Q} (hp : C.Holds P) (hq : C.Holds Q) (r : ℝ) :
    HasSum (fun v : C.Site => v.2.weight * (v.L P Q * r)) (C.total P Q * r) := by
  simpa only [mul_assoc] using (Climate.hasSum hp hq).mul_right r

/-! ## Payment and reassembly -/

namespace Palette

variable {W : Palette S E a b c h}

private lemma Slice.good_part (I : Slice W) {x} (gx : W.bundle.DGood x) :
    W.bundle.DGood (I.part x) :=
  (W.good_age _).sup (gx.inf (W.good_age _))

private lemma Slice.part_fee (I : Slice W) {x} (gx : W.bundle.DGood x) :
    W.bundle.fee (x ⊓ I.lo) + W.bundle.fee (I.part x) ≤
      W.bundle.fee I.lo + W.bundle.fee (x ⊓ I.hi) := by
  rw [← inf_eq_right.mpr I.lohi, ← inf_assoc, inf_comm (x ⊓ I.hi)]
  -- `I.lo` also on RHS
  rw [inf_eq_right.mpr I.lohi]
  exact W.bundle.fee_submod (W.good_age _) (gx.inf (W.good_age _))

namespace Trial

variable {w : Step a} (T : Trial W w) (I : Slice W) (kit : ToolKit S)

private def G (k x : ℝ) := w.gain b k x (T.C.total T.P T.Q)
  (T.C.total T.P T.R) (T.C.total T.Q T.R)

include kit in
private lemma slice (small : I.u-I.l ≤ w.η) :
    T.G I.k (T.x I) ≤
      W.bundle.fee (I.part T.X) + W.bundle.fee (I.part T.Y) + W.bundle.fee (I.part T.Z) +
        3 * W.bundle.put 0 := by
  have gx := I.good_part T.gx
  have gy := I.good_part T.gy
  have gz := I.good_part T.gz
  have p := kit.collect _ _ gx gy (weighted T.hp T.hq _) (T.first_gain I small)
  have q := kit.collect _ _ gz (gx.sup gy)
    (((weighted T.hp T.hr _).add (weighted T.hq T.hr _)).congr_fun fun _ => mul_add ..)
    (T.third_gain I small)
  cash only [p, q, W.bundle.fee_ge_neg_put (gx.inf gy),
    W.bundle.fee_ge_neg_put (gz.inf (gx.sup gy)), W.bundle.fee_ge_neg_put (gz.sup (gx.sup gy))]
    unfold [G, Step.gain]

private def debt (x : W.bundle.DCut) :=
  T.G (len x / a) (len (T.X ⊓ x)) -
    (W.bundle.fee (T.X ⊓ x) + W.bundle.fee (T.Y ⊓ x) + W.bundle.fee (T.Z ⊓ x))

include kit in
private lemma increase (small : I.u-I.l ≤ w.η) :
    T.debt I.hi ≤ T.debt I.lo + 3 * W.bundle.put 0 + 3 * W.bundle.fee I.lo := by
  have e :
      T.G (len I.hi / a) (len (T.X ⊓ I.hi)) =
      T.G (len I.lo / a) (len (T.X ⊓ I.lo)) + T.G I.k (T.x I) := by
    rw [G, G, G, ← Step.gain_add, Slice.k, sub_div, x, Slice.part,
      len_gr_sub I.lohi, add_sub_cancel, add_sub_cancel]
  cash only [e, T.slice I kit small, I.part_fee T.gx, I.part_fee T.gy, I.part_fee T.gz]
    unfold [debt]

end Trial

public lemma paid (W : Palette S E a b c h) (kit : ToolKit S) : W.Paid := by
  intro w
  have all : ∃ K, ∀ T : W.Trial w, T.debt (W.age h) ≤ K := by
    refine of_short (fun u => ∃ K, ∀ T : W.Trial w, T.debt (W.age u) ≤ K)
      W.h_pos.le w.he ⟨0,fun T => ?_⟩ ?_
    · simp [W.age_zero, Trial.debt, Trial.G, Step.gain_zero]
    · rintro l u hl e hu small ⟨K,bound⟩
      let I : W.Slice := ⟨l,u,hl,e.le,hu⟩
      exact ⟨_,fun T => (T.increase I kit small).trans
        (add_le_add (add_le_add (bound T) le_rfl) le_rfl)⟩
  obtain ⟨K,bound⟩ := all
  refine ⟨K, fun T => ?_⟩
  have h := bound T
  simp only [W.age_h, Trial.debt, inf_top_eq, DCut.len_top] at h
  exact sub_le_iff_le_add'.mp h

end Palette

/-! ## Return to a broad band -/

private lemma sum_call {A : AC} (B : A.Bundle) {ι : Type*} [Fintype ι]
    (x : ι → B.DCut) (gx : ∀ i, B.DGood (x i)) (r : ℝ) :
    B.qFee (⨆ i, x i) r ≤ ∑ i, B.qFee (x i) r := by
  classical
  suffices h : ∀ s : Finset ι, B.qFee (s.sup x) r ≤ ∑ i ∈ s, B.qFee (x i) r by
    simpa [Finset.sup_eq_iSup] using h .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (B.qFee_sup_le (gx _) (B.dgood_finset_sup fun i _ => gx i) r).trans (add_le_add le_rfl ih)

namespace Vertical

variable (V : Vertical S E a) (kit : ToolKit S) (B : Box)

include kit in
private lemma q_parts {s} (hs : Band.Parts s B.band.lo B.band.hi) (P d) :
    (V.box B).q P d ≤ ∑ i : s, (V.box (B.onBand i)).q P d := by
  obtain ⟨f,e⟩ := V.parts B hs
  unfold Palette.q
  rw [e P d]
  refine (sum_call _ _ (fun i => ((V.box _).pkt_good P d).dmap (f i)) _).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have g := (V.box (B.onBand i)).pkt_good P d
  refine (kit.image_call _ g _).trans ((V.box _).bundle.antitone_qFee g ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Band.upper_mono (hs.sub i.2)) (V.box B).a_pos.le)
    (tall_nonneg P)

include kit in
private lemma qbar_parts {s} (hs : Band.Parts s B.band.lo B.band.hi) (m d) :
    (V.box B).qbar m d ≤ ∑ i : s, (V.box (B.onBand i)).qbar m d := by
  refine le_of_tendsto_of_tendsto' ((V.box B).tendsto_q m d)
    (tendsto_finsetSum _ fun i _ => (V.box (B.onBand i)).tendsto_q m d)
    (fun n => ?_)
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (V.q_parts kit B hs _ _) (scale_nonneg _)

private lemma k_parts {s} (hs : Band.Parts s B.band.lo B.band.hi) :
    ∑ i : s, (V.box (B.onBand i)).k = (V.box B).k := by
  simp only [Palette.k, V.rank, ← Finset.sum_div, ← Finset.mul_sum]
  rw [Finset.sum_coe_sort s (fun i => (B.onBand i).m), hs.sum_onBand_m]

include kit in
public theorem flat : (V.box B).Flat := by
  apply Palette.flat_of_endpoints _
    (fun m d => (V.box B).k * Step.coeff a d B.band.upper m.H * d^2)
  intro m d hd n hn
  obtain ⟨s,hs,width⟩ := Band.exists_parts_freq B.band.lt.le
    (sq_pos_of_pos (div_pos hd.1 (Nat.cast_pos.mpr hn)))
  rw [← V.k_parts B hs, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
  exact (V.qbar_parts kit B hs m d).trans (Finset.sum_le_sum fun i _ =>
    (V.box _).narrow m ((V.box _).paid kit) hd (Band.upper_mono (hs.sub i.2)) hn (width i i.2))

end Vertical

/-! ## Cheap families of cuts and anchor comparison -/

public structure Cheap (B : S.A.Bundle) (a : ℝ) (x : Algebraic E → B.DCut) : Prop where
  good (P) : B.DGood (x P)
  lim (m : March E) : Tendsto
    (fun n => B.qFee (x (m.pt n)) (a * tall (m.pt n)) / scale n) High.U (𝓝 0)

namespace Cheap

variable {B D : S.A.Bundle} {x : Algebraic E → B.DCut} {y : Algebraic E → D.DCut}

private theorem bot : Cheap B a (fun _ : Algebraic E => ⊥) where
  good _ := B.dgood_bot
  lim _ := by simp

private theorem image (kit : ToolKit S) (hy : Cheap D a y) (f : B ⟶ᵦ D) :
    Cheap B a (fun P => f.fiber.dmap (y P)) where
  good P := (hy.good P).dmap f
  lim m := squeeze_zero
    (fun _ => div_nonneg (B.qFee_nonneg ((hy.good _).dmap f) _) (scale_nonneg _))
    (fun _ => div_le_div_of_nonneg_right (kit.image_call f (hy.good _) _) (scale_nonneg _))
    (hy.lim m)

public theorem tensor (hx : Cheap B a x) (kit : ToolKit S) (hy : Cheap D b y) :
    Cheap (B ⊗ᵦ D) (a+b) (fun P => x P ⊗ᵈ y P) := by
  let J := B ⊗ᵦ D
  have g (P) := kit.good_tensor _ _ (hx.good P) (hy.good P)
  refine ⟨g, fun m => ?_⟩
  have up := ((hx.lim m).const_mul D.rank).add ((hy.lim m).const_mul B.rank)
  rw [mul_zero,mul_zero,add_zero] at up
  refine squeeze_zero (fun _ => div_nonneg (J.qFee_nonneg (g _) _) (scale_nonneg _))
    (fun n => ?_) up
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, add_mul]
  refine div_le_div_of_nonneg_right ?_ (scale_nonneg n)
  exact (kit.tensor_call _ _ (hx.good _) (hy.good _) _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_right (DCut.len_le_vol _) (B.qFee_nonneg (hx.good _) _))
    (mul_le_mul_of_nonneg_right (DCut.len_le_vol _) (D.qFee_nonneg (hy.good _) _)))
end Cheap

public lemma Palette.Flat.cheap {W : Palette S E a b c h} (f : W.Flat) (d) :
    Cheap W.bundle (c*a) (fun P => W.pkt P d) where
  good P := W.pkt_good P d
  lim m := f m d ▸ W.tendsto_q m d

public lemma Vertical.cheap (V : Vertical S E a) (kit : ToolKit S) (B : Box)
    {u} (hu : u ∈ Set.Icc 0 B.h) (d) :
    Cheap (V.box B).bundle (B.band.upper*a) (fun P => (V.box B).age u ⊓ (V.box B).pkt P d) := by
  rcases hu.1.eq_or_lt with h|h
  · subst u
    simp only [(V.box B).age_zero, bot_inf_eq]
    exact Cheap.bot
  obtain ⟨f,e⟩ := V.shorter B ⟨h,hu.2⟩
  simp_rw [← e]
  exact Cheap.image kit ((V.flat kit _).cheap d) f

namespace Cheap

variable {B : S.A.Bundle} {x : Algebraic E → B.DCut} {J : B.DCut}
variable (s : Finset (Algebraic E)) (C : Climate E) (P : Algebraic E)

private lemma multi_charge (v : C.Site) (y J : B.DCut) (b : ℝ)
    (sep : {Q : Algebraic E | Q ∈ s ∧ 0 < v.L P Q}.Subsingleton)
    (one : ∀ Q ∈ s, 0 < v.L P Q → Charge (v.place S) B y J (v.L P Q * b)) :
    Charge (v.place S) B y J ((∑ Q ∈ s, v.L P Q) * b) := by
  have zero (Q) (h : ¬ 0 < v.L P Q) := (not_lt.mp h).antisymm (v.nonneg P Q)
  by_cases g : ∃ Q ∈ s, 0 < v.L P Q
  · obtain ⟨Q,hq,l⟩ := g
    rw [Finset.sum_eq_single_of_mem Q hq (fun R hr ne =>
      zero _ (fun l' => ne (sep ⟨hr,l'⟩ ⟨hq,l⟩)))]
    exact one Q hq l
  · rw [Finset.sum_eq_zero (fun Q hq => zero Q (fun l => g ⟨Q,hq,l⟩)), zero_mul]
    exact .nonpos le_rfl

private lemma charge_sum (hP : C.Holds P) (hq : ∀ Q ∈ s, C.Holds Q) (b : ℝ) :
    HasSum (fun v : C.Site => v.2.weight * ((∑ Q ∈ s, v.L P Q) * b)) ((∑ Q ∈ s, C.total P Q) * b) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun Q h => weighted hP (hq Q h) _

variable {s C P}

private lemma estimate (hx : Cheap B a x) (kit : ToolKit S) (hb : 0 < b)
    (gj : B.DGood J) (hP : C.Holds P) (hq : ∀ Q ∈ s, C.Holds Q)
    (sep : ∀ (v : C.Site), {Q : Algebraic E | Q ∈ s ∧ 0 < v.L P Q}.Subsingleton)
    (touch : ∀ (v : C.Site), ∀ Q ∈ s, 0 < v.L P Q →
      (v.place S).dspec (b * v.L P Q) B (x P) ≤ (v.place S).dspec (b * v.L P Q) B J) :
    ((∑ Q ∈ s, C.total P Q) * b - a*tall P) * gap (x P) J ≤
      B.qFee (x P) (a*tall P) + (B.fee J + B.put 0) := by
  have pay := kit.collect _ _ (hx.good P) gj (charge_sum s C P hP hq (b * gap (x P) J))
    (fun v => multi_charge s C P v _ _ _ (sep v) (fun Q hq l => by
      rw [← mul_assoc, mul_comm (v.L P Q)]
      exact Charge.of_le (mul_nonneg hb.le l.le) (touch v Q hq l)))
  cash only [pay, B.le_qFee ((hx.good P).inf gj) inf_le_left (a*tall P),
    B.fee_ge_neg_put ((hx.good P).sup gj)] unfold [gap]

/-- The value-for-rank step: vanishing of the limiting gap under transfer
of the cut to a fixed cut `J` at all contacts with a set `s` of anchors.
Only needs a single climate, typically supplied using `March.separated`. -/
public lemma anchored (hx : Cheap B a x) (kit : ToolKit S) (m : March E)
    (s : Finset (Algebraic E)) (hb : 0 < b) (hlt : a < s.card * b)
    (gj : B.DGood J) (hp : ∀ n, C.Holds (m.pt n)) (hq : ∀ Q ∈ s, C.Holds Q)
    (sep : ∀ (v : C.Site) P, {Q : Algebraic E | Q ∈ s ∧ 0 < v.L P Q}.Subsingleton)
    (touch : ∀ (v : C.Site) {P}, C.Holds P → ∀ Q ∈ s, 0 < v.L P Q →
      (v.place S).dspec (b * v.L P Q) B (x P) ≤ (v.place S).dspec (b * v.L P Q) B J) :
    Tendsto (fun n => gap (x (m.pt n)) J) High.U (𝓝 0) := by
  let coef n := ((∑ Q ∈ s, C.total (m.pt n) Q) * b - a*tall (m.pt n)) / scale n
  let u := s.card * m.H * b - a * m.H
  have cu : Tendsto coef High.U (𝓝 u) := by
    unfold coef
    simp_rw [sub_div, mul_div_right_comm (∑ _ ∈ _, _) b, Finset.sum_div, mul_div_assoc a]
    have sum := tendsto_finsetSum _ (fun Q h => m.against hp (hq Q h))
    rw [Finset.sum_const,nsmul_eq_mul] at sum
    exact (sum.mul_const b).sub (m.tall_limit.const_mul a)
  have pos : 0 < u := by cash only [mul_pos (sub_pos.mpr hlt) m.H_pos]
  have lim := ((hx.lim m).add (negligible (B.fee J + B.put 0))).div cu pos.ne'
  rw [add_zero, zero_div] at lim
  refine squeeze_zero' (.of_forall fun _ => gap_nonneg ..) ?_ lim
  filter_upwards [cu.eventually (lt_mem_nhds pos)] with n cn
  rw [Pi.div_apply, le_div_iff₀' cn, ← add_div]
  unfold coef
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (hx.estimate kit hb gj (hp n) hq (fun v => sep v _) (fun v => touch v (hp n))) (scale_nonneg n)

end Cheap

end OAI.NumberTheory.BSD.Diagonal
