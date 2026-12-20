module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Presentation
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import OAI.NumberTheory.BSD.RADCOM.HMat.Smooth

/-!
# Deriving StarLaw

Given raw-pressure laws, the star laws follow,
except for the recovery inequality (supplied separately).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet Filter Topology

variable {ι I I' : Type} [Fintype I] [Fintype I'] {s : Kit}
    {P : Pins I} {P' : Pins I'} {Y Z : s.N.Ob} {X : HMat I} {X' : HMat I'}

section Map

theorem map_session {f : s.N.Arr} (P : Pins I) (v : Ind I) (k)
    (hf : f :ₒ Y ⟶ Z) (he : f.Epi) :
    (s.session P v k Y).map (Z * s.full v k) (f * (s.full v k).id) = s.session P v k Z := by
  have h := (s.query P v k).map_id_mul_amp_of_epi hf he
  rwₒ [session, session, ← h, Term.map_map, Term.map_map, Ob.swap_nat_on (X := s.full v k) _ hf]

variable [s.PlugLaw]

theorem map_constraint_le {f : s.N.Arr} (v : Ind I) (k l r)
    (U : Term s P Y) (hf : f :ₒ Y ⟶ Z) :
    (s.constraint v k l r U).map (Z * s.full v k) (f * (s.full v k).id) ≤
      s.constraint v k l r (U.map Z f) := by
  have square : Z.id * s.project v k l r ⊚ f * (s.full v k).id =
      f * (s.window v k l r).id ⊚ Y.id * s.project v k l r := by
    rwₒ [← Arr.comp_mul_comp, ← Arr.comp_mul_comp,
      Arr.comp_id, Arr.id_comp, Arr.comp_id, Arr.id_comp]
  rwₒ [constraint, constraint, ← Term.map_le_iff_le_comap, Term.map_map, square,
    ← Term.map_map (Y := Y * s.window v k l r), Term.amp_map _ hf]
  exact Term.map_mono (Term.map_le_iff_le_comap.mpr le_rfl) _ _

theorem map_star_le [Fintype ι] {f : s.N.Arr} (v : Ind I) (k)
    (p : Pens ι (Term s P Y)) (lo) (hf : f :ₒ Y ⟶ Z) (he : f.Epi) :
    (s.star v k p lo).map (Z * s.full v k) (f * (s.full v k).id) ≤
      s.star v k (p.map (·.map Z f)) lo := by
  rw [le_star_iff]
  refine ⟨?_, fun i => ?_⟩
  · rw [← map_session _ _ _ hf he]
    exact Term.map_mono (s.star_le_session v k p lo) _ _
  · exact (Term.map_mono (s.star_le_constraint v k p lo i) _ _).trans
      (map_constraint_le _ _ _ _ _ hf)

theorem map_star [Fintype ι] {f : s.N.Arr} (v : Ind I) (k)
    (p : Pens ι (Term s P Y)) (lo) (hf : f :ₒ Y ⟶ Z) (hi : f.Iso) :
    (s.star v k p lo).map (Z * s.full v k) (f * (s.full v k).id) =
      s.star v k (p.map (·.map Z f)) lo := by
  apply le_antisymm (map_star_le v k p lo hf hi.epi)
  have hf' : f.inv :ₒ Z ⟶ Y := by wt
  have h := map_star_le v k (p.map (·.map Z f)) lo hf' hi.inv.epi
  have he : (p.map (·.map Z f)).map (·.map Y f.inv) = p := by
    refine Pens.ext rfl (funext fun i => ?_)
    change ((p.tgt i).map Z f).map Y f.inv = _
    rw [Term.map_map _ hf hf', hi.inv_comp, hf.src, Term.map_id]
  rw [he] at h
  have h' := Term.map_mono h (Z * s.full v k) (f * (s.full v k).id)
  rwₒ [Term.map_map, ← Arr.comp_mul_id,
    hi.comp_inv, hf.tgt, ← Ob.id_mul, Term.map_id] at h'
  exact h'

end Map

variable [Fintype ι] [s.RawPress] [s.PPRank] [s.PPLL]

theorem rk_star_fresh (hx : P'.Legal X') {e : PinEmb P P'}
    {v : Ind I'} (hf : e.Fresh v.ask)
    (p : Pens ι (Term s P Y)) {t : ℝ} (hb : v.b = s.M X' v.col + t)
    {lo : ι → ℝ} (fit : Fits lo p.w v.h) (k : ℕ) :
    (s.star v k (p.map (·.lift e)) lo).rk X' =
      s.W (X'.select e.anc) (QMat.select e.anc * (X'.mat * v.col)) p t :=
  (star_raw hx _ hb fit k).trans (R_eq_W hx hf fit.nonneg t)

private theorem W_rep {X : HMat I} {z : QCol I} {X' : HMat I'}
    (hx : P'.Legal X') {e : PinEmb P P'} {v : Ind I'} (hf : e.Fresh v.ask)
    (he : X'.select e.anc = X) (hz : QMat.select e.anc * (X'.mat * v.col) = z)
    (p : Pens ι (Term s P Y)) {t : ℝ} (hb : v.b = s.M X' v.col + t)
    {lo : ι → ℝ} (fit : Fits lo p.w v.h) :
    s.W X z p t = (s.star v 0 (p.map (·.lift e)) lo).rk X' := by
  rw [rk_star_fresh hx hf p hb fit, he, hz]

omit [s.RawPress] [s.PPRank] [s.PPLL] [Fintype ι] in
private theorem weight_nonneg_push (p : Pens ι (Term s P Y)) (hp : p.Nonneg)
    (e : PinEmb P P') : (p.map (·.lift e)).Nonneg := hp

private theorem W_LL {p : Pens ι (Term s P Y)} (hp : p.Nonneg) :
    LocallyLipschitzOn {v : HMat I × QCol I × ℝ | P.Legal v.1}
      (fun v => s.W v.1 v.2.1 p v.2.2) := by
  rintro v (hx : P.Legal v.1)
  have ha : 0 < (s.a : ℝ) := by exact_mod_cast s.pos
  obtain ⟨d, hd, hb⟩ := ((hx.eventually_aug v.2.1).and
    (eventually_ge_atTop (-v.2.2 / s.a))).exists
  let b : ℝ := s.a * d + v.2.2
  have hb0 : 0 ≤ b := by dsimp [b]; linarith [(div_le_iff₀ ha).mp hb]
  let probe : Ind (I ⊕ Unit) := .probe I hb0 p.mass
  obtain ⟨lo, fit⟩ := Fits.pack hp (show p.mass ≤ probe.h from le_max_right _ _)
  let U := s.star probe 0 (p.map (·.lift (P.mapEmb .inl))) lo
  let g (x : HMat I × QCol I × ℝ) := x.1.aug x.2.1 ((b-x.2.2)/s.a)
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have gv : (P.map .inl).Legal (g v) := by
    dsimp [g, b]
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']

  obtain ⟨K, T, ht, hU⟩ := U.locallyLipschitzOn_rk gv
  obtain ⟨L, S, hs, hl⟩ := hg.locallyLipschitz v
  rw [nhdsWithin_eq_nhds.mpr gv.eventually] at ht
  let D := {X : HMat (I ⊕ Unit) | (P.map .inl).Legal X}
  have hS : S ∩ g ⁻¹' (T ∩ D) ∈ 𝓝 v := inter_mem hs
    ((hg.continuous.tendsto v) (inter_mem ht gv.eventually))
  refine ⟨K * L, _, mem_nhdsWithin_of_mem_nhds hS, ?_⟩
  have hLip : LipschitzOnWith (K*L) (U.rk ∘ g) (S ∩ g ⁻¹' (T ∩ D)) :=
    hU.comp (hl.mono Set.inter_subset_left) (fun x hx => hx.2.1)
  suffices he : ∀ x ∈ S ∩ g ⁻¹' (T ∩ D), s.W x.1 x.2.1 p x.2.2 = U.rk (g x) by
    intro x hx y hy
    dsimp only
    rw [he x hx, he y hy]; exact hLip hx hy
  intro x hxs
  refine W_rep hxs.2.2 (Ind.fresh_probe hb0 p.mass P)
    (unitSig_aug ..).1 (unitSig_aug ..).2 p ?_ fit
  rw [Ind.col_probe, M_aug]
  change b = _
  rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]

private theorem raw_F_le_star (hx : P'.Legal X') {e : PinEmb P P'}
    {v : Ind I'} (hf : e.Fresh v.ask)
    (U : Term s P Y) (V : Term s P' Y)
    {τ t r : ℝ} (hb : v.b = s.M X' v.col + t) (h : t + r ≤ v.h)
    (hτ : 0 ≤ τ) (ht : τ ≤ t) (hr : τ ≤ r) (k : ℕ) :
    U.F (X'.select e.anc) (QMat.select e.anc * (X'.mat * v.col)) τ τ -
        τ * Term.rdist X' V (U.lift e) ≤
      t * V.rk X' - (s.star v k (.single (t + r) V) 0).rk X' := by
  have hw := add_nonneg (hτ.trans ht) (hτ.trans hr)
  have hu : (Pens.single (τ+τ) U).Nonneg := fun _ => add_nonneg hτ hτ
  have hv : (Pens.single (t+r) V).Nonneg := fun _ => hw
  obtain ⟨g, d, -, hg, b⟩ := opt_R hx v.ask hv t
  have hgu := b (show (Pens.single (τ+τ) (U.lift e)).Nonneg from hu) τ
  rw [g.payoff_single] at hg hgu
  rw [star_raw hx _ hb ((Fits.singleton hw).mono h), Term.F, Ind.col_eq,
    ← R_eq_W hx hf hu, ← Term.rk_lift hx hf.free, hg, Term.rdist]
  change τ * (U.lift e).rk X' - s.R X' v.ask (.single (τ+τ) (U.lift e)) τ - _ ≤ _
  have h₁ := g.sub_le (U.lift e) V
  rw [sup_comm] at h₁
  have h₂ := g.sub_le ⊥ V
  rw [bot_sup_eq, Term.rk_bot hx] at h₂
  have h₃ := Term.rk_val hx V (U.lift e)
  linarith only [hgu, mul_le_mul_of_nonneg_left h₁ hτ,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr hr) (g.nonneg V), congrArg (τ * ·) h₃]

private theorem raw_F_submod (hx : P.Legal X) (z : QCol I) (U V : Term s P Y)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (U ⊓ V).F X z t r + (U ⊔ V).F X z t r ≤ U.F X z t r + V.F X z t r := by
  obtain ⟨J, _, Q, e, v, X', hf, hx', he, hz, hb, hh⟩ := s.exists_fresh hx z t (t+r)
  let S (U : Term s P Y) :=
    s.session Q v 0 Y ⊓ s.constraint v 0 0 (t+r) (U.lift e)
  have hw (U : Term s P Y) :
      U.F X z t r = t * U.rk X - (S U).rk X' := by
    rw [Term.F, W_rep hx' hf he hz _ hb ((Fits.singleton (add_nonneg ht hr)).mono hh)]
    change _ - (s.star v 0 (.single (t+r) (U.lift e)) (fun _ => 0)).rk X' = _
    rw [star_single, zero_add]
  have hm : Monotone S := by
    intro A B h
    exact inf_le_inf le_rfl (Term.comap_mono (Term.amp_mono (Term.lift_mono h _) _) _ _)
  have hi : S (U ⊓ V) = S U ⊓ S V := by
    unfold S constraint
    rw [Term.lift_inf, Term.amp_inf, Term.comap_inf]
    rw [inf_inf_inf_comm _ _ _ _, inf_idem]

  rw [hw, hw, hw, hw, hi]
  have hs : S U ⊔ S V ≤ S (U ⊔ V) :=
    sup_le (hm le_sup_left) (hm le_sup_right)
  linarith only [Term.rk_val hx' (S U) (S V), Term.rk_mono hx' hs,
    congrArg (t * ·) (Term.rk_val hx U V)]

private theorem raw_W_scale (hx : P.Legal X) (z : QCol I)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) {c : ℝ} (hc : 0 < c) :
    s.W X (c • z) (p.scale (c ^ 2)) (c ^ 2 * t) = c ^ 2 * s.W X z p t := by
  obtain ⟨d, ha⟩ := (hx.eventually_aug z).exists
  let e := P.mapEmb (.inl : I ↪ I ⊕ Unit)
  obtain ⟨q, hz, he, h⟩ := R_scale ha (unitSig I) (weight_nonneg_push p hp e) t hc
  have hf := fresh_unitSig P
  have hf' : e.Fresh q := ⟨hf.surj, fun i => hz _ (hf.zero i)⟩
  have hp' : (p.scale (c ^ 2)).Nonneg := fun i => mul_nonneg (sq_nonneg c) (hp i)
  rw [W_unit hx ha hp, ← h]
  refine Eq.trans ?_ (R_eq_W ha hf' hp' (c^2*t)).symm
  change _ = s.W ((X.aug z d).select Sum.inl)
    (QMat.select (Sum.inl : I → I ⊕ Unit) * ((X.aug z d).mat * sigCol q)) _ _
  rw [he, QMat.mul_smul, QMat.mul_smul, (unitSig_aug ..).1, (unitSig_aug ..).2]

private theorem raw_W_map [s.PlugLaw] (hx : P.Legal X) (z : QCol I)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t)
    {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (hiso : f.Iso) :
    s.W X z (p.map (·.map Z f)) t = s.W X z p t := by
  obtain ⟨J, _, Q, e, v, X', hv, hx', he, hz, hb, hm⟩ := s.exists_fresh hx z t p.mass
  obtain ⟨lo,fit⟩ := Fits.pack hp hm
  rw [W_rep hx' hv he hz p hb fit, W_rep hx' hv he hz (p.map (·.map Z f)) hb fit]
  change (s.star v 0 ((p.map (·.lift e)).map (·.map Z f)) lo).rk X' = _
  rw [← map_star _ _ _ _ hf hiso]
  apply Term.rk_map_of_mono hx' <;> wt

private theorem raw_opt (hx : P.Legal X) (z : QCol I)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    ∃ (g : GapProfile (fun U : Term s P Y => U.rk X)) (d : ℝ), d ≤ 0 ∧
      s.W X z p t = d + g.payoff p t ∧
      ∀ {κ : Type} [Fintype κ] {q : Pens κ (Term s P Y)}, q.Nonneg →
        ∀ r : ℝ, d + g.payoff q r ≤ s.W X z q r := by
  obtain ⟨d, ha⟩ := (hx.eventually_aug z).exists
  let e := P.mapEmb (.inl : I ↪ I ⊕ Unit)

  obtain ⟨g, a, han, hg, h⟩ := opt_R ha (unitSig I) (weight_nonneg_push p hp e) t
  have he : (X.aug z d).select e.anc = X := (unitSig_aug ..).1
  let g' : GapProfile (fun U : Term s P Y => U.rk X) :=
    ⟨fun U => g.g (U.lift e), g.top, fun U V => by
      have b := g.sub_le (U.lift e) (V.lift e)
      have ef : e.Free := P.free_mapEmb _
      rw [← Term.lift_sup, Term.rk_lift ha ef, Term.rk_lift ha ef, he] at b
      exact b⟩
  refine ⟨g', a, han, (W_unit hx ha hp t).trans hg, ?_⟩
  intro κ _ q hq r
  rw [W_unit hx ha hq]
  exact h (weight_nonneg_push q hq e) r

private theorem raw_le_W_top (hx : P.Legal X) (z : QCol I)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    t * Y.rk - ∑ i, p.w i * (Y.rk - (p.tgt i).rk X) ≤ s.W X z p t := by
  obtain ⟨d, ha⟩ := (hx.eventually_aug z).exists
  let e := P.mapEmb (.inl : I ↪ I ⊕ Unit)
  rw [W_unit hx ha hp]
  have he : (X.aug z d).select e.anc = X := (unitSig_aug ..).1
  have ef : e.Free := P.free_mapEmb _
  simpa only [Pens.map, Function.comp_apply, Term.rk_lift ha ef, he] using
    le_R_top ha (unitSig I) (weight_nonneg_push p hp e) t

/-- Derive StarLaw after supplying the witness bound. -/
theorem starLaw_of_raw [s.PPLaw] [s.PlugLaw]
    (recovers : ∀ {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
      {X}, P.Legal X → ∀ {z d} {U : Term s P Y}, U.BReached X z d →
      ∀ {t r : ℝ}, 0 ≤ t → 0 ≤ r → U.F X z t r ≤ -d) :
    s.StarLaw where
  rk_star := rk_star_fresh
  W_scale := raw_W_scale
  W_lift := raw_W_lift
  W_amp hx z p hp t Z := by
    obtain ⟨d, ha⟩ := (hx.eventually_aug z).exists
    rw [W_unit hx ha hp]
    refine (W_unit hx ha (show (p.map (·.amp Z)).Nonneg from hp) t).trans ?_
    exact R_amp ha (unitSig _) (weight_nonneg_push p hp _) t Z
  W_map hx z p hp t _ _ := raw_W_map hx z hp t
  locallyLipschitzOn_W := W_LL
  opt_W := raw_opt
  W_nonneg hx z p hp t := by
    obtain ⟨d, ha⟩ := (hx.eventually_aug z).exists
    rw [W_unit hx ha hp]
    exact R_nonneg ha _ (weight_nonneg_push p hp _) _
  le_W_top := raw_le_W_top
  F_submod := raw_F_submod
  F_le_of_BReached := recovers
  F_le_star := raw_F_le_star

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
