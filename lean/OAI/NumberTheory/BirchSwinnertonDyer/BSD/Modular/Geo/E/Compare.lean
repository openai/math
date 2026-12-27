module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Fresh

/-!
# Comparing valuations over a base level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

namespace E

variable {U V W : Level}

open Polynomial

private lemma mem_of_root {K : Type*} [Field K] (v : ValuationSubring K)
    {p : K[X]} (hp : p.Monic) (hc : ∀ i, p.coeff i ∈ v)
    {x : K} (hx : p.eval x = 0) : x ∈ v := by
  have hl : p ∈ lifts (algebraMap v K) :=
    (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_,hc i⟩,rfl⟩
  obtain ⟨r,hr,_,hm⟩ := lifts_and_degree_eq_and_monic hl hp
  have hi : IsIntegral v x := ⟨r,hm,by rw [←eval_map,hr,hx]⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact y.property

/-- A valuation integral criterion: if all the chosen conjugates of x
are integral, so is x for any probe over the same base valuation. -/
lemma via_conjugates {ι : Type} [Fintype ι] {r : ι → G}
    (le : U ≤ V) (wk : W ≤ V) (hr : Reps U.sub V.sub r)
    (hw : ∀ i, Shift U W (r i)) (w : Subring (E W))
    {K : Type*} [Field K] (φ : E U →+* K) (v : ValuationSubring K)
    (h : ∀ y, pull wk y ∈ w → φ (pull le y) ∈ v)
    {x : E U} (hx : ∀ i, shift _ (hw i) x ∈ w) :
    φ x ∈ v := by
  obtain ⟨p,hp⟩ := (Corr.reps hr).equation x
  have s := hp.over wk hw
  have t : p.map (pull wk).toRingHom ∈ lifts w.subtype := by
    rw [s]
    refine prod_mem fun i _ => (mem_lifts _).mpr ⟨X - C ⟨_,hx i⟩, ?_⟩
    simp
  let g := φ.comp (pull le).toRingHom
  refine mem_of_root v (hp.monic.map g) (fun i => ?_) (hp.image le hr φ g (fun _ => rfl))
  rw [coeff_map]
  refine h _ ?_
  obtain ⟨a,ha⟩ := (lifts_iff_coeff_lifts _).mp t i
  rw [coeff_map] at ha
  exact ha ▸ a.property

lemma shift_smaller (h : W ≤ U) {g : G} (hg : g ∈ Subgroup.normalizer W.sub) :
    Shift U W g := by simpa using (Shift.normal hg).comp (Shift.one h)

lemma mul_recip_mul (x : E U) : x * recip x * x = x :=
  ext (by simp)

lemma map_recip {K : Type*} [Field K]
    (φ : E U →+* K) (x : E U) :
    φ (recip x) = (φ x)⁻¹ := by
  by_cases h : φ x = 0
  · have e : recip x * x * recip x = recip x := by simpa [show recip (recip x) = x from ext (by simp)] using mul_recip_mul (recip x)
    rw [← e,map_mul,map_mul,h]
    simp
  · exact eq_inv_of_mul_eq_one_right
      (mul_right_cancel₀ h (by rw [←map_mul,←map_mul,mul_recip_mul,one_mul]))

variable {q : Nat.Primes}

lemma widget_recip (v : Widget q (E U)) (x : E U) :
    v (recip x) = (v x)⁻¹ := by
  rw [←v.norm_pt,←v.norm_pt]
  exact (congrArg norm (map_recip v.pt.toRingHom x)).trans (norm_inv _)

lemma separate_big {s : Set (Widget q (E U))} (hs : s.Finite)
    {v : Widget q (E U)} (h : v ∉ s) :
    ∃ x, 1 < v x ∧ ∀ w ∈ s, w x < 1 := by
  obtain ⟨x,hx,hbig⟩ := Widget.splits hs h
  obtain ⟨a,ha,hb⟩ := norm_between (Cp q) (v.nonneg x) hx
  obtain ⟨c,rfl⟩ := (atPlace q).surjective a
  refine ⟨recip (x + algebraMap _ _ c), ?_,fun w hw => ?_⟩
  · rw [widget_recip,v.add_eq (by rw [v.scalar]; exact ha.ne),v.scalar,max_eq_right ha.le]
    exact (one_lt_inv₀ ((v.nonneg x).trans_lt ha)).mpr hb
  · have ht := hb.trans (hbig w hw)
    rw [widget_recip,w.add_eq (by rw [w.scalar]; exact ht.ne'),w.scalar,max_eq_left ht.le]
    exact inv_lt_one_of_one_lt₀ (hbig w hw)

lemma widget_conjugate {ι : Type} [Fintype ι] {r : ι → G}
    (le : U ≤ V) (wk : W ≤ V) (hr : Reps U.sub V.sub r)
    (hw : ∀ i, Shift U W (r i)) (v : Widget q (E U)) (w : Widget q (E W))
    (h : ∀ y, v (pull le y) = w (pull wk y)) :
    ∃ i, w.comap (shift _ (hw i)) = v := by
  by_contra hv
  obtain ⟨x,hx,small⟩ := separate_big
    (Set.finite_range (fun i => w.comap (shift _ (hw i)))) hv
  apply hx.not_ge
  rw [← v.norm_pt]
  apply via_conjugates le wk hr hw
    ((localSubring w.K).toSubring.comap w.pt.toRingHom)
    v.pt.toRingHom (localSubring v.K)
  · intro y hy
    change ‖w.pt _‖ ≤ 1 at hy
    change ‖v.pt _‖ ≤ 1
    rw [v.norm_pt,h,←w.norm_pt]
    exact hy
  · intro i
    change ‖w.pt _‖ ≤ 1
    rw [w.norm_pt]
    exact (small _ (Set.mem_range_self i)).le

lemma widget_deck (le : U ≤ V) (hn : V.sub ≤ Subgroup.normalizer U.sub)
    (v w : Widget q (E U)) (h : ∀ y, v (pull le y) = w (pull le y)) :
    ∃ g, ∃ hg : g ∈ V.sub, w.comap (deck g (hn hg)).toAlgHom = v := by
  obtain ⟨_,r,hr⟩ := U.reps V
  obtain ⟨i,rfl⟩ := widget_conjugate le le hr
    (fun i => .normal (hn (hr.mem i))) v w h
  exact ⟨r i,hr.mem i,Widget.ext (by
    intro x; rw [Widget.comap_apply,Widget.comap_apply]
    exact congrArg w (deck_eq_shift ..))⟩

@[elab_as_elim]
lemma top_induction {P : E ⊤ → Prop} (x : E ⊤)
    (const : ∀ c : ℂ, P (algebraMap ℂ _ c))
    (lin : ∀ a : ℂ, P (j ⊤ - algebraMap ℂ _ a))
    (mul : ∀ x y, P x → P y → P (x*y))
    (inv : ∀ x, P x → P (recip x)) :
    P x := by
  let f := algebraMap (RatFunc ℂ) (E ⊤)
  let e := algebraMap ℂ[X] (RatFunc ℂ)
  have c (a) : f (e (C a)) = algebraMap ℂ _ a := by
    change f (e (algebraMap ℂ ℂ[X] a)) = _
    rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (E ⊤),
      IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)]
  have p (p : ℂ[X]) : P (f (e p)) := by
    induction p using poly_ac_induction with
    | const a => rw [c]; exact const _
    | linear a =>
      rw [map_sub,map_sub,c,show f (e X) = j _ from base_X]
      exact lin _
    | mul p q hp hq => rw [map_mul,map_mul]; exact mul _ _ hp hq
  obtain ⟨r,rfl⟩ := top_surjective x
  have i (z) : f (z⁻¹) = recip (f z) := ext (fun t => by simp [f,eval_base])
  change P (f r)
  rw [← r.num_div_denom,div_eq_mul_inv,map_mul,i]
  exact mul _ _ (p _) (inv _ (p _))

lemma widget_top {v w : Widget q (E ⊤)}
    (hv : v.Gauss (j ⊤)) (hw : w.Gauss (j ⊤)) :
    v = w := by
  refine Widget.ext (fun x => ?_)
  induction x using top_induction with
  | const c => rw [v.scalar,w.scalar]
  | lin a => rw [hv,hw]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x hx => rw [widget_recip,widget_recip,hx]

lemma widget_over {v : Widget q (E U)} {w : Widget q (E W)}
    (hv : v.Gauss (j U)) (hw : w.Gauss (j W)) (y : E ⊤) :
    v (pull le_top y) = w (pull le_top y) := by
  have : v.comap (pull le_top) = w.comap (pull le_top) :=
    widget_top (by rwa [Widget.gauss_comap,pull_j]) (by rwa [Widget.gauss_comap,pull_j])
  exact DFunLike.congr_fun this y

/-! ### Realizing a level function in the tuple algebra -/

open scoped MatrixGroups

lemma realize {N : ℕ} [NeZero N] {f : GF.F} (h : f.Level N) :
    ∃ x : E (Level.principal N), eval (includeG 1) x = f ∧
      ∀ k, ∃ γ : SL(2,ℤ), eval (includeG k) x = GF.F.slash (GQ.int γ) f := by
  have e (k : Khat) : ∃ γ, GF.red N γ =
      GL2.diag 1 (Khat.reduce N k).det * (Khat.reduce N k)⁻¹ :=
    GF.exists_red _ (by simp)
  choose g hg using e
  have coh : Coherent (Level.principal N) (fun k => GF.F.slash (GQ.int (g k)) f) := by
    constructor
    · intro γ k
      rw [←GF.F.slash_mul, ←map_inv, ←map_mul]
      apply h.same
      have hd : (GF.red N γ).det = 1 := by
        rw [←red_int,Khat.det_reduce]; simp
      rw [hg,map_mul,red_int,map_mul,map_mul,map_inv,hg]
      simp [hd,mul_assoc]
    · intro k u hu
      apply h.same
      rw [Level.mem_principal] at hu
      rw [hg,hg,map_mul,hu,mul_one]
  obtain ⟨x,hx⟩ := exists_extend coh
  refine ⟨x, ?_, fun k => ⟨_,hx k⟩⟩
  rw [hx]
  exact h _ ((GF.mem_gamma _).mpr (by simp [hg]))

end E
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
