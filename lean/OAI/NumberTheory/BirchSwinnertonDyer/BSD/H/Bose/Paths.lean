module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Zones
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Nu

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open Flat MeasureTheory Filter
open scoped RealInnerProductSpace Topology Classical

variable {P Q K R S Λ Γ I J E : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!
Comparison via auxiliary path model. Rows: independent edges of every
path. Add a tap of the difference between that path-sum and
the best path-sum, at the path's weakest pair (at zero). Strict.
Feed edges from wires summing to z along each path; these extra
taps evaluate to zero. Thus adding a tap of z costs at most the
model increment, controlled by extrusion.
-/

section Move
variable (p : TF P K) (t : ℝ) (f : Q → P)

lemma fee_move (σ : S → Pair Q) (m) :
    fee p t (fun i => (σ i).mapX f) (move (Pair.mapX f) m) =
      fee (p.pull f) t σ m := by
  rw [fee_eq,fee_eq]
  rw [fac_move_impl,Factor.price_map]

lemma star_move (a : Pair Q) (l) :
    star p t (a.mapX f) (l.map (Pair.mapX f)) = star (p.pull f) t a l := by
  unfold star
  rw [←fee_move]
  simp [move,bundle,List.map_map,Function.comp_def]

lemma pull_realizes [PseudoMetricSpace P] [PseudoMetricSpace Q] {p : TF P K}
    (hp : p.Realizes) {f : Q → P} (hf : Isometry f) : (p.pull f).Realizes := by
  intro x y
  rw [TF.pull_dist,hp _ _, hf.dist_eq]

lemma compare_move [Finite Λ] [Fintype S]
    (ρ : R → Pair P) (A : Factor P K Λ) {s} (σ : S → Pair Q)
    {m} {z} {a} (h : Linear ((z,a)::m))
    (w : S → Signal R K Λ)
    (hx : ∀ i, Has p t ρ A s (w i) ((σ i).mapX f))
    (hy : ∀ b ∈ m, Has p t ρ A s (feed w b.1) (b.2.mapX f)) :
    val p t ρ A ((feed w z,a.mapX f)::s) + fee (p.pull f) t σ m ≤
      val p t ρ A s + fee (p.pull f) t σ ((z,a)::m) := by
  rw [←fee_move,←fee_move]
  refine compare_model (n := [(z,a.mapX f)]) p t ρ A _ w ?_ ?_ hx ?_
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact h c (List.mem_cons_of_mem _ hc)
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact h (z,a) List.mem_cons_self
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact hy c hc

end Move

variable [PseudoMetricSpace P] [Finite Λ]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {p : TF P K} {t : ℝ} {f : E → P} {ρ : R → Pair P} {A : Factor P K Λ} {s : Bose P R K Λ}

/-- Wire decomposition -/
def Split (p : TF P K) (t : ℝ) (f : E → P) (ρ : R → Pair P) (A : Factor P K Λ)
    (s : Bose P R K Λ) (z : Signal R K Λ) (d : Finset (Pair E)) : Prop :=
  ∃ w : d → Signal R K Λ,
    (∀ i, Has p t ρ A s (w i) (i.val.mapX f)) ∧ (∑ i, w i) = z

lemma via_paths [Finite J] (hp : p.Realizes) (ht : 0 < t) (hf : Isometry f)
    (D : Paths J E) {z : Signal R K Λ}
    (hd : ∀ j, Split p t f ρ A s z (D.d j))
    {a} (ha : D.head.Beats a)
    {g} (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ D.Guard q (a.eval q - g q)) :
    val p t ρ A ((z,a.mapX f)::s) ≤ val p t ρ A s + ↑(∫ q, g q ∂nu t) := by
  let := Fintype.ofFinite J
  let S := Σ j, ↥(D.d j)
  let σ : S → Pair E := fun i => i.2
  let x (j : J) : Signal S K Unit := ∑ i : D.d j, Signal.X ⟨j,i⟩
  let y (j : J) := x D.best - x j
  let m := wires σ (K:=K) (Λ:=Unit) Signal.X ++
    Finset.univ.toList.map (fun j => (y j,D.weak j))
  have mem (b) : b ∈ m ↔ (∃ i, b = (Signal.X i,σ i)) ∨ ∃ j, b = (y j,D.weak j) := by
    simp [m,wires,eq_comm]
  have fm : Full σ m := fun i => (mem _).mpr (.inl ⟨i,rfl⟩)
  have xf (j b) (h : (D.weak j).Beats b) :
      x j ∈ forms {i | Down (b - σ i)} := by
    refine AddSubgroup.sum_mem _ (fun i _ => forms_X ?_)
    change Down (b-i.val)
    rw [← sub_add_sub_cancel b (D.weak j)]
    exact (Clause.beats_down.mp h).add (Clause.beats_down.mp (D.low j _ i.property))
  have hm : Strict σ m := by
    intro b hb
    rcases (mem b).mp hb with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact forms_X (show Down (σ i - σ i) from .inl (sub_self _))
    · exact AddSubgroup.sub_mem _ (xf _ _ (D.beats j)) (xf _ _ (.inr rfl))
  have hn : Strict σ ((x D.best,a)::m) := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact xf _ _ ha
    exact hm b hb
  have hz (j) : x D.best ∈ AddSubgroup.closure {v | ∃ b ∈ D.d j, (v,b) ∈ m} := by
    rw [show x D.best = y j + x j from (sub_add_cancel ..).symm]
    refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_)
      (AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.subset_closure ?_))
    · exact ⟨_,D.mem j,(mem _).mpr (.inr ⟨j,rfl⟩)⟩
    exact ⟨_,i.property,fm ⟨j,i⟩⟩
  choose u hu eu using hd
  let w : S → Signal R K Λ := fun i => u i.1 i.2
  have hw (i) : Has p t ρ A s (w i) ((σ i).mapX f) := hu i.1 i.2
  have eval (j) : feed w (x j) = z := by
    simp only [x,map_sum,feed_X]
    exact eu j
  have hy : ∀ b ∈ m, Has p t ρ A s (feed w b.1) (b.2.mapX f) := by
    intro b hb
    rcases (mem b).mp hb with ⟨i,rfl⟩|⟨j,rfl⟩
    · simpa only [feed_X] using hw i
    · simp only [y,map_sub,eval,sub_self]
      exact Has.zero
  have hp' := pull_realizes hp hf
  have h := (compare_move p t f ρ A σ hn.linear w hw hy).trans
    (add_le_add le_rfl (zone_cmp hp' ht D hm fm hn ha hz hg hr))
  rw [eval, add_comm (fee ..), ←add_assoc, fee_num hp' ht hm] at h
  exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h

lemma near_small [Nontrivial E] (ht : 0 < t) {g : E → ℝ} (hg : Integrable g (nu t))
    {U V : E → Prop} (hu : ∀ᶠ q in 𝓝 0, U q) (hv : ∀ᵐ q ∂nu t, V q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, U q ∧ V q ∧ g q < δ := by
  by_contra! h
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp hu
  let c := min δ (r^2)
  have hc : 0 < c := by unfold c; positivity
  have hi : Integrable (fun _ : E => c) (nu t) := by
    refine (hg.abs.add (Frequency.integrable_sq_nu_impl _)).mono'
      aestronglyMeasurable_const ?_
    filter_upwards [hv] with q hq
    simp only [Real.norm_eq_abs,abs_of_pos hc,Pi.add_apply]
    rcases lt_or_ge ‖q‖ r with e|e
    · specialize h q (hu (by simpa using e)) hq
      exact (min_le_left ..).trans (h.trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (sq_nonneg _))))
    · exact (min_le_right ..).trans (le_add_of_nonneg_of_le (abs_nonneg _) (by gcongr))
  have := (integrable_const_iff_isFiniteMeasure hc.ne').mp hi
  exact (measure_lt_top (nu t : Measure E) Set.univ).ne (Frequency.nu_infinite ht)

lemma via_net [Nontrivial E] (hp : p.Realizes) (ht : 0 < t) (hf : Isometry f)
    {z : Signal R K Λ} (hz : z ≠ 0)
    (u : Finset (Pair E)) (hi : Set.InjOn Prod.snd (u : Set (Pair E)))
    {δ : ℝ} (hδ : 0 < δ) {a : Pair E}
    {g} (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ ∃ d ⊆ u, Split p t f ρ A s z d ∧
      ∀ b ∈ d, a.eval q - g q + δ ≤ b.eval q) :
    val p t ρ A ((z,a.mapX f)::s) ≤ val p t ρ A s + ↑(∫ q, g q ∂nu t) := by
  let v := u.powerset.filter (Split p t f ρ A s z)
  have mv (d) : d ∈ v ↔ d ⊆ u ∧ Split p t f ρ A s z d := by simp [v]
  have sub (j : v) := ((mv _).mp j.property).1
  have spl (j : v) := ((mv _).mp j.property).2
  have ne (j : v) : j.val.Nonempty := by
    rcases j with ⟨d,hd⟩
    by_contra h
    obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
    obtain ⟨w,-,ew⟩ := ((mv _).mp hd).2
    exact hz (by rw [←ew]; simp)
  choose w mw lw using fun j => Finset.exists_min_image _ Prod.snd (ne j)
  have ex : ∃ j, a.2 < (w j).2 := by
    have hu : ∀ᶠ q in 𝓝 0, ∀ j, Pair.eval (w j) q - a.eval q < (w j).2 - a.2 + δ/2 := by
      refine eventually_all.mpr (fun j => ?_)
      exact (((Pair.continuous_eval _).sub (Pair.continuous_eval _)).continuousAt).eventually
        (gt_mem_nhds (by simp; positivity))
    obtain ⟨q,hq,⟨-,d,hd,sd,h⟩,hq'⟩ := near_small ht hg hu hr (half_pos hδ)
    let j : v := ⟨d,(mv _).mpr ⟨hd,sd⟩⟩
    exact ⟨j,by linarith [hq j,h _ (mw j)]⟩
  obtain ⟨i,hwi⟩ := ex
  have : Nonempty (↥v) := ⟨i⟩
  obtain ⟨k,hk⟩ := Finite.exists_max (fun j => (w j).2)
  have beat {b c : Pair E} (hb : b ∈ u) (hc : c ∈ u) (h : b.2 ≤ c.2) :
      c.Beats b := h.lt_or_eq.imp_right (hi hb hc)
  have mem (j) := sub j (mw j)
  let D : Paths (↥v) E :=
    ⟨Subtype.val,fun j => hi.mono (sub j), w,mw,
      fun j _ hb => beat (mem j) (sub j hb) (lw j _ hb),
      k,fun j => beat (mem j) (mem k) (hk j)⟩
  refine via_paths hp ht hf D spl (.inl (hwi.trans_le (hk i))) hg ?_
  filter_upwards [hr] with q hq
  obtain ⟨hq,d,hd,sd,h⟩ := hq
  exact ⟨hq,⟨d,(mv _).mpr ⟨hd,sd⟩⟩,fun b hb =>
    (le_add_of_nonneg_right hδ.le).trans (h b hb)⟩

private lemma perturb {F : Type} (l : List (Pair F)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Finset (Pair F), Set.InjOn Prod.snd (u : Set (Pair F)) ∧
      ∀ a ∈ l, ∃ c ∈ Set.Ioo (a.2-δ) a.2, (a.1,c) ∈ u := by
  induction l with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨u,hi,hu⟩ := ih
    obtain ⟨c,hc,hn⟩ := (Set.Ioo_infinite (sub_lt_self a.2 hδ)).exists_notMem_finset
      (u.image Prod.snd)
    refine ⟨insert (a.1,c) u, ?_, List.forall_mem_cons.mpr ⟨⟨c,hc,by simp⟩,?_⟩⟩
    · rw [Finset.coe_insert,Set.injOn_insert (fun h =>
        hn (Finset.mem_image.mpr ⟨_,h,rfl⟩))]
      exact ⟨hi,fun e => hn (Finset.mem_image.mpr e)⟩
    · intro b hb
      obtain ⟨d,hd,hm⟩ := hu b hb
      exact ⟨d,hd,by simp [hm]⟩

omit [PseudoMetricSpace P] in
private lemma lower_sc (L : ℝ → Layout P I) (a : I → K)
    (hf : ∀ x, (L x).fmt = (L 0).fmt)
    (hc : ∀ i, Continuous (fun x => (L x).score i))
    {b} (h : ∀ ε > 0, p.price (L ε) a ≤ b) :
    p.price (L 0) a ≤ b := by
  refine TF.price_le (fun s _ hs => ?_)
  rw [← TF.price_eq_eval]
  by_contra! g
  obtain ⟨x,hx,hx'⟩ := EReal.exists_between_coe_real g
  obtain ⟨y,hy,hy'⟩ := EReal.exists_between_coe_real hx'
  have d := EReal.coe_lt_coe_iff.mp hy
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i : s, (L 0).score i ≤ (L ε).score i + (y-x) := by
    refine eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr (fun i => ?_))
    exact ((hc i).add continuous_const).continuousAt.eventually
      (le_mem_nhds (by dsimp; linarith))
  obtain ⟨ε,he,hε⟩ := (this.and self_mem_nhdsWithin).exists
  refine hy'.not_ge ((TF.price_select (L:= (L ε).shift (y-x)) (a:=a) p Subtype.val
    ?_ (fun _ => rfl) (fun i _ => he i)).trans ?_)
  · change Format.Morph _ (L ε).fmt _
    rw [hf]; exact Format.morph_sub hs
  · rw [TF.price_shift]
    refine (add_le_add ((h ε hε).trans hx.le) le_rfl).trans ?_
    rw [← EReal.coe_add,add_sub_cancel]

omit [PseudoMetricSpace P] in
lemma val_lower {z : Signal R K Λ} {x : P} {c : ℝ} {b}
    (h : ∀ ε > 0, val p t ρ A ((z,(x,c-ε))::s) ≤ b) :
    val p t ρ A ((z,(x,c))::s) ≤ b := by
  rw [← sub_zero c]
  simp only [val,fac_pf,pf_cons,tap] at h ⊢
  generalize pf t s = B at h ⊢
  cases A with | of I L a =>
  cases B with | of J M d =>
  simp only [Factor.of_mul,pack_of,Factor.price_of] at h ⊢
  refine lower_sc (fun ε => L.prod (((leg t (x,c-ε)).prod M).prod (rows t ρ))) _
    (fun _ => rfl) ?_ h
  intro i
  simp [leg]
  fun_prop

lemma via_menu [Nontrivial E] (hp : p.Realizes) (ht : 0 < t) (hf : Isometry f)
    {z : Signal R K Λ} {a : Pair E}
    (menu : List (Pair E))
    {g} (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ z ∈ AddSubgroup.closure
      {x | ∃ y ∈ menu, Has p t ρ A s x (y.mapX f) ∧ a.eval q - g q ≤ y.eval q}) :
    val p t ρ A ((z,a.mapX f)::s) ≤ val p t ρ A s + ↑(∫ q, g q ∂nu t) := by
  refine val_lower (fun ε hε => ?_)
  by_cases hz : z = 0
  · rw [hz,Has.eq Has.zero]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr
      (integral_nonneg_of_ae (hr.mono (fun _ h => h.1))))
  let b : Pair E := (a.1,a.2-ε)
  obtain ⟨u,hi,hu⟩ := perturb menu (half_pos hε)
  refine via_net (a:=b) hp ht hf hz u hi (half_pos hε) hg ?_
  filter_upwards [hr] with q hq
  let d := u.filter (fun x => b.eval q - g q + ε/2 ≤ x.eval q)
  refine ⟨hq.1, d, Finset.filter_subset .., ?_, fun _ h => (Finset.mem_filter.mp h).2⟩
  refine AddSubgroup.closure_induction (p := fun z _ => Split p t f ρ A s z d)
    ?_ ?_ ?_ ?_ hq.2
  · rintro x ⟨y,hy,hm,he⟩
    obtain ⟨c,⟨hc,hc'⟩,h⟩ := hu y hy
    let j : d := ⟨(y.1,c), Finset.mem_filter.mpr ⟨h, by
      dsimp [Pair.eval,b] at he ⊢
      linarith⟩⟩
    refine ⟨fun i => if i = j then x else 0, fun i => ?_, by simp⟩
    dsimp only
    split
    · next h =>
        subst i
        exact Has.lower ht hm hc'.le
    · exact Has.zero
  · exact ⟨fun _ => 0, fun _ => Has.zero, by simp⟩
  · rintro x y _ _ ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    exact ⟨fun i => u i + v i, fun i => Has.add (hu i) (hv i),
      by rw [Finset.sum_add_distrib,eu,ev]⟩
  · rintro x _ ⟨u,hu,eu⟩
    exact ⟨fun i => -u i, fun i => Has.neg (hu i), by rw [Finset.sum_neg_distrib,eu]⟩


theorem price_read_impl [Nontrivial E] (hp : p.Realizes) (ht : 0 < t) (hf : Isometry f)
    (A : Factor P K Λ) (ρ : R → Pair P)
    {z : Signal R K Λ} {a : Pair E} {g : E → ℝ}
    (hg : Integrable g (nu t))
    (hr : ∀ᵐ q ∂nu t, 0 ≤ g q ∧ z ∈ span s f q (a.eval q - g q)) :
    val p t ρ A ((z,a.mapX f)::s) ≤ val p t ρ A s + ↑(∫ q, g q ∂nu t) := by
  refine via_menu hp ht hf (s.map fun x => x.2.mapX (Function.invFun f)) hg ?_
  filter_upwards [hr] with q hq
  refine ⟨hq.1, AddSubgroup.closure_mono ?_ hq.2⟩
  rintro x ⟨y,hm,he⟩
  exact ⟨y,List.mem_map.mpr ⟨_,hm,Prod.ext
    (Function.leftInverse_invFun hf.injective _) rfl⟩, Has.mem hm,he⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
