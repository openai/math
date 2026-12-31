module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.DeskMerge
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Realize

/-!
# Affording low price scenes

Stock need not define a valid budget on the desk, but does after fusion.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Global Filter Sites CategoryTheory TensorProduct Via

variable {k : Type} [Field k] [Points k]

private lemma on_add {R S : CommAlgCat.{0} k} {d : Deco S} {b : Budget R} {f : R ⟶ S}
    {n m} {t} {x y : d.O} (hx : b.On f n x t) (hy : b.On f m y t) : b.On f (n+m) (x+y) t := by
  obtain ⟨a,rfl,h⟩ := hx
  obtain ⟨z,rfl,g⟩ := hy
  refine ⟨_,map_add _ a z,Short.add (Short.mono h ?_) (Short.mono g ?_)⟩
  · rintro _ ⟨_,_,ha,hp,rfl⟩
    exact ⟨_,_, ha.trans (by exact_mod_cast Nat.le_add_right ..),hp,rfl⟩
  · rintro _ ⟨_,_,ha,hp,rfl⟩
    exact ⟨_,_, ha.trans (by exact_mod_cast Nat.le_add_left ..),hp,rfl⟩

private lemma on_sum {R S : CommAlgCat.{0} k} {d : Deco S} {b : Budget R} {f : R ⟶ S}
    {ι : Type} {x : ι → d.O} {n t} (hx : ∀ i, b.On f n (x i) t) (s : Finset ι) :
    b.On f (s.card*n) (∑ i ∈ s, x i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,.zero⟩
  | @insert a s h ih =>
    rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, add_comm _ 1, add_mul, one_mul]
    exact on_add (hx a) ih

namespace Desk

variable (X : Desk k)

private def cash : Filter (Budget X.R) where
  sets := {U | ∃ s, s ⊆ X.stock ∧ s.Countable ∧ ∀ t, s ⊆ t → X.cashbox 1 t ∈ U}
  univ_sets := ⟨∅, Set.empty_subset _, Set.countable_empty, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨s,hs,hc,h⟩ he
    exact ⟨_,hs,hc,fun _ ht => he (h _ ht)⟩
  inter_sets := by
    rintro _ _ ⟨s,hs,hc,h⟩ ⟨t,ht,htc,ht'⟩
    exact ⟨_, Set.union_subset hs ht, hc.union htc, fun _ he =>
      ⟨h _ (Set.subset_union_left.trans he), ht' _ (Set.subset_union_right.trans he)⟩⟩

private instance : CountableInterFilter X.cash where
  countable_sInter_mem I h hI := by
    have : Countable I := h
    choose s hs hc he using fun i : I => hI i.1 i.2
    exact ⟨_, Set.iUnion_subset hs, Set.countable_iUnion hc, fun _ ht =>
      Set.mem_sInter.mpr fun i hi => he ⟨i,hi⟩ _ ((Set.subset_iUnion _ _).trans ht)⟩

variable [X.Geared] [Points.HeightAPI k] [Points.AccessAPI k] [HaveOmega k]
  [HaveComponent k] [ClockRead k] [RatPSD.StepAction] [X.Working]

private lemma cash_real {f h} (x : X.room.DL f h) {t} (hx : ‖x.val‖ < t)
    (a : Reals (away X.R f)) (ha : ‖a‖ ≤ 1) :
    ∀ᶠ b in X.cash, b.On (toAway _ f) 1
      ((Patch X.d f).act (toComplex a) (X.room.rawL _ _ x)) t := by
  let V := X.patch f h
  obtain ⟨w,hw⟩ := (X.raw.patch f h).exists_symbol x
  have ev : ∀ᶠ b in X.cash, ∀ i, ‖V.toOpen.val (w i)‖ < t →
      b.Pays V.map V.dec (w i) t := by
    refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun hi => ?_
    obtain ⟨_,hs,hs',hp⟩ := V.payment (hw.pb i) zero_lt_one (by rwa [one_mul])
    exact ⟨_,hs',hs.countable,fun _ ht => hp.mono (X.cashbox_mono 1 ht)⟩
  refine ev.mono fun b hb => ⟨a ⊗ₜ[ℚ] w, ?_, Short.of ⟨_,_, by simpa, ?_,rfl⟩⟩
  · erw [Expr.realize_tmul, (X.raw.patch _ _).sends w _ hw]
    rfl
  · exact (hw.lim.norm.eventually (gt_mem_nhds hx)).mono fun i => hb i

private lemma cash_complex {f h} (x : X.room.DL f h) {t} (hx : ‖x.val‖ < t)
    (a : Complexes (away X.R f)) (ha : ‖a‖ ≤ 1) :
    ∀ᶠ b in X.cash, b.On (toAway _ f) 2 ((Patch X.d f).act a (X.room.rawL _ _ x)) t := by
  let u : Reals (away X.R f) := ⟨_, Complex.continuous_re.comp a.continuous⟩
  let v : Reals (away X.R f) := ⟨_, Complex.continuous_im.comp a.continuous⟩
  have hu : ‖u‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun p =>
    (Complex.abs_re_le_norm _).trans ((a.norm_coe_le_norm p).trans ha)
  have hv : ‖v‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun p =>
    (Complex.abs_im_le_norm _).trans ((a.norm_coe_le_norm p).trans ha)
  have e : a = toComplex u + Complex.I • toComplex v := by
    ext p : 1
    change _ = (a p).re + Complex.I * (a p).im
    rw [mul_comm, Complex.re_add_im]
  filter_upwards [X.cash_real x hx u hu, X.cash_real (Complex.I • x) (t := t)
    (by simpa [norm_smul]) v hv] with b h₁ h₂
  rw [map_smul, map_smul] at h₂
  rw [e, map_add, map_smul]
  exact on_add h₁ h₂

variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ : Col ι X.d.O} {n : ℕ}

omit [RatPSD.StepAction] in
private lemma peak {J : Type} [Fintype J] (j : J) {f : J → ℝ} {r} (h : ∑ i, f i < r)
    (h₀ : ∀ i, 0 ≤ f i) : f j < r :=
  (Finset.single_le_sum (fun i _ => h₀ i) (Finset.mem_univ j)).trans_lt h

private lemma cash_scene (p : X.room.Scene γ n) {t : ℝ} (ht : 0 < t)
    (hp : p.price < t^2) (i : ι) :
    ∀ᶠ b in X.cash, b.Affords (2+n*2) (mv₂ (stepAct X.d) p.u.val γ i) t := by
  suffices he : ∀ᶠ b in X.cash, ∀ k, b.On (toAway _ (p.cell k).f) (2+n*2)
      (X.d.ores (p.cell k).f (mv₂ (stepAct X.d) p.u.val γ i)) t by
    refine he.mono fun b hb => Budget.affords_of_on p.cover ?_ hb
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    exact p.le.trans (by omega)
  refine eventually_all.mpr fun k => ?_
  let c := p.cell k
  have hlt : ‖(c.x i).val‖^2 + ∑ j, ‖(c.y i j).val‖^2 < t^2 := by
    unfold Room.Scene.price Room.Scene.cost at hp
    exact peak i (peak k hp (by intro; positivity)) (by intro; positivity)
  have hx : ‖(c.x i).val‖ < t :=
    lt_of_pow_lt_pow_left₀ 2 ht.le ((le_add_of_nonneg_right (by positivity)).trans_lt hlt)
  have hy j : ‖(c.y i j).val‖ < t := by
    apply lt_of_pow_lt_pow_left₀ 2 ht.le
    exact peak j ((le_add_of_nonneg_left (by positivity)).trans_lt hlt) (by intro; positivity)
  filter_upwards [X.cash_complex _ hx 1 ((ContinuousMap.norm_le _ zero_le_one).mpr (by simp)),
    eventually_all.mpr fun j => X.cash_complex _ (hy j) _ (c.bound i j)] with b h g
  rw [p.shows k i]
  rw [map_one] at h
  exact on_add h (by simpa using on_sum g Finset.univ)

public lemma brittle (h : ∀ ε : ℝ, 0 < ε → ∃ p : X.room.Scene γ n, p.price < ε) :
    ∃ (f : X.B.Fold) (hf : X.Preserves f) (u : ℕ → Via.Gauge ι (Step X.R)),
      ∀ i, X.d.Small (fun j => (X.fold_maps hf).ok.omap (mv₂ (stepAct X.d) (u j).val γ i)) := by
  choose p hp using fun j => h _ (sq_pos_of_pos (tol_pos j))
  obtain ⟨s,hs,hc,he⟩ := eventually_countable_forall.mpr fun j =>
    eventually_all.mpr (X.cash_scene (p j) (tol_pos j) (hp j))
  obtain ⟨c,hv⟩ := (X.valid_mapped hs hc ∅ 1).exists
  refine ⟨_,c.good, fun j => (p j).u, fun i =>
    Deco.Tiny.toSmall (Deco.tiny_iff.mpr ⟨_,hv,2+n*2,_,tendsto_tol,fun j => ?_⟩)⟩
  exact (he s le_rfl j i).map (X.fold_maps c.good).ok
