module

public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PlaceSpec
public import OAI.NumberTheory.BSD.C04.B.Complete.JetLocal
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
import OAI.NumberTheory.BSD.C03.Lit.Regional
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.HeckeWeil.AR.GapSum

/-!
# Independence of multiple jet packets

For an arbitrary bare place corresponding to a Spot, use
`AG.JetLocalAPI.split` to split a joint jet map with total depth
less than width. Specializing, we get independence. Then we can
approach full coverage with all widths held fixed, to get the law.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Multi
open ShaFiniteness Stage Obj HeckeWeil.AR Lit Filter AC
open scoped HeckeWeil.AR.DualLen
open RankCircuits RankCircuits.EC

variable {ι : Type} [Fintype ι]

private theorem pick {α : Type} {B : α → Type} [∀ i, Nonempty (B i)]
    {l : Filter α} {P : ∀ i, B i → Prop} (h : ∀ᶠ i in l, ∃ b, P i b) :
    ∃ b : ∀ i, B i, ∀ᶠ i in l, P i (b i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

private theorem epi_sum {C : Stage} {X : C.Obj} {Y : ι → C.Obj}
    (f : ∀ i, X ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ X)
    (hid : ∀ i, f i ∘ₒ g i = (Y i).id)
    (horth : ∀ i j, i ≠ j → f i ∘ₒ g j = 0) :
    len (Finset.univ.sup fun i => (f i).drange) = ∑ i, (Y i).vol := by
  have hs : Function.Surjective (Hom.pi f) := by
    intro y
    refine ⟨∑ i, g i (y i), ?_⟩
    funext i
    rw [Hom.pi_apply, map_sum, Finset.sum_eq_single i]
    · exact DFunLike.congr_fun (hid i) (y i)
    · exact fun j _ h => DFunLike.congr_fun (horth i j h.symm) (y j)
    · simp
  have hk : Finset.univ.sup (fun i => (f i).drange) = (Hom.pi f).drange := by
    refine le_antisymm (Finset.sup_le ?_) ?_
    · intro i _ x h
      exact congrFun (show (Hom.pi f) x = 0 from h) i
    · intro x h
      change (Hom.pi f) x = 0
      funext i
      have le := Finset.le_sup (f := fun j => (f j).drange) (Finset.mem_univ i)
      exact le h
  rw [hk, DCut.len_def, Hom.ofDual_drange, ← Hom.rk_eq_sub,
    Hom.rk_of_surjective hs, vol_pi]

private theorem small (w : ℝ) (d : ι → ℝ)
    (hs : ∑ i, max (d i) 0 < w) (i : ι) : d i ≤ w :=
  (le_max_left ..).trans <| le_trans
    (Finset.single_le_sum (f := fun j => max (d j) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i)) hs.le

private theorem small_nat (w : ℝ) (d : ι → ℝ)
    (hs : ∑ i, max (d i) 0 < w) :
    ∀ᶠ D in dlarge, ∑ i, powerNat (min (d i) w) D < powerNat w D := by
  filter_upwards [eventually_powerNat_lt
    (Finset.sum_nonneg fun _ _ => le_max_right ..) hs] with D hD
  refine lt_of_le_of_lt (Nat.le_floor ?_) hD
  rw [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    le_trans (Nat.cast_le.mpr <| powerNat_mono ((min_le_left ..).trans <| le_max_left ..) D)
      (powerNat_le (le_max_right ..) D)

private theorem dsp_mono {A : AC} (v : A.BarePlace) (t : ℝ)
    {B : A.Bundle} {X Y : B.DCut} (hX : B.DGood X) (h : X ≤ Y) :
    v.dsp t B X ≤ v.dsp t B Y :=
  (v.dwrapR _ _).monotone ((v.red t).cut_mono <| B.sat_mono hX h)

variable {E : Geo} {w : ℚ} {F : Amb} [NumberField F] {P : ι → Pt} {p : Nat.Primes}

theorem world_fin (v : Spot F p) :
    ∃ σ : ℂ ≃+* Cp p, v.world = .fin σ := by
  cases h : v.world with
  | inf => have := v.base_world; simp [h] at this
  | @fin q σ =>
    obtain rfl : q = p := by simpa [h] using v.base_world
    exact ⟨σ, rfl⟩

variable [AG.JetLocalAPI]

private theorem cols (good : E.Good p) (v : Spot F p)
    (hP : ∀ i, P i ∈ Defined E F)
    (sep : Pairwise fun i j => E.rho v.world (P i - P j) = 1)
    (d : ι → ℝ) (hs : ∑ i, max (d i) 0 < w) :
    ∃ g : ∀ i, (unarySpace (min (d i) (w : ℝ))).Mat (unarySpace w), ∀ i,
      (g i).localCost v 0 ∧
      (∀ᶠ D in dlarge, (jet E w F (P i) p (d i) * g i) D =
        (1 : (unarySpace (min (d i) w)).Mat (unarySpace (min (d i) w))) D) ∧
      ∀ j, i ≠ j → ∀ᶠ D in dlarge, (jet E w F (P i) p (d i) * g j) D = 0 := by
  obtain ⟨σ, hv⟩ := world_fin v
  rw [hv] at sep
  let (i : ι) (D : ℕ+) : DecidableEq ((unarySpace (min (d i) (w : ℝ))).idx D) :=
    inferInstanceAs (DecidableEq (Fin _))
  obtain ⟨g, hg⟩ := pick <| (small_nat w d hs).mono fun D hD =>
    AG.JetLocalAPI.split good σ P hP sep _ _
      (fun i => powerNat_mono (min_le_right (d i) (w : ℝ)) D) hD
  refine ⟨fun i => ⟨fun D => g D i⟩, fun i =>
    ⟨⟨hg.mono (fun _ h => (h i).2.2.1), ?_⟩,
      hg.mono ?_, fun j h => hg.mono fun _ hD => (hD i).2.1 j h⟩⟩
  · apply Space.Mat.localBound.of_radius
    rw [Spot.extAbs, hv]
    refine hg.mono fun D h => ?_
    rw [radius_zero]
    exact (h i).2.2.2
  · intro D h
    rw [Space.Mat.one_apply]
    exact (h i).1

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) [C.HasPlaces]
  [Coord.LocalAPI]

omit [AG.JetLocalAPI] in
private theorem lmap_mul_congr {X Y Z : Space} {R : Region ⊤} (t : ℝ)
    {f : Y.Mat Z} {g : X.Mat Y} {h : X.Mat Z}
    (h₁ : Y.grade = Z.grade) (h₂ : X.grade = Y.grade)
    (hf : f.LocalCost R 0) (hg : g.LocalCost R 0)
    (eq : ∀ᶠ D in dlarge, (f * g) D = h D) :
    C.lmap R t f ∘ₒ C.lmap R t g = C.lmap R t h := by
  rw [← C.lmap_mul t h₁ h₂ hf hg]
  exact C.lmap_congr (h₂.trans h₁) (hf.mul_zero_left hg)
    (Space.Mat.LocalCost.zero.congr (eq.mono fun D he => by simp only
      [Space.Mat.zero_apply, Space.Mat.sub_apply, he, sub_self]))

variable [PktAPI] [PktPlaceAPI]

private theorem dsp_len_lt (hw : 0 < w) (good : E.Good p) (v : Spot F p)
    (hP : ∀ i, P i ∈ Defined E F)
    (sep : Pairwise fun i j => E.rho v.world (P i - P j) = 1)
    (t : ℝ) (d : ι → ℝ) (hs : ∑ i, max (d i) 0 < w) :
    len (Finset.univ.sup fun i => (C.loc v le_top).dsp t (Z C w)
      (pkt C E w (P i) (d i))) = max t 0 * ∑ i, max (d i) 0 := by
  obtain ⟨g, hg⟩ := cols good v hP sep d hs
  let R : Region ⊤ := v.region le_top
  let V := C.loc v le_top
  have hR : R ≤ .rat p := v.region_le_rat _
  let f i := C.lmap R t (jet E w F (P i) p (d i))
  have hf i := jet_localCost hw (hP i) hR (d i)
  have hg' i : (g i).LocalCost R 0 := (hg i).1.region le_top
  let f' i := V.wrapRHom t (Z C w) t _ (f i)
  let g' i := V.wrapRHom t _ t (Z C w) (C.lmap R t (g i))
  have eq i : (C.loc v le_top).dsp t (Z C w) (pkt C E w (P i) (d i)) =
      (f' i).drange :=
    congrArg (fun x => V.dwrapR t _ (OrderDual.toDual x))
      (sp_pkt C hw (hP i) hR t _)
  simp_rw [eq]
  rw [epi_sum f' g' ?_ ?_, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [V.vol_RL, unarySpace_rank, min_eq_left (small _ d hs i)]
  · intro i
    have h := lmap_mul_congr C t (by rfl) (by rfl) (hf i) (hg' i) (hg i).2.1
    rw [C.lmap_one] at h
    exact congrArg (V.wrapRHom t _ t _) h
  · intro i j ne
    have h := lmap_mul_congr C t (by rfl) (by rfl) (hf i) (hg' j) (h := 0)
      ((hg i).2.2 j ne)
    rw [C.lmap_zero R t (by rfl)] at h
    exact congrArg (V.wrapRHom t _ t _) h

open scoped Topology

theorem dsp_len_ge (hw : 0 < w) (good : E.Good p) (v : Spot F p)
    (hP : ∀ i, P i ∈ Defined E F)
    (sep : Pairwise fun i j => E.rho v.world (P i - P j) = 1)
    (t : ℝ) (d : ι → ℝ) :
    max t 0 * min (∑ i, max (d i) 0) w ≤
      len (Finset.univ.sup fun i => (C.loc v le_top).dsp t (Z C w)
        (pkt C E w (P i) (d i))) := by
  rcases lt_or_ge (∑ i, max (d i) 0) (w : ℝ) with hs | hs
  · rw [dsp_len_lt C hw good v hP sep t d hs, min_eq_left hs.le]
  rw [min_eq_right hs]
  have hw' : 0 < (w : ℝ) := Rat.cast_pos.mpr hw
  refine le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (w : ℝ))
    (tendsto_id.const_mul (max t 0))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw')]
    with a (ha : a < w) (ha' : 0 < a)
  let c := a / (∑ i, max (d i) 0)
  have hc : 0 < c := div_pos ha' (hw'.trans_le hs)
  have hc' : c ≤ 1 := (div_le_one (hw'.trans_le hs)).mpr (ha.le.trans hs)
  let d' i := min (c * d i) (d i)
  have md i : max (d' i) 0 = c * max (d i) 0 := by
    unfold d'
    rcases le_total 0 (d i) with h | h
    · rw [min_eq_left (mul_le_of_le_one_left h hc'), max_eq_left (mul_nonneg hc.le h),
        max_eq_left h]
    · rw [max_eq_right (min_le_of_right_le h), max_eq_right h, mul_zero]
  have hs' : ∑ i, max (d' i) 0 = a := by
    simp_rw [md, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ (hw'.trans_le hs).ne'
  change max t 0 * a ≤ _
  rw [← hs', ← dsp_len_lt C hw good v hP sep t d' (hs'.trans_lt ha)]
  have hp i := Defined.algebraic F (hP i)
  exact len_mono (Finset.sup_mono_fun fun i _ =>
    dsp_mono _ _ (pkt_dgood C hw (hp i) _) (pkt_mono C hw (hp i) (min_le_right ..)))

theorem full_sp (hw : 0 < w) (good : E.Good p) (v : Spot F p)
    (hP : ∀ i, P i ∈ Defined E F)
    (sep : Pairwise fun i j => E.rho v.world (P i - P j) = 1)
    (t : ℝ) (d : ι → ℝ) (hs : (w : ℝ) ≤ ∑ i, max (d i) 0) :
    (Finset.univ.sup fun i => OrderDual.toDual
      ((C.loc v le_top).sp t (Z C w) (OrderDual.ofDual (pkt C E w (P i) (d i))))) = ⊤ := by
  apply (C.loc v le_top).dwrapR t (Z C w) |>.injective
  rw [map_finset_sup, TopHomClass.map_top]
  refine eq_of_len_eq le_top (le_antisymm (len_mono le_top) ?_)
  rw [DCut.len_top, BarePlace.vol_RL, rank_Z C hw]
  have h := dsp_len_ge C hw good v hP sep t d
  rw [min_eq_right hs] at h
  exact h

omit [AG.JetLocalAPI] [Coord.LocalAPI] [PktAPI] [PktPlaceAPI] in
private theorem exists_fresh (hP : ∀ i, P i ∈ Algebraic E) (hinj : Function.Injective P) :
    ∃ p, E.Good p ∧ ∀ e : ℂ ≃+* Cp p,
      Pairwise fun i j => E.rho (.fin e) (P i - P j) = 1 := by
  have hev (i j : ι) :
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p,
        i ≠ j → E.rho (.fin e) (P i - P j) = 1 := by
    have hx := (mem_defined.mp ((Algebraic E).sub_mem (hP i) (hP j))).1
    exact (cofinite_v_le_one hx).mono fun _ h e ne =>
      (E.rho_eq_one ..).mpr ⟨sub_ne_zero.mpr (hinj.ne ne), h e⟩
  obtain ⟨p, hp, h⟩ := ((cofinite_good E).and <| eventually_all.mpr fun i =>
    eventually_all.mpr (hev i)).exists
  exact ⟨p, hp, fun e i j => h i j e⟩

omit [AG.JetLocalAPI] [Coord.LocalAPI] [PktAPI] [PktPlaceAPI] in
theorem together (hP : ∀ i, P i ∈ Algebraic E) :
    ∃ G : Amb, NumberField G ∧ ∀ i, P i ∈ Defined E G := by
  classical
  suffices h : ∀ s : Finset ι, ∃ G : Amb, NumberField G ∧ ∀ i ∈ s, P i ∈ Defined E G by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨G, _, hG⟩ := ih
    obtain ⟨H, _, hH⟩ := exists_defined (hP i)
    refine ⟨G ⊔ H, inferInstance, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Defined.mono le_sup_right hH
    · exact Defined.mono le_sup_left (hG _ hj)

theorem pkt_len_law (hw : 0 < w)
    (hP : ∀ i, P i ∈ Algebraic E) (hinj : Function.Injective P)
    (d : ι → ℝ) :
    len (Finset.univ.sup fun i => pkt C E w (P i) (d i)) =
      len (⊤ : (Z C w).DCut) * min 1 ((∑ i, max (d i) 0) / w) := by
  have hw' : 0 < (w : ℝ) := Rat.cast_pos.mpr hw
  have htop : len (⊤ : (Z C w).DCut) = w :=
    DCut.len_top.trans (rank_Z C hw)
  rw [htop, mul_min_of_nonneg _ _ hw'.le, mul_one, mul_div_cancel₀ _ hw'.ne', min_comm]
  refine le_antisymm (le_min ((len_sum ..).trans (Finset.sum_le_sum ?_))
    ((len_mono le_top).trans_eq htop)) ?_
  · intro i _
    rw [pkt_len C hw (hP i)]
    exact max_le_max (min_le_left ..) le_rfl
  let x i := pkt C E w (P i) (d i)
  have hg i : (Z C w).DGood (x i) := pkt_dgood C hw (hP i) (d i)
  have hs (s : Finset ι) : (Z C w).DGood (s.sup x) := by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact (Z C w).good_top
    | @insert i s _ ih =>
      rw [Finset.sup_insert]
      exact (hg i).good.inf ih
  obtain ⟨G, _, hG⟩ := together hP
  obtain ⟨q, hq, sep⟩ := exists_fresh hP hinj
  obtain ⟨v⟩ := (inferInstance : Nonempty (Spot G q))
  obtain ⟨σ, hv⟩ := world_fin v
  let V := C.loc v le_top
  have hd := dsp_len_ge C hw hq v hG (by rw [hv]; exact sep σ) 1 d
  rw [max_eq_left zero_le_one, one_mul] at hd
  have h : (Finset.univ.sup fun i => V.dsp 1 (Z C w) (x i)) ≤
      V.dsp 1 (Z C w) (Finset.univ.sup x) :=
    Finset.sup_le (fun i hi => dsp_mono V 1 (hg i) (Finset.le_sup (f := x) hi))
  have hh := len_mono h
  rw [V.len_dsp 1 (hs _), max_eq_left zero_le_one, one_mul] at hh
  exact hd.trans hh

theorem pkt_len_finset (hw : 0 < w)
    {α : Type} {Q : α → Pt} (hQ : ∀ i, Q i ∈ Algebraic E)
    (hinj : Function.Injective Q)
    (s : Finset α) (d : α → ℝ) :
    len (s.sup fun i => pkt C E w (Q i) (d i)) =
      len (⊤ : (Z C w).DCut) * min 1 ((∑ i ∈ s, max (d i) 0) / w) := by
  rw [← Finset.sup_attach, ← Finset.sum_attach]
  exact pkt_len_law C hw (P := fun i : s => Q i) (fun i => hQ i)
    (hinj.comp Subtype.val_injective) (fun i => d i)

end OAI.NumberTheory.BSD.Horiz.Multi
