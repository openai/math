module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Stripe

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder.Send
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic

/-!
# Peeling profile heights

We extend single-height vanishing to all profiles.

* Split the seam to reduce, locally in the phase pair, to a
  single height and degree.
* Use strict interlacing to localize on a countable cover, and
  absorb the boundary of seam support by a rank estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Common.Hodge MeasureTheory Filter
open scoped SharedCat.Cut

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {n : ℕ}
variable {I : Type} [Finite I] [LinearOrder I] {x y : I}
variable {M D : Type*} [Category* M] [Preadditive M] [Category* D] [Abelian D] [LengthInf D]
  {Q : Obj M ⥤ D} [Q.Additive] {c : ℝ}
variable {X : Sh I (Twist I (RefinedPole p) Seam) (Obj M)}

local notation "T" => Twist I (RefinedPole p) Seam

namespace Layer

variable (L : Layer n Q c X x y)

open Cyc Topology TopologicalSpace

variable {E F G : Cut Seam} {h k : EdgeProfile p}
variable {s : Set (Pair p)} {w : NNReal}

omit [Finite I] [LinearOrder I] in
lemma stripe (e : E = F + G) (t : T) :
    QSlot.Stripe (t - ↑(seamCut x y F : Cut T)) t
      (contactCuts p x y G w) (contactCuts p x y E w) (contactCuts p x y F w) := by
  apply QSlot.Stripe.tail (sub_add_cancel ..)
  rw [add_comm,e]
  exact Subtype.ext (map_add (Twist.pairHom x y) F.val G.val).symm

private lemma rank_product {hE : E.val.Compact} {hF : F.val.Compact} {hG : G.val.Compact}
    (e : E = F + G) {a : Bi p} (ha : a ∈ L.contact hF w s) (b : Bi p) (t) :
    L.rank hE w t (L.crop s (a*b)) ≤
      L.rank hG w (t - ↑(seamCut x y F : Cut T)) (L.crop s b) := by
  have := L.setting.left
  have := L.setting.right
  let st := stripe (w := w) (x := x) (y := y) e t
  have := L.S.stripe_mono st (L.regular _ _) (L.regular _ _) (L.regular _ _)
  have ex := L.S.stripe_exact st (L.regular _ _) (L.regular _ _) (L.regular _ _)
  have hf := (L.hear _ (L.regular F w) _).mp ((L.mem_relations ..).mp ha) t
  have hz := L.S.send_listen (L.regular _ _) (L.regular _ _) st.snd.step
    (L.crop s a) (L.live hE w) (L.live hF w)
  rw [hf,End.coeHom_zero,comp_zero] at hz
  rw [mul_comm,map_mul,rank,map_mul,End.coeHom_mul]
  unfold echo
  rw [← ex.lift_f _ hz.symm, Category.assoc, L.S.send_listen _ _ _ _ (L.live hG w)]
  exact (rk_comp_le_right ..).trans (rk_comp_le_left ..)

private lemma couple {hE : E.val.Compact} {hF : F.val.Compact} {hG : G.val.Compact}
    (e : E = F + G) (V : Clopens (WeilGroup p))
    (h₁ : Falls (L.contact hF w s) (k.restrict V))
    (h₂ : Falls (L.contact hG w s) (k.restrict Vᶜ))
    (stable : ∀ A : Cyc.Chart p, A.Stable k → A.Stable (· ∈ V)) :
    Falls (L.contact hE w s) k := by
  classical
  intro A hk
  have st := stable A hk
  have sf : A.Stable (k.restrict V) := fun g hg v => by
    rw [EdgeProfile.restrict_apply,EdgeProfile.restrict_apply]
    exact if_ctx_congr (Iff.of_eq (st g hg v)) (fun _ => hk g hg v) (fun _ => rfl)
  have sg : A.Stable (k.restrict Vᶜ) := fun g hg v => by
    rw [EdgeProfile.restrict_apply,EdgeProfile.restrict_apply]
    exact if_ctx_congr (not_congr (Iff.of_eq (st g hg v))) (fun _ => hk g hg v) (fun _ => rfl)
  filter_upwards [(tendsto_restrict sf).eventually (h₁ A sf),
    (tendsto_restrict sg).eventually (h₂ A sg)] with u f g i
  rw [L.contact_iff]
  intro t
  rw [Chart.P,← A.product_restrict _ _ _ V]
  exact le_antisymm ((L.rank_product e (f i) _ t).trans_eq
    ((L.contact_iff ..).mp (g i) _)) (L.rank_nonneg ..)

private def tag (k : EdgeProfile p) (v : WeilGroup p) := (v.deg,k v)

private lemma tag_loc (k : EdgeProfile p) : IsLocallyConstant (tag k) :=
  (show IsLocallyConstant (WeilGroup.deg (p := p)) from fun _ =>
    (isOpen_discrete _).preimage WeilGroup.continuous_deg).prodMk k.loc

private lemma tags (k : EdgeProfile p) :
    ∃ S : Finset (ℤ × ℝ), (∀ i ∈ S, 0 < i.2) ∧ ∀ v ∈ k.support, tag k v ∈ S := by
  have : CompactSpace k.support := isCompact_iff_compactSpace.mp k.compact
  have h := ((tag_loc k).comp_continuous
    (continuous_subtype_val (p := (· ∈ k.support)))).range_finite
  refine ⟨h.toFinset,?_,?_⟩
  · intro i hi
    obtain ⟨⟨v,hv⟩,rfl⟩ := h.mem_toFinset.mp hi
    exact k.mem_support.mp hv
  · exact fun v hv => h.mem_toFinset.mpr ⟨⟨v,hv⟩,rfl⟩

private def Enough (z : Pair p) (E : Cut Seam) (k : EdgeProfile p) : Prop :=
  ∀ v, Phase.label z v ∈ tsupport E.val →
    E.val (Phase.label z v) < k v * Real.exp (-z.1.time)

variable (P : Layer 1 Q c X x y) (xy : Twins x y) (z : Pair p)

private lemma peel (hs : P.Sharp xy)
    (hE : E.val.Compact) (w : NNReal) (he : Enough z E k)
    (S : Finset (ℤ × ℝ)) (hp : ∀ i ∈ S, 0 < i.2)
    (cover : ∀ v ∈ k.support, tag k v ∈ S) :
    ∃ U ∈ 𝓝 (coord z), ∀ s, MeasurableSet s → s ⊆ coord ⁻¹' U → Falls (P.contact hE w s) k := by
  induction S using Finset.induction_on generalizing E k with
  | empty =>
    have av : Avoid E z Set.univ := by
      intro v _ hv
      have pos := (E.property _).trans_lt (he v hv)
      exact Finset.notMem_empty _ (cover v (k.mem_support.mpr
        (pos_of_mul_pos_left pos (Real.exp_pos _).le)))
    obtain ⟨_,hood,a⟩ := av.stable hE isClosed_univ
    refine ⟨_,hood,?_⟩
    intro s m sub A _
    have zz := hs.matched hE w m (.of_forall fun _ hz v => a _ (sub hz) v trivial)
    refine .of_forall fun u i => ?_
    rw [contact,mem_relations,crop_eq,map_mul,zz,mul_zero]
  | @insert i S hi ih =>
    let V : Clopens (WeilGroup p) := ⟨_,(tag_loc k).isClopen_fiber i⟩
    have pi := hp i (Finset.mem_insert_self ..)
    have val v (h : v ∈ V) : k v = i.2 := congrArg Prod.snd h
    have pos := mul_pos pi (Real.exp_pos (-z.1.time))
    obtain ⟨b,bp,lt,F,G,e,f,af,ag⟩ := separate (z := z) hE V.isClopen pos (by
      intro v hv
      by_cases hz : E.val (Phase.label z v) = 0
      · rw [hz]; exact pos
      · rw [← val v hv]; exact he v (subset_tsupport _ hz))
    have hF := compact_mono (split_le e).1 hE
    have hG := compact_mono (split_le e).2 hE
    have eg : Enough z G (k.restrict Vᶜ) := by
      intro v hv
      have nv : v ∈ Vᶜ := fun h => ag v h hv
      rw [EdgeProfile.restrict_mem _ nv]
      exact ((split_le e).2 _).trans_lt (he _ (support_mono (split_le e).2 hv))
    obtain ⟨J,hn,g⟩ := ih hG eg (fun j hj => hp j (Finset.mem_insert_of_mem hj)) (by
      rw [EdgeProfile.support_restrict]
      rintro v ⟨hv,mem⟩
      have same : tag (k.restrict Vᶜ) v = tag k v := by
        rw [tag,EdgeProfile.restrict_mem _ hv]; rfl
      rw [same]
      exact (Finset.mem_insert.mp (cover v mem)).resolve_left hv)
    obtain ⟨r,br,rz⟩ := exists_between ((div_lt_iff₀' pi).mpr lt)
    obtain ⟨J',hn',av⟩ := af.stable hF V.isClopen.isOpen.isClosed_compl
    have time : {a | r < Real.exp (-a.1.t)} ∈ 𝓝 (coord z) :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simpa [coord])
    refine ⟨_,inter_mem hn (inter_mem hn' time),?_⟩
    intro s m sub
    refine P.couple (hF := hF) e V ?_ (g _ m fun _ h => (sub h).1) ?_
    · have supp : (k.restrict V).support = V := by
        rw [EdgeProfile.support_restrict]
        exact Set.inter_eq_self_of_subset_left fun v hv =>
          k.mem_support.mpr (by rw [val v hv]; exact pi)
      refine P.single_height xy hs hF w m bp.le f ((div_pos bp pi).trans br)
        (fun z h => ?_) (by rw [supp]; exact fun z h => av z (sub h).2.1)
        (d := i.1) ?_ ?_ ((div_lt_iff₀' pi).mp br)
      · simpa [coord] using (show r < Real.exp (-(coord z).1.t) from (sub h).2.2).le
      · intro v hv
        rw [supp] at hv
        exact congrArg Prod.fst hv
      · rw [supp]
        exact fun v hv => (k.restrict_mem hv).trans (val v hv)
    · intro A st g hg v
      change (tag k (v*g) = i) = (tag k v = i)
      rw [tag,tag,A.stable_deg g hg v,st g hg v]

private lemma supported_parts (hE : E.val.Compact) :
    ∃ f g : ℕ → Cut Seam,
      (∀ i, E = f i + g i ∧ tsupport (f i).val ⊆ {q | 0 < E.val q}) ∧
      Tendsto (fun i => mass (rev (g i).val)) atTop (𝓝 0) := by
  obtain ⟨δ,-,dp,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hc : IsCompact (tsupport E.val) := hE.hasCompactSupport
  let K i := {q | δ i ≤ E.val q}
  have hk i : IsCompact (K i) :=
    hc.of_isClosed_subset (isClosed_le continuous_const E.val.smooth.continuous)
      (fun q h => subset_tsupport _ ((dp i).trans_le h).ne')
  choose f g e hf hg using fun i => chop hE (hk i)
    (isOpen_lt continuous_const E.val.smooth.continuous)
    (show K i ⊆ {q | 0 < E.val q} from fun _ h => (dp i).trans_le h)
  have le i q : (g i).val q ≤ E.val q := (split_le (e i)).2 q
  refine ⟨f,g,fun i => ⟨e i,hf i⟩,?_⟩
  simp only [Seam.mass_rev,Profile.nu]
  rw [show (0 : ℝ) = ∫ _ : TimeAxis, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence _
    (fun i => (g i).val.integrable_R.aestronglyMeasurable)
    E.val.integrable_R (fun i => .of_forall fun q => ?_) (.of_forall fun q => ?_)
  · rw [Real.norm_of_nonneg (mul_nonneg q.R_pos.le ((g i).property q))]
    exact mul_le_mul_of_nonneg_left (le i q) q.R_pos.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [lim.eventually (show {r | 0 < E.val q → r < E.val q} ∈ 𝓝 0 from
      eventually_all.mpr fun h => gt_mem_nhds h)] with i hi
    have z : (g i).val q = 0 := by
      by_contra ne
      exact hg i q (hi ((((g i).property q).lt_of_ne (Ne.symm ne)).trans_le (le i q))).le
        (subset_tsupport _ ne)
    exact (mul_eq_zero_of_right _ z).symm

private lemma boundary (cl : CleanContact L.S p xy) (hE : E.val.Compact) {a : Bi p}
    (h : ∀ (F : Cut Seam), F ≤ E → tsupport F.val ⊆ {q | 0 < E.val q} →
      ∀ hF, a ∈ L.contact hF w s (E := F)) :
    a ∈ L.contact hE w s := by
  obtain ⟨f,g,e,lim⟩ := supported_parts hE
  rw [L.contact_iff]
  intro t
  have ht := lim.const_mul (c * (w * Real.log p.val))
  rw [mul_zero] at ht
  refine le_antisymm (ge_of_tendsto ht (.of_forall fun i => ?_)) (L.rank_nonneg ..)
  obtain ⟨sp,hf⟩ := e i
  obtain ⟨u,v⟩ := split_le sp
  have g := compact_mono v hE
  have hi := L.rank_product (hE := hE) (hG := g) sp (h _ u hf (compact_mono u hE)) 1 t
  rw [mul_one] at hi
  exact hi.trans ((rk_le_len_source _).trans_eq (cl.length g w _))

/-- Products of strictly excess thickness annihilate the contact. -/
def FallsLaw : Prop :=
  ∀ {E : Cut Seam} (hE : E.val.Compact) (w : NNReal) {s} (_ : MeasurableSet s)
    {h k : EdgeProfile p}, h.Covers E.val s → Strict h k → Falls (L.contact hE w s) k

/-- The contact law modulo p. -/
theorem falls_mod (hs : P.Sharp xy) : P.FallsLaw := by
  intro E hE w s m h k cover st
  obtain ⟨h',i,j⟩ := st.between
  obtain ⟨stage,d⟩ := min_stage j 1 (cap p w)
  apply stage.openIdeal.falls_self.mono
  intro a ha
  apply P.boundary xy hs.clean
  intro F le hf hF
  apply P.mem_local _ (P.regular F w) _ m
  apply P.local_nhds m measurable_coord
  obtain ⟨tags,pos,all⟩ := tags h'
  filter_upwards [cover] with z hz zmem
  have he : Enough z F h' := by
    intro v hv
    have hle := hz zmem v
    rw [Seam.density] at hle
    have vp := h.mem_support.mpr ((mul_pos (Real.exp_pos _) (hf hv)).trans_le hle)
    rw [Real.exp_neg,← div_eq_mul_inv,lt_div_iff₀' (Real.exp_pos _)]
    exact ((mul_le_mul_of_nonneg_left (le _) (Real.exp_pos _).le).trans hle).trans_lt (i v vp)
  obtain ⟨U,n,b⟩ := P.peel xy z hs hF w he tags pos all
  exact ⟨U,n,fun piece _ hU =>
    d _ (P.cuts hF w piece.s) (b _ piece.meas hU) ha⟩

end Layer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Current
