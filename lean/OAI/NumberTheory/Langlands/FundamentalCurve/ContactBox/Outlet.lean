module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.TestTriangle
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Label

import OAI.NumberTheory.Langlands.Profile.Fee
import Mathlib.Topology.TietzeExtension
import OAI.NumberTheory.Langlands.Profile.Continuous

/-! Extending labels on a (possibly projected) stabilizer. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology
open LocalLaw hiding scale scale_one scale_pos scale_inv scale_mul continuous_scale

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    {S : Site K} {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

/-- Outlet to a place or a projected place. -/
structure Outlet (S : Site K) (D : Type) [Group D] [TopologicalSpace D]
    [MeasurableSpace D] [Setup D] where
  π : S.D →ₜ* D
  proper : IsProperMap π
  surj : Surjective π
  time_eq (z : S.D) : time (π z) = z.val.1.toAdd
  period_eq : period D = S.period
  toll (f : D → ℝ) (h : Continuous f) (hc : HasCompactSupport f) (F : Light K)
      (e : ∀ z : S.D, F z = f (π z)) :
    S.toll F = ∫ d, f d ∂vol
  depth (f : D → ℝ) (h : Continuous f) (hc : HasCompactSupport f)
      (ha : 1 ∉ tsupport f) (F : Light K)
      (e : ∀ z : S.D, F z = f (π z)) (hf : F.Away) :
    S.depth F = ∫ d, f d ∂lam

namespace Outlet

variable (O : Outlet S D) {f g h : D → ℝ} {u v : Set D} {F G : Light K}

theorem scale_eq (z : S.D) : LocalLaw.scale (O.π z) = scale z.val :=
  congrArg Real.exp (O.time_eq z)

def Renders (f : D → ℝ) (F : Light K) : Prop := ∀ z : S.D, F z = f (O.π z)

def patch (f : D → ℝ) : Set (TimeGroup K) :=
  Subtype.val '' (O.π ⁻¹' tsupport f)

lemma compact_patch (h : HasCompactSupport f) : IsCompact (O.patch f) :=
  (O.proper.isCompact_preimage h).image continuous_subtype_val

theorem compare (e : O.Renders f F) (d : O.Renders g G) (le : f ≤ g) : S.On F G := by
  intro z hz
  change F (⟨z,hz⟩ : S.D).val ≤ G (⟨z,hz⟩ : S.D).val
  rw [e,d]; exact le _

variable [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] [T2Space K]

private theorem cut (hf : NTest u f) (A : TimeGroup K → ℝ)
    (ha : Continuous A) (e : ∀ z : S.D, f (O.π z) = max 0 (A z))
    {V} (hv : IsOpen V) (hsub : O.patch f ⊆ V) :
    ∃ F, O.Renders f F ∧ tsupport F ⊆ V ∧ ∀ z, F z ≤ max 0 (A z) := by
  let b z := max 0 (A z)
  have bn z : 0 ≤ b z := le_max_left _ _
  obtain ⟨c,hc,s,n,k⟩ := Profile.exists_bump (O.compact_patch hf.hasCompactSupport) hv hsub 1
  let r := fun z => c z * b z
  have hr : Continuous r := hc.mul (continuous_const.max ha)
  have hs : tsupport r ⊆ tsupport c :=
    closure_mono fun z hz he => hz (by simp [r,he])
  have cr := c.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs
  refine ⟨⟨⟨r,.of_continuous hr cr,fun z => mul_nonneg (c.nonneg z) (bn _)⟩,hr⟩,
    ?_,hs.trans s, fun z => mul_le_of_le_one_left (bn z) (n z)⟩
  intro z
  change c z * max 0 (A z) = _
  rw [← e]
  by_cases hz : O.π z ∈ tsupport f
  · rw [k z ⟨z,hz,rfl⟩]; simp
  · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

lemma reduce (hf : NTest u f) (e : O.Renders f F) {V}
    (hv : IsOpen V) (hsub : O.patch f ⊆ V) :
    ∃ G, O.Renders f G ∧ tsupport G ⊆ V ∧ G ≤ F := by
  have z z : max 0 (F z) = F z := max_eq_right (F.nonneg _)
  obtain ⟨G,g,s,n⟩ := O.cut hf F F.continuous (fun x => by rw [z,e]) hv hsub
  exact ⟨G,g,s,fun x => (n x).trans_eq (z x)⟩

lemma extend (hf : NTest u f) :
    ∃ F, O.Renders f F ∧ (1 ∉ tsupport f → F.Away) := by
  classical
  let V := if 1 ∈ tsupport f then Set.univ else {(1 : TimeGroup K)}ᶜ
  have hv : IsOpen V := by
    unfold V; split; exact isOpen_univ; exact isClosed_singleton.isOpen_compl
  have hs : O.patch f ⊆ V := by
    unfold V; split
    · exact subset_univ _
    · rintro _ ⟨z,hz,rfl⟩ (he : z.val = 1)
      have hz' : O.π z ∈ tsupport f := hz
      rw [show z = 1 from Subtype.ext he,map_one] at hz'
      contradiction
  let g : C(S.D, ℝ) := ⟨fun z => f (O.π z), hf.continuous.comp O.π.continuous⟩
  obtain ⟨A,a⟩ := g.exists_restrict_eq S.D.isClosed'
  obtain ⟨F,e,s,-⟩ := O.cut hf A A.continuous (fun z => by
    rw [show A z = f (O.π z) from DFunLike.congr_fun a z,max_eq_right (hf.nonneg _)]) hv hs
  exact ⟨F,e, fun hw he => by simpa [V,hw] using s he⟩

/-- Default ambient extension. -/
def write (f : D → ℝ) : Light K :=
  open Classical in if h : NTest univ f then (O.extend h).choose else 0

lemma write_spec (hf : NTest u f) :
    O.Renders f (O.write f) ∧ (1 ∉ tsupport f → (O.write f).Away) := by
  have ht : NTest univ f := { hf with support := subset_univ _ }
  rw [write,dite_eq_left ht]; exact (O.extend ht).choose_spec

lemma smaller (hf : NTest u f) (A : TimeGroup K → ℝ) (ha : Continuous A)
    (h : ∀ z : S.D, f (O.π z) ≤ max 0 (A z)) {V} (hv : IsOpen V) (hs : O.patch f ⊆ V) :
    ∃ F, O.Renders f F ∧ tsupport F ⊆ V ∧ ∀ z, F z ≤ max 0 (A z) := by
  let H := O.write f
  let b z := min (H z) (max 0 (A z))
  have bc : Continuous b := H.continuous.min (continuous_const.max ha)
  have be (z : S.D) : f (O.π z) = max 0 (b z) := by
    dsimp [b,H]
    rw [(O.write_spec hf).1 z,min_eq_left (h z),max_eq_right (hf.nonneg _)]
  obtain ⟨F,e,s,n⟩ := O.cut hf b bc be hv hs
  exact ⟨F,e,s,fun z => (n z).trans (max_le (le_max_left ..) (min_le_right ..))⟩

lemma extend_corner (hf : NTest u f) (hg : NTest v g) {R : Light K} (ehr : O.Renders h R)
    (he : ∀ a ∈ tsupport f, ∀ b ∈ tsupport g,
      f a < h (a*b) ∧ g b < LocalLaw.scale a * h (a*b)) :
    ∃ P Q : Light K, O.Renders f P ∧ (1 ∉ tsupport f → P.Away) ∧
      O.Renders g Q ∧ (1 ∉ tsupport g → Q.Away) ∧ P.Corner Q R := by
  obtain ⟨F,e,fA⟩ := O.extend hf
  obtain ⟨G,d,gA⟩ := O.extend hg
  let W := {p : TimeGroup K × TimeGroup K |
    F p.1 < R (p.1*p.2) ∧ G p.2 < scale p.1 * R (p.1*p.2)}
  have o : IsOpen W := by
    rw [show W = _ from ofPred_and ..]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  obtain ⟨U,V,ou,ov,pu,pv,w⟩ := generalized_tube_lemma
    (O.compact_patch hf.hasCompactSupport) (O.compact_patch hg.hasCompactSupport) o (by
      rintro ⟨_,_⟩ ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
      change F a < R (a*b : S.D) ∧ G b < scale a.val * R (a*b : S.D)
      rw [e,d,ehr, map_mul,← O.scale_eq]; exact he _ ha _ hb)
  obtain ⟨P,p,s,l⟩ := O.reduce hf e ou pu
  obtain ⟨Q,q,t,r⟩ := O.reduce hg d ov pv
  refine ⟨P,Q,p,fun hw hs => fA hw (closure_mono (Light.support_mono l) hs),
    q,fun hw hs => gA hw (closure_mono (Light.support_mono r) hs),?_⟩
  intro a ha b hb
  obtain ⟨j,k⟩ := w (mk_mem_prod (s ha) (t hb))
  exact ⟨lt_of_le_of_lt (l a) j, lt_of_le_of_lt (r b) k⟩

end Outlet

namespace Outlet

open Langlands

structure Reach (s : Set D) (r C : ℝ) : Prop where
  pos : 0 < r
  span : ∃ a L q : ℝ, Contact.SpanSafe (period D) L q C ∧
    ∀ x ∈ s, time x ∈ Ioo a (a+L) ∧ r ≤ q * LocalLaw.scale x

variable (O : Outlet S D) {s : Set D} {r C : ℝ}

lemma Reach.cost (h : Reach s r C) : 0 < C := by
  obtain ⟨_,_,_,hs,-⟩ := h.span; exact hs.pos

lemma reach_slice (hp : 0 < period D) {t} (hr : 0 < r) (hle : r ≤ Real.exp t) :
    Reach (D := D) (slice t) r (period D) := by
  refine ⟨hr,t-period D / 4,period D / 2,1,Contact.spanSafe_discrete hp (by linarith),?_⟩
  intro x (hx : time x = t)
  rw [LocalLaw.scale,hx,one_mul]
  exact ⟨⟨by linarith,by linarith⟩,hle⟩

lemma reach_compact (hs : IsCompact s) (hr : 0 < r) (h : ∀ x ∈ s, r < LocalLaw.scale x) :
    ∃ C, Reach s r C := by
  obtain ⟨a,ha⟩ := (hs.image continuous_time).bddBelow
  obtain ⟨b,hb⟩ := (hs.image continuous_time).bddAbove
  have t : ∀ᶠ q in 𝓝[<] (1:ℝ), ∀ x ∈ s, r < q * LocalLaw.scale x := by
    apply mem_nhdsWithin_of_mem_nhds
    refine tube hs (x := (1:ℝ)) (p := fun q x => r < q * LocalLaw.scale x) ?_ (by simpa)
    exact isOpen_lt continuous_const (continuous_fst.mul (LocalLaw.continuous_scale.comp continuous_snd))
  obtain ⟨q,tq,lq,pq⟩ := (t.and (eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)))).exists
  obtain ⟨C,w⟩ := Contact.exists_spanSafe (period_nonneg (D := D)) (b-a+2) pq lq
  refine ⟨C,hr,a-1,b-a+2,q,w,fun x hx => ⟨?_,(tq x hx).le⟩⟩
  have : time x ∈ Icc a b := ⟨ha ⟨_,hx,rfl⟩,hb ⟨_,hx,rfl⟩⟩
  exact ⟨by linarith [this.1],by linarith [this.2]⟩

variable [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K] [T2Space K]
    {f : D → ℝ} {u : Set D}

lemma covered (hr : Reach s r C) (hf : NTest u f)
    (hs : tsupport f ⊆ s) {m} (hm : ∀ d, f d ≤ m)
    {t w} (ht : 0 ≤ t) (hw : C*m + t/r ≤ w) :
    ∃ F, O.Renders f F ∧ S.Covers w t F := by
  obtain ⟨a,L,q,hp,e⟩ := hr.span
  rw [O.period_eq] at hp
  obtain ⟨F,g,sub,b⟩ := O.smaller hf
    (fun z => (w - t/(q*scale z)) / C)
    (Continuous.div_const (continuous_const.sub
      (continuous_const.div (by fun_prop)
        (fun z => mul_ne_zero hp.eff.ne' (scale_pos _).ne'))) _) (by
      intro z
      by_cases hz : f (O.π z) = 0
      · rw [hz]; exact le_max_left ..
      apply le_max_of_le_right
      rw [← O.scale_eq, le_div_iff₀' hp.pos, le_sub_iff_add_le]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hm _) hp.pos.le)
        (div_le_div_of_nonneg_left ht hr.pos (e _ (hs (subset_closure hz))).2)).trans hw)
    ((isOpen_Ioo (a := a) (b := a+L)).preimage continuous_fst.toAdd)
    (by
      rintro _ ⟨z,hz,rfl⟩
      change z.val.1.toAdd ∈ Ioo a (a+L)
      rw [← O.time_eq]
      exact (e _ (hs hz)).1)
  refine ⟨F,g,a,L,q,C,hp,fun z hz => ⟨Ioo_subset_Icc_self (sub (subset_closure hz.ne')),?_⟩⟩
  rw [← le_sub_iff_add_le, ← le_div_iff₀' hp.pos]
  exact (le_max_iff.mp (b z)).resolve_left hz.not_ge

variable [SecondCountableTopology K]

lemma shortening (hf : NTest u f) (ha : 1 ∉ tsupport f) {c} (hc : 0 < c)
    (hd : c < ∫ d, f d ∂lam) :
    ∃ U ∈ 𝓝 (1:D), ∃ δ : ℝ, 0 < δ ∧
      ∀ (g : D → ℝ), NTest univ g → tsupport g ⊆ U → (∀ d, g d ≤ δ) →
        ∃ G F Y : Light K, O.Renders g G ∧ O.Renders f F ∧
          Y.Away ∧ G.Clears F Y ∧ c ≤ S.depth Y := by
  obtain ⟨F,e,h⟩ := O.extend hf
  have aw := h ha
  rw [← O.depth f hf.continuous hf.hasCompactSupport ha F e aw] at hd
  obtain ⟨t,ht,d⟩ := F.pr.exists_fee_trim (μ := S.lam) (t := ENNReal.ofReal c) (by
    rw [Profile.fee_eq _ (S.lam_int aw)]
    exact ENNReal.ofReal_lt_ofReal_iff (hc.trans hd) |>.mpr hd)
  let T := F.trim t
  have under : ∀ z ∈ tsupport T, T z + t ≤ F z :=
    fun _ hz => closure_minimal (t := {z | T z + t ≤ F z})
      (fun z h => F.pr.trim_pos (((T.nonneg z).lt_of_ne h.symm)))
      (isClosed_le (by fun_prop) F.continuous) hz
  have at' : T.Away := fun hz => aw (closure_mono (Light.support_mono (F.trim_le _)) hz)
  have td : c ≤ S.depth T := by
    change _ < T.pr.fee S.lam at d
    rw [Profile.fee_eq _ (S.lam_int at')] at d
    exact le_of_not_gt fun hh => d.not_ge (ENNReal.ofReal_le_ofReal hh.le)
  let K₀ := Subtype.val '' (O.π ⁻¹' {(1:D)})
  have comp : IsCompact K₀ :=
    (O.proper.isCompact_preimage isCompact_singleton).image continuous_subtype_val
  have o : IsOpen {p : TimeGroup K × TimeGroup K |
      t/2 + T p.2 / scale p.1 < F (p.1 * p.2)} :=
    isOpen_lt (continuous_const.add (Continuous.div (by fun_prop) (by fun_prop)
      (fun p => (scale_pos _).ne'))) (by fun_prop)
  obtain ⟨v,w,ov,ow,pv,pw,hv⟩ := generalized_tube_lemma comp
    (T.compact.inter_right S.D.isClosed') o (by
      rintro ⟨_,z⟩ ⟨⟨a,hz,rfl⟩,hz',m⟩
      change O.π a = 1 at hz
      have ez : F (a.val * z) = F z := by
        change F (a*⟨z,m⟩ : S.D) = F (⟨z,m⟩ : S.D)
        rw [e,e,map_mul,hz,one_mul]
      change t/2 + T z / scale a.val < F (a.val*z)
      rw [← O.scale_eq,hz, LocalLaw.scale_one, div_one,ez]
      linarith [under z hz'])
  obtain ⟨B,b,s,n,w1⟩ := Profile.exists_bump (T.compact.inter_right S.D.isClosed') ow pw 1
  let Y : Light K :=
    ⟨⟨_,B.isSignal.mul T.pr.isSignal,fun z => mul_nonneg (B.nonneg z) (T.nonneg z)⟩,
      b.mul T.continuous⟩
  have le : Y ≤ T := fun z => mul_le_of_le_one_left (T.nonneg _) (n _)
  have ay : Y.Away := fun hz => at' (closure_mono (Light.support_mono le) hz)
  have yd : c ≤ S.depth Y := by
    refine td.trans (S.depth_mono at' ay ?_)
    intro z hz
    by_cases he : T z = 0
    · rw [he]; exact Y.nonneg _
    change T z ≤ B z * T z
    rw [show B z = 1 from w1 _ ⟨subset_closure he,hz⟩,one_mul]
  let bad : Set S.D := (Subtype.val ⁻¹' v)ᶜ
  refine ⟨(O.π '' bad)ᶜ, ?_,t/2, half_pos ht,?_⟩
  · apply (O.proper.isClosedMap bad (ov.preimage continuous_subtype_val).isClosed_compl).isOpen_compl.mem_nhds
    rintro ⟨a,p,q⟩
    exact p (pv ⟨a,q,rfl⟩)
  intro g hg sub bound
  obtain ⟨G,ge,sG,bG⟩ := O.smaller hg (fun _ => t/2) continuous_const
    (fun z => le_max_of_le_right (bound _)) ov (by
      rintro _ ⟨a,ha,rfl⟩
      by_contra he
      exact sub ha ⟨a,he,rfl⟩)
  refine ⟨G,F,Y,ge,e,ay,?_,yd⟩
  intro a ha z hz
  refine lt_of_le_of_lt ?_ (hv (mk_mem_prod (sG ha) (s (tsupport_mul_subset_left hz))))
  exact add_le_add ((bG a).trans_eq (max_eq_right (half_pos ht).le))
    (div_le_div_of_nonneg_right (le z) (scale_pos _).le)

end Outlet

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
