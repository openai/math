module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Round
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Release
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Jet
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Average

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle



variable {ι j : Type} [Fintype ι] [Fintype j] {s : SS ι}

lemma project_continuous (C : Matrix ι j ℝ) : Continuous (project C) :=
  continuous_via _

lemma Legal.project_continuous (h : Legal (tests _) s) :
    Continuous (fun C : Matrix ι j ℝ => project C s) := by
  refine h.continuous_via.comp (continuous_pi fun _ => ?_)
  apply continuous_matrix
  intro p q
  simp only [signedMap_apply]
  split <;> fun_prop

lemma closed_round : IsClosed {s : SS ι | Round s} := by
  simp only [Round,ofPred_forall]
  exact isClosed_iInter fun Q => isClosed_iInter fun _ =>
    isClosed_eq (project_continuous Q) continuous_id

private structure Family (S : Set (SS ι)) : Prop where
  ne : S.Nonempty
  compact : IsCompact S
  cv : Convex ℝ S
  map Q : Frame Q → MapsTo (project Q) S S

private lemma Family.minimal {S : Set (SS ι)} (h : Family S) :
    ∃ T ⊆ S, Minimal Family T := by
  apply zorn_superset_nonempty {S | Family S} _ S h
  intro c hc hch hne
  have := hne.to_subtype
  have : Std.Refl (flip (fun s t : Set (SS ι) => s ⊆ t)) := ⟨fun _ => subset_rfl⟩
  have hs (s : c) : Family s.1 := hc s.2
  refine ⟨⋂ s : c, s.1, ?_, fun s h => iInter_subset _ (⟨s,h⟩ : c)⟩
  constructor
  · exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
      hch.symm.directedOn.directed_val
      (fun s => (hs s).ne) (fun s => (hs s).compact) (fun s => (hs s).compact.isClosed)
  · exact (hs (Classical.arbitrary c)).compact.of_isClosed_subset
      (isClosed_iInter fun s => (hs s).compact.isClosed) (iInter_subset _ _)
  · exact convex_iInter fun s => (hs s).cv
  · exact fun Q hQ _ hx => mem_iInter.mpr fun s => (hs s).map Q hQ (mem_iInter.mp hx s)

private lemma minimal_constant {S : Set (SS ι)} (hm : Minimal Family S)
    (leg : ∀ s ∈ S, Legal (tests _) s)
    (f : SS ι →ₗ[ℝ] ℝ) (cf : Continuous f)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : f y ≤ f x := by
  classical
  by_contra! h
  have hS := hm.1
  obtain ⟨m,hm',mx⟩ := hS.compact.exists_isMaxOn hS.ne cf.continuousOn
  obtain ⟨s,hs⟩ := compact_frame.elim_finite_subcover
    (fun z : S => {Q : Matrix ι ι ℝ | f (project Q z) < f m})
    (fun z => isOpen_lt (cf.comp (leg z z.2).project_continuous) continuous_const)
    (by
      intro Q hQ
      let z : S := ⟨project Qᵀ x,hS.map _ (Frame.transpose hQ) hx⟩
      refine mem_iUnion.mpr ⟨z,?_⟩
      change f (project Q (project Qᵀ x)) < f m
      rw [project_project,(frame_iff _).mp hQ,project_one (leg x hx)]
      exact h.trans_le (mx hy))
  have cover Q (hQ : Frame Q) : ∃ i : s, f (project Q i.1.1) < f m := by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs hQ)
    exact ⟨⟨i,hi⟩,h⟩
  have : Nonempty ↥s := ⟨(cover 1 frame_one).choose⟩
  let a := 𝔼 i : s, i.1.1
  have ha : a ∈ S := by
    rw [show a = _ from expect_real _, Finset.smul_sum]
    exact hS.cv.sum_mem (fun _ _ => by positivity)
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))]) (fun i _ => i.1.2)
  obtain ⟨P,hP,bound⟩ := (compact_frame (ι:=ι) (j:=ι)).exists_isMaxOn ⟨1,frame_one⟩
    (cf.comp (leg _ ha).project_continuous).continuousOn
  let b := f (project P a)
  have lt : b < f m := by
    obtain ⟨i,hi⟩ := cover P hP
    unfold b a
    rw [map_expect_real, map_expect_real, ← Fintype.expect_const (ι:=↥s) (f m)]
    exact Finset.expect_lt_expect
      (fun i _ => mx (hS.map _ hP i.1.2)) ⟨i,Finset.mem_univ _,hi⟩
  have hF : Family (S ∩ {s | ∀ Q, Frame Q → f (project Q s) ≤ b}) := by
    constructor
    · exact ⟨a,ha,fun _ h => bound h⟩
    · refine hS.compact.inter_right ?_
      simp only [ofPred_forall]
      exact isClosed_iInter fun Q => isClosed_iInter fun _ =>
        isClosed_le (cf.comp (project_continuous Q)) continuous_const
    · refine hS.cv.inter ?_
      simp only [ofPred_forall]
      exact convex_iInter fun Q => convex_iInter fun _ =>
        (convex_Iic b).linear_preimage (f.comp (project Q))
    · intro Q hQ z hz
      refine ⟨hS.map _ hQ hz.1,fun D hD => ?_⟩
      rw [project_project]
      exact hz.2 _ (hQ.mul hD)
  have := (hm.2 hF inter_subset_left hm').2 1 frame_one
  rw [project_one (leg m hm')] at this
  exact lt.not_ge this

theorem exists_round_compact {S : Set (SS ι)}
    (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S)
    (map : ∀ Q, Frame Q → MapsTo (project Q) S S)
    (leg : ∀ s ∈ S, Legal (tests _) s) :
    ∃ s ∈ S, Round s := by
  obtain ⟨T,hT,hm⟩ := Family.minimal (S:=S) ⟨hne,hc,hv,map⟩
  obtain ⟨s,hs⟩ := hm.1.ne
  refine ⟨_,hT hs,fun Q hQ => ?_⟩
  have e (f : SS ι →ₗ[ℝ] ℝ) (cf : Continuous f) : f (project Q s) = f s :=
    (minimal_constant hm (fun _ h => leg _ (hT h)) f cf hs (hm.1.map Q hQ hs)).antisymm
      (minimal_constant hm (fun _ h => leg _ (hT h)) f cf (hm.1.map Q hQ hs) hs)
  apply State.ext
  · exact fun x => e { toFun := fun t => t.w x
                       map_add' := fun _ _ => rfl
                       map_smul' := fun _ _ => rfl } (State.w_cont x)
  · exact Form.ext fun x y => e
      { toFun := fun t => t.e x y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ((Form.cont x y).comp State.e_cont)
  · exact Form.ext fun x y => e
      { toFun := fun t => t.g x y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ((Form.cont x y).comp State.g_cont)
  · exact Form.ext fun x y => e
      { toFun := fun t => t.h x y
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ((Form.cont x y).comp State.h_cont)

def spins (s : SS ι) : Set (SS ι) :=
  closure (convexHull ℝ ((fun Q => project Q s) '' {Q | Frame Q}))

lemma spins_subset {S : Set (SS ι)} (hc : IsClosed S) (hv : Convex ℝ S)
    (h : ∀ Q, Frame Q → project Q s ∈ S) : spins s ⊆ S :=
  closure_minimal (convexHull_min (image_subset_iff.mpr h) hv) hc

lemma spins_eq {t} (ht : t ∈ spins s) (f : SS ι →ₗ[ℝ] ℝ) (cf : Continuous f)
    (h : ∀ Q, Frame Q → f (project Q s) = f s) :
    f t = f s :=
  spins_subset (isClosed_singleton.preimage cf)
    ((convex_singleton (f s)).linear_preimage f) h ht

lemma spins_bounded (hs : Legal (tests _) s) (f : SS ι →ₗ[ℝ] ℝ) (cf : Continuous f) :
    ∃ a b, ∀ t ∈ spins s, f t ∈ Icc a b := by
  have c := (compact_frame (ι:=ι) (j:=ι)).image (cf.comp hs.project_continuous)
  obtain ⟨a,ha⟩ := c.bddBelow
  obtain ⟨b,hb⟩ := c.bddAbove
  refine ⟨a,b,?_⟩
  intro t ht
  exact spins_subset (isClosed_Icc.preimage cf) ((convex_Icc a b).linear_preimage f)
    (fun Q hQ => ⟨ha ⟨Q,hQ,rfl⟩,hb ⟨Q,hQ,rfl⟩⟩) ht

lemma legal_compact {S : Set (SS ι)} (hc : IsClosed S)
    (hl : ∀ s ∈ S, Legal (tests _) s)
    {X : ST ι} (hx : X ∈ interior (tests _))
    (he : ∀ Y ∈ tests _, ∃ a b, ∀ s ∈ S, s.e Y Y ∈ Icc a b)
    (hw : ∃ b, ∀ s ∈ S, s.w X ≤ b) : IsCompact S := by
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have hu : ∀ᶠ s in (u : Filter _), s ∈ S := le_principal_iff.mp hu
  obtain ⟨b,hb⟩ := hw
  obtain ⟨e,he⟩ : ∃ e, Tendsto State.e (u : Filter (SS ι)) (𝓝 e) := by
    refine Form.exists_limit (tests_cone _) fun Y hY => ?_
    obtain ⟨a,d,h⟩ := he _ hY
    obtain ⟨x,_,hx⟩ := ul_bounded_limit isCompact_Icc (hu.mono h)
    exact ⟨x,hx⟩
  obtain ⟨t,ht⟩ := state_ul_limit (tests_cone _) (f:=id)
    (hu.mono hl) he tendsto_const_nhds hx (hu.mono hb)
  exact ⟨t,hc.mem_of_tendsto ht hu,ht⟩

lemma Legal.exists_round (hs : Legal (tests _) s) : ∃ t ∈ spins s, Round t := by
  classical
  have hl : spins s ⊆ {t | Legal (tests _) t} := by
    refine spins_subset ?_ convex_legal (fun Q _ => hs.pull (tests_cone _) (turn_mem Q))
    rw [←closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨u,h1,h2⟩ := mem_closure_iff_ultrafilter.mp hx
    exact legal_limit (f:=id) (l:=(u : Filter (SS ι))) (by simpa [Tendsto]) h1
  apply exists_round_compact _ _ (convex_convexHull .. |>.closure) _ (fun _ ht => hl ht)
  · exact ⟨_,subset_closure (subset_convexHull _ _ ⟨1,frame_one,rfl⟩)⟩
  · obtain ⟨X,hX⟩ := (tests_cone (Signed ι)).thick
    apply legal_compact isClosed_closure (fun _ ht => hl ht) hX
    · intro Y _
      exact spins_bounded hs
        { toFun := fun t => t.e Y Y
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        ((Form.cont Y Y).comp State.e_cont)
    · obtain ⟨a,b,h⟩ := spins_bounded hs
        { toFun := fun t => t.w X
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } (State.w_cont X)
      exact ⟨b,fun t ht => (h _ ht).2⟩
  · intro Q hQ
    refine MapsTo.closure ?_ (Entangle.project_continuous Q)
    rw [mapsTo_iff_image_subset,LinearMap.image_convexHull]
    apply convexHull_mono
    rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
    exact ⟨P*Q,Frame.mul hP hQ,(project_project ..).symm⟩

def Central (X : ST ι) : Prop := ∀ Q : Matrix ι ι ℝ, Frame Q → turn Q X = X

variable {X Y : ST ι}

lemma central_one [DecidableEq ι] : Central (1 : ST ι) :=
  fun _ h => h.turn_one

lemma Central.add (hx : Central X) (hy : Central Y) : Central (X+Y) :=
  fun Q h => by rw [map_add,hx Q h,hy Q h]

lemma Central.smul (hx : Central X) (a : ℝ) : Central (a • X) :=
  fun Q h => by rw [map_smul,hx Q h]

variable {t : SS ι}

namespace Central

lemma w (hx : Central X) (ht : t ∈ spins s) (mx : X ∈ tests _) :
    t.w X = s.w X :=
  spins_eq ht
    { toFun := fun t => t.w X
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (State.w_cont X)
    (fun Q h => by
      change (project Q s).w X = s.w X
      rw [project_def,State.w_pull _ _ mx,hx Q h])

lemma e (hx : Central X) (hy : Central Y) (ht : t ∈ spins s) :
    t.e X Y = s.e X Y :=
  spins_eq ht
    { toFun := fun t => t.e X Y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ((Form.cont X Y).comp State.e_cont)
    (fun Q h => show s.e (turn Q X) (turn Q Y) = _ by rw [hx Q h,hy Q h]; rfl)

lemma g (hx : Central X) (hy : Central Y) (ht : t ∈ spins s) :
    t.g X Y = s.g X Y :=
  spins_eq ht
    { toFun := fun t => t.g X Y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ((Form.cont X Y).comp State.g_cont)
    (fun Q h => show s.g (turn Q X) (turn Q Y) = _ by rw [hx Q h,hy Q h]; rfl)

lemma h (hx : Central X) (hy : Central Y) (ht : t ∈ spins s) :
    t.h X Y = s.h X Y :=
  spins_eq ht
    { toFun := fun t => t.h X Y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } ((Form.cont X Y).comp State.h_cont)
    (fun Q h => show s.h (turn Q X) (turn Q Y) = _ by rw [hx Q h,hy Q h]; rfl)


lemma r (hx : Central X) (ht : t ∈ spins s) (mx : X ∈ tests _) :
    t.r X = s.r X := by rw [State.r,State.r,hx.w ht mx,hx.g hx ht]

lemma b (hx : Central X) (hy : Central Y) (ht : t ∈ spins s) :
    t.b X Y = s.b X Y := by
  simp only [State.b,Form.sub_app,Form.add_app,hx.e hy ht,hx.g hy ht,hx.h hy ht]

end Central
end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
