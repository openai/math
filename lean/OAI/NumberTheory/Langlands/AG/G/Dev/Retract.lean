module

public import OAI.NumberTheory.Langlands.AG.G.Dev.Delta
public import OAI.NumberTheory.Langlands.AG.K0.Devissage

/-!
# Exactness via devissage to weight at most one
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.G.Dev

variable {k : Type} [Field k] {X : Space k} {i : ℤ} {x : X.Pt} {M N P : QC X}

lemma thin_le : Thin (X := X) i ≤ High i :=
  fun _ h => h.high

variable [FTSep X] [GLengthAPI k] [GBasic k]

section
variable [SkyAPI k]
open SimpleStalk
attribute [local instance] SkyAPI.left

omit [GLengthAPI k] [GBasic k] in
private lemma lift_image_iso {L : ModuleCat.{0} (stalk x)}
    (s : Sky x L) (f : At x M ⟶ L) [Epi f] :
    IsIso ((St x).map (image.ι (s.lift f))) := by
  have : Epi ((St x).map (s.lift f)) := by
    rw [(Iso.eq_comp_inv _).mpr (s.fac f)]
    infer_instance
  have : Epi ((St x).map (image.ι (s.lift f))) := by
    apply epi_of_epi_fac (f := (St x).map (factorThruImage (s.lift f)))
      (h := (St x).map (s.lift f))
    rw [← Functor.map_comp, image.fac]
  exact isIso_of_mono_of_epi _

private lemma extract (hm : High i M) (hx : x ∈ M.smallSupport) (hd : iDim x = i) :
    ∃ (N P : QC X) (a : M ⟶ N) (b : P ⟶ N), Epi a ∧ Mono b ∧ Pearl i x P := by
  have pt := pearl_point hd
  have : Module.Finite (stalk x) (At x M) := hm.finite _
  obtain ⟨f,hf⟩ := quotient_res (M := At x M)
    (fun h => (GLengthAPI.length_zero hm.finite x).mp h hx)
  obtain ⟨e⟩ := iso_res (M := At x (pointSheaf x)) pt.length
  obtain ⟨s⟩ := SkyAPI.sky x (res _)
  let j := image.ι (s.lift f)
  let k' := image.ι (s.lift e.hom)
  refine ⟨_,_,factorThruImage (s.lift f), pullback.fst j k', inferInstance, inferInstance, ?_⟩
  refine ⟨hd, (sq _).mono (pullback.snd j k') inferInstance ((sq _).epi
    (factorThruImage (s.lift e.hom)) inferInstance pt.focus), ?_⟩
  have : IsIso ((St x).map j) := lift_image_iso s f
  have : IsIso ((St x).map k') := lift_image_iso s e.hom
  have := ((IsPullback.of_hasPullback j k').map (St x)).isIso_fst_of_isIso
  exact (asIso ((St x).map (pullback.fst j k')) ≪≫
    asIso ((St x).map j) ≪≫ s.iso).toLinearEquiv.length_eq.trans length_res

lemma filtered {M : QC X} (hm : High i M) : K0.Filtered (Thin i) M := by
  induction h : wt i M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases z : wt i M = 0
    · exact .of (thin_low (low_of_wt hm z))
    obtain ⟨x,hx,hd⟩ := exists_dim hm z
    obtain ⟨N,P,a,b,ha,hb,hp⟩ := extract hm hx hd
    have hn := (sq _).epi _ ha hm
    have w₁ := wt_ses (SEPair.kernel a) hm
    have w₂ := wt_ses (SEPair.cokernel b) hn
    have w := hp.weight
    exact .ses (SEPair.kernel a)
      (ih _ (by omega) ((sq _).mono (kernel.ι a) inferInstance hm) rfl)
      (.ses (SEPair.cokernel b) (.of hp.thin)
        (ih _ (by omega) ((sq _).epi (cokernel.π b) inferInstance hn) rfl))

lemma thin_dev :
    Function.Bijective (K0.incl (Thin (X := X) i) (High i)) :=
  K0.devissage (thin_sq X i) (sq _) thin_le (fun _ => filtered)

lemma thin_split (hm : Thin i M) :
    ∃ z : filt X (i-1), ∃ w : Cy X,
      cl (dimLE X i) M = incl _ _ z + Cy.lift (fun x => cl _ (pointSheaf x)) w ∧
      cycle X i (cl _ M) = w := by
  rcases hm.cases with h | ⟨x,h⟩
  · have e := incl_cl (dimLE_mono (show i-1 ≤ i by omega)) h
    exact ⟨cl _ M,0,by rw [map_zero, add_zero]; exact e.symm, by rw [← e, cycle_incl]⟩
  · obtain ⟨e⟩ : Nonempty (At x M ≅ At x (pointSheaf x)) :=
      SimpleStalk.iso h.length (pearl_point h.dim).length
    have w := incl_delta h.dim h.focus (pearl_point h.dim).focus e
    refine ⟨delta i e, Cy.gen x, by rw [Cy.lift_gen, w, sub_add_cancel], ?_⟩
    rw [← sub_add_cancel (cl _ M) (cl _ (pointSheaf x)), ← w,
      map_add, cycle_incl, cycle_point h.dim, zero_add]

lemma cycle_split (z : filt X i) :
    ∃ w : filt X (i-1),
      incl _ _ w + Cy.lift (fun x => cl _ (pointSheaf x)) (cycle X i z) = z := by
  obtain ⟨z,rfl⟩ := thin_dev.2 z
  induction z using K0.induction with
  | zero => exact ⟨0, by simp⟩
  | cl M hm =>
    rw [K0.incl_cl thin_le hm]
    obtain ⟨w,_,h,rfl⟩ := thin_split hm
    exact ⟨w,h.symm⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y, by simp only [map_add]; rw [add_add_add_comm, hx, hy]⟩
  | smul r a ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨r • x, by simp only [map_smul]; rw [← smul_add, hx]⟩

lemma exactAPI (k : Type) [Field k] [GLengthAPI k] [GBasic k] [SkyAPI k] :
    GLengthExact k where
  cycle_exact X _ i z hz := by
    obtain ⟨w,h⟩ := cycle_split z
    rw [hz, map_zero, add_zero] at h
    exact ⟨_,h⟩

end

universe v
variable [SkyAPI k] {V : Type v} [AddCommGroup V] [Module ℚ V]

omit [GBasic k] [SkyAPI k] in
lemma point_id (h : Pearl i x M) :
    Nonempty (At x M ≅ At x (pointSheaf x)) :=
  SimpleStalk.iso h.length (pearl_point h.dim).length

private structure Ticket (L : filt X (i-1) →ₗ[ℚ] V) (M : QC X) (v : V) : Prop where
  low : Low i M → v = L (cl _ M)
  pearl {x : X.Pt} (h : Pearl i x M) (e : At x M ≅ At x (pointSheaf x)) :
    v = L (delta i e)

set_option backward.isDefEq.respectTransparency.types false in
private lemma ticket (L : filt X (i-1) →ₗ[ℚ] V)
    (hl : ∀ x, iDim x = i → ∀ u, L (bead i x u) = 0)
    (hm : Thin i M) : ∃ v, Ticket L M v := by
  rcases hm.cases with h|⟨x,h⟩
  · exact ⟨_, fun _ => rfl, fun p => absurd (p.weight.symm.trans (wt_zero h)) (by decide)⟩
  obtain ⟨e⟩ := point_id h
  have p := pearl_point h.dim
  refine ⟨L (delta i e), fun l => absurd (h.weight.symm.trans (wt_zero l)) (by decide), ?_⟩
  intro y h' e'
  obtain rfl := h.unique h'
  obtain ⟨u,hu⟩ := SimpleStalk.aut_scale (M := At _ _) p.length (e.symm ≪≫ e')
  have eq : e' = e ≪≫ SimpleStalk.scale _ u := by rw [← hu]; ext; simp
  rw [eq, delta_trans h.focus p.focus p.focus, map_add, ← dscale, ← bead, hl _ h.dim, add_zero]

attribute [local instance] SkyAPI.left

private lemma ticket_map {L : filt X (i-1) →ₗ[ℚ] V} {m n : V}
    (tm : Ticket L M m) (tn : Ticket L N n)
    (hm : Pearl i x M) (hn : Pearl i x N) (f : M ⟶ N)
    (hf : IsIso ((St x).map f)) :
    m = -L (K0.index (Low i) f) + n := by
  obtain ⟨e⟩ := point_id hn
  rw [tm.pearl hm (asIso ((St x).map f) ≪≫ e), tn.pearl hn e,
    delta_trans hm.focus hn.focus (pearl_point hn.dim).focus,
    delta_map hm.focus hn.focus _ f rfl, map_add, map_neg]

private lemma ticket_add {L : filt X (i-1) →ₗ[ℚ] V} {m n p : V}
    (tm : Ticket L M m) (tn : Ticket L N n) (tp : Ticket L P p)
    {a : M ⟶ N} {b : N ⟶ P} (hs : SEPair a b) (hn : Thin i N) :
    n = m + p := by
  have ha := hs.mono_f
  have hb := hs.epi_g
  rcases hn.cases with h|⟨y,h⟩
  · rw [tn.low h, tm.low ((sq _).mono _ ha h), tp.low ((sq _).epi _ hb h), rel hs h, map_add]
  have hm := (sq _).mono _ ha h.focus
  have hp := (sq _).epi _ hb h.focus
  have w := wt_ses hs hn.high
  rw [h.weight] at w
  have hs' := hs.map (St y)
  have := hs'.mono_f
  have := hs'.epi_g
  have r : (M.stalkLength y = 1 ∧ P.stalkLength y = 0) ∨
      (M.stalkLength y = 0 ∧ P.stalkLength y = 1) := by
    rw [← wt_focus hm h.dim, ← wt_focus hp h.dim]
    norm_cast
    omega
  rcases r with ⟨u,v⟩|⟨u,v⟩
  · have : Epi ((St y).map a) :=
      hs'.shortExact.exact.epi_f ((at_zero.mpr v).eq_of_tgt _ _)
    have e : cokernel a ≅ P :=
      (cokernelIsCokernel a).coconePointUniqueUpToIso hs.shortExact.gIsCokernel
    rw [ticket_map tm tn ⟨h.dim, hm,u⟩ h a (isIso_of_mono_of_epi _),
      tp.low (Focus.low hp v), K0.index_mono, ← cl_iso _ e]
    abel
  · have : Mono ((St y).map b) :=
      hs'.shortExact.exact.mono_g ((at_zero.mpr u).eq_of_src _ _)
    have e : kernel b ≅ M :=
      (kernelIsKernel b).conePointUniqueUpToIso hs.shortExact.fIsKernel
    rw [ticket_map tn tp h ⟨h.dim, hp,v⟩ b (isIso_of_mono_of_epi _),
      tm.low (Focus.low hm u), K0.index_epi, ← cl_iso _ e, map_neg, neg_neg]

/-- Any map on lower G killing boundaries extends. -/
lemma extend (L : filt X (i-1) →ₗ[ℚ] V)
    (hl : ∀ x, iDim x = i → ∀ u, L (bead i x u) = 0) :
    ∃ r : filt X i →ₗ[ℚ] V, r.comp (incl _ _) = L := by
  choose! w hw using fun M => ticket (M := M) L hl
  have hadd : K0.IsAdditive (Thin i) w := by
    refine ⟨?_, fun hs hm hn hp => ticket_add (hw _ hm) (hw _ hn) (hw _ hp) (.of hs) hn⟩
    intro A B ha hb e
    have z := isZero_cokernel_of_epi e.hom
    have h : Low i _ := (serre _).zero z
    have t := hw _ (thin_low h)
    have eq := ticket_add (hw _ ha) (hw _ hb) t (SEPair.cokernel e.hom) hb
    rw [t.low h, show cl _ _ = 0 from K0.cl_of_isZero _ z, map_zero, add_zero] at eq
    exact eq.symm
  obtain ⟨l,he⟩ := K0.exists_lift hadd
  let e := LinearEquiv.ofBijective _ (thin_dev (X := X) (i := i))
  refine ⟨l.comp e.symm.toLinearMap, ?_⟩
  apply K0.ext
  intro A h
  change l (e.symm (incl _ _ (cl _ A))) = _
  rw [incl_cl (dimLE_mono (show i-1 ≤ i by omega)) h,
    ← show e (K0.cl _ A) = cl _ A from K0.incl_cl thin_le (thin_low h),
    e.symm_apply_apply, he _ (thin_low h)]
  exact (hw A (thin_low h)).low h

end OAI.NumberTheory.Langlands.AG.G.Dev
