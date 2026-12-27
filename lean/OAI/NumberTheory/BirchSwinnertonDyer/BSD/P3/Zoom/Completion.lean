module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeRestrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact

@[expose] public section

noncomputable section

/-!
Dense completion criterion using a rounding lattice.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Zoom

open Probe Probe.RAb Vol

variable {P : Probe.{0}} {L X Y Z : P.RAb}

/-- A complete group filling in a given lattice by homogeneity and rounding. -/
structure Trail (B : Gauge X) (i : L ⟶ X) : Prop where
  right : B.RightCont
  mult (n : ℕ) : 0 < n → ∀ {r : ℝ}, 0 ≤ r →
    (B.ball (r*n)).preimage (n • 𝟙 X) = B.ball r
  divide (n : ℕ) : 0 < n → Epi (n • 𝟙 X)
  round : ∃ K : ℝ, 0 < K ∧ ⊤ ≤ Part.image ⊤ i + B.ball K

namespace Trail

variable {B : Gauge X} {C : Gauge Y} {i : L ⟶ X} {j : L ⟶ Y}
  (h : Trail B i) (k : Trail C j)

include h

lemma mono (n : ℕ) (hn : 0 < n) : Mono (n • 𝟙 X) :=
  (mono_iff_preimage_bot _).mpr (by simpa using h.mult n hn (r := 0) le_rfl)

lemma iso (n : ℕ) (hn : 0 < n) : IsIso (n • 𝟙 X) :=
  isIso_iff_mono_and_epi _ |>.mpr ⟨h.mono n hn,h.divide n hn⟩

def half (n : ℕ) : L ⟶ X :=
  haveI := h.iso (2^n) (by positivity)
  i ≫ inv ((2^n : ℕ) • 𝟙 X)

lemma half_eq (n) : h.half n ≫ ((2^n : ℕ) • 𝟙 X) = i :=
  haveI := h.iso (2^n) (by positivity)
  by rw [half,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

@[simp] lemma half_zero : h.half 0 = i := by simpa using h.half_eq 0

lemma twice_half (n) : ((2 : ℕ) • 𝟙 L) ≫ h.half (n+1) = h.half n := by
  have := h.mono (2^n) (by positivity)
  apply (cancel_mono ((2^n : ℕ) • 𝟙 X)).mp
  conv_rhs => rw [half_eq,← h.half_eq (n+1)]
  simp [pow_succ,mul_smul]

lemma half_pre (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (B.ball r).preimage (h.half n) = (B.ball (r * (2^n : ℕ))).preimage i := by
  rw [← h.mult (2^n) (by positivity) hr,← Part.preimage_comp,half_eq]

lemma approx {r : ℝ} (hr : 0 < r) :
    ∃ n, ⊤ ≤ Part.image ⊤ (h.half n) + B.ball r := by
  obtain ⟨K,-,hc⟩ := h.round
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (K/r) (by norm_num : (1 : ℝ) < 2)
  have e : K ≤ r * (2^n : ℕ) := by push_cast; exact ((div_lt_iff₀' hr).mp hn).le
  refine ⟨n,?_⟩
  rw [← h.mult (2^n) (by positivity) hr.le, ← Part.preimage_image_add,
    ← Part.image_comp,h.half_eq]
  exact Part.preimage_mono _ (hc.trans (add_le_add le_rfl (B.ball_mono e)))

lemma ext {f g : X ⟶ Y} (e : i ≫ f = i ≫ g)
    (hf : ∀ r > 0, B.ball r ≤ (C.ball r).preimage f)
    (hg : ∀ r > 0, B.ball r ≤ (C.ball r).preimage g)
    (dy : ∀ n : ℕ, 0 < n → Mono (n • 𝟙 Y)) :
    f = g := by
  have he n : h.half n ≫ f = h.half n ≫ g := by
    have := dy (2^n) (by positivity)
    rw [← h.half_eq n] at e
    apply (cancel_mono ((2^n : ℕ) • 𝟙 Y)).mp
    simpa using e
  suffices ⊤ ≤ Part.preimage ⊥ (f-g) by
    ext U x
    have a := this (Part.top_apply x)
    simpa [sub_eq_zero] using a
  rw [← C.sep]
  simp_rw [Part.preimage_iInf]
  refine le_iInf₂ fun r hr => ?_
  obtain ⟨n,hn⟩ := h.approx (half_pos hr)
  refine hn.trans ?_
  rw [← Part.image_le_iff_le_preimage,Part.image_add,← Part.image_comp,
    Preadditive.comp_sub,he,sub_self]
  have z : Part.image ⊤ (0 : L ⟶ Y) = ⊥ :=
    bot_unique (Part.image_le_iff_le_preimage.mpr (fun _ _ _ => rfl))
  rw [z,Part.bot_add, Part.image_le_iff_le_preimage]
  intro U x hx
  have hf' : C.ball (r/2) (f x) := hf _ (half_pos hr) hx
  have hg' : C.ball (r/2) (g x) := hg _ (half_pos hr) hx
  simpa using C.sub_mem (half_pos hr).le (half_pos hr).le hf' hg'

/-! Projecting a complete subspace isometrically with dense image. -/

variable [P.Saturated]

lemma iso_of_approx {G : Gauge Z} (p : Z ⟶ X)
    (sq : ∀ r : ℝ, 0 ≤ r → (B.ball r).preimage p = G.ball r)
    (lift : ∀ n, Part.image ⊤ (h.half n) ≤ Part.image ⊤ p) :
    IsIso p := by
  rw [isIso_iff_mono_and_epi,mono_iff_preimage_bot,epi_iff]
  refine ⟨by simpa using sq _ le_rfl, ?_⟩
  intro U x
  have point {r : ℝ} (hr : 0 < r) :
      Loc (fun {V} (a : V ⟶ U) => ∃ z, B.ball r (X.res a x - p z)) := by
    obtain ⟨n,hn⟩ := h.approx hr
    have hx := (hn.trans (add_le_add (lift n) le_rfl)) (Part.top_apply x)
    rw [Part.add_apply] at hx
    apply hx.bind
    rintro V a ⟨u,v,hu,hv,e⟩
    rw [Part.image_apply] at hu
    apply hu.mono
    rintro T b ⟨z,-,ez⟩
    exact ⟨z, by simpa [ez,← e] using (B.ball r).res b hv⟩
  let r (n : ℕ) : ℝ := (1/2)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  have sm : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (Loc.all fun n => point (hr n)).mono ?_
  intro V a ha
  choose z hz using ha
  have step (n) : G.ball (r n+r (n+1)) (z (n+1)-z n) := by
    rw [← sq _ (add_nonneg (hr n).le (hr _).le)]
    simpa using B.sub_mem (hr n).le (hr (n+1)).le (hz n) (hz (n+1))
  obtain ⟨w,hw⟩ := G.complete.exists_hasLim _ _ (fun n => add_nonneg (hr n).le (hr _).le)
    (sm.add ((summable_nat_add_iff 1).mpr sm)) step
  have e : B.HasLim (fun n => p (z n)) (X.res a x) :=
    fun _ hr => (sm.tendsto_atTop_zero.eventually (gt_mem_nhds hr)).mono
      fun n hn => B.mono_mem hn.le (hz n)
  refine ⟨w,(e.unique (z := p w) ?_).symm⟩
  intro t ht
  filter_upwards [hw _ ht] with n hn
  rwa [← p.app_sub,← Part.preimage_apply,sq _ ht.le]

/-- Closing a sequence of subgroups in Z that project isometrically onto
the dyadic images. -/
lemma square {G : Gauge Z} (right : G.RightCont)
    (p : Z ⟶ X) (mk : ℕ → (L ⟶ Z))
    (contract : ∀ r, G.ball r ≤ (B.ball r).preimage p)
    (comp : ∀ n, mk n ≫ p = h.half n)
    (tight : ∀ n, ∀ r : ℝ, 0 ≤ r →
      (B.ball r).preimage (h.half n) ≤ (G.ball r).preimage (mk n))
    {S : Subobject Z} (eq : S.part = G.cl (⨆ n, Part.image ⊤ (mk n))) :
    (∀ r : ℝ, 0 ≤ r →
      (B.ball r).preimage (S.arrow ≫ p) = (G.ball r).preimage S.arrow) ∧ IsIso (S.arrow ≫ p) := by
  have closed : G.IsClosed S := by
    rw [Balls.IsClosed,eq]
    exact G.closed_cl _
  suffices sq : ∀ r : ℝ, 0 ≤ r →
      (B.ball r).preimage (S.arrow ≫ p) = (G.ball r).preimage S.arrow by
    refine ⟨sq,h.iso_of_approx (G := G.subgroup S closed) _ sq (fun n => ?_)⟩
    rw [← comp,Part.image_comp,Part.image_comp]
    apply Part.image_mono
    change _ ≤ S.part
    rw [eq]
    exact (le_iSup (fun m => Part.image ⊤ (mk m)) n).trans (G.le_cl _)
  let A := ⨆ n, Part.image ⊤ (mk n)
  have sharp (r) (hr : 0 ≤ r) :
      A ⊓ (B.ball r).preimage p ≤ G.ball r := by
    unfold A
    rw [iSup_inf_eq]
    refine iSup_le fun n => ?_
    rw [← Part.image_preimage,Part.image_le_iff_le_preimage,
      ← Part.preimage_comp, comp]
    exact tight _ _ hr
  intro r hr
  rw [Part.preimage_comp]
  refine le_antisymm ?_ (Part.preimage_mono _ (contract r))
  rw [← Part.image_le_iff_le_preimage,Part.image_preimage]
  conv_rhs => rw [← right]
  refine le_iInf₂ fun s hs => ?_
  let t := (s-r)/2
  have ht := half_pos (sub_pos.mpr hs)
  rintro U x ⟨hx,kx⟩
  change S.part x at hx
  rw [eq] at hx
  have h := (G.cl_le A (show 0 < t from ht)) hx
  rw [Part.add_apply] at h
  apply Part.of_loc
  apply h.mono
  rintro V a ⟨y,z,hy,hz,e⟩
  have ky : ((B.ball (r+t)).preimage p) y := by
    rw [Part.preimage_apply]
    have h : B.ball r (p (Z.res a x)) :=
      ((B.ball r).preimage p).res a kx
    rw [← e,p.app_add] at h
    simpa using B.sub_mem hr ht.le h (show B.ball t (p z) from (contract t) hz)
  rw [← e,show s = r+t+t by dsimp [t]; ring]
  exact G.add_mem (add_nonneg hr ht.le) ht.le (sharp _ (add_nonneg hr ht.le) ⟨hy,ky⟩) hz

include k

theorem compare
    (matchBall : ∀ r : ℝ, 0 ≤ r → (B.ball r).preimage i = (C.ball r).preimage j) :
    ∃ e : X ≅ Y, i ≫ e.hom = j ∧
      ∀ r : ℝ, 0 ≤ r → (C.ball r).preimage e.hom = B.ball r := by
  let G := B.prod C
  have right : G.RightCont := h.right.prod k.right
  let mk n := RAb.pair (h.half n) (k.half n)
  let A n := Part.image ⊤ (mk n)
  have mon : Monotone A := by
    refine monotone_nat_of_le_succ fun n => ?_
    have eq : mk n = ((2:ℕ) • 𝟙 L) ≫ mk (n+1) := by
      let f := (2:ℕ) • 𝟙 L
      change RAb.pair (h.half n) (k.half n) = RAb.pair (f ≫ h.half (n+1)) (f ≫ k.half (n+1))
      unfold f
      rw [h.twice_half,k.twice_half]
    unfold A
    rw [eq,Part.image_comp]
    exact Part.image_mono _ le_top
  have group : (G.cl (⨆ n, A n)).IsGroup :=
    G.isGroup_cl (.iSup (fun _ => Part.IsGroup.top.image _) mon.directed_le)
  let S := group.subobject
  have eq (n) (r) (hr : 0 ≤ r) :
      (B.ball r).preimage (h.half n) = (C.ball r).preimage (k.half n) := by
    rw [h.half_pre n hr,k.half_pre n hr]
    exact matchBall _ (by positivity)
  obtain ⟨e₁,left⟩ := h.square right (X.fst Y) mk
    (fun _ _ _ hx => hx.1) (fun _ => pair_fst ..)
    (fun n r hr _ _ hx => ⟨hx,(eq n r hr).le hx⟩) group.part_subobject
  obtain ⟨e₂,snd⟩ := k.square right (X.snd Y) mk
    (fun _ _ _ hx => hx.2) (fun _ => pair_snd ..)
    (fun n r hr _ _ hx => ⟨(eq n r hr).ge hx,hx⟩) group.part_subobject
  let p := S.arrow ≫ X.fst Y
  let q := S.arrow ≫ X.snd Y
  refine ⟨(asIso p).symm ≪≫ asIso q, ?_, ?_⟩
  · have incl : A 0 ≤ S.part :=
      (le_iSup A 0).trans ((G.le_cl _).trans_eq group.part_subobject.symm)
    obtain ⟨w,ew⟩ := lift_mono_exists S.arrow (mk 0)
      (fun x => (S.part_apply _).mp (incl (Part.mem_image _ (Part.top_apply x))))
    have ew₁ : w ≫ p = i := by unfold p; rw [← Category.assoc,ew]; simp [mk]
    have ew₂ : w ≫ q = j := by unfold q; rw [← Category.assoc,ew]; simp [mk]
    change i ≫ inv p ≫ q = j
    conv_lhs => lhs; rw [← ew₁]
    simpa using ew₂
  · intro r hr
    change (C.ball r).preimage (inv p ≫ q) = _
    rw [Part.preimage_comp,e₂ _ hr, ← e₁ _ hr]
    change ((B.ball r).preimage p).preimage _ = _
    rw [← Part.preimage_comp,IsIso.inv_hom_id,Part.preimage_id]

end Trail
end BSD.P3.Zoom

end OAI.NumberTheory.BirchSwinnertonDyer
