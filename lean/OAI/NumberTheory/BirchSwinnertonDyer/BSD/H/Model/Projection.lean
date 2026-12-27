module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Realm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Trap

/-!
# Projection from model lengths to actual cuts

The entropy portal and a selected sketch. Realize the entire lattice of
digit traces on each label, through any duration window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open CAT _root_.CategoryTheory CategoryTheory H2 P2 Count _root_.Filter Filter SharedCat Slot

variable {σ : Scale} {F : Level} {G : Rig}
  {A : Anchored (places F) G σ} {Q : Bouquet A} {v : FPlace F}

/-- A showing projects a selected sketch into entropy geometry. -/
structure Showing (R : Realm Q (CC σ)) (v : FPlace F) where
  s : Sketch A.toBurner v
  sel : s.Selected Q

namespace Showing

variable {R : Realm Q (CC σ)} (S : Showing R v)
variable {D E : CountCat σ}

variable (f g : Trace v.p D)

lemma mark_high {h : ℝ} (hh : 0 ≤ h) (hf : f.Cap h) :
    A.send (A.c (some v) h (tag D)) (S.s.mark f) := by
  rw [← S.s.full f.dies hh]
  exact S.s.emits_id hf.forces

lemma exists_lift : ∃ y, (R.loc v D).view y = S.s.mark f := by
  obtain ⟨_,hh,hf⟩ := f.exists_cap
  exact (R.loc v D).onto (S.sel f) (S.s.emits_self f)
    (S.s.emits_zero f) (S.mark_high f hh hf)

def render : (R.body D).L v := (S.exists_lift f).choose

def rep : A.st (some v) ((CC σ).obj D).label := S.s.mark f

lemma view_render : (R.loc v D).view (S.render f) = S.rep f :=
  (S.exists_lift f).choose_spec

lemma low : 0 ≤ S.render f := by
  rw [← (R.loc v D).send_zero,S.view_render]
  simpa using! S.s.emits_zero f

lemma high {h : ℝ} (hh : 0 ≤ h) (hf : f.Cap h) :
    S.render f ≤ shift h 0 := by
  rw [← (R.loc v D).c_send,S.view_render]
  exact S.mark_high f hh hf

lemma dist_sq : dist (S.render f) (S.render g) ^ 2 = f.energy g := by
  rw [← (R.loc v D).view_dist,S.view_render,S.view_render]
  exact S.s.dist_mark _ _

lemma render_shift {h} (hh : 0 ≤ h) :
    S.render (f.shift h) = shift h (S.render f) := by
  rw [← (R.loc v D).view_inj,S.view_render,Portal.view_shift,S.view_render]
  exact S.s.mark_shift_spin _ hh

lemma volume : vol (S.render f) = f.cost := by
  rw [← (R.loc v D).coord_view,S.view_render]
  exact S.s.coord _

lemma render_full (h : ∀ n, Dies v.p (D n)) {t} (ht : 0 ≤ t) :
    S.render (.full h t) = shift t 0 := by
  rw [← (R.loc v D).view_inj,S.view_render,Portal.view_const]
  exact S.s.full h ht

lemma mono (h : f.Forces g) : S.render g ≤ S.render f := by
  rw [← (R.loc v D).view_send,S.view_render,S.view_render]
  exact S.s.emits_id h

lemma sup_le_concat : S.render f ⊔ S.render g ≤ S.render (f.concat g) :=
  sup_le (S.mono _ _ (Eventually.of_forall fun _ _ _ => by
    rw [Trace.ker_concat]; exact inf_le_left))
    (S.mono _ _ (Eventually.of_forall fun _ _ _ => by rw [Trace.ker_concat]; exact inf_le_right))

lemma gap_le (t) (ht : 0 ≤ t) :
    H2.gap (S.render f) (shift t (S.render g)) ≤ f.gap g t := by
  rw [← S.render_shift _ ht,H2.gap,S.volume,sup_comm,Trace.gap,Trace.damage]
  gcongr
  rw [← S.volume]
  exact vol_mono (S.sup_le_concat ..)

open MeasureTheory Set in
lemma gap_eq (t) (ht : 0 ≤ t) :
    H2.gap (S.render f) (shift t (S.render g)) = f.gap g t := by
  let := R.tight v D
  have hi (x y : (R.body D).L v) : IntegrableOn (fun u => H2.gap x (shift u y)) (Ici 0) := by
    rw [IntegrableOn,← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact integrableOn_gap ..
  refine area_rigid (hi ..) (hi ..) (f.integrable g) (g.integrable f)
    ((continuous_const.h2Gap (continuous_const.h2Shift continuous_id')).continuousOn)
    (f.declines g).continuousOn (S.gap_le f g) (S.gap_le g f) ?_ (mem_Ici.mpr ht)
  change f.energy g ≤ _
  rw [← S.dist_sq,← (H2.Tight.near (S.render f) (S.render g)).area_sum]
  simp [area,H2.area,integral_Ici_eq_integral_Ioi,mul_add]

lemma render_concat : S.render (f.concat g) = S.render f ⊔ S.render g := by
  let := R.tight v D
  by_contra h
  have a := vol_strictMono (lt_of_le_of_ne (S.sup_le_concat f g) (Ne.symm h))
  have b := S.gap_eq g f 0 le_rfl
  rw [S.volume] at a
  rw [shift_zero,H2.gap,sup_comm,S.volume,Trace.gap_zero,Trace.damage,sub_left_inj] at b
  exact a.ne b

open Classical in
def film (h : ℝ) : Film v.p (R.atlas.loc v h) where
  draw f :=
    if hh : 0 ≤ h ∧ f.Cap h then
      (R.exists_patch v hh.1 (S.low f) (S.high f hh.1 hh.2)).choose
    else ⊤

variable {f} {h : ℝ}

lemma patch_draw (hh : 0 ≤ h) (hf : f.Cap h) :
    R.patch v hh ((S.film h).draw f) = S.render f := by
  simp only [film,_root_.dite_eq_left (And.intro hh hf)]
  exact (R.exists_patch v hh (S.low f) (S.high f hh hf)).choose_spec

lemma stamp_draw (hh : 0 ≤ h) (hf : f.Cap h) :
    R.stamp v hh ((S.film h).draw f) = S.rep f := by
  rw [Realm.stamp,S.patch_draw hh hf,S.view_render]

lemma good (hh : 0 ≤ h) : (S.film h).TrueTo h where
  nn := hh
  length D := by
    rw [R.loc_len v hh,← rate_tag]
    rfl
  fee hf := by rw [← S.volume,← S.patch_draw hh hf,R.vol_patch]; rfl
  mono hf hg hfg := by
    rw [← R.patch_le v hh,S.patch_draw hh hf,S.patch_draw hh hg]
    exact S.mono _ _ hfg
  on_pair hf hg := by
    rw [← R.patch_inj v hh,R.patch_inf,S.patch_draw hh hf,S.patch_draw hh hg,
      S.patch_draw hh ((Trace.cap_concat ..).2 ⟨hf,hg⟩),S.render_concat]
  comp_le hf hE e := by
    rw [← R.emits_stamp v hh (CC_rep (CountCat.rep_ofAdd e)), S.stamp_draw hh hf,
      S.stamp_draw hh (by exact hf)]
    exact S.s.emits _ _ e (Eventually.of_forall fun _ _ _ => by rw [Trace.ker_comp])

/-! ### LT calculus of varying windows -/

section
variable (a : E ⟶ D)

/-- Geometric pull of a digit trace in one window. -/
def pull (hh : 0 ≤ h) (f : Trace v.p D) : (R.body E).L v :=
  R.patch v hh ((R.atlas.loc v h).pull a ((S.film h).draw f))

lemma pull_low (hh : 0 ≤ h) (f : Trace v.p D) : 0 ≤ S.pull a hh f :=
  R.patch_low ..

lemma pull_high (hh : 0 ≤ h) (f : Trace v.p D) : S.pull a hh f ≤ shift h 0 :=
  R.patch_high ..

variable {g} {s t : ℝ}

lemma pull_concat (hh : 0 ≤ h) (hf : f.Cap h) (hg : g.Cap h) :
    S.pull a hh (f.concat g) = S.pull a hh f ⊔ S.pull a hh g := by
  simp only [pull,(S.good hh).on_pair hf hg,pull_inf,R.patch_inf]

lemma pull_test (hh : 0 ≤ h) (hf : f.Cap h)
    {b} (hb : Lab.Rep ((CC σ).map a) b) {x : (R.body E).L v} (hx : 0 ≤ x) :
    S.pull a hh f ≤ x ↔
      A.emits ((R.loc v E).view x) b ((R.loc v D).view (S.render f)) := by
  rw [S.view_render,← S.stamp_draw hh hf,
    ← R.pull_stamp v hh hb ((R.loc v E).view_mem _) (((R.loc v E).send_zero _).2 hx),
    Realm.stamp, Portal.view_send]
  rfl

lemma window (hh : 0 ≤ h) (ht : 0 ≤ t) (hf : f.Cap h) (hf' : f.Cap t) :
    S.pull a hh f = S.pull a ht f := by
  obtain ⟨_,hb⟩ := Lab.exists_rep ((CC σ).map a)
  have e (x) (hx : 0 ≤ x) : S.pull a hh f ≤ x ↔ S.pull a ht f ≤ x := by
    rw [S.pull_test _ hh hf hb hx,S.pull_test _ ht hf' hb hx]
  exact le_antisymm ((e _ (S.pull_low ..)).mpr le_rfl) ((e _ (S.pull_low ..)).mp le_rfl)

lemma pull_shift (hh : 0 ≤ h) (ht : 0 ≤ t) (hf : f.Cap h) (hg : g.Cap t)
    (eq : S.render f = shift s (S.render g)) (hs : 0 ≤ s) :
    S.pull a hh f ⊔ shift s 0 = shift s (S.pull a ht g) := by
  obtain ⟨_,hb⟩ := Lab.exists_rep ((CC σ).map a)
  have e (x) (hx : 0 ≤ x) : S.pull a hh f ≤ shift s x ↔ S.pull a ht g ≤ x := by
    rw [S.pull_test _ hh hf hb (hx.trans (le_shift_self hs _)),S.pull_test _ ht hg hb hx,
      eq,Portal.view_shift,Portal.view_shift,A.emits_spin]
  refine le_antisymm (sup_le ((e _ (S.pull_low ..)).mpr le_rfl)
    (shift_mono le_rfl (S.pull_low ..))) ?_
  rw [shift_le_iff]
  rw [← e _ (by rw [← shift_le_iff]; exact le_sup_right)]
  simp

lemma pull_splice (hh : 0 ≤ h) (ht : 0 ≤ t) (hf : f.Cap h) (hg : g.Cap t)
    (hs : 0 ≤ s) (hs' : s ≤ h)
    (eq : (f.concat (Trace.full f.dies s)).Matches (g.shift s)) :
    S.pull a hh f ⊔ shift s 0 = shift s (S.pull a ht g) := by
  have hd := Trace.cap_full f.dies s
  have hD := hd.mono hs'
  rw [← S.pull_shift a hh ht ((Trace.cap_concat ..).2 ⟨hf,hD⟩) hg _ hs,
    S.pull_concat a hh hf hD,sup_assoc,S.window a hh hs hD hd,
    sup_of_le_right (S.pull_high a hs _)]
  rw [← S.render_shift g hs]
  exact le_antisymm (S.mono _ _ eq.symm.forces) (S.mono _ _ eq.forces)

end

variable {K : Type} [Field K] [NumberField K] {c : Coords σ}
  (M : Radix σ) {t s : ℝ}

/-- Geometric evaluation kernel. -/
def screen (hh : 0 ≤ h) (U : Job v.p K c) : (R.body (spool K c M)).L v :=
  R.patch v hh ((S.film h).eval h M U)

lemma vol_screen (hh : 0 ≤ h) (U : Job v.p K c) :
    vol (S.screen M hh U) = codim ((S.film h).eval h M U) := R.vol_patch ..

lemma screen_low (hh : 0 ≤ h) (U : Job v.p K c) : 0 ≤ S.screen M hh U :=
  R.patch_low ..

lemma screen_high (hh : 0 ≤ h) (U : Job v.p K c) : S.screen M hh U ≤ shift h 0 :=
  R.patch_high ..

lemma screen_pull (hh : 0 ≤ h) {U : Job v.p K c} {x}
    {f : Trace v.p (digits K c v.p x)} (hf : f.Cap h) (hU : U.Presents f) :
    S.screen M hh U = S.pull (digit _ _ M _ _) hh f := by
  rw [screen,(S.good hh).eval_of M hf hU]; rfl

variable {U : ℝ → Job v.p K c} {τ L : ℝ} (hu : Job.Steep U τ L)

include hu

lemma screen_mono (hh : 0 ≤ h) (hs : 0 ≤ s) (hle : s ≤ h) :
    S.screen M hs (U s) ≤ S.screen M hh (U h) := by
  have he := hu.finishes hs
  obtain ⟨_,_,hf,hf'⟩ := he
  rw [S.screen_pull M hs hf hf', S.window _ hs hh hf (hf.mono hle),
    ← S.screen_pull M hh (hf.mono hle) hf', screen,screen,R.patch_le]
  exact (S.good hh).eval_mono M (hu.finishes hh) ((hu.finishes hs).mono hle) (hu.anti hs hle)

lemma screen_splice (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 ≤ h) (hst : s + t = h) :
    S.screen M hh (U h) ⊔ shift s 0 = shift s (S.screen M ht (U t)) := by
  subst h
  obtain ⟨_,⟨_,hf,hf'⟩,_,hg,hg'⟩ :=
    ((hu.finishes hh).eventually.and (hu.finishes ht).eventually).exists
  rw [S.screen_pull M hh hf hf',S.screen_pull M ht hg hg']
  apply S.pull_splice _ hh ht hf hg hs (by linarith)
  exact (Job.splice_shift hf' hg' (hu.splice hs ht)).mono fun n hn r hr =>
    by rw [Trace.ker_concat]; exact hn r hr

lemma superadd (hs : 0 ≤ s) (ht : 0 ≤ t) :
      codim ((S.film s).eval s M (U s)) + codim ((S.film t).eval t M (U t)) ≤
        codim ((S.film (s+t)).eval (s+t) M (U (s+t))) := by
  have hh := add_nonneg hs ht
  rw [← S.vol_screen M hs,← S.vol_screen M ht,← S.vol_screen M hh]
  have a := vol_modular (S.screen M hh (U (s+t))) (shift s 0)
  rw [S.screen_splice M hu hs ht hh rfl,vol_shift,vol_shift,vol_zero] at a
  linarith only [a,vol_mono (le_inf (S.screen_mono M hu hh hs (by linarith)) (S.screen_high ..))]

omit hu in
def cinema : Cinema v.p (R.atlas.loc v) where
  atTime := S.film
  good := S.good
  superadd M hU _ _ hs ht := S.superadd M hU hs ht

open Set MeasureTheory in
lemma screen_norm (hh : 0 ≤ h) (ρ : ℝ)
    (he : ∀ t (ht : 0 ≤ t), vol (S.screen M ht (U t)) = t * ρ) :
    dist 0 (S.screen M hh (U h)) ^ 2 = h ^ 2 * ρ := by
  let := R.tight v (spool K c M)
  have e := (H2.Tight.near 0 (S.screen M hh (U h))).area_sup
  rw [sup_of_le_right (S.screen_low ..)] at e
  rw [← e,H2.area,setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
     (show Ioc 0 h ⊆ _ from Ioc_subset_Ioi_self)]
  · rw [setIntegral_congr_fun (g := fun t => (h - t) * ρ) measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hh, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable ..),
      intervalIntegral.integral_const,smul_eq_mul,integral_id]
    · ring
    · rintro t ⟨ht,ht'⟩
      change H2.gap (S.screen M hh (U h)) (shift t 0) = (h - t) * ρ
      rw [H2.gap,S.screen_splice M hu ht.le (sub_nonneg.mpr ht') hh (by ring),vol_shift,
        vol_shift,he,vol_zero]; ring
  · rintro t ⟨ht,hnt⟩
    exact gap_of_le ((S.screen_high ..).trans
      (shift_mono (le_of_not_gt fun g => hnt ⟨ht,g.le⟩) le_rfl))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Showing
