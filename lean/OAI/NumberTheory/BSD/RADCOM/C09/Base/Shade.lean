module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.BaseService
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Pan
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
import OAI.NumberTheory.BSD.RADCOM.C09.Base.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Coh
variable {G : QGroup} {W : Coh} [W.Core]
variable {L : Weaver W G} {U : Ultrafilter ℕ}

private def shift (G : QGroup) (n : ℕ) : Z G := Z.tau (-n)

/-- Ordinary constants and shifted representatives. -/
private structure Rich (L : Weaver W G) (p : Pan W U) : Prop where
  kernel (c w P) :
    p.Rep (W.η.ob (L.tape c w).obj)
      (fun _ => (L.tape c w).ker P) ((L.tape c w).ker P)
  diagonal (c w d v P) :
    p.Rep (W.η.ob ((L.tape c w).obj * (L.tape d v).obj))
      (fun _ => (L.tape c w).diag (L.tape d v) P) ((L.tape c w).diag (L.tape d v) P)
  shade (c w) (P : Profile G) :
    p.Rep (W.η.ob (L.tape c w).obj)
      (fun n => (L.tape c w).ker (P.rt (shift G n))) ((L.shade c w).ker P)
  clear (c w P) : W.Clear (L.tape c w).obj ((L.shade c w).ker P)

private lemma early [FreeUl U] : Tendsto (shift G) U Z.early :=
  (Z.tendsto_tau_neg_early.comp tendsto_natCast_atTop_atTop).mono_left (FreeUl.le_atTop U)

private lemma obtain_shift [FreeUl U] (p : Pan W U)
    [C08.CoreTheory] {R : Rotor W G} [R.Law]
    {T : Kernel W G} (h : T.Normal R) (P : Profile G) :
    ∃ X, p.Rep (W.η.ob T.obj) (fun n => T.ker (P.rt (shift G n))) X ∧
      W.Clear (p.ret.c.ob T.obj) X := by
  refine p.cheap h.neutral ?_ (.of_forall fun n => h.toBasic.ker_le _)
  simp only [← h.toInput.tr_ker]
  exact (h.toInput.core P).cheap.comp early

private lemma obtain_rich [W.Monster] [Pan.Theory] [C08.CoreTheory]
    (U : Ultrafilter ℕ) [FreeUl U] [L.Ready]
    {R : Rotor W G} [R.Law] (h : L.Normal R) (hb : ∀ w, (L.base w).Normal R) :
    ∃ z, ∃ p : Pan W U, Rich {L with second := z} p := by
  -- Pin small family
  have hobj := W.near_forall fun c => W.near_forall fun w =>
    W.near_c_ob (L.tape c w).obj
  have harr := W.near_forall fun c => W.near_forall fun w =>
    W.near_g_arr ((W.η.ob (L.base w).obj).enter c)
  have hker := W.near_forall fun c => W.near_forall fun w => W.near_forall fun P =>
    W.near_g_cut ((L.tape c w).ker P)
  have hd := W.near_forall fun c => W.near_forall fun w =>
    W.near_forall fun d => W.near_forall fun v => W.near_forall fun P =>
      W.near_g_cut ((L.tape c w).diag (L.tape d v) P)
  obtain ⟨p, hpobj, hparr, hpker, hpd⟩ :=
    Pan.Theory.exists_pan W U (hobj.and <| harr.and <| hker.and hd)
  -- Return the shifts before tagging
  choose z hz _ using fun w => obtain_shift p (hb w)
  let L' := {L with second := z}
  have hrep (c w) (P : Profile G) :
      p.Rep (W.η.ob (L.tape c w).obj)
        (fun n => (L.tape c w).ker (P.rt (shift G n))) ((L'.shade c w).ker P) := by
    have ht := p.map ((W.η.ob (L.base w).obj).enter_on c) (hz w P)
    rw [hparr, ← W.η.ob_tag (W.η.dom_all _)] at ht
    exact ht
  refine ⟨z, p, {
    kernel c w P := p.fixed ((L.basic c w).ker_le P) (hpker c w P)
    diagonal c w d v P := p.fixed (L.clear_diag c w d v P).le (hpd c w d v P)
    shade := hrep
    clear := ?_
  }⟩
  intro c w P
  obtain ⟨X, hr, hc⟩ := obtain_shift p (h.normal c w) P
  rw [hpobj, p.eq hr (hrep c w P) (.of_forall fun _ => rfl)] at hc
  exact hc

variable [L.Ready] {p : Pan W U}

private lemma Rich.full (r : Rich L p) (c w) :
    p.Rep (W.η.ob (L.tape c w).obj)
      (fun _ => (W.η.ob (L.tape c w).obj).full) (W.η.ob (L.tape c w).obj).full := by
  simpa only [(L.basic c w).ker_zero] using r.kernel c w 0

section Shaded
variable [C08.CoreTheory] {R : Rotor W G} [R.Law]

/-- Transfer arbitrary (nonempty) meets through finite operations. -/
private lemma meets_through_shift {ι : Type} [Nonempty ι] {f g : ι → W.G.Cut}
    (A : W.C.Ob) (hc : W.Clear A (⨅ i, f i))
    (hd : p.Rep (W.η.ob A) (fun _ => ⨅ i, f i) (⨅ i, f i))
    (h : ∀ i, R.action.Core A (f i) ∧
      p.Rep (W.η.ob A) (fun n => R.action.tr A (f i) (shift G n)) (g i)) :
    (⨅ i, g i) = ⨅ i, f i := by
  symm
  apply eq_of_len_eq
  · -- All new rectangles contain old diagonal
    refine le_ciInf fun i => p.mono hd (h i).2 (.of_forall fun n => ?_)
    rw [← hc.tr R.action (shift G n), (hc.core R.action).tr_le_tr (h i).1]
    exact ciInf_le (by bddDefault) i
  · -- Finite meets have same length
    obtain ⟨j⟩ := ‹Nonempty ι›
    rw [← meets_eq_iInf f j, ← meets_eq_iInf g j]
    refine tendsto_nhds_unique ((tendsto_meetsFin ..).len.congr fun s => ?_)
      (tendsto_meetsFin ..).len
    have hr : R.action.Core A (meetsFin (f j) f s) ∧
        p.Rep (W.η.ob A) (fun n => R.action.tr A (meetsFin (f j) f s) (shift G n))
          (meetsFin (g j) g s) := by
      refine rel_meetsFin (R := fun x y => R.action.Core A x ∧
        p.Rep (W.η.ob A) (fun n => R.action.tr A x (shift G n)) y) (h j)
        (fun i _ x y k => ⟨k.1.inf (h i).1, ?_⟩)
      simp only [k.1.tr_inf (h i).1]
      exact p.inf k.2 (h i).2
    refine tendsto_nhds_unique ?_ (p.len hr.2)
    simp only [hr.1.len_tr]
    exact tendsto_const_nhds

private lemma Rich.shaded (r : Rich L p) (h : L.Normal R) : L.Shaded where
  clear_shade := r.clear
  basic_shade c w := {
    neutral := (L.basic c w).neutral
    width_nonneg := (L.basic c w).width_nonneg
    ρ_pos := (L.basic c w).ρ_pos
    rank := (L.basic c w).rank
    visible P := ((r.clear c w P).core R.action).visible
    ker_sup P Q := by
      refine p.eq (r.shade c w _) (p.inf (r.shade c w P) (r.shade c w Q))
        (.of_forall fun n => ?_)
      rw [Profile.rt_sup, (L.basic c w).ker_sup]
    len_ker P := by
      refine tendsto_nhds_unique (p.len (r.shade c w P)) ?_
      simp only [(L.basic c w).len_ker, Profile.mass_rt]
      exact tendsto_const_nhds
  }
  diag_shade c w d v P := by
    unfold Kernel.diag Kernel.rect
    refine meets_through_shift (R := R) _ (L.clear_diag c w d v P)
      (r.diagonal c w d v P) (fun b => ?_)
    have h1 := (h.normal c w).toInput
    have h2 := (h.normal d v).toInput
    have hL := h1.core b.left
    have hR := h2.core b.right
    refine ⟨hL.cyl hR, ?_⟩
    simp only [hL.tr_cyl hR, h1.tr_ker, h2.tr_ker, W.η.ob_mulT]
    exact p.sup (p.mul (r.shade c w b.left) (r.full d v))
      (p.mul (r.full c w) (r.shade d v b.right))

end Shaded

section Mixed

private lemma Rich.section_rep (r : Rich L p) {ι : Type} [Finite ι] (c : L.Cloth ι) (E) :
    p.Rep c.baseOb (fun _ => c.sec E) (c.sec E) := by
  have hf {κ : Type} [Finite κ] (b : L.Cloth κ) :
      p.Rep b.baseOb (fun _ => b.full) b.full := by
    rw [b.base_batch, b.full_batch]
    exact p.ten (x := fun _ i => (b.fiber i).full) _ (fun i => r.full ..)
  refine pred_meets_finite (P := fun x => p.Rep c.baseOb (fun _ => x) x) (hf c) ?_
  rintro ⟨⟨i, j⟩, hij⟩ X hX
  refine p.inf hX (y := fun _ => c.edge i j (E i j)) ?_
  rw [c.base_peel_pair hij]
  have hd := r.diagonal (c.color i) (c.width i) (c.color j) (c.width j) (E i j)
  rw [W.η.ob_mulT] at hd
  exact p.mul hd (hf _)

private lemma early_mass (P Q : Profile G) :
    ∀ᶠ z in Z.early, (P ⊔ Q.rt z).mass = P.mass + Q.mass := by
  filter_upwards [P.eventually_disjoint_support_early Q] with z hz
  have hs : P ⊔ Q.rt z = P + Q.rt z := by
    ext x
    rw [Profile.sup_apply, Profile.add_apply]
    by_cases hx : x ∈ P.support
    · rw [(Q.rt z).eq_zero_of_notMem_support (Set.disjoint_left.mp hz hx),
        max_eq_left (P.nonneg x), add_zero]
    · rw [P.eq_zero_of_notMem_support hx, max_eq_right ((Q.rt z).nonneg x), zero_add]
  rw [hs, Profile.mass_add, Profile.mass_rt]

private lemma Rich.mixed (r : Rich L p) [FreeUl U]
    [W.Scaled] [C08.StarTheory.{0}] [C08.PriceTheory]
    {R : Rotor W G} [R.Law] [R.HasTapes] (h : L.Normal R) :
    Mixed L := by
  intro ι _ c E hE F H
  let J (n : ℕ) (i : ι) := (H i).rt (shift G n)
  have hk : p.Rep c.baseOb (fun _ => c.kernels F) (c.kernels F) := by
    rw [c.base_batch]
    exact p.ten (x := fun _ i => (c.slot i).ker (F i)) _ (fun i => r.kernel ..)
  have hs : p.Rep c.baseOb (fun n => c.kernels (J n)) (c.shades H) := by
    rw [c.base_batch]
    exact p.ten (x := fun n i => (c.slot i).ker (J n i)) _ (fun i => r.shade ..)
  refine tendsto_nhds_unique
    (p.len <| p.inf (p.inf (r.section_rep c E) hk) hs) (tendsto_const_nhds.congr' ?_)
  have hm : ∀ᶠ n in (U : Filter ℕ), ∀ i, ((F ⊔ J n) i).mass = (F i).mass + (H i).mass :=
    eventually_all.mpr fun i => early.eventually (early_mass (F i) (H i))
  filter_upwards [hm] with n hn
  rw [inf_assoc, ← c.kernels_sup, deletion h hE c _]
  exact congrArg _ (funext fun i => by rw [hn, sub_add_eq_sub_sub])

end Mixed

public theorem baseService [C08.StarTheory.{0}] [C08.PriceTheory]
    [C08.CoreTheory] [Pan.Theory] : BaseService := by
  constructor
  intro W _ _ _ _ _ G hG R _ _ a ha hb L hbase hn hr
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
  obtain ⟨z, p, r⟩ := obtain_rich U hn hbase
  let L' := {L with second := z}
  have : L'.Ready := ⟨L.basic, L.algebra, L.clear_diag⟩
  have h : L'.Normal R := ⟨hn.normal⟩
  exact ⟨z, exists_sky hG ha hb h (r.shaded h) (r.mixed h)⟩

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver.Formula
