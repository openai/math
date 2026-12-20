module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Scalar

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits

namespace Length

variable {p : Nat.Primes} {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
  {tight : Prop} {L U V : Submodule (Ainf p) M} {a b c : ℝ}
  {x y z : M}

lemma smul_mem_of_dvd {r s : Ainf p} (h : r ∣ s) (hx : r • x ∈ L) : s • x ∈ L := by
  obtain ⟨t,rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact L.smul_mem _ hx

lemma mem_of_sub {x y : M} (h : x - y ∈ L) (hy : y ∈ L) : x ∈ L := by
  simpa only [sub_add_cancel] using L.add_mem h hy

namespace Gen

lemma of_mem (hy : y ∈ L) : Gen L x y :=
  ⟨0, by rwa [zero_smul, sub_zero]⟩

lemma mem (h : Gen L x y) (hle : L ≤ U) (hx : x ∈ U) : y ∈ U := by
  obtain ⟨r,h⟩ := h
  exact mem_of_sub (hle h) (U.smul_mem _ hx)

lemma mono (h : Gen L x y) (hle : L ≤ U) : Gen U x y :=
  h.imp fun _ hr => hle hr

lemma smul_mem (h : Gen L x y) {r : Ainf p} (hx : r • x ∈ L) : r • y ∈ L := by
  obtain ⟨s,h⟩ := h
  have := L.smul_mem r h
  rw [smul_sub, smul_comm] at this
  exact mem_of_sub this (L.smul_mem _ hx)

lemma iff_mem : Gen L x y ↔ y ∈ L ⊔ Ainf p ∙ x := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_, h, _, Submodule.mem_span_singleton.mpr ⟨r,rfl⟩, sub_add_cancel ..⟩
  · rintro ⟨z,hz,w,hw,rfl⟩
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨r, by rwa [add_sub_cancel_right]⟩

lemma trans (h₁ : Gen L x y) (h₂ : Gen L y z) : Gen L x z :=
  iff_mem.mpr (h₂.mem le_sup_left (iff_mem.mp h₁))

end Gen

namespace Kills

lemma mono (h : Kills L U a) (ha : Attain p a) (hb : Attain p b) (hab : a ≤ b) :
    Kills L U b :=
  fun _ hx => smul_mem_of_dvd (ha.dvd hb hab) (h hx)

lemma trans (h : Kills L U a) (h' : Kills U V b)
    (ha : Attain p a) (hb : Attain p b) : Kills L V (a + b) := by
  intro x hx
  apply smul_mem_of_dvd (ha.assoc_add hb).symm.dvd
  rw [mul_smul]
  exact h (h' hx)

/-- Multiplying killing scalars with total depth prescribed. -/
lemma add_limit (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ d, Attain p d → a < d → Kills L U d)
    (h' : ∀ d, Attain p d → b < d → Kills U V d)
    (hc : Attain p c) (hlt : a + b < c) : Kills L V c := by
  obtain ⟨d,hd,lo,hi⟩ := Attain.between p ha (lt_sub_iff_add_lt.mpr hlt)
  have hcd := hc.sub hd (hi.le.trans (sub_le_self _ hb))
  have := (h _ hd lo).trans (h' _ hcd (lt_sub_comm.mp hi)) hd hcd
  rwa [add_sub_cancel] at this

end Kills

/-- Certificate for an elementary layer: agreed generator and annihilator. -/
structure Basic (L U : Submodule (Ainf p) M) (a : ℝ) (x : M) : Prop where
  le : L ≤ U
  mem : x ∈ U
  gen : ∀ ⦃y⦄, y ∈ U → Gen L x y
  ann (r : Ainf p) : r • x ∈ L ↔ W.Deep 1 a r

namespace Basic

lemma eq (h : Basic L U a x) : U = L ⊔ Ainf p ∙ x :=
  le_antisymm (fun _ hy => Gen.iff_mem.mp (h.gen hy))
    (sup_le h.le ((Submodule.span_singleton_le_iff_mem ..).mpr h.mem))

lemma gen_of_deep (h : Basic L U a x) {r s : Ainf p}
    (hy : y - r • x ∈ L) (hz : z - s • x ∈ L)
    (hdiv : ∃ c, W.Deep 1 a (s - c * r)) : Gen L y z := by
  obtain ⟨c,hc⟩ := hdiv
  have h1 := (h.ann _).mpr hc
  rw [sub_smul, mul_smul] at h1
  have h2 := L.smul_mem c hy
  rw [smul_sub] at h2
  refine ⟨c, ?_⟩
  have := L.add_mem hz (L.sub_mem h1 h2)
  rwa [sub_sub_sub_cancel_right, sub_add_sub_cancel] at this

lemma total (h : Basic L U a x) (hy : y ∈ U) (hz : z ∈ U) :
    Gen L y z ∨ Gen L z y := by
  obtain ⟨r,hr⟩ := h.gen hy
  obtain ⟨s,hs⟩ := h.gen hz
  exact (deep_one_total a r s).imp (h.gen_of_deep hr hs) (h.gen_of_deep hs hr)

lemma kills_iff (h : Basic L U a x) (hb : Attain p b) :
    Kills L U b ↔ a ≤ b := by
  rw [← hb.deep_one_theta, ← h.ann]
  exact ⟨fun hk => hk h.mem, fun hx _ hy => (h.gen hy).smul_mem hx⟩

lemma layer (h : Basic L U a x) (ha : 0 ≤ a) (ht : tight → Attain p a) :
    Layer tight L U a where
  le := h.le
  total _ hy _ hz := h.total hy hz
  nonneg := ha
  kills _ hb hlt := (h.kills_iff hb).mpr hlt.le
  lower _ hb := (h.kills_iff hb).mp
  strict ht' := ⟨ht ht', x, h.mem, fun _ hy => h.gen hy, h.ann⟩

lemma strict (h : Basic L U a x) (ha : Attain p a) : Layer True L U a :=
  h.layer ha.nonneg (fun _ => ha)

lemma refl (L : Submodule (Ainf p) M) : Basic L L 0 0 where
  le := le_rfl
  mem := L.zero_mem
  gen _ := Gen.of_mem
  ann r := by
    rw [smul_zero]
    exact iff_of_true L.zero_mem (W.deep_nonpos le_rfl)

lemma p_mem (h : Basic L U a x) : (p.val : Ainf p) • x ∈ L :=
  (h.ann _).mpr deep_one_p

lemma theta_mem (h : Basic L U a x) (ha : Attain p a) : theta p a • x ∈ L :=
  (h.ann _).mpr ha.deep

end Basic

namespace Layer

lemma refl (L : Submodule (Ainf p) M) : Layer tight L L 0 :=
  (Basic.refl L).layer le_rfl fun _ => Attain.zero p

lemma basic (h : Layer tight L U a) (ht : tight) :
    Attain p a ∧ ∃ x, Basic L U a x := by
  obtain ⟨ha,x,hx,hgen,hann⟩ := h.strict ht
  exact ⟨ha,x,h.le,hx, fun _ => hgen _, hann⟩

lemma weaken {t : Prop} (h : Layer tight L U a) (ht : t → tight) : Layer t L U a :=
  { h with strict := fun ht' => h.strict (ht ht') }

lemma loose (h : Layer tight L U a) : Layer False L U a :=
  h.weaken False.elim

lemma upper (h : Layer tight L U a) (hb : 0 ≤ b)
    (hbound : ∀ d, Attain p d → b < d → Kills L U d) : a ≤ b :=
  Attain.le_of_gt p hb fun d hd hlt => h.lower hd (hbound d hd hlt)

lemma unique {t : Prop} (h : Layer tight L U a) (h' : Layer t L U b) : a = b :=
  le_antisymm (h.upper h'.nonneg fun _ hd => h'.kills hd)
    (h'.upper h.nonneg fun _ hd => h.kills hd)

/-- Any subinterval still thin; choose its weight. -/
lemma interval {L' U' : Submodule (Ainf p) M} (h : Layer tight L U a)
    (hl : L ≤ L') (hle : L' ≤ U') (hu : U' ≤ U) :
    ∃ b, Layer False L' U' b := by
  let S : Set ℝ := {d | Attain p d ∧ Kills L' U' d}
  have hne : S.Nonempty := by
    obtain ⟨d,hd,hlt⟩ := Attain.above p a
    exact ⟨d,hd,fun _ hx => hl (h.kills hd hlt (hu hx))⟩
  have hzero : 0 ∈ lowerBounds S := fun _ hd => hd.1.nonneg
  refine ⟨sInf S, hle, ?_, le_csInf hne hzero, ?_, ?_, False.elim⟩
  · introv hx hy
    exact (h.total (hu hx) (hu hy)).imp (fun g => g.mono hl) (fun g => g.mono hl)
  · intro d hd hlt
    obtain ⟨c,⟨hc,hk⟩,hcd⟩ := exists_lt_of_csInf_lt hne hlt
    exact hk.mono hc hd hcd.le
  · exact fun d hd hk => csInf_le (s := S) ⟨0,hzero⟩ ⟨hd,hk⟩

/-- Additivity through arbitrary cut of a uniserial layer. -/
lemma add_eq (h : Layer False L U a) (h₁ : Layer False L V b)
    (h₂ : Layer False V U c) : b + c = a := by
  apply le_antisymm
  · refine Attain.le_of_gt p h.nonneg fun d hd had => ?_
    have hk := h.kills hd had
    have hb : b ≤ d := h₁.lower hd fun _ hx => hk (h₂.le hx)
    have hc : c ≤ d := h₂.lower hd fun _ hx => h₁.le (hk hx)
    rw [← le_sub_iff_add_le']
    refine Attain.ge_of_lt p (sub_nonneg.mpr hb) fun e he hec => ?_
    rw [le_sub_comm]
    have hnk : ¬ Kills V U e := fun k => hec.not_ge (h₂.lower he k)
    unfold Kills at hnk
    push Not at hnk
    obtain ⟨x,hx,hout⟩ := hnk
    have hed := hec.le.trans hc
    refine h₁.lower (hd.sub he hed) ?_
    intro y hy
    rcases h.total (U.smul_mem (theta p e) hx) (h₂.le hy) with g|g
    · apply g.smul_mem
      rw [← mul_smul]
      exact smul_mem_of_dvd (hd.assoc_sub he hed).dvd (hk hx)
    · exact False.elim (hout (g.mem h₁.le hy))
  · exact h.upper (add_nonneg h₁.nonneg h₂.nonneg) fun _ hd hlt =>
      Kills.add_limit h₁.nonneg h₂.nonneg (fun _ hb => h₁.kills hb)
        (fun _ hc => h₂.kills hc) hd hlt

lemma loose_cut (h : Layer False L U a) (hl : L ≤ V) (hu : V ≤ U) :
    ∃ b c, Layer False L V b ∧ Layer False V U c ∧ b + c = a := by
  obtain ⟨b,hb⟩ := h.interval le_rfl hl hu
  obtain ⟨c,hc⟩ := h.interval hl hu le_rfl
  exact ⟨b,c,hb,hc, h.add_eq hb hc⟩

end Layer

lemma mem_singleton (L : Submodule (Ainf p) M) (x : M) :
    x ∈ L ⊔ Ainf p ∙ x :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

lemma sup_singleton_le (hle : L ≤ U) (hx : x ∈ U) : L ⊔ Ainf p ∙ x ≤ U :=
  sup_le hle ((Submodule.span_singleton_le_iff_mem ..).mpr hx)

/-- To check compatibility with an annihilator, test two generators. -/
lemma deep_one_smul_mem (ha : Attain p a)
    (hθ : theta p a • x ∈ L) (hp : (p.val : Ainf p) • x ∈ L)
    {r : Ainf p} (hr : W.Deep 1 a r) :
    r • x ∈ L := by
  obtain ⟨s,t,rfl⟩ := ha.deep_factor_one hr
  rw [add_smul, mul_smul, mul_smul]
  exact L.add_mem (L.smul_mem s hθ) (L.smul_mem t hp)

namespace Basic

lemma lower (h : Basic L U a x) (hb : Attain p b) :
    Basic L (L ⊔ Ainf p ∙ (theta p b • x)) (a - b) (theta p b • x) where
  le := le_sup_left
  mem := mem_singleton L _
  gen _ := Gen.iff_mem.mpr
  ann r := by rw [smul_comm, ← mul_smul, h.ann, hb.deep_mul]

lemma upper (h : Basic L U a x) (hb : Attain p b) (hba : b ≤ a) :
    Basic (L ⊔ Ainf p ∙ (theta p b • x)) U b x where
  le := sup_singleton_le h.le (U.smul_mem _ h.mem)
  mem := h.mem
  gen _ hy := (h.gen hy).mono le_sup_left
  ann r := by
    constructor
    · intro hr
      obtain ⟨s,hs⟩ := Gen.iff_mem.mpr hr
      rw [← mul_smul, ← sub_smul, h.ann] at hs
      simpa only [sub_add_cancel] using (hs.mono hba).add (hb.deep.mul_left s)
    · exact deep_one_smul_mem hb (mem_singleton L _) (Submodule.mem_sup_left h.p_mem)

lemma normal_one (h : Basic L U a x) (ha : Attain p a) (hy : y ∈ U) :
    ∃ b, Attain p b ∧ b ≤ a ∧ L ⊔ Ainf p ∙ y = L ⊔ Ainf p ∙ (theta p b • x) := by
  obtain ⟨r,hr⟩ := h.gen hy
  obtain ⟨b,hb,hba,hdeep,hdiv⟩ := ha.deep_one_normal r
  refine ⟨b,hb,hba, le_antisymm (sup_singleton_le le_sup_left ?_)
    (sup_singleton_le le_sup_left ?_)⟩
  · exact mem_of_sub (Submodule.mem_sup_left hr) ((h.upper hb hba).ann r |>.mpr hdeep)
  · exact Gen.iff_mem.mp (h.gen_of_deep hr (by rw [sub_self]; exact L.zero_mem) hdiv)

lemma normal (h : Basic L U a x) (ha : Attain p a) (hle : V ≤ U) (hfg : V.FG) :
    ∃ b, Attain p b ∧ b ≤ a ∧ L ⊔ V = L ⊔ Ainf p ∙ (theta p b • x) := by
  induction V, hfg using Submodule.fg_induction with
  | singleton y => exact h.normal_one ha (hle (Submodule.mem_span_singleton_self y))
  | sup V V' _ _ ih ih' =>
    obtain ⟨b,hb,hba,e⟩ := ih (le_sup_left.trans hle)
    obtain ⟨c,hc,hca,e'⟩ := ih' (le_sup_right.trans hle)
    rw [show L ⊔ (V ⊔ V') = (L ⊔ V) ⊔ (L ⊔ V') by
      rw [sup_sup_sup_comm, sup_idem], e, e']
    rcases le_total b c with hbc|hcb
    · exact ⟨b,hb,hba, sup_eq_left.mpr (sup_singleton_le le_sup_left
        (smul_mem_of_dvd (hb.dvd hc hbc) (mem_singleton L _)))⟩
    · exact ⟨c,hc,hca, sup_eq_right.mpr (sup_singleton_le le_sup_left
        (smul_mem_of_dvd (hc.dvd hb hcb) (mem_singleton L _)))⟩

private lemma exists_fg (h : Basic L U a x) (hle : V ≤ U) (hfg : V.FG) :
    ∃ W ≤ L, W.FG ∧ V ≤ W ⊔ Ainf p ∙ x := by
  induction V, hfg using Submodule.fg_induction with
  | singleton y =>
    obtain ⟨r,hr⟩ := h.gen (hle (Submodule.mem_span_singleton_self y))
    refine ⟨_, (Submodule.span_singleton_le_iff_mem ..).mpr hr,
      Submodule.fg_span_singleton _, ?_⟩
    rw [Submodule.span_singleton_le_iff_mem, ← Gen.iff_mem]
    exact ⟨r, Submodule.mem_span_singleton_self _⟩
  | sup V V' _ _ ih ih' =>
    obtain ⟨W,hw,hf,hv⟩ := ih (le_sup_left.trans hle)
    obtain ⟨W',hw',hf',hv'⟩ := ih' (le_sup_right.trans hle)
    exact ⟨_, sup_le hw hw', hf.sup hf',
      sup_le (hv.trans (sup_le_sup_right le_sup_left _)) (hv'.trans (sup_le_sup_right le_sup_right _))⟩

lemma fg_iff (h : Basic L U a x) (ha : Attain p a) : L.FG ↔ U.FG := by
  constructor
  · intro hL
    rw [h.eq]
    exact hL.sup (Submodule.fg_span_singleton _)
  · intro hU
    obtain ⟨W,hw,hfg,hU'⟩ := h.exists_fg le_rfl hU
    suffices L = (W ⊔ Ainf p ∙ (theta p a • x)) ⊔ Ainf p ∙ ((p.val : Ainf p) • x) by
      rw [this]
      exact (hfg.sup (Submodule.fg_span_singleton _)).sup (Submodule.fg_span_singleton _)
    apply le_antisymm _ (sup_singleton_le (sup_singleton_le hw (h.theta_mem ha)) h.p_mem)
    intro y hy
    obtain ⟨r,hr⟩ := Gen.iff_mem.mpr (hU' (h.le hy))
    have hd := (h.ann r).mp (by
      simpa only [sub_sub_cancel] using L.sub_mem hy (hw hr))
    refine mem_of_sub (Submodule.mem_sup_left (Submodule.mem_sup_left hr)) ?_
    exact deep_one_smul_mem ha (Submodule.mem_sup_left (mem_singleton W _))
      (mem_singleton _ _) hd

end Basic

lemma Layer.fg_iff (h : Layer tight L U a) (ht : tight) : L.FG ↔ U.FG := by
  obtain ⟨ha,_,hx⟩ := h.basic ht
  exact hx.fg_iff ha

/-- Cut a layer through the submodule V (f.g. required only in tight mode). -/
lemma Layer.cut (h : Layer tight L U a) (hle : V ≤ U) (hfg : tight → V.FG) :
    ∃ b c, Layer tight L (L ⊔ V) b ∧ Layer tight (L ⊔ V) U c ∧ b + c = a := by
  by_cases ht : tight
  · obtain ⟨ha,x,hx⟩ := h.basic ht
    obtain ⟨c,hc,hca,e⟩ := hx.normal ha hle (hfg ht)
    rw [e]
    have hb := ha.sub hc hca
    exact ⟨_,_, (hx.lower hc).layer hb.nonneg (fun _ => hb),
      (hx.upper hc hca).layer hc.nonneg (fun _ => hc), sub_add_cancel ..⟩
  · rw [eq_false ht]
    exact h.loose.loose_cut le_sup_left (sup_le h.le hle)

end Length
end OAI.NumberTheory.BSD.RADCOM.Witt
