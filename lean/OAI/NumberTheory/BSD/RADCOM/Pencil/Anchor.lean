module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cover
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom

/-!
# Propagation and anchors

* `HomOn.eq_down`, `.eq_up`: NT equality propagates between
  comparable widths (lex target to propagate down, exact source to
  propagate up).
* `Hom.anchor`: equality at one width implies equality.
* `HomOn.mono_down`, `.epi_up`. Asymmetric!
* `iso_of_...`, `IsoOn.extend`: pointwise isomorphism propagates
  from any cofinal set; extend isomorphisms.
* Left exactness propagates from a cofinal set; short exactness
  from a generating grid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open Sheet

variable {S S' : Finset ℕ} {D E : Set (HMat ℕ)} {u v : HMat ℕ}

/-! ## Intersecting domains -/

theorem Widths.interSupp (h : Widths S D) (h' : Widths S' E) :
    Widths (S ∩ S') (D ∩ E) where
  width hu := ⟨(h.width hu.1).allowed, HMat.on_of_rows (fun _ _ hij =>
    Finset.mem_inter.mpr ⟨(h.width hu.1).on.rows hij, (h'.width hu.2).on.rows hij⟩)⟩

theorem Domain.all_inter (h : Domain S D) (hs : S' ⊆ S) :
    Domain S' (all S' ∩ D) := by
  have e : all S' ∩ D = {u | u.Width S' ∧ u + 0 ∈ D} := by
    ext; simp
  rw [e]
  exact h.slice hs 0

theorem Domain.interSupp (h : Domain S D) (h' : Domain S' E) :
    Domain (S ∩ S') (D ∩ E) := by
  have e : D ∩ E = (all (S ∩ S') ∩ D) ∩ (all (S ∩ S') ∩ E) :=
    Set.Subset.antisymm (fun _ hu =>
      let hw := (h.toWidths.interSupp h'.toWidths).subset_all hu
      ⟨⟨hw, hu.1⟩, hw, hu.2⟩) (fun _ hu => ⟨hu.1.2, hu.2.2⟩)
  rw [e]
  exact (h.all_inter Finset.inter_subset_left).inter (h'.all_inter Finset.inter_subset_right)

variable {T : Tower} {C : Sheet} [T.Laws]
variable {F G H : Pen T C} {a b : HMat ℕ → C.Arr}

/-! ## Propagation between comparable widths -/

namespace HomOn

theorem eq_down [Laws] (ha : F.HomOn G a D) (hb : F.HomOn G b D)
    (hg : G.Lex) (hd : D ⊆ G.dom) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (he : a v = b v) : a u = b u := by
  refine hg.map_ext (hd hu) (hd hv) hle (ha.on hu) (hb.on hu) ?_
  intro s hs
  rw [ha.natural hu hv hs, he, hb.natural hu hv hs]

theorem eq_up [Steps] (ha : F.HomOn G a D) (hb : F.HomOn G b D)
    (hf : F.Ex) (hd : D ⊆ F.dom) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (he : a u = b u) : a v = b v := by
  refine hf.ext_map (hd hu) (hd hv) hle (ha.on hv) (hb.on hv) ?_
  intro s hs
  rw [← ha.natural hu hv hs, he, hb.natural hu hv hs]

theorem mono_down [Laws] (ha : F.HomOn G a D)
    (hf : F.Lex) (hd : D ⊆ F.dom) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (hm : (a v).Mono) : (a u).Mono := by
  rw [Arr.mono_iff, ha.src hu]
  intro x hx he
  apply hf.eq_zero_of_map (hd hu) (hd hv) hle hx
  intro s hs
  apply Arr.mono_iff.mp hm
  · rw [ha.src hv]; exact map_mem ..
  · rw [← ha.natural_apply hu hv hs, he, map_zero]

theorem epi_up [Steps] (ha : F.HomOn G a D)
    (hg : G.Ex) (hd : D ⊆ G.dom) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (he : (a u).Epi) : (a v).Epi := by
  refine le_antisymm (Arr.im_le_full _) ?_
  rw [ha.tgt hv]
  intro y hy
  obtain ⟨ι, _, c, hm, hj⟩ := hg.exists_gen (hd hu) (hd hv) hle
  obtain ⟨x, hx, rfl⟩ := hj y hy
  apply Cut.sum_mem
  intro i _
  have hx' : x i ∈ (a u).tgt.full := by rw [ha.tgt hu]; exact hx i
  obtain ⟨z, _, ez⟩ := he.surj hx'
  rw [← ez, ha.natural_apply hu hv (hm i)]
  exact Arr.mem_im.mpr ⟨_, by rw [ha.src hv]; exact map_mem .., rfl⟩

variable [Laws]

/-- If `a` is mono at `2v-u`, image membership at `u` is detected by
mapping to `v`. -/
theorem mem_im_of_map (ha : F.HomOn G a D)
    (hf : F.Lex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom)
    (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v) (hw : v+(v-u) ∈ D)
    (hm : (a (v+(v-u))).Mono)
    {y : C.El} (hy : y ∈ (G.obj u).full)
    (hi : ∀ s ∈ T.H (v-u), G.map u v s y ∈ (a v).im) :
    y ∈ (a u).im := by
  have hD := (hf.toWidths.interSupp hg.toWidths).of_subset hd
  obtain ⟨c, hc⟩ := exists_cover T ((hD.width hv).sub (hD.width hu)) (sub_nonneg.mpr hle)
  have hx (i) := Arr.mem_im.mp (hi _ (hc.mem i))
  simp only [ha.src hv] at hx
  choose x hx eq using hx
  have hc' i : c i ∈ T.H (v+(v-u)-v) := by simpa using hc.mem i
  have hcompat i j :
      F.map v (v+(v-u)) (c i) (x j) = F.map v (v+(v-u)) (c j) (x i) := by
    have := ha.on hw
    apply hm.inj (by wt) (by wt)
    rw [← ha.natural_apply hv hw (hc' i), ← ha.natural_apply hv hw (hc' j),
      eq, eq,
      hg.map_comp_apply (hd hu).2 (hd hv).2 (hd hw).2 (hc.mem j) (hc' i),
      hg.map_comp_apply (hd hu).2 (hd hv).2 (hd hw).2 (hc.mem i) (hc' j),
      mul_comm]
  obtain ⟨z, hz, hz'⟩ := hc.lift hf Finset.inter_subset_left (hd hu).1 rfl x hx hcompat
  have := ha.on hu
  apply Arr.mem_im.mpr
  refine ⟨z, by rw [ha.src hu]; exact hz, sub_eq_zero.mp ?_⟩
  apply hc.inj hg Finset.inter_subset_right (hd hu).2 rfl _ (by wt)
  intro i
  rw [map_sub, ha.natural_apply hu hv (hc.mem i), hz', eq, sub_self]

theorem iso_down (ha : F.HomOn G a D)
    (hf : F.Lex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom)
    (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v) (hw : v+(v-u) ∈ D)
    (hm : (a (v+(v-u))).Mono) (he : (a v).Epi) : (a u).Iso := by
  constructor
  · apply ha.mono_down hf (hd.trans Set.inter_subset_left) hu hw _ hm
    exact hle.trans (le_add_of_nonneg_right (sub_nonneg.mpr hle))
  · refine le_antisymm (Arr.im_le_full _) ?_
    rw [ha.tgt hu]
    intro y hy
    apply ha.mem_im_of_map hf hg hd hu hv hle hw hm hy
    rw [he.im, ha.tgt hv]
    exact fun s _ => map_mem ..

theorem exact_down (ha : F.HomOn G a D) (hb : G.HomOn H b D)
    (hf : F.Lex) (hg : G.Lex) (hh : H.Lex)
    (hd : D ⊆ (F.dom ∩ G.dom) ∩ H.dom)
    (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v) (hw : v+(v-u) ∈ D)
    (hm : (a (v+(v-u))).Mono) (he : Exact (a v) (b v)) :
    Exact (a u) (b u) := by
  have := ha.on hu
  have := hb.on hu
  refine ⟨by wt, le_antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Arr.mem_im.mp hy
    refine Arr.mem_ker.mpr ⟨by wt, ?_⟩
    apply hh.eq_zero_of_map (hd hu).2 (hd hv).2 hle (by wt)
    intro s hs
    rw [hb.natural_apply hu hv hs, ha.natural_apply hu hv hs]
    exact he.apply_apply _
  · intro y hy
    obtain ⟨hy, e⟩ := Arr.mem_ker.mp hy
    rw [hb.src hu] at hy
    apply ha.mem_im_of_map hf hg (hd.trans Set.inter_subset_left) hu hv hle hw hm hy
    intro s hs
    rw [he.eq]
    refine Arr.mem_ker.mpr ⟨by rw [hb.src hv]; exact map_mem .., ?_⟩
    rw [← hb.natural_apply hu hv hs, e, map_zero]

/-! ## Propagating throughout a testing region -/

theorem eq_of_cofinal (ha : F.HomOn G a D) (hb : F.HomOn G b D)
    (hg : G.Lex) (hd : D ⊆ G.dom) (he : E ⊆ D) (hc : Cofinal G.supp E)
    (heq : Set.EqOn a b E) : Set.EqOn a b D := by
  intro u hu
  obtain ⟨v, hv, _, hle⟩ := hc _ (hg.width (hd hu))
  exact ha.eq_down hb hg hd hu (he hv) hle (heq hv)

theorem anchor_of_directed (ha : F.HomOn G a D) (hb : F.HomOn G b D)
    (hf : F.Ex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom)
    (hdir : DirectedOn (· ≤ ·) D) (hu : u ∈ D) (he : a u = b u) :
    Set.EqOn a b D := by
  intro v hv
  obtain ⟨w, hw, hu', hv'⟩ := hdir u hu v hv
  exact ha.eq_down hb hg (hd.trans Set.inter_subset_right) hv hw hv'
    (ha.eq_up hb hf (hd.trans Set.inter_subset_left) hu hw hu' he)

theorem all_mono (ha : F.HomOn G a D)
    (hf : F.Lex) (hd : D ⊆ F.dom)
    (hm : ∀ u ∈ D, ∃ v ∈ D, u ≤ v ∧ (a v).Mono) :
    ∀ u ∈ D, (a u).Mono := by
  intro u hu
  obtain ⟨v, hv, hle, hm⟩ := hm u hu
  exact ha.mono_down hf hd hu hv hle hm

omit [Laws] in
theorem all_epi [Steps] (ha : F.HomOn G a D)
    (hg : G.Ex) (hd : D ⊆ G.dom)
    (he : ∀ u ∈ D, ∃ v ∈ D, v ≤ u ∧ (a v).Epi) :
    ∀ u ∈ D, (a u).Epi := by
  intro u hu
  obtain ⟨v, hv, hle, he⟩ := he u hu
  exact ha.epi_up hg hd hv hu hle he

theorem iso_of_high (ha : F.HomOn G a D)
    (hf : F.Lex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom) (hD : Domain S D)
    (hi : ∀ u ∈ D, ∃ v ∈ D, u ≤ v ∧ (a v).Iso) : F.IsoOn G a D := by
  have hm := ha.all_mono hf (hd.trans Set.inter_subset_left) (by
    intro u hu
    obtain ⟨v, hv, hle, hi⟩ := hi u hu
    exact ⟨v, hv, hle, hi.mono⟩)
  refine ⟨ha, ?_⟩
  intro u hu
  obtain ⟨v, hv, hle, hi⟩ := hi u hu
  have hw := hD.add hv ((hD.width hv).sub (hD.width hu)) (sub_nonneg.mpr hle)
  exact ha.iso_down hf hg hd hu hv hle hw (hm _ hw) hi.epi

theorem leftExact_of_high (ha : F.HomOn G a D) (hb : G.HomOn H b D)
    (hf : F.Lex) (hg : G.Lex) (hh : H.Lex)
    (hd : D ⊆ (F.dom ∩ G.dom) ∩ H.dom) (hD : Domain S D)
    (hi : ∀ u ∈ D, ∃ v ∈ D, u ≤ v ∧ (a v).Mono ∧ Exact (a v) (b v)) :
    ∀ u ∈ D, (a u).Mono ∧ Exact (a u) (b u) := by
  have hm := ha.all_mono hf (fun _ hu => (hd hu).1.1) (by
    intro u hu
    obtain ⟨v, hv, hle, hm, _⟩ := hi u hu
    exact ⟨v, hv, hle, hm⟩)
  intro u hu
  obtain ⟨v, hv, hle, _, he⟩ := hi u hu
  have hw := hD.add hv ((hD.width hv).sub (hD.width hu)) (sub_nonneg.mpr hle)
  exact ⟨hm u hu, ha.exact_down hb hf hg hh hd hu hv hle hw (hm _ hw) he⟩

theorem shortExact_of_grid (ha : F.HomOn G a D) (hb : G.HomOn H b D)
    (hf : F.Lex) (hg : G.Lex) (hh : H.Ex)
    (hd : D ⊆ (F.dom ∩ G.dom) ∩ H.dom)
    (hE : Grid S E) (he : hull S E = D)
    (hi : ∀ u ∈ E, ShortExact (a u) (b u)) :
    ∀ u ∈ D, ShortExact (a u) (b u) := by
  subst D
  have hleft := ha.leftExact_of_high hb hf hg hh.toLex hd hE.hull (by
    intro u hu
    obtain ⟨w, hw, _⟩ := hu.2
    obtain ⟨v, hv, _, hle⟩ := hE.cofinal ⟨w, hw⟩ u hu.1
    exact ⟨v, hE.subset_hull hv, hle, (hi v hv).mono, (hi v hv).toExact⟩)
  intro u hu
  obtain ⟨w, hw, hle⟩ := hu.2
  exact ⟨(hleft u hu).2, (hleft u hu).1,
    hb.epi_up hh (hd.trans Set.inter_subset_right) (hE.subset_hull hw) hu hle (hi w hw).epi⟩

end HomOn

variable [Laws]

namespace Hom

/-- Any common width is an anchor for natural transformations. -/
theorem anchor (ha : F.Hom G a) (hb : F.Hom G b)
    (hf : F.Ex) (hg : G.Lex) (hu : u ∈ F.dom ∩ G.dom) (he : a u = b u) :
    Set.EqOn a b (F.dom ∩ G.dom) :=
  ha.anchor_of_directed hb hf hg (Set.Subset.refl _)
    (fun _ hv _ hw => (hf.interSupp hg.toDomain).exists_upper hv hw) hu he

theorem iso_of_cofinal (ha : F.Hom G a)
    (hf : F.Lex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D)
    (hi : ∀ u ∈ D, (a u).Iso) : F.Iso G a := by
  apply ha.iso_of_high hf hg (Set.Subset.refl _) (hf.interSupp hg.toDomain)
  intro u hu
  obtain ⟨v, hv, _, hle⟩ := hc _ (hg.width hu.2)
  exact ⟨v, hd hv, hle, hi v hv⟩

end Hom

theorem IsoOn.extend (ha : F.IsoOn G a D) (hf : F.Lex) (hg : G.Lex)
    (hd : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    F.Iso G (F.extend G a D) ∧ Set.EqOn (F.extend G a D) a D := by
  obtain ⟨h, e⟩ := ha.toHomOn.extend hf.toAct hg hd hc
  exact ⟨h.iso_of_cofinal hf hg hd hc (fun _ hu => (e hu).symm ▸ ha.isIso hu), e⟩

theorem EqOn.extend (he : F.EqOn G D)
    (hf : F.Lex) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D) :
    F.Iso G (F.extend G F.id D) ∧ Set.EqOn (F.extend G F.id D) F.id D :=
  he.isoOn.extend hf hg hd hc

theorem Lex.ex_of_grid [C.Reg] (hf : F.Lex)
    (he : (F.over D).RawEx) (hd : hull F.supp D = F.dom) : F.Ex := by
  let G := (F.over D).up
  have hg : G.Ex := he.up_ex
  have ed : G.dom = F.dom := hd
  have hs : D ⊆ G.dom := he.subset_up
  by_cases hn : D.Nonempty
  · have h : F.EqOn G D :=
      (F.eqOn_over D).symm.trans he.rawLex.up_eqOn.symm
    obtain ⟨hi, _⟩ := h.extend hf hg.toLex (Set.subset_inter (ed ▸ hs) hs)
      (he.cofinal hn)
    exact (hi.left ed.symm.subset).ex_congr hg rfl ed.symm
  · have h : F.dom = ∅ := by rw [← hd, Set.not_nonempty_iff_eq_empty.mp hn, hull_empty]
    exact { hf with epi := fun hu => by rw [h] at hu; exact hu.elim }

theorem Lex.ex_over_hull [C.Reg] (hf : F.Lex)
    (he : (F.over D).RawEx) (hd : D ⊆ F.dom) : (F.over (hull F.supp D)).Ex :=
  (hf.over (hf.hull_subset hd) he.hull).ex_of_grid he rfl

/-- Uniqueness of extension. -/
theorem Hom.eqOn_extend (ha : F.Hom G a)
    (hf : F.Act) (hg : G.Lex) (hd : D ⊆ F.dom ∩ G.dom) (hc : Cofinal G.supp D)
    (he : Set.EqOn a b D) :
    Set.EqOn a (F.extend G b D) (F.dom ∩ G.dom) := by
  obtain ⟨hb, h⟩ := ((ha.mono hd).congr he).extend hf hg hd hc
  exact ha.eq_of_cofinal hb hg Set.inter_subset_right hd hc (he.trans h.symm)

end OAI.NumberTheory.BSD.RADCOM.Pen
