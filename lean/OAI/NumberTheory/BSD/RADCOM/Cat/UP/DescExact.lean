module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Natural
import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso

/-!
# Exact functors descend
-/

public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP.PreFun

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}

open Sheet.Arr
variable {D : Sheet} (p : PreFun U C D)

/-- Factor through a matching mono. -/
private theorem lift_epi {k} (hf : FitsArr U f) (hk : FitsArr U k)
    (h : ∀ᶠ i in (U : Filter ι),
      (k i).Mono ∧ (f i).tgt = (k i).tgt ∧ (f i).im = (k i).im) :
    ∃ e, FitsArr U e ∧ (∀ i, (e i).tgt = (k i).src) ∧
      (∀ᶠ i in (U : Filter ι), (e i).Epi) ∧
      ∀ᶠ i in (U : Filter ι), k i ⊚ e i = f i := by
  refine ⟨fun i => (f i).into (k i),
    .of_on hf.src hk.src (.of_forall fun _ => ⟨src_into .., tgt_into ..⟩),
    fun _ => tgt_into .., h.mono ?_, h.mono ?_⟩
  · rintro i ⟨m,t,e⟩; exact epi_into m t e
  · rintro i ⟨m,t,e⟩; exact comp_into m t e.le

/-- Componentwise epi-mono factorization. -/
private theorem factor [∀ i, (C i).Reg] (hf : FitsArr U f) :
    ∃ k e, FitsArr U k ∧ FitsArr U e ∧
      (∀ i, (k i).Mono) ∧ (∀ i, (e i).tgt = (k i).src) ∧
      (∀ᶠ i in (U : Filter ι), (e i).Epi) ∧
      ∀ᶠ i in (U : Filter ι), k i ⊚ e i = f i := by
  let k i := (f i).tgt.incl (f i).im
  have hk : FitsArr U k := hf.tgt.incl
  have m i : (k i).Mono := Ob.mono_incl ..
  obtain ⟨e, he, h⟩ := lift_epi hf hk (.of_forall fun i =>
    ⟨m i, (Ob.tgt_incl ..).symm, (Ob.im_incl (f i).im_le_full).symm⟩)
  exact ⟨k, e, hk, he, m, h⟩

/-- Witness a componentwise kernel. -/
private theorem kernel_witness [∀ i, (C i).Reg] (hf : FitsArr U f) :
    ∃ k, FitsArr U k ∧ (∀ i, (k i).Mono) ∧ ∀ i, Exact (k i) (f i) :=
  ⟨_, hf.src.incl, fun _ => Ob.mono_incl ..,
    fun i => ⟨Ob.tgt_incl .., Ob.im_incl (f i).ker_le_full⟩⟩

theorem middle (hf : FitsArr U f) (hg : FitsArr U g)
    (h : ∀ᶠ i in (U : Filter ι), (f i).tgt = (g i).src) :
    (p.arr f).tgt = (p.arr g).src := by
  rw [(p.arr_on hf).tgt, (p.arr_on hg).src]
  exact p.ob_congr hf.tgt h

theorem arr_zero (hx : Fits U X) (hy : Fits U Y) :
    p.arr (fun i => (X i).zero (Y i)) = (p.ob X).zero (p.ob Y) := by
  let f i := (X i).zero (Y i)
  have hf : FitsArr U f := hx.zero hy
  have e : p.arr f + p.arr f = p.arr f := by
    rw [← p.arr_add hf hf (.of_forall fun _ => .refl _)]
    exact p.arr_congr hf.add (.of_forall fun _ => add_zero_arr ..)
  refine Arr.ext (p.arr_on hf).src (p.arr_on hf).tgt fun v => ?_
  have ev := congr_apply e v
  rw [Arr.add_apply (.refl _)] at ev
  exact add_left_cancel (ev.trans (add_zero _).symm)

/-! ## Short implies MidExact -/

section
variable [∀ i, (C i).Ab] [p.Short]

private theorem epi_of_short (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) : (p.arr f).Epi := by
  obtain ⟨k, hk, mk, ex⟩ := kernel_witness hf
  exact (Short.short hk hf (h.mono fun i hi => ⟨ex i, mk i, hi⟩)).epi

private theorem mono_of_short (hf : FitsArr U f)
    (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) : (p.arr f).Mono := by
  let q i := (f i).tgt.proj (f i).im
  have hq : FitsArr U q := hf.tgt.proj
  exact (Short.short hf hq (h.mono fun i hi =>
    ⟨⟨(Ob.src_proj ..).symm, (Ob.ker_proj (f i).im_le_full).symm⟩, hi, Ob.epi_proj ..⟩)).mono

omit [∀ i, (C i).Ab] [p.Short] in
private theorem exact_pair {a b c d : D.Arr} (h : Exact (b ⊚ a) (d ⊚ c))
    (hab : a.tgt = b.src) (hcd : c.tgt = d.src) (ea : a.Epi) (md : d.Mono) :
    Exact b c :=
  ⟨h.mid, by rw [← ea.im_comp hab, ← md.ker_comp hcd, h.eq]⟩

instance : p.MidExact where
  mid {f g} hf hg h := by
    obtain ⟨b, a, hb, ha, mb, hab, ea, ef⟩ := factor hf
    obtain ⟨d, c, hd, hc, md, hcd, ec, eg⟩ := factor hg
    have ex : ShortExact (p.arr b) (p.arr c) := by
      apply Short.short hb hc
      filter_upwards [h, ea, ec, ef, eg] with i hi ea' ec' ef' eg'
      rw [← ef', ← eg'] at hi
      exact ⟨exact_pair hi (hab i) (hcd i) ea' (md i), mb i, ec'⟩
    rw [← p.arr_congr (hb.comp ha) ef, ← p.arr_congr (hd.comp hc) eg,
      p.arr_comp hb ha (.of_forall hab), p.arr_comp hd hc (.of_forall hcd)]
    exact (ex.toExact.pre (p.epi_of_short ha ea) (p.middle ha hb (.of_forall hab))).post
      (p.mono_of_short hd (.of_forall md)) (p.middle hc hd (.of_forall hcd))

end

variable [p.MidExact]

theorem arr_epi (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Epi) :
    (p.arr f).Epi := by
  have e := (MidExact.mid (p := p) hf (hf.tgt.zero hf.tgt)
    (h.mono fun _ hi => ⟨rfl, hi.trans (Ob.ker_zero ..).symm⟩)).eq
  rw [p.arr_zero hf.tgt hf.tgt, Ob.ker_zero, ← (p.arr_on hf).tgt] at e
  exact e

theorem arr_mono (hf : FitsArr U f) (h : ∀ᶠ i in (U : Filter ι), (f i).Mono) :
    (p.arr f).Mono := by
  have e := (MidExact.mid (p := p) (hf.src.zero hf.src) hf
    (h.mono fun _ hi => ⟨rfl, (Ob.im_zero ..).trans (Eq.symm hi)⟩)).eq.symm
  rw [p.arr_zero hf.src hf.src, Ob.im_zero] at e
  exact e

variable [∀ i, (C i).Reg]

/-! ## Length criterion -/

section
variable [D.Length] [p.LengthPreserving]

theorem tendsto_ker (hf : FitsArr U f) :
    Tendsto (fun i => len (f i).ker) U (𝓝 (len (p.arr f).ker)) := by
  obtain ⟨k, hk, mk, ex⟩ := kernel_witness hf
  have m := p.arr_mono hk (.of_forall mk)
  rw [← (MidExact.mid hk hf (.of_forall ex)).eq, Arr.len_im, m.len_eq, (p.arr_on hk).src]
  refine (LengthPreserving.tendsto_rk hk.src).congr fun i => ?_
  rw [← (ex i).eq, Arr.len_im, (mk i).len_eq]

theorem tendsto_len (hf : FitsArr U f) :
    Tendsto (fun i => len (f i)) U (𝓝 (len (p.arr f))) := by
  rw [eq_sub_of_add_eq (p.arr f).len_add_ker, (p.arr_on hf).src]
  exact ((LengthPreserving.tendsto_rk hf.src).sub (p.tendsto_ker hf)).congr fun _ =>
    (eq_sub_of_add_eq (Arr.len_add_ker _)).symm

instance [D.Ranked] : p.Inverts where
  iso {f} h := by
    have ht : Tendsto (fun i => (f i).tgt.rk) U (𝓝 (p.arr f).tgt.rk) := by
      rw [(p.arr_on h.fits).tgt]
      exact LengthPreserving.tendsto_rk h.fits.tgt
    rw [Arr.Iso, Arr.Mono, ← Cut.len_eq_zero, Arr.epi_iff_len]
    exact ⟨tendsto_nhds_unique (p.tendsto_ker h.fits) h.ker,
      (sub_eq_zero.mp (tendsto_nhds_unique (ht.sub (p.tendsto_len h.fits)) h.coker)).symm⟩

end

/-! ## Exactness descent -/

variable [Small.{1} ι] [UPTheory]
variable [p.Inverts]

private theorem epi_base (hf : FitsArr U f) (e : (UP.arr U f).Epi) :
    (p.arr f).Epi := by
  obtain ⟨b, a, hb, ha, mb, hab, ea, ef⟩ := factor hf
  rw [← UP.arr_congr ef, UP.arr_comp hb ha] at e
  have hi := denom_of_iso hb ⟨UP.arr_mono hb (.of_forall mb), e.of_comp⟩
  rw [← p.arr_congr (hb.comp ha) ef, p.arr_comp hb ha (.of_forall hab)]
  exact (Inverts.iso hi).epi.comp (p.arr_epi ha ea) (p.middle ha hb (.of_forall hab))

theorem desc_epi {a : (UP U C).Arr} (h : a.Epi) :
    (p.desc.arr a).Epi := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  have e := h.comp hs.iso.epi ms
  rw [es] at e
  suffices (p.desc.arr a ⊚ p.desc.arr (UP.arr U s)).Epi from this.of_comp
  rw [← Map.arr_comp _ ms (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..),
    es, p.desc_arr hf]
  exact p.epi_base hf e

omit [UPTheory] in
private theorem exact_shift {E : Sheet} {a b c : E.Arr} (h : Exact a (b ⊚ c))
    (m : c.tgt = b.src) (e : c.Epi) :
    Exact (c ⊚ a) b := by
  refine ⟨m, ?_⟩
  rw [im_comp, h.eq, ker_comp m]
  exact e.map_comap (m.symm ▸ b.ker_le_full)

private theorem desc_kernel (a : (UP U C).Arr) :
    ∃ b : (UP U C).Arr, b.Mono ∧ Exact b a ∧ Exact (p.desc.arr b) (p.desc.arr a) := by
  obtain ⟨s, f, hs, hf, ms, es⟩ := exists_fraction a
  obtain ⟨k, hk, mk, ex⟩ := kernel_witness hf
  have e := UP.arr_exact hk hf (.of_forall ex)
  rw [← es] at e
  refine ⟨_, hs.iso.mono.comp (UP.arr_mono hk (.of_forall mk)) e.mid,
    exact_shift e ms hs.iso.epi, ?_⟩
  rw [Map.arr_comp _ (show (UP.arr U k).tgt = (UP.arr U s).src from e.mid)
    (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..)]
  apply exact_shift
  · rw [← Map.arr_comp _ ms (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..),
      es, p.desc_arr hf, p.desc_arr hk]
    exact MidExact.mid hk hf (.of_forall ex)
  · rw [Map.tgt_arr, Map.src_arr, ms]
  · exact p.desc_epi hs.iso.epi

theorem desc_midExact : p.desc.MidExact where
  mid {a b} h _ _ _ := by
    obtain ⟨k, mk, ex, ex'⟩ := p.desc_kernel b
    have t := h.mid.trans ex.mid.symm
    have im := h.eq.trans ex.eq.symm
    rw [← comp_into mk t im.le, Map.arr_comp _ (tgt_into ..)
      (Map.dom_all ..) (Map.dom_all ..) (Map.dom_all ..)]
    exact ex'.pre (p.desc_epi (epi_into mk t im)) (by rw [Map.tgt_arr, Map.src_arr, tgt_into])

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP.PreFun
