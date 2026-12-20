module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Cell
import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Localization on cells

Inductive proof by binary splits (Heine–Borel principle).
Integral bound for superadditive quantities by localization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open MeasureTheory Set Filter
open scoped Topology

private theorem patch {a b : ℝ} (hab : a ≤ b) {P : ℝ → ℝ → Prop}
    (split : ∀ ⦃x y z⦄, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z)
    (small : ∀ t ∈ Icc a b, ∃ s ∈ 𝓝 t, ∀ ⦃x y⦄, a ≤ x → x ≤ t → t ≤ y → y ≤ b →
      Icc x y ⊆ s → P x y) :
    P a b := by
  let good := {x ∈ Icc a b | P a x}
  have ha : a ∈ good := by
    obtain ⟨s, hs, p⟩ := small a ⟨le_rfl, hab⟩
    exact ⟨⟨le_rfl, hab⟩, p le_rfl le_rfl le_rfl hab (by simpa using mem_of_mem_nhds hs)⟩
  let t := sSup good
  have lub : IsLUB good t := isLUB_csSup ⟨a,ha⟩ ⟨b,fun _ hx => hx.1.2⟩
  have ta := lub.1 ha
  have tb : t ≤ b := lub.2 fun _ hx => hx.1.2
  obtain ⟨s, hs, p⟩ := small t ⟨ta,tb⟩
  obtain ⟨l,r,⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨x,hx,lx,xt⟩ := lub.exists_between hl
  have near {y} (ty : t ≤ y) (yr : y < r) (yb : y ≤ b) : y ∈ good := by
    refine ⟨⟨ta.trans ty,yb⟩,?_⟩
    rcases (xt.trans ty).eq_or_lt with rfl | xy
    · exact hx.2
    have step := p hx.1.1 xt ty yb ((Icc_subset_Ioo lx yr).trans sub)
    rcases hx.1.1.eq_or_lt with eq | ax
    · simpa [←eq] using step
    exact split le_rfl ax xy yb hx.2 step
  rcases tb.eq_or_lt with eq | lt
  · exact (near tb (eq ▸ hr) le_rfl).2
  obtain ⟨y,ty,ym⟩ := exists_between (lt_min hr lt)
  exact absurd (lub.1 (near ty.le (lt_min_iff.mp ym).1 (lt_min_iff.mp ym).2.le)) (not_le.mpr ty)

/-- Localize a band assertion. -/
theorem Band.patch {I : Band} {P : Band → Prop}
    (split : ∀ ⦃J L R : Band⦄, J ≤ I → J.Bin L R → P L → P R → P J)
    (small : ∀ t ∈ I.cc, ∃ s ∈ 𝓝 t, ∀ ⦃J : Band⦄, J ≤ I → t ∈ J.cc → J.cc ⊆ s → P J) :
    P I := by
  suffices h : ∀ J : Band, J.lo = I.lo → J.hi = I.hi → P J by exact h I rfl rfl
  apply OAI.NumberTheory.BSD.RADCOM.patch I.lo_lt_hi.le (P := fun x y => ∀ J : Band, J.lo = x → J.hi = y → P J)
  · rintro x y z hx xy yz hz hL hR J rfl rfl
    let L : Band := ⟨J.lo,y,xy,(sub_le_sub yz.le le_rfl).trans J.small⟩
    let R : Band := ⟨y,J.hi,yz,(sub_le_sub le_rfl xy.le).trans J.small⟩
    exact @split J L R ⟨hx,hz⟩ ⟨rfl,rfl,rfl⟩ (hL L rfl rfl) (hR R rfl rfl)
  · intro t ht
    obtain ⟨s,hs,p⟩ := small t ht
    refine ⟨s,hs,?_⟩
    rintro x y hx xt ty hy h J rfl rfl
    exact p ⟨hx,hy⟩ ⟨xt,ty⟩ h

namespace Cones.Cell
variable {c : Cell}

/-- Localize a cell assertion using binary splits. -/
theorem patch {P : Cell → Prop}
    (split : ∀ ⦃d a b : Cell⦄, d ≤ c → d.Split a b → P a → P b → P d)
    (small : ∀ p ∈ c.closed, ∃ s ∈ 𝓝 p,
      ∀ ⦃d : Cell⦄, d ≤ c → p ∈ d.closed → d.closed ⊆ s → P d) :
    P c := by
  change P (c.withBand c.band)
  apply Band.patch
    (fun _ _ _ h s => split (withBand_le h) (hsplit_withBand s).split)
  intro t ht
  suffices h : ∃ s ∈ 𝓝 t, ∀ d : Cell, d ≤ c → t ∈ d.cc → d.cc ⊆ s →
      d.u = c.u → d.h = c.h → P d by
    obtain ⟨s,hs,p⟩ := h
    exact ⟨s,hs,fun _ h => fun ht sub => p _ (withBand_le h) ht sub rfl rfl⟩
  apply OAI.NumberTheory.BSD.RADCOM.patch c.u_le (P := fun x y =>
    ∃ s ∈ 𝓝 t, ∀ d : Cell, d ≤ c → t ∈ d.cc → d.cc ⊆ s →
      d.u = x → d.h = y → P d)
  · rintro x y z _ xy yz _ ⟨s₁,h₁,p₁⟩ ⟨s₂,h₂,p₂⟩
    refine ⟨s₁ ∩ s₂, inter_mem h₁ h₂,?_⟩
    rintro d dc td sub rfl rfl
    have hy := d.u_nonneg.trans xy.le
    let a : Cell := ⟨⟨d.band,y,hy⟩, d.u, d.u_nonneg, xy.le⟩
    let b : Cell := ⟨d.box, y,hy,yz.le⟩
    have sp : d.VSplit a b := ⟨rfl,rfl,rfl⟩
    exact split dc sp.split
      (p₁ a (sp.left.trans dc) td (sub.trans inter_subset_left) rfl rfl)
      (p₂ b (sp.right.trans dc) td (sub.trans inter_subset_right) rfl rfl)
  · intro u hu
    obtain ⟨s,hs,p⟩ := small (t,u) ⟨ht,hu⟩
    obtain ⟨v,hv,w,hw,sub⟩ := mem_nhds_prod_iff.mp hs
    refine ⟨w,hw,fun _ _ _ xu uy _ uw => ⟨v,hv,?_⟩⟩
    rintro d dc td dv rfl rfl
    exact p dc ⟨td,xu,uy⟩ ((prod_mono dv uw).trans sub)

variable {a b : Cell}

theorem Split.union (s : c.Split a b) : a.half ∪ b.half = c.half := by
  unfold half
  rcases s with h|h
  · rw [h.u_left,h.u_right,h.box.h_left,h.box.h_right, ← union_prod]
    have k := h.box.band
    unfold Band.oc
    rw [← k.mid, Ioc_union_Ioc_eq_Ioc a.lo_lt_hi.le (k.mid.le.trans b.lo_lt_hi.le), k.lo, k.hi]
  · rw [h.band_left, h.top, ← prod_union, h.u_right]
    rw [Ioc_union_Ioc_eq_Ioc a.u_le h.left.1.2, h.u_left]

theorem Split.disj (s : c.Split a b) : Disjoint a.half b.half := by
  unfold half
  rcases s with h|h
  · exact h.box.band.disj.oc.set_prod_left _ _
  · exact (Ioc_disjoint_Ioc.mpr
      ((min_le_left ..).trans (h.u_right.ge.trans (le_max_right ..)))).set_prod_right _ _

variable {f g : ℝ × ℝ → ℝ}

theorem integrableOn_half (hf : ContinuousOn f c.closed) : IntegrableOn f c.half :=
  (hf.integrableOn_compact compact_closed).mono_set half_subset

theorem integral_mono (hf : ContinuousOn f c.closed) (hg : ContinuousOn g c.closed)
    (h : ∀ x ∈ c.closed, f x ≤ g x) :
    c.integral f ≤ c.integral g :=
  setIntegral_mono_on (integrableOn_half hf) (integrableOn_half hg) measurableSet_half
    (fun x hx => h x (half_subset hx))

theorem integral_congr (h : EqOn f g c.closed) : c.integral f = c.integral g :=
  setIntegral_congr_fun measurableSet_half (h.mono half_subset)

theorem integral_const (c : Cell) (x : ℝ) :
    c.integral (fun _ => x) = c.area * x := by
  rw [integral, setIntegral_const, area_volume, smul_eq_mul]

theorem integral_add (hf : ContinuousOn f c.closed) (hg : ContinuousOn g c.closed) :
    c.integral (fun x => f x + g x) = c.integral f + c.integral g :=
  MeasureTheory.integral_add (integrableOn_half hf) (integrableOn_half hg)

theorem integral_sub (hf : ContinuousOn f c.closed) (hg : ContinuousOn g c.closed) :
    c.integral (fun x => f x - g x) = c.integral f - c.integral g :=
  MeasureTheory.integral_sub (integrableOn_half hf) (integrableOn_half hg)

theorem integral_const_mul (c : Cell) (x : ℝ) (f : ℝ × ℝ → ℝ) :
    c.integral (fun p => x * f p) = x * c.integral f :=
  MeasureTheory.integral_const_mul _ _

theorem Split.integral_add (s : c.Split a b) (hf : ContinuousOn f c.closed) :
    c.integral f = a.integral f + b.integral f := by
  unfold integral
  rw [← s.union]
  exact setIntegral_union s.disj measurableSet_half
    (integrableOn_half (hf.mono (closed_mono s.left)))
    (integrableOn_half (hf.mono (closed_mono s.right)))

theorem integral_neg (c : Cell) (f : ℝ × ℝ → ℝ) :
    c.integral (fun x => -f x) = - c.integral f :=
  MeasureTheory.integral_neg _

/-- Superadditivity on cell splits. -/
def Super (c : Cell) (F : Cell → ℝ) : Prop :=
  ∀ ⦃d a b : Cell⦄, d ≤ c → d.Split a b → F a + F b ≤ F d

/-- Local means bound for a measure integral. -/
theorem measure_le_of_local {F : Cell → ℝ} (supF : c.Super F)
    {μ : Measure (ℝ × ℝ)} [IsFiniteMeasureOnCompacts μ] (hf : ContinuousOn f c.closed)
    (loc : ∀ p ∈ c.closed, ∀ z < f p, ∃ s ∈ 𝓝 p,
      ∀ ⦃d : Cell⦄, d ≤ c → p ∈ d.closed → d.closed ⊆ s →
        μ.real d.half * z ≤ F d) :
    ∫ x in c.half, f x ∂μ ≤ F c := by
  have int {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g c.closed) {d : Cell} (hd : d ≤ c) :
      IntegrableOn g d.half μ :=
    (hg.integrableOn_compact compact_closed).mono_set (half_subset.trans (closed_mono hd))
  let G := ∫ x in c.half, f x ∂μ
  have k : Tendsto (fun ε : ℝ => G - μ.real c.half * ε) (𝓝[>] 0) (𝓝 G) := by
    have h : Continuous fun ε : ℝ => G - μ.real c.half * ε := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
  apply le_of_tendsto k
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  unfold G
  rw [← smul_eq_mul, ← setIntegral_const,
    ← MeasureTheory.integral_sub (int hf le_rfl) (int continuousOn_const le_rfl)]
  have sub : ContinuousOn (fun x => f x - ε) c.closed := hf.sub continuousOn_const
  apply patch (P := fun d => ∫ x in d.half, (f x - ε) ∂μ ≤ F d)
  · intro d a b hd s ha hb
    rw [← s.union, setIntegral_union s.disj measurableSet_half
      (int sub (s.left.trans hd)) (int sub (s.right.trans hd))]
    exact (add_le_add ha hb).trans (supF hd s)
  · intro p hp
    obtain ⟨z,hz,zp⟩ := exists_between (sub_lt_self (f p) he)
    obtain ⟨s,hs,v⟩ := loc p hp z zp
    obtain ⟨t,ht,k⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (sub p hp (Iio_mem_nhds hz))
    refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
    intro d hd pd hst
    refine le_trans ?_ (v hd pd (hst.trans inter_subset_left))
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on (int sub hd) (int continuousOn_const hd) measurableSet_half
    intro x hx
    exact le_of_lt (k ⟨(hst (half_subset hx)).2, closed_mono hd (half_subset hx)⟩)

theorem integral_le_of_local {F : Cell → ℝ} (supF : c.Super F)
    (hf : ContinuousOn f c.closed)
    (loc : ∀ p ∈ c.closed, ∀ z < f p, ∃ s ∈ 𝓝 p,
      ∀ ⦃d : Cell⦄, d ≤ c → p ∈ d.closed → d.closed ⊆ s →
        d.area * z ≤ F d) :
    c.integral f ≤ F c := by
  apply measure_le_of_local supF hf
  simpa only [area_volume] using loc

/-- Band localization, only an additive error term needed. -/
theorem nonpos_band {I : Band} {F : Band → ℝ}
    (split : ∀ ⦃J L R : Band⦄, J ≤ I → J.Bin L R → F J ≤ F L + F R)
    (loc : ∀ ε : ℝ, 0 < ε → ∀ t ∈ I.cc, ∃ s ∈ 𝓝 t,
      ∀ ⦃J : Band⦄, J ≤ I → t ∈ J.cc → J.cc ⊆ s → F J ≤ ε * J.ell) :
    F I ≤ 0 := by
  have h : Tendsto (fun ε => ε * I.ell) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hid.mul_const I.ell
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply Band.patch _ (loc ε hε)
  intro J L R hj sp hl hr
  calc F J
      ≤ F L + F R := split hj sp
    _ ≤ _ := by
      refine (add_le_add hl hr).trans ?_
      unfold Band.ell
      rw [sp.lo, sp.hi, sp.mid]
      exact le_of_eq (by ring)

end Cones.Cell
end OAI.NumberTheory.BSD.RADCOM
