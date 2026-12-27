module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below



@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Ops
open Classical

namespace Ribbon

abbrev Patch := Place ℚ ⊕ ℤ
def arch : Patch := .inl (.infinite ratInf)
def area : Label → Patch
  | .inl x => .inl x.base
  | .inr z => .inr ⌊z.t⌋

end Ribbon

open Ribbon

structure Ribbon where
  weight : Patch → ℝ
  zero : weight arch = 0
  pos {p} (h : p ≠ arch) : 0 < weight p
  total : HasSum weight 1

namespace Ribbon

variable (r : Ribbon)

instance : Nonempty Ribbon := by
  let S := {p | p ≠ arch}
  obtain ⟨f,hf,c,hc,_⟩ := S.to_countable.exists_pos_hasSum_le zero_lt_one
  have hc0 : 0 < c := (hf _).trans_le
    (le_hasSum hc ⟨.inr 0,nofun⟩ (fun _ _ => (hf _).le))
  refine ⟨fun p => S.indicator f p / c, by simp [S], ?_, ?_⟩
  · intro p hp; rw [Set.indicator_of_mem (show p ∈ S from hp)]
    exact div_pos (hf _) hc0
  · simpa [hc0.ne'] using ((hasSum_subtype_iff_indicator (s:=S) (f:=f)).mp hc).div_const c

def J (x : Label) : ℝ := r.weight (area x)

private def marker : Patch → Pole
  | .inl v => .atBase v
  | .inr j => .band j (j+1)

private lemma mass : ∀ p, (marker p).width = 1
  | .inl _ => Pole.width_atBase _
  | .inr _ => by simp [marker]

private lemma marker_eval (p) (x) :
    marker p x = if area x = p then 1 else 0 := by
  cases p <;> cases x <;>
    simp [marker, area, Pole.atBase_inl, Pole.band_inr, Int.floor_eq_iff]

private lemma H_eval (x) : Pole.H x = if area x = arch then 1 else 0 :=
  marker_eval arch x


private def used (p : Pole) := area '' {x | p x ≠ 0}

private lemma finite_used (p) : (used p).Finite := by
  obtain ⟨B,_,hB⟩ := p.exists_timeBound
  apply ((p.finite_baseSupport.image Sum.inl).union
    ((Set.finite_Icc ⌊-B⌋ ⌊B⌋).image Sum.inr)).subset
  rintro _ ⟨(x|z),h,rfl⟩
  · exact .inl ⟨_,Pole.mem_baseSupport h,rfl⟩
  · obtain ⟨l,u⟩ := abs_lt.mp (hB z h)
    exact .inr ⟨_,⟨Int.floor_mono l.le,Int.floor_mono u.le⟩,rfl⟩

private lemma weight_nonneg (p) : 0 ≤ r.weight p :=
  if h : p = arch then by rw [h,r.zero] else (r.pos h).le

private lemma area_onto : Function.Surjective area := by
  intro p
  by_contra! h
  have : marker p = 0 := by ext; rw [marker_eval,_root_.ite_eq_right (h _),Pole.zero_apply]
  simpa [this] using mass p

private lemma bounds (p : Pole) :
    ∃ v : ℝ, ∃ u ≥ 0, ∀ s t : ℝ,
      (∀ x, p x ≤ t * Pole.H x - s * r.J x) ↔ v ≤ t ∧ s ≤ -u := by
  let high := p '' {x | area x = arch}
  let low := (fun x => p x / r.J x) '' {x | area x ≠ arch}
  have nh : high.Nonempty := Set.Nonempty.image _ (area_onto arch)
  have bh : BddAbove high := p.finite_range.bddAbove.mono (Set.image_subset_range _ _)
  have nl : 0 ∈ low := by
    obtain ⟨q,hq⟩ := ((finite_used p).insert arch).exists_notMem
    obtain ⟨x,rfl⟩ := area_onto q
    have : p x = 0 := by_contra fun e => hq (.inr ⟨_,e,rfl⟩)
    exact ⟨x,fun e => hq (.inl e),by simp [this]⟩
  have bl : BddAbove low := by
    apply ((p.finite_range.image2 (fun y q => y / r.weight q) (finite_used p)).insert 0).bddAbove.mono
    rintro _ ⟨x,_,rfl⟩
    rcases eq_or_ne (p x) 0 with h|h
    · simp [h]
    · exact .inr ⟨_,Set.mem_range_self _,_,⟨_,h,rfl⟩,rfl⟩
  refine ⟨sSup high, sSup low, le_csSup bl nl, fun s t => ?_⟩
  rw [le_neg, csSup_le_iff bh nh, csSup_le_iff bl ⟨_,nl⟩]
  refine ⟨fun h => ⟨?_,?_⟩, ?_⟩
  · rintro _ ⟨x,hx : area _ = arch,rfl⟩
    simpa [H_eval,hx,J,r.zero] using h x
  · rintro _ ⟨x,hx : area _ ≠ arch,rfl⟩
    apply (div_le_iff₀ (r.pos hx)).mpr
    simpa [H_eval,hx,J] using h x
  · rintro ⟨h,l⟩ x
    rw [H_eval]
    split <;> rename_i hx
    · simpa [hx,J,r.zero] using h _ ⟨x,hx,rfl⟩
    · simpa using (div_le_iff₀ (show 0 < r.J x from r.pos hx)).mp (l _ ⟨x,hx,rfl⟩)

lemma integral_J : ∫ x, r.J x ∂Label.μ = 1 := by
  let f (i) := r.weight i • marker i
  have nn (i x) : 0 ≤ f i x :=
    mul_nonneg (r.weight_nonneg _) (by rw [marker_eval]; split <;> simp)
  have mass' (i) : ∫ x, f i x ∂Label.μ = r.weight i := by
    change (f i).width = _
    simp [f,mass]
  have eq (x) : ∑' i, f i x = r.J x := by simp [f,marker_eval,J]
  have h := hasSum_integral_of_summable_integral_norm (fun i => (f i).integrable)
    (by simpa only [Real.norm_of_nonneg, nn, mass'] using r.total.summable)
  simp_rw [eq, mass'] at h
  exact h.unique r.total

lemma integrable_J : Integrable r.J Label.μ := by
  by_contra h; exact one_ne_zero (r.integral_J.symm.trans (integral_undef h))

private lemma part (S : Finset Patch) :
    ∃ j : Pole, ∀ x, j x = if area x ∈ S then r.J x else 0 :=
  ⟨∑ q ∈ S, r.weight q • marker q, fun x => by simp [marker_eval,J]⟩

lemma J_nonneg (x) : 0 ≤ r.J x := r.weight_nonneg _

end Ribbon

inductive SlotKind where
  | arithmetic
  | pencil

structure Extent (z : Ribbon) (kind : SlotKind) where
  toFun : Label → ℝ
  extended : ∃ (p : Pole) (a : ℝ), ∀ x, toFun x = p x + a * z.J x
  thin : kind = .pencil → ∃ l u : ℝ, ∀ x, toFun x = u * Pole.H x - l * z.J x

abbrev XPole (z) := Extent z .arithmetic
abbrev XSpan (z) := Extent z .pencil

namespace Extent

variable {z : Ribbon} {k : SlotKind} {p q : Extent z k}
instance : CoeFun (Extent z k) (fun _ => Label → ℝ) := ⟨toFun⟩

@[ext] lemma ext (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q; congr; exact funext h

lemma inj : Function.Injective (toFun (z := z) (kind := k)) := fun _ _ h => ext (congrFun h)

instance : Zero (Extent z k) := ⟨⟨0,⟨0,0, by simp⟩, fun _ => ⟨0,0, by simp⟩⟩⟩

def linear (p q : Extent z k) (s t : ℝ) (f : Label → ℝ)
    (hf : ∀ x, f x = s * p x + t * q x) :
    Extent z k where
  toFun := f
  extended := by
    obtain ⟨a,b,h⟩ := p.extended
    obtain ⟨a',b',h'⟩ := q.extended
    exact ⟨s • a + t • a', s*b+t*b', fun x => by simp [hf,h,h']; ring⟩
  thin hk := by
    obtain ⟨a,b,h⟩ := p.thin hk
    obtain ⟨a',b',h'⟩ := q.thin hk
    exact ⟨s*a+t*a', s*b+t*b', fun x => by rw [hf,h,h']; ring⟩

instance : Neg (Extent z k) :=
  ⟨fun p => linear p p (-1) 0 (-p.toFun) (by simp)⟩
instance : Add (Extent z k) :=
  ⟨fun p q => linear p q 1 1 (p.toFun + q.toFun) (by simp)⟩
instance : Sub (Extent z k) :=
  ⟨fun p q => linear p q 1 (-1) (p.toFun - q.toFun) (by simp [sub_eq_add_neg])⟩
instance : SMul ℝ (Extent z k) :=
  ⟨fun s p => linear p p s 0 (s • p.toFun) (by simp)⟩
instance : SMul ℕ (Extent z k) :=
  ⟨fun s p => linear p p s 0 (s • p.toFun) (by simp)⟩
instance : SMul ℤ (Extent z k) :=
  ⟨fun s p => linear p p s 0 (s • p.toFun) (by simp)⟩

instance : AddCommGroup (Extent z k) :=
  inj.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (Extent z k) :=
  Function.Injective.module ℝ ⟨⟨toFun,rfl⟩, fun _ _ => rfl⟩ inj (fun _ _ => rfl)

variable (p q)

@[simp] lemma zero_apply (x) : (0 : Extent z k) x = 0 := rfl
@[simp] lemma neg_apply (x) : (-p) x = -p x := rfl
@[simp] lemma add_apply (x) : (p+q) x = p x + q x := rfl
@[simp] lemma sub_apply (x) : (p-q) x = p x - q x := rfl
@[simp] lemma smul_apply (a : ℝ) (x) : (a • p) x = a * p x := rfl

private lemma thin_min (z : Ribbon) (l u s t) (x) :
    min (u * Pole.H x - l * z.J x) (t * Pole.H x - s * z.J x) =
      min u t * Pole.H x - max l s * z.J x := by
  rw [H_eval]; split
  · simp [Ribbon.J,‹_ = arch›,z.zero]
  · simp [max_mul_of_nonneg _ _ (z.J_nonneg _), min_neg_neg]

instance : Min (Extent z k) := ⟨fun p q => {
  toFun := p.toFun ⊓ q.toFun
  extended := by
    obtain ⟨a,b,h⟩ := p.extended
    obtain ⟨a',b',h'⟩ := q.extended
    obtain ⟨j,e⟩ := z.part ((finite_used a).union (finite_used a')).toFinset
    refine ⟨((a + b • j) ⊓ (a' + b' • j)) - min b b' • j, min b b', fun x => ?_⟩
    simp only [Pi.inf_apply,h,h', Pole.inf_apply, Pole.sub_apply, Pole.add_apply, Pole.smul_apply,
      e, Set.Finite.mem_toFinset]
    split
    · rw [sub_add_cancel]
    · rename_i hx
      have : a x = 0 := not_ne_iff.mp fun ha => hx (.inl ⟨_,ha,rfl⟩)
      have : a' x = 0 := not_ne_iff.mp fun ha => hx (.inr ⟨_,ha,rfl⟩)
      simp [*, min_mul_of_nonneg _ _ (z.J_nonneg x)]
  thin hk := by
    obtain ⟨a,b,h⟩ := p.thin hk
    obtain ⟨a',b',h'⟩ := q.thin hk
    exact ⟨_, _, fun x => by rw [Pi.inf_apply,h,h']; exact thin_min ..⟩
}⟩

@[simp] lemma inf_apply (x) : (p ⊓ q) x = min (p x) (q x) := rfl

instance : Max (Extent z k) :=
  ⟨fun p q => linear (-p ⊓ -q) p (-1) 0 (p.toFun ⊔ q.toFun) (by simp [min_neg_neg])⟩

@[simp] lemma sup_apply (x) : (p ⊔ q) x = max (p x) (q x) := rfl

instance : LE (Extent z k) := ⟨fun p q => p.toFun ≤ q.toFun⟩
instance : LT (Extent z k) := ⟨fun p q => p.toFun < q.toFun⟩
instance : DistribLattice (Extent z k) :=
  inj.distribLattice _ Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Extent z k) where
  add_le_add_left _ _ h s x := add_le_add_left (h x) (s x)

lemma le_iff : p ≤ q ↔ ∀ x, p x ≤ q x := Iff.rfl

lemma integrable : Integrable p Label.μ := by
  obtain ⟨a,b,h⟩ := p.extended
  rw [funext h]
  exact a.integrable.add (z.integrable_J.const_mul _)

/-- Mass of an extended pole or signed width. -/
def width : ℝ := ∫ x, p x ∂Label.μ

def widthLinear : Extent z k →ₗ[ℝ] ℝ where
  toFun := width
  map_add' p q := integral_add p.integrable q.integrable
  map_smul' a p := integral_smul a p

@[simp] lemma width_zero : (0 : Extent z k).width = 0 := widthLinear.map_zero
@[simp] lemma width_add : (p+q).width = p.width + q.width := widthLinear.map_add p q
@[simp] lemma width_sub : (p-q).width = p.width - q.width := widthLinear.map_sub p q
@[simp] lemma width_neg : (-p).width = -p.width := widthLinear.map_neg p
@[simp] lemma width_smul (a : ℝ) : (a • p).width = a * p.width :=
  widthLinear.map_smul _ _
@[simp] lemma width_nsmul (n : ℕ) : (n • p).width = n * p.width :=
  (map_nsmul widthLinear n p).trans (nsmul_eq_mul ..)

@[gcongr] lemma width_mono {p q : Extent z k} (h : p ≤ q) : p.width ≤ q.width :=
  integral_mono p.integrable q.integrable h

/-- Interval as an extent (signed width allowed). -/
def bar (l u : ℝ) : Extent z k where
  toFun x := u * Pole.H x - l * z.J x
  extended := ⟨u • Pole.H, -l, by simp [sub_eq_add_neg]⟩
  thin _ := ⟨_,_,fun _ => rfl⟩

@[simp] lemma width_bar (l u) : (bar l u : Extent z k).width = u-l := by
  rw [width, bar]
  simp only
  rw [integral_sub (Pole.H.integrable.const_mul u) (z.integrable_J.const_mul l),
    integral_const_mul, integral_const_mul, z.integral_J, ← Pole.width]
  simp

variable (l u s t : ℝ)
local notation "E" => Extent z k

lemma bar_apply (x) : (bar l u : E) x = u * Pole.H x - l * z.J x := rfl

@[simp] lemma bar_zero : (bar 0 0 : E) = 0 := by ext; simp [bar_apply]

lemma bar_add_bar : bar l u + bar s t = (bar (l+s) (u+t) : E) := by
  ext; simp only [bar_apply,add_apply]; ring

lemma bar_sub_bar : bar l u - bar s t = (bar (l-s) (u-t) : E) := by
  ext; simp only [bar_apply,sub_apply]; ring

lemma bar_inf_bar : bar l u ⊓ bar s t = (bar (max l s) (min u t) : E) :=
  ext (thin_min z l u s t)

@[simp] lemma bar_le_bar : (bar l u : E) ≤ bar s t ↔ s ≤ l ∧ u ≤ t := by
  constructor
  · intro h
    constructor
    · obtain ⟨x,e⟩ := area_onto (.inr 0)
      have ne : area x ≠ arch := by rw [e]; exact nofun
      simpa [bar_apply,H_eval,ne,mul_le_mul_iff_left₀ (show 0 < z.J x from z.pos ne)] using h x
    · obtain ⟨x,e⟩ := area_onto arch
      simpa [bar_apply,H_eval,e,Ribbon.J,z.zero] using h x
  · rintro ⟨h,h'⟩
    rw [← inf_eq_left,bar_inf_bar,max_eq_left h,min_eq_left h']

@[simp] lemma bar_eq_bar : (bar l u : E) = bar s t ↔ l = s ∧ u = t := by
  rw [le_antisymm_iff, bar_le_bar, bar_le_bar, and_and_and_comm, ← le_antisymm_iff,
      ← le_antisymm_iff, eq_comm (a := s)]

private lemma bounds : ∃ l u : ℝ, ∀ s t, p ≤ bar s t ↔ s ≤ l ∧ u ≤ t := by
  obtain ⟨a,b,h⟩ := p.extended
  obtain ⟨v,w,_,e⟩ := z.bounds a
  refine ⟨-w-b,v,fun s t => ?_⟩
  rw [le_iff, le_sub_iff_add_le, and_comm, ← e]
  simp [bar_apply,h,add_mul, ← sub_sub, le_sub_iff_add_le]

@[no_expose] noncomputable def lo : ℝ := p.bounds.choose
@[no_expose] noncomputable def hi : ℝ := p.bounds.choose_spec.choose

lemma le_bar : p ≤ bar l u ↔ l ≤ p.lo ∧ p.hi ≤ u :=
  p.bounds.choose_spec.choose_spec l u

lemma le_bar_self : p ≤ bar p.lo p.hi := (p.le_bar ..).mpr ⟨le_rfl,le_rfl⟩

lemma width_le : p.width ≤ p.hi - p.lo :=
  (width_mono p.le_bar_self).trans_eq (width_bar ..)

@[simp] lemma lo_bar : (bar l u : E).lo = l :=
  le_antisymm
    ((bar_le_bar ..).mp (bar l u).le_bar_self).1
    (((bar l u).le_bar ..).mp le_rfl).1

@[simp] lemma hi_bar : (bar l u : E).hi = u :=
  le_antisymm
    (((bar l u).le_bar ..).mp le_rfl).2
    ((bar_le_bar ..).mp (bar l u).le_bar_self).2

/-- In a pencil slot, this is just a way of storing two real numbers. -/
@[simp] lemma bar_lo_hi (w : XSpan z) : bar w.lo w.hi = w := by
  obtain ⟨s,t,h⟩ := w.thin rfl
  rw [show w = bar s t from ext h]; simp

/-- Ordinary pole as extended pole. -/
def ordinary (a : Pole) : XPole z where
  toFun := a
  extended := ⟨a,0, by simp⟩
  thin := nofun

@[simp] lemma ordinary_apply (a x) : (ordinary a : XPole z) x = a x := rfl
@[simp] lemma width_ordinary (a) : (ordinary a : XPole z).width = a.width := rfl
@[simp] lemma ordinary_zero : ordinary 0 = (0 : XPole z) := rfl
lemma ordinary_add (a b) : ordinary (a+b) = ordinary a + (ordinary b : XPole z) := rfl
lemma ordinary_inf (a b) : ordinary (a⊓b) = ordinary a ⊓ (ordinary b : XPole z) := rfl

lemma ordinary_H : ordinary (s • Pole.H) = (bar 0 s : XPole z) := by
  ext; simp [bar_apply]

/-! ### Truncation -/

private lemma piece (S : Finset Patch) :
    ∃ a : Pole, ∀ x, a x = if area x ∈ S then p x else 0 := by
  obtain ⟨a,b,h⟩ := p.extended
  obtain ⟨j,e⟩ := z.part S
  exact ⟨a * (∑ q ∈ S, marker q) + b • j, fun x => by simp [marker_eval,h,e]; split <;> simp⟩

private lemma exhaustion :
    ∃ sets, Monotone sets ∧ Tendsto sets atTop atTop ∧ ∀ n : ℕ, arch ∈ (sets n : Finset Patch) := by
  obtain ⟨s,h,t⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Patch)
  exact ⟨fun n => insert arch (s n), fun _ _ e => Finset.insert_subset_insert _ (h e),
    tendsto_atTop_mono (fun _ => Finset.subset_insert ..) t, fun _ => Finset.mem_insert_self ..⟩

@[no_expose] noncomputable def patches := exhaustion.choose

lemma patches_mono : Monotone patches := exhaustion.choose_spec.1
lemma patches_tendsto : Tendsto patches atTop atTop := exhaustion.choose_spec.2.1
lemma patches_arch : ∀ n, arch ∈ patches n := exhaustion.choose_spec.2.2

@[no_expose] noncomputable def truncate (n : ℕ) : Pole := (p.piece (patches n)).choose

variable (n : ℕ)

lemma truncate_apply (x) : p.truncate n x = if area x ∈ patches n then p x else 0 :=
  (p.piece _).choose_spec x

lemma truncate_zero : (0:E).truncate n = 0 := by ext; simp [truncate_apply]

lemma truncate_add : (p+q).truncate n = p.truncate n + q.truncate n := by
  ext; simp [truncate_apply,ite_add_ite]

lemma truncate_inf : (p⊓q).truncate n = p.truncate n ⊓ q.truncate n := by
  ext; simp [truncate_apply]; split <;> simp

lemma truncate_mono : Monotone (fun p : E => p.truncate n) := by
  intro _ _ h; simpa [truncate_inf,inf_eq_left] using
    congrArg (fun p : E => p.truncate n) (inf_eq_left.mpr h)

lemma truncate_fix (a) : ∀ᶠ n in atTop, (ordinary a : XPole z).truncate n = a := by
  filter_upwards [patches_tendsto.eventually (eventually_ge_atTop (finite_used a).toFinset)]
    with i hi
  ext x
  rw [truncate_apply]; split
  · rfl
  · by_contra! e
    exact ‹area x ∉ patches i› (hi ((Set.Finite.mem_toFinset _).mpr ⟨_, Ne.symm e,rfl⟩))

lemma truncate_exact (x) : ∀ᶠ n in atTop, p.truncate n x = p x := by
  filter_upwards [patches_tendsto.eventually (eventually_ge_atTop {area x})] with m hm
  rw [truncate_apply, _root_.ite_eq_left (hm (Finset.mem_singleton_self _))]

lemma tendsto_width_truncate :
    Tendsto (fun n => (p.truncate n).width) atTop (𝓝 p.width) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (p.truncate n).integrable.aestronglyMeasurable) p.integrable.norm
    (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
  · rw [truncate_apply]; split <;> simp
  · exact tendsto_const_nhds.congr' (EventuallyEq.symm (p.truncate_exact x))

@[simp] lemma abs_apply (x) : |p| x = |p x| := rfl

lemma tendsto_error_truncate (r : XPole z) :
    Tendsto (fun n => |r - ordinary (r.truncate n)|.width) atTop (𝓝 0) := by
  have e (i) : |r - ordinary (r.truncate i)| = |r| - ordinary (|r|.truncate i) := by
    ext; simp [truncate_apply]; split <;> simp
  simp_rw [e,width_sub,width_ordinary]
  rw [← sub_self |r|.width]
  exact tendsto_const_nhds.sub (tendsto_width_truncate |r|)

lemma le_iff_ae : p ≤ q ↔ ∀ᵐ x ∂Label.μ, p x ≤ q x := by
  refine ⟨fun h => .of_forall h, fun h x => ?_⟩
  obtain ⟨i,hp,hq⟩ := ((p.truncate_exact x).and (q.truncate_exact x)).exists
  suffices e : (p⊓q).truncate i = p.truncate i by
    rw [← hp,← hq,← min_eq_left_iff,← Pole.inf_apply,← truncate_inf,e]
  refine Pole.eq_of_le_of_width_ge (truncate_mono i inf_le_left) (ge_of_eq ?_)
  refine integral_congr_ae (h.mono fun y hy => ?_)
  simp only [truncate_apply, inf_apply, min_eq_left hy]

/-! ### Interval majorants -/

/-- Interval in one slot of a box as an extent. -/
def interval (i : NonemptyInterval ℝ) : E := bar i.fst i.snd

variable (i j : NonemptyInterval ℝ)

@[simp] lemma lo_interval : (interval i : E).lo = i.fst := lo_bar ..
@[simp] lemma hi_interval : (interval i : E).hi = i.snd := hi_bar ..
@[simp] lemma width_interval : (interval i : E).width = i.length := width_bar ..
@[simp] lemma interval_zero : (interval 0 : E) = 0 := bar_zero
lemma interval_add : (interval (i+j) : E) = interval i + interval j := (bar_add_bar ..).symm
@[simp] lemma interval_le_interval : (interval i : E) ≤ interval j ↔ i ≤ j := bar_le_bar ..

lemma interval_seg (h : l ≤ u) : (interval (seg l u) : E) = bar l u := by
  simp [interval,h]

def cap : NonemptyInterval ℝ := seg p.lo p.hi

lemma le_interval_cap : p ≤ interval p.cap :=
  (p.le_bar ..).mpr ⟨le_rfl,le_max_left ..⟩

lemma cap_le_iff {p : E} (h : 0 ≤ p.width) : p.cap ≤ i ↔ p ≤ interval i := by
  have : p.lo ≤ p.hi := sub_nonneg.mp (h.trans p.width_le)
  simp [cap,NonemptyInterval.le_def,this,interval,le_bar]

@[simp] lemma cap_interval : (interval i : E).cap = i := by simp [cap]

/-- The centered displacement for this extent. -/
def center := p - bar 0 p.width

@[simp] lemma width_center : p.center.width = 0 := by simp [center]

lemma center_of {p : E} (h : p.width = 0) : p.center = p := by simp [center,h]
@[simp] lemma center_center : p.center.center = p.center := center_of (width_center _)
@[simp] lemma center_zero : (0:E).center = 0 := center_of width_zero

lemma center_add : (p+q).center = p.center + q.center := by
  simp [center,sub_add_sub_comm,bar_add_bar]

lemma center_bar : (bar l u : E).center = bar l l := by
  simp [center,bar_sub_bar]
lemma center_interval : (interval i : E).center = bar i.fst i.fst := center_bar ..

/-- Price of translation by the center. -/
def price := p.center.cap

lemma price_le : p.price ≤ i ↔ p.center ≤ interval i :=
  cap_le_iff _ (by simp)

lemma center_le : p.center ≤ interval p.price := (p.price_le _).mp le_rfl

@[simp] lemma price_bar : (bar l u : E).price = NonemptyInterval.pure l := by
  rw [price,center_bar]; exact cap_interval (NonemptyInterval.pure _)
@[simp] lemma price_interval : (interval i : E).price = NonemptyInterval.pure i.fst :=
  price_bar ..
@[simp] lemma price_zero : (0:E).price = 0 := by rw [← bar_zero,price_bar]; rfl

lemma price_le_std {p : E} {x : ℝ} (h : p ≤ bar 0 x) : p.price ≤ seg 0 (x-p.width) := by
  have : p.width ≤ x := by simpa using width_mono h
  rwa [price_le, interval_seg _ _ (sub_nonneg.mpr this), center, sub_le_iff_le_add,
    bar_add_bar, sub_add_cancel, zero_add]

lemma center_pencil (w : XSpan z) : w.center = bar w.lo w.lo := by
  rw [← center_bar _ w.hi,bar_lo_hi]

lemma price_pencil (w : XSpan z) : w.price = NonemptyInterval.pure w.lo := by
  conv_lhs => rw [← bar_lo_hi w]
  exact price_bar ..

lemma lo_add_pencil (w v : XSpan z) : (w+v).lo = w.lo + v.lo := by
  conv_lhs => rw [← bar_lo_hi w,← bar_lo_hi v,bar_add_bar,lo_bar]

end Extent
end BSD.P2.Ops

end OAI.NumberTheory.BirchSwinnertonDyer
