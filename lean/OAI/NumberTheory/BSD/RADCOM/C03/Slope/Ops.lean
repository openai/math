module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

/-!
# Operations on degrees

Basic algebra and inheritance of supermodularity, upper semicontinuity,
etc. `Same` for equality respecting regular loci.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {L M V W : Type*}

section Basic

/-- Equality (including on junk). Prefer `Same` if not matching junk. -/
@[ext] lemma ext {d e : Deg L V} (hr : ∀ x, d.Reg x ↔ e.Reg x)
    (hd : ∀ x, d.deg x = e.deg x) : d = e :=
  congrArg₂ Deg.mk (funext (fun x => propext (hr x))) (funext hd)

variable (d e : Deg L V)

@[simp] lemma reg_ofFun (f : L → V) (x) : (ofFun f).Reg x := trivial
@[simp] lemma deg_ofFun (f : L → V) : (ofFun f).deg = f := rfl
@[simp] lemma reg_zero [Zero V] (x) : (0 : Deg L V).Reg x := trivial
@[simp] lemma deg_zero [Zero V] (x) : (0 : Deg L V).deg x = 0 := rfl
@[simp] lemma reg_add [Add V] (x) : (d + e).Reg x ↔ d.Reg x ∧ e.Reg x := Iff.rfl
@[simp] lemma deg_add [Add V] (x) : (d + e).deg x = d.deg x + e.deg x := rfl
@[simp] lemma reg_comap (f : M → L) (x) : (d.comap f).Reg x ↔ d.Reg (f x) := Iff.rfl
@[simp] lemma deg_comap (f : M → L) (x) : (d.comap f).deg x = d.deg (f x) := rfl
@[simp] lemma reg_map (f : V → W) : (d.map f).Reg = d.Reg := rfl
@[simp] lemma deg_map (f : V → W) (x) : (d.map f).deg x = f (d.deg x) := rfl
@[simp] lemma reg_plus [Add V] (f : L → V) : (d.plus f).Reg = d.Reg := rfl
@[simp] lemma deg_plus [Add V] (f : L → V) (x) :
    (d.plus f).deg x = d.deg x + f x := rfl
@[simp] lemma reg_restrict (p) (x) : (d.restrict p).Reg x ↔ d.Reg x ∧ p x := Iff.rfl
@[simp] lemma deg_restrict (p) : (d.restrict p).deg = d.deg := rfl
@[simp] lemma reg_interval [Preorder L] [Sub V] (x y : L) (z : Icc x y) :
    (d.interval x y).Reg z ↔ d.Reg z := Iff.rfl
@[simp] lemma deg_interval [Preorder L] [Sub V] (x y : L) (z : Icc x y) :
    (d.interval x y).deg z = d.deg z - d.deg x := rfl

lemma plus_eq_add [Add V] (f : L → V) : d.plus f = d + ofFun f := by ext <;> simp

instance [AddCommMonoid V] : AddCommMonoid (Deg L V) where
  add_zero _ := by ext <;> simp
  zero_add _ := by ext <;> simp
  add_assoc _ _ _ := by ext <;> simp [and_assoc, add_assoc]
  add_comm _ _ := by ext <;> simp [and_comm, add_comm]
  nsmul := nsmulRec

@[simp] lemma reg_sum [AddCommMonoid V] {ι : Type*} (s : Finset ι) (D : ι → Deg L V) (x) :
    (∑ i ∈ s, D i).Reg x ↔ ∀ i ∈ s, (D i).Reg x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih => simp [hn, ih]

@[simp] lemma deg_sum [AddCommMonoid V] {ι : Type*} (s : Finset ι) (D : ι → Deg L V) (x) :
    (∑ i ∈ s, D i).deg x = ∑ i ∈ s, (D i).deg x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih => simp [hn, ih]

/-- Multiply values on the same regular locus, even by zero. -/
instance [SMul ℝ V] : SMul ℝ (Deg L V) := ⟨fun a D => D.map (a • ·)⟩

@[simp] lemma reg_smul [SMul ℝ V] (a : ℝ) : (a • d).Reg = d.Reg := rfl
@[simp] lemma deg_smul [SMul ℝ V] (a : ℝ) (x) : (a • d).deg x = a • d.deg x := rfl

instance [AddCommMonoid V] [Module ℝ V] : DistribMulAction ℝ (Deg L V) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]

end Basic

namespace Same

variable {d e f g : Deg L V}

@[refl] lemma refl (d : Deg L V) : d.Same d := ⟨fun _ => Iff.rfl, fun _ => rfl⟩

@[symm] lemma symm (h : d.Same e) : e.Same d :=
  ⟨fun _ => (h.iff _).symm, fun hx => (h.eq ((h.iff _).mpr hx)).symm⟩

@[trans] lemma trans (h : d.Same e) (k : e.Same f) : d.Same f :=
  ⟨fun _ => (h.iff _).trans (k.iff _), fun hx => (h.eq hx).trans (k.eq ((h.iff _).mp hx))⟩

lemma of_eq (h : d = e) : d.Same e := by subst e; exact .refl d

lemma add [Add V] (h : d.Same e) (k : f.Same g) : (d + f).Same (e + g) :=
  ⟨fun _ => and_congr (h.iff _) (k.iff _), fun hx => congrArg₂ (· + ·) (h.eq hx.1) (k.eq hx.2)⟩

lemma restrict (h : d.Same e) (p) : (d.restrict p).Same (e.restrict p) :=
  ⟨fun _ => and_congr_left' (h.iff _), fun hx => h.eq hx.1⟩

lemma comap (h : d.Same e) (f : M → L) : (d.comap f).Same (e.comap f) :=
  ⟨fun _ => h.iff _, fun hx => h.eq hx⟩

lemma map (h : d.Same e) (f : V → W) : (d.map f).Same (e.map f) :=
  ⟨h.iff, fun hx => congrArg f (h.eq hx)⟩

lemma smul [SMul ℝ V] (h : d.Same e) (a : ℝ) : (a • d).Same (a • e) := h.map _

lemma plus [Add V] (h : d.Same e) (f : L → V) : (d.plus f).Same (e.plus f) := by
  rw [plus_eq_add, plus_eq_add]
  exact h.add (.refl _)

lemma interval [Preorder L] [Sub V] (h : d.Same e) {x} (hx : d.Reg x) (y) :
    (d.interval x y).Same (e.interval x y) :=
  ⟨fun _ => h.iff _, fun hz => congrArg₂ (· - ·) (h.eq hz) (h.eq hx)⟩

lemma edeg (h : d.Same e) : d.edeg = e.edeg := by
  funext x
  unfold Deg.edeg
  by_cases hx : d.Reg x
  · rw [ite_eq_left hx, ite_eq_left ((h.iff _).mp hx), h.eq hx]
  · rw [ite_eq_right hx, ite_eq_right ((h.iff _).not.mp hx)]

lemma law [Max L] [Min L] [Bot L] [Add V] [Zero V] [LE V]
    (h : d.Same e) (hd : d.Law) : e.Law where
  sup := by simpa only [← h.iff] using @hd.sup
  inf := by simpa only [← h.iff] using @hd.inf
  bot := (h.iff _).mp hd.bot
  deg_bot := by rw [← h.eq hd.bot, hd.deg_bot]
  supermod {x y} := by
    rw [← h.iff, ← h.iff]
    intro hx hy
    rw [← h.eq hx, ← h.eq hy, ← h.eq (hd.sup hx hy), ← h.eq (hd.inf hx hy)]
    exact hd.supermod hx hy

end Same

namespace Law

variable [Max L] [Min L] [Bot L] {d e : Deg L V}

section
variable [Add V] [Zero V] [LE V]

lemma comap [Max M] [Min M] [Bot M] (h : d.Law) (f : M → L)
    (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : (d.comap f).Law where
  bot := by rw [reg_comap, bot]; exact h.bot
  deg_bot := by rw [deg_comap, bot]; exact h.deg_bot
  sup hx hy := by rw [reg_comap, sup]; exact h.sup hx hy
  inf hx hy := by rw [reg_comap, inf]; exact h.inf hx hy
  supermod hx hy := by simpa only [deg_comap, inf, sup] using h.supermod hx hy

lemma restrict (h : d.Law) (p : L → Prop)
    (bot : p ⊥)
    (sup : ∀ x y, p x → p y → p (x ⊔ y))
    (inf : ∀ x y, p x → p y → p (x ⊓ y)) :
    (d.restrict p).Law where
  bot := ⟨h.bot, bot⟩
  deg_bot := h.deg_bot
  sup hx hy := ⟨h.sup hx.1 hy.1, sup _ _ hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, inf _ _ hx.2 hy.2⟩
  supermod hx hy := h.supermod hx.1 hy.1

end

section
variable [AddCommMonoid V] [Preorder V]

lemma map [AddCommMonoid W] [Preorder W] (h : d.Law) (f : V → W)
    (zero : f 0 = 0) (add : ∀ x y, f (x+y) = f x + f y)
    (mono : Monotone f) : (d.map f).Law where
  bot := h.bot
  deg_bot := by rw [deg_map, h.deg_bot, zero]
  sup := h.sup
  inf := h.inf
  supermod hx hy := by simpa only [deg_map, ← add] using mono (h.supermod hx hy)

lemma smul [Module ℝ V] [PosSMulMono ℝ V] (h : d.Law) {a : ℝ} (ha : 0 ≤ a) :
    (a • d).Law :=
  h.map _ (smul_zero _) (smul_add _) (fun _ _ le => smul_le_smul_of_nonneg_left le ha)

lemma zero : (0 : Deg L V).Law where
  bot := trivial
  deg_bot := rfl
  sup _ _ := trivial
  inf _ _ := trivial
  supermod _ _ := le_rfl

variable [IsOrderedAddMonoid V]

lemma add (h : d.Law) (k : e.Law) : (d + e).Law where
  bot := ⟨h.bot, k.bot⟩
  deg_bot := by simp [h.deg_bot, k.deg_bot]
  sup hx hy := ⟨h.sup hx.1 hy.1, k.sup hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, k.inf hx.2 hy.2⟩
  supermod hx hy := by
    simp only [deg_add]
    rw [add_add_add_comm]
    exact (add_le_add (h.supermod hx.1 hy.1) (k.supermod hx.2 hy.2)).trans_eq
      (add_add_add_comm ..)

lemma sum {ι : Type*} {s : Finset ι} {D : ι → Deg L V} (h : ∀ i ∈ s, (D i).Law) :
    (∑ i ∈ s, D i).Law :=
  Finset.sum_induction D (·.Law) (fun _ _ => add) zero h

lemma plus (h : d.Law) (f : L → V)
    (bot : f ⊥ = 0)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)) : (d.plus f).Law := by
  rw [plus_eq_add]
  exact h.add ⟨fun _ _ => trivial, fun _ _ => trivial, trivial, bot, fun _ _ => supermod _ _⟩

end
end Law

lemma Law.interval [Lattice L] [OrderBot L] [AddCommGroup V] [Preorder V]
    [IsOrderedAddMonoid V] {d : Deg L V}
    (h : d.Law) {x y : L} [Fact (x ≤ y)] (hx : d.Reg x) :
    (d.interval x y).Law where
  bot := hx
  deg_bot := sub_self _
  sup ha hb := h.sup ha hb
  inf ha hb := h.inf ha hb
  supermod ha hb := by
    simp only [deg_interval]
    rw [sub_add_sub_comm, sub_add_sub_comm]
    exact sub_le_sub_right (h.supermod ha hb) _

variable {d e : Deg L ℝ}

section Usc
variable [TopologicalSpace L]

def Usc (d : Deg L ℝ) : Prop :=
  IsClosed {p : L × ℝ | d.Reg p.1 ∧ p.2 ≤ d.deg p.1}

lemma Good.usc [Lattice L] [OrderBot L] (h : d.Good) : d.Usc := h.closed

lemma Usc.eventually {x : L} {t : ℝ} (h : d.Usc) (hx : d.Reg x → d.deg x < t) :
    ∀ᶠ y in 𝓝 x, d.Reg y → d.deg y < t := by
  have hc : IsClosed {y | d.Reg y ∧ t ≤ d.deg y} :=
    h.preimage (continuous_id.prodMk continuous_const)
  have : x ∈ {y | d.Reg y ∧ t ≤ d.deg y}ᶜ := fun k => (hx k.1).not_ge k.2
  filter_upwards [hc.isOpen_compl.mem_nhds this] with y hy ry
  exact lt_of_not_ge fun le => hy ⟨ry, le⟩

lemma usc_of_eventually
    (h : ∀ x t, (d.Reg x → d.deg x < t) → ∀ᶠ y in 𝓝 x, d.Reg y → d.deg y < t) :
    d.Usc := by
  rw [Usc, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hx
  obtain ⟨s, hxs, hst⟩ : ∃ s : ℝ, (d.Reg x → d.deg x < s) ∧ s < t := by
    by_cases r : d.Reg x
    · obtain ⟨s, hs, hs'⟩ := exists_between (show d.deg x < t from lt_of_not_ge fun l => hx ⟨r,l⟩)
      exact ⟨s, fun _ => hs, hs'⟩
    · exact ⟨t-1, fun k => (r k).elim, by linarith⟩
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually (h x s hxs),
    (continuous_snd.tendsto (x,t)).eventually (lt_mem_nhds hst)] with p hp hp'
  exact fun k => ((hp k.1).trans hp').not_ge k.2

lemma Usc.add (h : d.Usc) (k : e.Usc) : (d+e).Usc := by
  apply usc_of_eventually
  intro x t ht
  obtain ⟨s, hd, he⟩ : ∃ s : ℝ,
      (d.Reg x → d.deg x < s) ∧ (e.Reg x → e.deg x < t - s) := by
    by_cases a : d.Reg x
    · by_cases b : e.Reg x
      · obtain ⟨s, hs, hs'⟩ := exists_between (lt_sub_iff_add_lt.mpr
          (show d.deg x + e.deg x < t from ht ⟨a,b⟩))
        exact ⟨s, fun _ => hs, fun _ => by linarith⟩
      · exact ⟨d.deg x + 1, fun _ => by linarith, fun be => (b be).elim⟩
    · exact ⟨t - e.deg x - 1, fun ad => (a ad).elim, fun _ => by linarith⟩
  filter_upwards [h.eventually hd, k.eventually he] with y hy hy' ry
  rw [deg_add]
  linarith [hy ry.1, hy' ry.2]

lemma usc_ofFun {f : L → ℝ} (hf : Continuous f) : (ofFun f).Usc := by
  simp only [Usc, reg_ofFun, true_and, deg_ofFun]
  exact isClosed_le continuous_snd (hf.comp continuous_fst)

lemma Usc.zero : (0 : Deg L ℝ).Usc := usc_ofFun continuous_const

lemma Usc.sum {ι : Type*} {s : Finset ι} {D : ι → Deg L ℝ}
    (h : ∀ i ∈ s, (D i).Usc) : (∑ i ∈ s, D i).Usc :=
  Finset.sum_induction D (·.Usc) (fun _ _ => Usc.add) Usc.zero h

lemma Usc.comap [TopologicalSpace M] (h : d.Usc) {f : M → L} (hf : Continuous f) :
    (d.comap f).Usc :=
  h.preimage ((hf.comp continuous_fst).prodMk continuous_snd)

lemma Usc.plus (h : d.Usc) {f : L → ℝ} (hf : Continuous f) : (d.plus f).Usc := by
  rw [plus_eq_add]
  exact h.add (usc_ofFun hf)

lemma Usc.smul (h : d.Usc) {a : ℝ} (ha : 0 < a) : (a • d).Usc := by
  have cf : Continuous (fun p : L × ℝ => (p.1, p.2/a)) := by fun_prop
  unfold Usc
  convert h.preimage cf using 1
  ext p
  change ((a • d).Reg p.1 ∧ p.2 ≤ (a • d).deg p.1) ↔ d.Reg p.1 ∧ p.2 / a ≤ d.deg p.1
  rw [reg_smul, deg_smul, smul_eq_mul, div_le_iff₀' ha]

lemma Usc.restrict (h : d.Usc) {p : L → Prop} (hp : IsClosed {x | p x}) :
    (d.restrict p).Usc := by
  unfold Usc
  convert h.inter (hp.preimage continuous_fst) using 1
  ext z
  change ((d.Reg z.1 ∧ p z.1) ∧ z.2 ≤ d.deg z.1) ↔
      (d.Reg z.1 ∧ z.2 ≤ d.deg z.1) ∧ p z.1
  exact and_right_comm

lemma Usc.interval [Preorder L] (h : d.Usc) (x y : L) : (d.interval x y).Usc := by
  have cf : Continuous (fun p : Icc x y × ℝ => (p.1.val, p.2 + d.deg x)) := by fun_prop
  unfold Usc
  convert h.preimage cf using 1
  ext p
  exact and_congr Iff.rfl le_sub_iff_add_le

lemma Same.usc (he : d.Same e) (hd : d.Usc) : e.Usc := by
  unfold Usc at *
  convert hd using 1
  ext p
  change _ ∧ _ ↔ _ ∧ _
  rw [← he.iff]
  exact and_congr_right fun hx => by rw [he.eq hx]

end Usc

namespace Good
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma add (h : d.Good) (k : e.Good) : (d+e).Good where
  toLaw := h.toLaw.add k.toLaw
  closed := h.usc.add k.usc
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    obtain ⟨b,hb⟩ := k.bdd
    exact ⟨c+b, fun _ hx => add_le_add (hc hx.1) (hb hx.2)⟩
  host := by
    obtain ⟨u,hu⟩ := h.host
    exact ⟨u, fun _ hx => hu hx.1⟩

lemma zero [OrderTop L] : (0 : Deg L ℝ).Good where
  toLaw := Law.zero
  closed := Usc.zero
  bdd := ⟨0, fun _ _ => le_rfl⟩

lemma sum [OrderTop L] {ι : Type*} {s : Finset ι} {D : ι → Deg L ℝ}
    (h : ∀ i ∈ s, (D i).Good) : (∑ i ∈ s, D i).Good :=
  Finset.sum_induction D (·.Good) (fun _ _ => add) zero h

lemma smul (h : d.Good) {a : ℝ} (ha : 0 < a) : (a • d).Good where
  toLaw := h.toLaw.smul ha.le
  closed := h.usc.smul ha
  host := h.host
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨a*c, fun _ hx => mul_le_mul_of_nonneg_left (hc hx) ha.le⟩

lemma comap [Lattice M] [OrderBot M] [OrderTop M] [TopologicalSpace M]
    (h : d.Good) (f : M → L) (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (cont : Continuous f) :
    (d.comap f).Good where
  toLaw := h.toLaw.comap f bot sup inf
  closed := h.usc.comap cont
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c, fun _ hx => hc hx⟩

lemma restrict (h : d.Good) (p : L → Prop)
    (bot : p ⊥)
    (sup : ∀ x y, p x → p y → p (x ⊔ y))
    (inf : ∀ x y, p x → p y → p (x ⊓ y))
    (closed : IsClosed {x | p x}) :
    (d.restrict p).Good where
  toLaw := h.toLaw.restrict p bot sup inf
  closed := h.usc.restrict closed
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c, fun _ hx => hc hx.1⟩
  host := by
    obtain ⟨u,hu⟩ := h.host
    exact ⟨u, fun _ hx => hu hx.1⟩

lemma restrict_le [OrderClosedTopology L] (h : d.Good) (u : L) :
    (d.restrict (· ≤ u)).Good :=
  h.restrict _ bot_le (fun _ _ => sup_le) (fun _ _ ha _ => inf_le_left.trans ha) isClosed_Iic

lemma plus (h : d.Good) (f : L → ℝ) (bot : f ⊥ = 0)
    (supermod : ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y))
    (cont : Continuous f)
    (bdd : ∃ c, ∀ x, d.Reg x → f x ≤ c) :
    (d.plus f).Good where
  toLaw := h.toLaw.plus f bot supermod
  closed := h.usc.plus cont
  host := h.host
  bdd := by
    obtain ⟨a,ha⟩ := h.bdd
    obtain ⟨c,hc⟩ := bdd
    exact ⟨a+c, fun _ hx => add_le_add (ha hx) (hc _ hx)⟩

lemma interval (h : d.Good) {x y : L} [Fact (x ≤ y)] (hx : d.Reg x) :
    (d.interval x y).Good where
  toLaw := h.toLaw.interval hx
  closed := h.usc.interval x y
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c - d.deg x, fun _ hz => sub_le_sub_right (hc hz) _⟩

lemma full_interval (h : d.Good) {x y : L} [Fact (x ≤ y)] (hx : d.Reg x) (hy : d.Reg y) :
    (d.interval x y).Full where
  toGood := h.interval hx
  top := hy

end Good

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L] {u : L}

lemma Same.good (he : d.Same e) (hd : d.Good) : e.Good where
  toLaw := he.law hd.toLaw
  closed := he.usc hd.usc
  bdd := by
    obtain ⟨c,hc⟩ := hd.bdd
    exact ⟨c, fun _ hx => (he.symm.eq hx).trans_le (hc ((he.iff _).mpr hx))⟩
  host := by simpa only [← he.iff] using hd.host

lemma Same.full (he : d.Same e) (hd : d.FullOn u) : e.FullOn u where
  toGood := he.good hd.toGood
  top := (he.iff _).mp hd.top
  le hx := hd.le ((he.iff _).mpr hx)

lemma Good.full [OrderTop L] (h : d.Good) (ht : d.Reg ⊤) : d.Full where
  toGood := h
  top := ht

lemma FullOn.add (h : d.FullOn u) (k : e.FullOn u) : (d + e).FullOn u where
  toGood := h.toGood.add k.toGood
  top := ⟨h.top, k.top⟩
  le hx := h.le hx.1

lemma FullOn.smul (h : d.FullOn u) {a : ℝ} (ha : 0 < a) : (a • d).FullOn u where
  toGood := h.toGood.smul ha
  top := h.top
  le := h.le

end

variable [ValLat L] [OrderBot L] [LenZero L]

lemma Law.shift (h : d.Law) (c : ℝ) : (d.shift c).Law := by
  refine h.plus _ (by simp [LenZero.len_bot]) ?_
  intro x y
  rw [← mul_add, ← mul_add, len_val]

lemma Feasible.shift (h : d.Feasible) (c : ℝ) : (d.shift c).Feasible where
  nonempty := h.nonempty
  host := h.host
  bdd := by
    obtain ⟨b,hb⟩ := h.score_bdd (-c)
    exact ⟨b, fun _ hx => by simpa [score] using hb hx⟩

variable [TopologicalSpace L] [ContinuousLen L]

lemma Good.shift (h : d.Good) (c : ℝ) : (d.shift c).Good where
  toLaw := h.toLaw.shift c
  closed := h.usc.plus (by fun_prop)
  bdd := (h.feasible.shift c).bdd
  host := h.host

lemma FullOn.shift {u} (h : d.FullOn u) (c : ℝ) : (d.shift c).FullOn u where
  toGood := h.toGood.shift c
  top := h.top
  le := h.le

end OAI.NumberTheory.BSD.RADCOM.Deg
