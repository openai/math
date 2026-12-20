module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Compact
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Wire
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.FixedLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LinkCone
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.HeckeWeil.Information.Law

/-!
# Limit book

Take ultralimit of the bit, and use tensor powers of its link everywhere.
Actions pass. Each reading has a law determined **exactly** by the
output alphabet; thus can pass flag cuts at every level, as well as all
page laws.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.BookData.CompactProof

open OAI.NumberTheory.HeckeWeil AR Information Sheet Filter Coh.Ultra

/-- Underlying data. We'll have this everywhere and come from a book a.e. -/
structure Draft (W : Coh) [W.Core] where
  bit : W.C.Ob
  perm {n} : Equiv.Perm (Wire n) → W.C.Arr
  read {n} {α : Type} : (Wire n → α) → (W.η.ob (bit ^ n)).Flag

def draft {W : Coh} [W.Core] (b : W.Book) : Draft W :=
  ⟨b.bit, b.perm, fun {n} => (b.page n).read⟩

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} [∀ i, (W i).Core] {V : Coh}
variable (L : Coh.Ultra U W V)

structure Net where
  data (i : ι) : Draft (W i)
  ev : ∀ᶠ i in U, ∃ b, data i = draft b
  bit : L.BLink
  src (i : ι) : bit.src i = (data i).bit
  gsrc (i : ι) : bit.g.src i = (W i).η.ob (data i).bit

omit [UPTheory] in
lemma sk {I : Type*} {l : Filter I} {A : I → Type*} [∀ i, Nonempty (A i)]
    {p : ∀ i, A i → Prop} (h : ∀ᶠ i in l, ∃ a, p i a) :
    ∃ a : ∀ i, A i, ∀ᶠ i in l, p i (a i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ => Classical.epsilon_spec⟩

lemma net (h : ∀ᶠ i in U, (W i).Bookable) : Nonempty (Net L) := by
  have : ∀ i, Nonempty (Draft (W i)) := fun i => ⟨⟨1, fun _ => 1, fun _ => 0⟩⟩
  obtain ⟨data, ev⟩ : ∃ data : ∀ i, Draft (W i), ∀ᶠ i in U, ∃ b, data i = draft b :=
    sk (p := fun i d => ∃ b : (W i).Book, d = draft b)
      (by filter_upwards [h] with i ⟨b⟩; exact ⟨_, b, rfl⟩)
  have adm : Coh.Adm U W (fun i => (data i).bit) := by
    refine .of_neutral ?_ ⟨1, ?_⟩
    · filter_upwards [ev] with i ⟨b, e⟩
      rw [e]; exact b.neutral
    · filter_upwards [ev] with i ⟨b, e⟩
      rw [e]; exact b.rank.le
  exact ⟨data, ev, L.bLink adm, fun _ => rfl, fun _ => rfl⟩

namespace Net
variable {L} (N : Net L)

lemma rank : V.r N.bit.tgt = 1 := by
  apply tendsto_nhds_unique N.bit.r
  apply tendsto_const_nhds.congr'
  filter_upwards [N.ev] with i ⟨b, e⟩
  rw [N.src, e]; exact b.rank.symm

lemma neutral [V.Core] [L.BundleLaws] : V.Neutral N.bit.tgt := by
  apply N.bit.neutral
  filter_upwards [N.ev] with i ⟨b, e⟩
  rw [N.src, e]; exact b.neutral

lemma src_pow (n : ℕ) (i : ι) : (N.bit ^ n).src i = (N.data i).bit ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, BLink.src_mul, Pi.mul_apply, ih, N.src]

lemma tgt_pow (n : ℕ) : (N.bit ^ n).tgt = N.bit.tgt ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, BLink.tgt_mul, ih]

lemma gsrc_pow (n : ℕ) (i : ι) :
    (N.bit ^ n).g.src i = (W i).η.ob ((N.data i).bit ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, (W i).η.ob_one]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, (W i).η.ob_mulT, ← ih, ← N.gsrc]
    rfl

lemma gtgt_pow (n : ℕ) : (N.bit ^ n).g.tgt = V.η.ob (N.bit.tgt ^ n) := by
  rw [← N.tgt_pow, (N.bit ^ n).eta_tgt]

/-! ## Passing one page -/

lemma fixed {n} {α : Type} {f : Wire n → α} (hf : Uniform f) :
    RankCone.FixedLaw U (fun i => (N.data i).read f) (readLaw α) := by
  filter_upwards [N.ev] with i ⟨b, e⟩
  beta_reduce
  rw [e]
  exact (b.page n).displ_zero hf

variable [V.Core]

lemma cone (n : ℕ) :
    ∃ c : RankCone U (fun i => Set.Iic ((W i).η.ob ((N.data i).bit ^ n)).full)
        (Set.Iic (V.η.ob (N.bit.tgt ^ n)).full),
      ∀ x, (N.bit ^ n).g.Cut (fun i => (x i).val) (c.lim x).val := by
  suffices ∀ (A : ∀ i, (W i).G.Ob) (B : V.G.Ob),
      (N.bit ^ n).g.src = A → (N.bit ^ n).g.tgt = B →
      ∃ c : RankCone U (fun i => Set.Iic (A i).full) (Set.Iic B.full),
        ∀ x, (N.bit ^ n).g.Cut (fun i => (x i).val) (c.lim x).val from
    this _ _ (funext (N.gsrc_pow n)) (N.gtgt_pow n)
  rintro _ _ rfl rfl
  exact ⟨_, (N.bit ^ n).g.cut_rankCone⟩

variable [L.BundleLaws]

lemma clear {n : ℕ} {X : ∀ i, (W i).G.Cut} {Y}
    (h : (N.bit ^ n).g.Cut X Y)
    (ev : ∀ᶠ i in U, (W i).Reg ((N.data i).bit ^ n) (X i) ∧
      (W i).deg ((N.data i).bit ^ n) (X i) = 0) :
    V.Reg (N.bit.tgt ^ n) Y ∧ V.deg (N.bit.tgt ^ n) Y = 0 := by
  have neu : V.Neutral (N.bit.tgt ^ n) := by
    clear ev h
    induction n with
    | zero => rw [pow_zero]; exact V.neutral_one
    | succ n ih => rw [pow_succ]; exact ih.mul N.neutral
  rw [← N.tgt_pow] at neu ⊢
  suffices V.Reg (N.bit ^ n).tgt Y ∧ 0 ≤ V.deg (N.bit ^ n).tgt Y from
    ⟨this.1, le_antisymm (neu.le this.1) this.2⟩
  apply (N.bit ^ n).relax.lower h
  · filter_upwards [ev] with i hi
    rw [N.src_pow]
    exact hi.1
  · apply tendsto_const_nhds.congr'
    filter_upwards [ev] with i hi
    rw [N.src_pow]
    exact hi.2.symm

lemma page [StrikeAPI] (n : ℕ) :
    ∃ p : Page (Wire n) _ (V.BookClear (N.bit.tgt ^ n)),
      ∀ {α : Type} {f : Wire n → α}, Uniform f → ∀ t,
        (N.bit ^ n).g.Cut (fun i => ((N.data i).read f).atCut t) ((p.read f).atCut t) := by
  obtain ⟨c, hc⟩ := N.cone n
  have cuts {x μ} (hx : RankCone.FixedLaw U x μ) (t : ℝ) :
      (N.bit ^ n).g.Cut (fun i => (x i).atCut t) ((c.limF x).atCut t) := by
    unfold OAI.NumberTheory.ShaFiniteness.F.atCut
    rw [c.cut_limF_fixedLaw hx]
    exact hc _
  have clear {x μ} (hx : RankCone.FixedLaw U x μ)
      (ev : ∀ᶠ i in U, (W i).BookClear ((N.data i).bit ^ n) (x i)) :
      V.BookClear (N.bit.tgt ^ n) (c.limF x) :=
    fun t => N.clear (cuts hx t) (ev.mono fun _ hi => hi t)
  refine ⟨{
    read f := c.limF (fun i => (N.data i).read f)
    read_map h r := c.limF_congr ?_
    read_joint h := ?_
    read_ok h := clear (N.fixed h) ?_
    displ_zero h := c.displ_zero_limF (N.fixed h)
    opp := ?_
    displ_read hf hg := c.gaussian_displ_limF (N.fixed hf) (N.fixed hg) ?_
    dist_le_info hf hg :=
      le_of_tendsto (c.tendsto_dist_limF_fixedLaw (N.fixed hf) (N.fixed hg)) ?_
  }, fun h => cuts (N.fixed h)⟩
  · filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact (b.page n).read_map h r
  · apply c.limF_cadd_fixedLaw (N.fixed ((uniform_fst _ _).comp h))
      (N.fixed ((uniform_snd _ _).comp h)) (N.fixed h)
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact (b.page n).read_joint h
  · filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact (b.page n).read_ok h
  · intro α f hf
    obtain ⟨y, hy⟩ := sk (l := U) (p := fun i y =>
        (W i).BookClear ((N.data i).bit ^ n) y ∧
        displ 0 y = readLaw α ∧ cadd ((N.data i).read f) y = 0) (by
      filter_upwards [N.ev] with i ⟨b, e⟩
      rw [e]
      exact (b.page n).opp hf)
    have fy : RankCone.FixedLaw U y (readLaw α) := hy.mono fun _ hi => hi.2.1
    exact ⟨_, clear fy (hy.mono fun _ hi => hi.1),
      c.displ_zero_limF fy,
      c.cadd_limF_eq_zero_fixedLaw (N.fixed hf) fy (hy.mono fun _ hi => hi.2.2)⟩
  · filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact (b.page n).displ_read hf hg
  · filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact (b.page n).dist_le_info hf hg

/-! ## The book -/

lemma limit [StrikeAPI] (N : Net L) : V.Bookable := by
  choose p cuts using N.page
  let perm (n : ℕ) (g : Equiv.Perm (Wire n)) :=
    (N.bit ^ n).arr (N.bit ^ n) (fun i => (N.data i).perm g)
  have actor {n} (g : Equiv.Perm (Wire n)) :
      (N.bit ^ n).Arr (N.bit ^ n) (fun i => (N.data i).perm g) (perm n g) := by
    refine BLink.arr_self _ _ ?_
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [N.src_pow, e]
    exact b.perm_on g
  refine ⟨{
    bit := N.bit.tgt
    neutral := N.neutral
    rank := N.rank
    page := p
    perm g := perm _ g
    perm_on g := by rw [← N.tgt_pow]; exact (actor g).on
    perm_iso := ?_
    perm_refl := ?_
    perm_trans := ?_
    perm_par := ?_
    perm_swap := ?_
    perm_read := ?_
    read_pad := ?_
  }⟩
  · intro n g
    apply (actor g).iso
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact b.perm_iso g
  · intro n
    rw [← N.tgt_pow]
    apply (actor _).eq_of (.id _)
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [N.src_pow, e]
    exact b.perm_refl n
  · intro n g f
    apply (actor _).eq_of ((actor f).comp (actor g))
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact b.perm_trans g f
  · intro n m k h g f
    have a := (actor g).mul (actor f)
    rw [← pow_add, h] at a
    apply (actor _).eq_of a
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact b.perm_par h g f
  · intro n m k h h'
    have a := BLink.Arr.swap (N.bit ^ n) (N.bit ^ m)
    rw [← pow_add, h, ← pow_add, h', N.tgt_pow, N.tgt_pow] at a
    apply (actor _).eq_of a
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [N.src_pow, N.src_pow, e]
    exact b.perm_swap h h'
  · intro n α g f hf t
    have a := (actor g).eta.map (cuts n (hf.comp (uniform_equiv g)) t)
    refine (a.congr ?_).unique (cuts n hf t)
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [e]
    exact b.perm_read g hf t
  · intro n m k α h f hf t
    have a := (cuts n hf t).mul (Map.UPLink.Cut.full (N.bit ^ m).g)
    rw [← BLink.g_mul, ← pow_add, h, N.gtgt_pow] at a
    refine ((cuts k (Wire.uniform_pad h hf) t).congr ?_).unique a
    filter_upwards [N.ev] with i ⟨b, e⟩
    rw [N.gsrc_pow, e]
    exact b.read_pad h hf t

end Net
end OAI.NumberTheory.BSD.RADCOM.BookData.CompactProof

namespace OAI.NumberTheory.BSD.RADCOM.BookData
open OAI.NumberTheory.HeckeWeil.AR

public theorem compact [StrikeAPI] : Compact where
  limit L h := (CompactProof.net L.toUltra h).some.limit

end OAI.NumberTheory.BSD.RADCOM.BookData
