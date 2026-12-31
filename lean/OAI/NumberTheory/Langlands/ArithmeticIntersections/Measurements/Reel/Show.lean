module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ExtendedTest

/-!
# Prices and increments for several packets

`showing` gives the price formula. Furthermore adding packets that leave joint
colength unchanged a.e. costs nothing if price is finite. Finally finiteness under
a bound on depth excess for each packet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}

open Copy

variable {J J' : Type} [Countable J] [Countable J']

namespace Cut

def join (F : J → Cut p D) : Cut p D where
  I := Σ j, (F j).I
  r i := (F i.1).r i.2
  d i := (F i.1).d i.2
  valid i := (F i.1).valid i.2

lemma join_state (F : J → Cut p D) (c : LocalScene p N) (a t) :
    (join F).state c a t = c.D.record (0,t) id ⊔ ⨆ j, (F j).state c a t := by
  refine eq_of_forall_ge_iff fun s => ?_
  simp only [join,state,sup_le_iff,iSup_le_iff,Sigma.forall]
  exact and_congr_right fun h => forall_congr' fun _ => (and_iff_right h).symm

section
omit [VerticalSystem]

lemma embeds_kernel (P Q : Cut p D)
    (h : ∀ i, ∃ k, Q.r k = P.r i ∧ Q.d k = P.d i)
    (q u) : ∃ v, Q.kernel v q ≤ P.kernel u q := by
  classical
  choose f hr hd using h
  refine ⟨u.image f,P.le_kernel.mpr fun i hi => ?_⟩
  rw [← hr,← hd]
  exact Q.le_kernel.mp le_rfl (f i) (Finset.mem_image_of_mem _ hi)

end
end Cut

variable (G : J → Clip p D) (A : Axes p D) (o : Octave p)

def splice := Cut.join (fun j => (G j).cut A o)

def play (c : LocalScene p N) (a : Apt N) :=
  c.D.record (0,0) id ⊔ ⨆ j, (G j).state c a

section
variable [DigitLaws] [SaveAPI]
variable (c : LocalScene p N) (a : Apt N)

lemma play_eq : play G c a = (splice G A o).state c a 0 := by
  rw [splice,Cut.join_state]
  simp only [play,Clip.exchange]
  refine eq_of_forall_ge_iff fun s => ?_
  simp only [sup_le_iff,iSup_le_iff]
  exact and_congr_right fun h => forall_congr' fun _ => (and_iff_right h).symm

theorem showing [PPower p D] : (play G c a).val.price = (splice G A o).bill := by
  rw [play_eq G A o]
  exact Cut.exact_price (splice G A o) o (fun i => (G i.1).on A o i.2) ..

theorem play_eq_of_add [PPower p D] (G' : J' → Clip p D)
    (h : Set.range G ⊆ Set.range G')
    (he : (splice G A o).length =ᵐ[Λ Plane] (splice G' A o).length)
    (hf : (play G c a).val.price ≠ ⊤) :
    play G c a = play G' c a := by
  apply le_antisymm
  · refine sup_le_sup le_rfl (iSup_le fun j => ?_)
    obtain ⟨k,hk⟩ := h (Set.mem_range_self j)
    rw [← hk]; exact le_iSup (fun k => (G' k).state c a) k
  rw [showing G A o] at hf
  have hn : (splice G A o).bill ≠ ∞ := fun ht => hf (by rw [ht];rfl)
  rw [play_eq G A o,play_eq G' A o,← State.gap_eq_zero,← nonpos_iff_eq_zero,
    ← ENNReal.add_le_add_iff_left hn,add_zero]
  refine (Cut.increment _ _ c a 0 (.of_forall (Cut.embeds_kernel _ _ ?_))).trans
    (lintegral_congr_ae he.symm).le
  rintro ⟨j,i⟩
  obtain ⟨k,hk⟩ := h (Set.mem_range_self j)
  suffices ∃ l, ((G' k).cut A o).r l = ((G j).cut A o).r i ∧
      ((G' k).cut A o).d l = ((G j).cut A o).d i by
    obtain ⟨l,hl⟩ := this
    exact ⟨⟨k,l⟩,hl⟩
  rw [hk]; exact ⟨i,rfl,rfl⟩

end

namespace Clip
variable (g : Clip p D)

def Bounded :=
  (Set.range g.home.r).Finite ∧
  ∃ f, LowerSemicontinuous f ∧
    (∀ i q, ENNReal.ofReal (g.home.d i q) ≤ f q) ∧
    (∫⁻ q : Plane, f q - ENNReal.ofReal (g.b * q.re⁺) ∂Λ Plane) ≠ ∞

section
omit [VerticalSystem] [Nontrivial N]
variable {s x y : State c.D.data D}

omit [AddCommGroup D] in
lemma gap_sup (hx : s.gap x ≠ ∞) (hy : s.gap y ≠ ∞) :
    s.gap (x ⊔ y) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx,hy⟩)
    (by simpa using State.gap_sup_le s x s y)

omit [AddCommGroup D] in
lemma gap_join {ι : Type} [Finite ι] {f : ι → State c.D.data D}
    (h : ∀ i, s.gap (f i) ≠ ∞) : s.gap (⨆ i, f i) ≠ ∞ := by
  classical
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction with
  | empty => rw [Finset.sup_empty, State.gap_eq_zero.mpr bot_le];simp
  | insert i u _ ih => rw [Finset.sup_insert]; exact gap_sup (h i) ih

lemma gap_record (c : LocalScene p N) (x y : Book N) :
    (c.D.record x (id : D → D)).gap (c.D.record y id) ≠ ∞ := by
  classical
  let s := ({x,y} : Finset (Book N))
  have h := c.D.records_cost (show x ∈ s by simp [s]) (id : D → D)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (Probe.gap_le_ofReal ((State.val_mono (c.D.record_mem (show y ∈ s by simp [s]) id)).trans h))

end

lemma finite [TestAPI] (h : g.Bounded) (c : LocalScene p N) (a : Apt N) :
    (c.D.record (0,0) id).gap (g.state c a) ≠ ∞ := by
  obtain ⟨hfin,f,hf,hd,hi⟩ := h
  let s := c.D.record (0,g.t) (id : D → D) ⊔ c.D.record (a.atTime g.t g.b) id
  have hx : c.Held s (0,g.t) id := c.held_iff.mpr le_sup_left
  have hy : c.Held s (a.atTime g.t g.b) id := c.held_iff.mpr le_sup_right
  have hs : (c.D.record (0,0) id).gap s ≠ ∞ := gap_sup (gap_record c _ _) (gap_record c _ _)
  let T := Set.range g.home.r
  let item (i : T) := (c.etest a g.t i.val.reading f).pull id
  let : Finite T := hfin
  have le : g.state c a ≤ s ⊔ ⨆ i, item i := by
    refine sup_le (sup_le (le_sup_of_le_left le_sup_left)
      (le_sup_of_le_right (iSup_le fun i => ?_))) (le_sup_of_le_left le_sup_right)
    refine le_iSup_of_le (⟨_,Set.mem_range_self i⟩ : T) ?_
    have hr := (g.home.r i).valid_reading
    have hh := (c.etest_le_iff (a:=a) (t:=g.t) (x:=id) hr hf).mp le_rfl
    exact (c.test_le_iff_id hr (g.home.valid i)).mpr
      ((Spectrum.accepts_iff _ hr (g.home.valid i)).mpr
        ⟨hh.1,hh.2.mono fun q hq => (hd i q).trans hq⟩)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hs,?_⟩)
    ((State.gap_mono le_rfl le).trans (State.gap_triangle _ s _))
  rw [State.gap_sup]
  refine gap_join fun i => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (a := ENNReal.ofReal i.val.reading.weight) ENNReal.ofReal_ne_top hi)
    ((c.etest_cost hx i.val.valid_reading hf).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => mul_le_mul' le_rfl (tsub_le_tsub_left ?_ _)
  rcases le_total 0 q.re with h|h
  · simpa [posPart_eq_self.mpr h,mul_comm] using
      (c.spectrum s).profile_site hx hy i.val.valid_reading q
  simp [posPart_eq_zero.mpr h]

end Clip

omit [Countable J] in
theorem play_finite [TestAPI] [Finite J] (h : ∀ j, (G j).Bounded)
    (c : LocalScene p N) (a : Apt N) : (play G c a).val.price ≠ ⊤ := by
  let s := c.D.record (0,0) (id : D → D)
  have hx : c.Held s (0,0) id := c.held_iff.mpr le_rfl
  intro ht
  have hg : (play G c a).val.price.toENNReal ≠ ∞ := ne_top_of_le_ne_top (by
    unfold s
    rw [play,State.gap_sup,Scene.price_record_id,EReal.toENNReal_zero,zero_add]
    exact Clip.gap_join fun j => (G j).finite (h j) c a) (price_gap hx _)
  simp [ht] at hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
