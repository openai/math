module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Sound

/-!
# Local calculus in phase patches

Finite boxes. To localize an ideal to a patch, add to its defining cut
the depth pin off the patch. This only costs the inactive part: adding
more away from the patch will not change the ideal further. CRT says we
can prove ideal containments locally (or test vanishing by local
restrictions).
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}


open Topology MeasureTheory

variable {K L H : Set (Phase p)} {f g : Stop p}

/-- The depth in the patch. -/
def portion (f : Stop p) (K : Set (Phase p)) : Stop p :=
  ⟨Duration.cut K f, map_nonneg _ f.2⟩

lemma portion_le : portion f K ≤ f := Duration.cut_le f.2

lemma portion_mono (h : f ≤ g) : portion f K ≤ portion g K :=
  (Duration.cut K).monotone' h

@[simp] lemma portion_empty : portion f ∅ = 0 := Subtype.ext (Duration.cut_empty _)

@[simp] lemma portion_univ : portion f univ = f := Subtype.ext (Duration.cut_univ _)

lemma portion_union (hk : MeasurableSet K) (hl : MeasurableSet L) (h : Disjoint K L) :
    portion f (K∪L) = portion f K + portion f L :=
  Subtype.ext (Duration.cut_union hk hl h _)

lemma portion_compl (hk : MeasurableSet K) (f : Stop p) :
    portion f K + portion f Kᶜ = f :=
  Subtype.ext (Duration.cut_add_cut_compl hk _)

lemma portion_inter (hk : MeasurableSet K) (hl : MeasurableSet L) (f : Stop p) :
    portion f (K∩L) = portion (portion f L) K :=
  Subtype.ext (Duration.cut_inter hk hl _)

abbrev On (f : Stop p) (K : Set (Phase p)) := f.1.Supported K

lemma portion_on : On (portion f K) K := Duration.supported_cut _ _

lemma On.smaller (hf : On f K) (h : g ≤ f) : On g K := by
  filter_upwards [hf, Duration.le_iff.mp (show g.1 ≤ f.1 from h), Duration.nonneg_iff.mp g.2]
    with q hk hq hg
  exact fun hn => le_antisymm (hq.trans (hk hn).le) hg

lemma On.add (hf : On f K) (hg : On g K) : On (f+g) K := by
  change (f.1 + g.1).Supported K
  filter_upwards [hf,hg,Lp.coeFn_add f.1 g.1] with q h k e
  intro hn; rw [e,Pi.add_apply,h hn,k hn,add_zero]

lemma On.inter (h : On f K) (k : On f L) : On f (K∩L) := by
  filter_upwards [h,k] with q a b
  intro hn
  by_cases g : q ∈ K
  · exact b (fun g' => hn ⟨g,g'⟩)
  · exact a g

lemma On.zero : On 0 K := by simp [On,Duration.Supported]
lemma On.univ : On f univ := by simp [On,Duration.Supported]

lemma On.portion_eq (h : On f K) (hk : MeasurableSet K) : portion f K = f :=
  Subtype.ext ((Duration.supported_iff hk).mp h)

lemma On.off_zero (h : On f K) (hk : MeasurableSet K) : portion f Kᶜ = 0 :=
  add_left_cancel ((portion_compl hk f).trans (by rw [h.portion_eq hk,add_zero]))

lemma portion_subset (h : K ⊆ L) (hl : MeasurableSet L) : portion f K ≤ portion f L := by
  have k := (portion_on (f := f)).weaken h
  rw [← On.portion_eq k hl]; exact portion_mono portion_le

lemma portion_extend (hk : MeasurableSet K) (hl : MeasurableSet L) (f : Stop p) :
    portion f K + portion f (L \ K) = portion f (K∪L) := by
  rw [← portion_union hk (hl.diff hk) (by exact disjoint_sdiff_self_right),
    Set.union_sdiff_self]

lemma portion_cross (hk : MeasurableSet K) (hl : MeasurableSet L) (f : Stop p) :
    portion f (K∪L)ᶜ + portion f (L \ K) = portion f Kᶜ := by
  rw [← portion_union (hk.union hl).compl (hl.diff hk)
    (disjoint_left.mpr fun _ h k => h (.inr k.1))]
  congr 1
  ext; simp; tauto

/-- Pin off a patch. -/
def off (P : Box I p) (i) (K) := pin i (portion (P.d i) Kᶜ)

variable {P Q : Box I p} {D : T I p} {i : I}

@[simp] lemma off_empty : off P i ∅ = pin i (P.d i) := by simp [off]
@[simp] lemma off_univ : off P i univ = 0 := by simp [off]

lemma off_anti (h : P ≤ Q) (hi : i ∈ P.active) : off Q i K ≤ off P i K :=
  pin_mono (portion_mono (h.2 hi))

lemma Internal.off {S : Set I} (hi : i ∈ S) : Internal S (off P i K) := .pin hi

lemma off_zero (h : On (P.d i) K) (hk : MeasurableSet K) : off P i K = 0 := by
  rw [off,h.off_zero hk,pin_zero]

lemma cover_extend {m : Set (Phase p) → Prop}
    (h : IsClosed H) (h₀ : m ∅)
    (join : ∀ U V, MeasurableSet U → MeasurableSet V → m U → m V → m (U∪V))
    (loc : ∀ q ∈ H, ∃ K ∈ 𝓝 q, IsClosed K ∧ m K) :
    ∃ K, H ⊆ K ∧ MeasurableSet K ∧ m K := by
  refine h.isCompact.induction_on (p := fun L => ∃ K, L ⊆ K ∧ MeasurableSet K ∧ m K)
    ⟨_,Subset.rfl,.empty,h₀⟩ ?_ ?_ ?_
  · rintro _ _ hs ⟨K,hk,k⟩; exact ⟨_,hs.trans hk,k⟩
  · rintro _ _ ⟨K,k,hk,x⟩ ⟨L,l,hl,y⟩
    exact ⟨_,union_subset_union k l,hk.union hl,join _ _ hk hl x y⟩
  · intro x hx; obtain ⟨K,hk,hc,hm⟩ := loc x hx
    exact ⟨K,nhdsWithin_le_nhds hk,_,Subset.rfl,hc.measurableSet,hm⟩

lemma off_hit {e} (hu : off P i K ≤ e) (hk : MeasurableSet K) :
    pin i (P.d i) ≤ e + pin i (portion (P.d i) K) := by
  refine le_trans ?_ (add_le_add_left hu _)
  rw [add_comm,off,← pin_add,portion_compl hk]

namespace Sound
variable {C : Type u} [Category.{v} C] [Abelian C] [SubobjectComplete C] [LengthInf C]
variable [Fintype I] {B : Ledger I p (Stop p) C} {c : ℝ} (s : Sound B c)
variable {e : Cut (T I p)} {X : Subobject (B.obj P D)}
include s

lemma harmless (hd : Good P.active D) (hi : i ∈ P.active) (he : Internal P.active e)
    (hk : MeasurableSet K) (hu : off P i K ≤ e) (hf : apart f.1 (portion (P.d i) K).1) :
    B.ideal P D e ≤ B.ideal P D (e + pin i f) := by
  have k := (s.crt hi hf).crt he hd
  rwa [s.killed hd hi (off_hit hu hk),sup_bot_eq] at k

lemma harmless_out (hd : Good P.active D) (hi : i ∈ P.active) (he : Internal P.active e)
    (hk : MeasurableSet K) (hu : off P i K ≤ e) (hf : On f Kᶜ) :
    B.ideal P D e ≤ B.ideal P D (e + pin i f) :=
  s.harmless hd hi he hk hu (hf.apart portion_on disjoint_compl_left)

lemma extend_portion (hd : Good P.active D) (hi : i ∈ P.active) (he : Internal P.active e)
    (hk : MeasurableSet K) (hu : off P i K ≤ e) (hf : pin i (portion f K) ≤ e) :
    B.ideal P D e ≤ B.ideal P D (pin i f) := by
  refine (s.harmless_out hd hi he hk hu (portion_on (f := f))).trans (B.anti ?_)
  refine le_trans ?_ (add_le_add_left hf _)
  rw [← pin_add,portion_compl hk]

lemma off_union (hd : Good P.active D) (hi : i ∈ P.active) (he : Internal P.active e)
    (hk : MeasurableSet K) (hl : MeasurableSet L) :
    B.ideal P D (e + off P i (K∪L)) ≤ B.ideal P D (e + off P i K) ⊔ B.ideal P D (e + off P i L) := by
  have ha : apart (portion (P.d i) (L \ K)).1 (portion (P.d i) (K \ L)).1 :=
    portion_on.apart portion_on (disjoint_left.mpr fun _ h k => h.2 k.1)
  have h := (s.crt hi ha).crt (he.add (Internal.off (P := P) (K := K∪L) hi)) hd
  rw [off,add_assoc,add_assoc,← pin_add,← pin_add,portion_cross hk hl,
    union_comm,portion_cross hl hk,union_comm L] at h
  exact h

lemma in_union (hd : Good P.active D) (hi : i ∈ P.active)
    (hk : MeasurableSet K) (hl : MeasurableSet L) :
    B.ideal P D (pin i (portion (P.d i) K)) ⊓ B.ideal P D (pin i (portion (P.d i) L)) ≤
      B.ideal P D (pin i (portion (P.d i) (K∪L))) := by
  rw [← portion_extend hk hl, ← s.inf_apart hd hi
     (portion_on.apart portion_on disjoint_sdiff_self_right) portion_le]
  exact inf_le_inf_left _ (B.anti (pin_mono (portion_subset Set.sdiff_subset hl)))

lemma patch (hd : Good P.active D) (hi : i ∈ P.active) (he : Internal P.active e)
    (hh : IsClosed H) (hs : On (P.d i) H)
    (loc : ∀ q ∈ H, ∃ K ∈ 𝓝 q, IsClosed K ∧ B.ideal P D (e + off P i K) ≤ X) :
    B.ideal P D e ≤ X := by
  obtain ⟨K,k,hk,h⟩ := cover_extend (m := fun L => B.ideal P D (e + off P i L) ≤ X) hh
    (by rw [off_empty, s.killed hd hi le_add_self]; exact bot_le)
    (fun _ _ a b x y => (s.off_union hd hi he a b).trans (sup_le x y)) loc
  rwa [off_zero (hs.weaken k) hk,add_zero] at h

lemma patch_top (hd : Good P.active D) (hi : i ∈ P.active)
    (hh : IsClosed H) (hs : On (P.d i) H)
    (loc : ∀ q ∈ H, ∃ K ∈ 𝓝 q, IsClosed K ∧ B.ideal P D (off P i K) ≤ X) :
    ⊤ ≤ X := by
  rw [← B.ideal_zero]; exact s.patch hd hi .zero hh hs (by simpa)

lemma detect (hd : Good P.active D) (hi : i ∈ P.active)
    (hh : IsClosed H) (hs : On (P.d i) H)
    (loc : ∀ q ∈ H, ∃ K ∈ 𝓝 q, IsClosed K ∧ X ≤ B.ideal P D (pin i (portion (P.d i) K))) :
    X = ⊥ := by
  obtain ⟨K,k,hk,h⟩ := cover_extend (m := fun L => X ≤ B.ideal P D (pin i (portion (P.d i) L))) hh (by simp)
    (fun _ _ a b x y => (le_inf x y).trans (s.in_union hd hi a b)) loc
  rw [On.portion_eq (hs.weaken k) hk, s.hit hd hi] at h
  exact le_bot_iff.mp h

/-- Splitting one axis in two. -/
lemma complementary {R : Box I p} (h : Narrow i P Q) (k : Narrow i P R)
    (ha : apart (Q.d i).1 (R.d i).1) (hs : Q.d i + R.d i = P.d i)
    (hd : Good P.active D) :
    IsCompl (kernelSubobject (B.res h.le D)) (kernelSubobject (B.res k.le D)) := by
  rw [s.narrow_kernel h hd, s.narrow_kernel k hd]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr (top_le_iff.mp ?_)⟩
  · rw [s.inf_apart hd h.here ha k.bound, hs, s.hit hd h.here]
  · simpa using s.crt h.here ha hd

/-- Test pin injectivity at a shallower depth. -/
lemma pin_sense (hd : Good P.active D) (h : Press P Q) (hi : i ∈ P.active)
    (hk : MeasurableSet K) (hs : On (P.d i) K)
    (hf : portion f K + Q.d i ≤ P.d i) :
    kernelSubobject (B.inc P D (pin i f)) ≤ kernelSubobject (B.res h.le _) := by
  let a := portion f K
  let b := portion f Kᶜ
  let e := pin i b
  let M := D-e.1
  let L := D-(pin i f).1
  have eq : L = M-(pin i a).1 := by
    unfold L M e
    have : f = b + a := by rw [add_comm]; exact (portion_compl hk f).symm
    -- don't unfold b, a
    rw [this,pin_add]
    exact (sub_sub ..).symm
  have := s.iso_apart hd hi (f := b) (portion_on.apart hs disjoint_compl_left)
  suffices ∀ {L'} (d : L' ≤ D), L' = M-(pin i a).1 →
      kernelSubobject (B.up P d) ≤ kernelSubobject (B.res h.le _) from this _ eq
  rintro _ d rfl
  have hm : Good P.active M := hd.lower (.pin hi)
  obtain ⟨z,hz⟩ := exists_add_of_le hf
  have hh : a + (Q.d i + z) = P.d i := by rwa [← add_assoc, eq_comm]
  rw [show B.up P d = B.inc P M (pin i a) ≫ B.inc P D (pin i b) by rw [B.tr_comp],
      Subobject.kernel_comp, Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot,
      s.kernel_pin hm hi hh, s.press_kernel h (hm.lower (.pin hi))]
  exact le_iSup₂_of_le i hi (B.anti (pin_mono le_self_add))

end Sound
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
