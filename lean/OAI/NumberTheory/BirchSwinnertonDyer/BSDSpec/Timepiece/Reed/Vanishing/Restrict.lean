module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Stratum
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Split

/-!
# Building a crop system

Pass to vanishing windows, using natural projector and length
calculation. We later use the resulting system and its canonical
inclusion in the case of removal of a suffix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory Limits BSD SharedCat FM
open BSD.Common.Hodge
open scoped Classical

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C] [Length.Complete C]
  {p : Nat.Primes} {M : Type} {L : Levels} {W : Windows p (len : C → ℝ) L}
  {S : Stack (Cp p) M W} {τ : Tuning}

open Stratum Stack

namespace Vanishing

/-- Trimmed system on K; also records pullback through the
surcharged cost and the exact pullback property on foreign tests. -/
structure Trim (S : Stack (Cp p) M W) (τ : Tuning)
    (μ : M) (a : Center (Cp p)) (s : ℝ) where
  U : Windows p (len : C → ℝ) L
  wt : U.weight = W.weight * ((S.width μ - s) / S.width μ)
  T : Stack (Cp p) M U
  width : T.width = reduced S.width μ s
  tuned : Tuned τ T
  f (i) : U.V i ⟶ W.V i
  mono (i) : Mono (f i)
  low {i j} (h : i ≤ j) : f j ≫ W.lower h = U.lower h ≫ f i
  image (i) : imageSubobject (f i) = S.vanish i μ a s
  tail (i d) : U.tail i d = (W.tail i d).pull (f i)
  maps (i A) : (T.cut i A).push (f i) ≤ S.cut i (surcharge μ a s A)
  high (i A) (h : (surcharge μ a s A).cost ≤ i.dur) :
    T.cut i A = (S.cut i (surcharge μ a s A)).pull (f i)
  foreign (i A) (h : A.balls μ = .unit) :
    (T.cut i A).push (f i) = imageSubobject (f i) ⊓ S.cut i A

variable {μ : M} {a : Center (Cp p)} {s : ℝ}

/-- Inputs for building the restriction. `e` projects onto K. -/
structure Root (S : Stack (Cp p) M W) (τ : Tuning)
    (μ : M) (a : Center (Cp p)) (s : ℝ) where
  hk : Tuned τ S
  hs : 0 ≤ s
  lt : s < S.width μ
  lim (i) : Tendsto (fun r : ℝ => S.cut i (steep μ a r s)) atTop (𝓝 (S.vanish i μ a s))
  sz (i) : size (S.vanish i μ a s) = len (W.V i) * ((S.width μ - s) / S.width μ)
  e (i) : W.V i ⟶ W.V i
  idem (i) : e i ≫ e i = e i
  ran (i) : imageSubobject (e i) = S.vanish i μ a s
  nat {i j} (h : i ≤ j) : e j ≫ W.lower h = W.lower h ≫ e i
  keeps (i A) (h : A.balls μ = .unit) : (S.cut i A).push (e i) ≤ S.cut i A

namespace Root
variable (r : Root S τ μ a s)

abbrev K (_r : Root S τ μ a s) (i) := S.vanish i μ a s

def ret (i) : W.V i ⟶ (r.K i : C) :=
  (r.K i).factorThru (r.e i) (Subobject.image_le_iff.mp (r.ran i).le)

lemma arrow_image (i) : imageSubobject (r.K i).arrow = r.K i := by
  exact Subobject.image_arrow _

lemma ret_arrow (i) : r.ret i ≫ (r.K i).arrow = r.e i :=
  Subobject.factorThru_arrow ..

@[reassoc]
lemma arr_e (i) : (r.K i).arrow ≫ r.e i = (r.K i).arrow := by
  rw [← Subobject.image_le_image_idem_iff _ (r.idem i), r.arrow_image, r.ran]

lemma split (i) : (r.K i).arrow ≫ r.ret i = 𝟙 _ := by
  rw [← cancel_mono (r.K i).arrow, Category.assoc, r.ret_arrow, r.arr_e, Category.id_comp]

lemma ret_epi (i) : Epi (r.ret i) := epi_of_epi_fac (r.split i)

variable {i j : L.Index}

def low (h : i ≤ j) : (r.K j : C) ⟶ (r.K i : C) :=
  (r.K j).arrow ≫ W.lower h ≫ r.ret i

lemma low_arrow (h : i ≤ j) :
    r.low h ≫ (r.K i).arrow = (r.K j).arrow ≫ W.lower h := by
  rw [low, Category.assoc, Category.assoc, r.ret_arrow, ← r.nat, r.arr_e_assoc]

lemma ret_low (h : i ≤ j) :
    r.ret j ≫ r.low h = W.lower h ≫ r.ret i := by
  rw [← cancel_mono (r.K i).arrow, Category.assoc, r.low_arrow,
    ← Category.assoc, r.ret_arrow, r.nat, Category.assoc, r.ret_arrow]

lemma low_ker (h : i ≤ j) :
    kernelSubobject (r.low h) =
      (kernelSubobject (W.lower h)).push (r.ret j) := by
  refine le_antisymm (FM.le_iff.mpr fun {x} hx => ?_) (FM.le_iff.mpr fun {x} hx => ?_)
  · rw [mem_kernelSubobject] at hx
    rw [mem_push]
    refine ⟨ap (r.K j).arrow x, ?_, ?_⟩
    · rw [mem_kernelSubobject, ← ap_comp, ← r.low_arrow, ap_comp, hx, map_zero]
    · rw [← ap_comp, r.split, ap_id]
  · obtain ⟨y, hy, rfl⟩ := (mem_push ..).mp hx
    rw [mem_kernelSubobject] at hy
    rw [mem_kernelSubobject, ← ap_comp, r.ret_low, ap_comp, hy, map_zero]

def win : Windows p (len : C → ℝ) L where
  V i := r.K i
  lower := r.low
  lower_id i := by rw [low, W.lower_id, Category.id_comp, r.split]
  lower_lower {i j k} h h' := by
    rw [← cancel_mono (r.K k).arrow, r.low_arrow, Category.assoc, r.low_arrow,
      ← Category.assoc, r.low_arrow, Category.assoc, W.lower_lower]
  epi {i j} h := by
    have := r.ret_epi j
    have := W.epi h
    exact epi_of_epi_fac (r.ret_low h)
  red {i j} h eq := by
    have shift (n : ℕ) : (n • 𝟙 _) ≫ r.ret i = r.ret i ≫ (n • 𝟙 _) := by
      rw [Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, Category.comp_id]
    rw [r.low_ker, W.red h eq, ← Subobject.image_comp, shift, Subobject.image_comp,
      Subobject.image_eq_top_iff.mpr (r.ret_epi i), Subobject.push_top]
  weight := W.weight * ((S.width μ - s) / S.width μ)
  weight_pos := mul_pos W.weight_pos (div_pos (sub_pos.mpr r.lt) (S.width_pos μ))
  length i := by
    change size (S.vanish i μ a s) = _
    rw [r.sz, W.length]
    ring

abbrev f (i) : r.win.V i ⟶ W.V i := (r.K i).arrow

lemma mono (i) : Mono (r.f i) := show Mono (r.K i).arrow by infer_instance

lemma natural (h : i ≤ j) :
    r.win.lower h ≫ r.f i = r.f j ≫ W.lower h := r.low_arrow h

lemma image (i) : imageSubobject (r.f i) = S.vanish i μ a s := r.arrow_image i

lemma tail (i d) :
    r.win.tail i d = (W.tail i d).pull (r.f i) := by
  refine FM.ext_iff.mpr fun x => ?_
  rw [mem_pull, Windows.tail, Windows.tail, mem_kernelSubobject, mem_kernelSubobject,
    ← ap_comp, ← r.natural, ap_comp]
  have := r.mono (i.atDepth (min i.D d))
  exact (map_eq_zero_iff _ (injective_ap _)).symm

/-- The naive surcharged pullback, correct high up. -/
def base (A : Test (Cp p) M) (i) :=
  (S.cut i (surcharge μ a s A)).pull (r.f i)

def stack : Stack (Cp p) M r.win where
  width := reduced S.width μ s
  width_pos ν := by
    by_cases h : ν = μ
    · rw [h, reduced_self]
      exact sub_pos.mpr r.lt
    · rw [reduced_ne h]
      exact S.width_pos _
  cut i A := down (r.base A) i

lemma coherent (A) : Coherent (r.base A) := by
  intro i j h
  rw [Subobject.push_le_iff_le_pull, base, base, ← Subobject.pull_comp, r.natural,
    Subobject.pull_comp]
  exact Subobject.pull_mono _ (Subobject.push_le_iff_le_pull.mp ((r.hk.cut _).lower h))

lemma settled {A} (hi : (surcharge μ a s A).cost ≤ i.dur) : Settled (r.base A) i := by
  intro j h same
  have := r.win.epi h
  rw [base, ← (r.hk.cut _).pull_eq h same hi, ← Subobject.pull_comp,
    ← r.natural, Subobject.pull_comp, Subobject.push_pull_of_epi]
  rfl

lemma cut_high (i A) (hi : (surcharge μ a s A).cost ≤ i.dur) :
    r.stack.cut i A = (S.cut i (surcharge μ a s A)).pull (r.f i) :=
  (r.coherent A).down_same (r.settled hi)

lemma cut_lower (h : i ≤ j) (A) :
    (r.stack.cut j A).push (r.win.lower h) ≤ r.stack.cut i A :=
  (r.coherent A).down_lower h

lemma maps (i A) :
    (r.stack.cut i A).push (r.f i) ≤ S.cut i (surcharge μ a s A) := by
  rw [Subobject.push_le_iff_le_pull]
  have h := down_le (X := r.base A) (le_refl i) rfl
  rw [r.win.lower_id, Subobject.push_id] at h
  exact h

lemma cut_onto (h : i ≤ j) (same : i.m = j.m) (A) :
    (r.stack.cut j A).push (r.win.lower h) = r.stack.cut i A := by
  obtain ⟨k, u, s', hi⟩ := high_exists j {surcharge μ a s A}
  exact (r.coherent A).down_onto h same ⟨k, u, s', r.settled (high_singleton.mp hi)⟩

lemma foreign_pull (i A) (empty : A.balls μ = .unit) :
    r.stack.cut i A = (S.cut i A).pull (r.f i) := by
  let g j : W.V j ⟶ r.win.V j := r.ret j
  have want : r.base A i = (S.cut i A).pull (r.f i) := by
    rw [base, surcharge_foreign empty]
  have fixed j : r.base A j = (S.cut j A).push (g j) := by
    rw [base, surcharge_foreign empty]
    apply le_antisymm
    · have h := Subobject.push_mono (g j) (Subobject.push_pull_le (r.f j) (S.cut j A))
      have eq : r.f j ≫ g j = 𝟙 _ := r.split j
      rwa [← Subobject.push_comp, eq, Subobject.push_id] at h
    · have eq : g j ≫ r.f j = r.e j := r.ret_arrow j
      rw [← Subobject.push_le_iff_le_pull, ← Subobject.push_comp, eq]
      exact r.keeps j A empty
  rw [← want]
  apply (r.coherent A).down_same
  intro j h same
  have eq : g j ≫ r.win.lower h = W.lower h ≫ g i := r.ret_low h
  have surj : (S.cut j A).push (W.lower h) = S.cut i A := (r.hk.cut A).onto h same
  rw [fixed j, fixed i, ← Subobject.push_comp, eq, Subobject.push_comp, surj]

lemma cut_tail (i d) : r.stack.cut i (.tail d) = r.win.tail i d := by
  rw [r.foreign_pull _ _ rfl, r.hk.tail, r.tail]

lemma strict_high {F} (hi : High i (F.image (surcharge μ a s))) :
    r.stack.strict i F = (S.strict i (F.image (surcharge μ a s))).pull (r.f i) := by
  unfold Stack.strict
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A F _ ih =>
    rw [Finset.image_insert] at hi ⊢
    obtain ⟨hA, hF⟩ := high_insert.mp hi
    rw [Finset.inf_insert, Finset.inf_insert, Subobject.pull_inf, r.cut_high i A hA, ih hF]

/-- High through surcharges, the new strict prices are as desired. -/
lemma price_high {F} (hi : High i (F.image (surcharge μ a s))) :
    colen len (r.stack.strict i F) =
      r.win.weight * i.m * bill τ r.stack.width F := by
  have := r.mono i
  change size (S.vanish i μ a s) - size (r.stack.strict i F) =
    W.weight * ((S.width μ - s) / S.width μ) * i.m * bill τ (reduced S.width μ s) F
  rw [← size_push_of_mono (r.f i), r.strict_high hi, Subobject.push_pull, r.image,
    r.hk.squeeze a r.hs r.lt (r.lim _) (r.sz _) hi]
  ring

/-- To see openness through the *original* cost, compare with the
intersection with that tail, high first. In the reduced width bill,
the tail implies the original test, so adding the test to the tail
costs nothing. -/
lemma cut (A) : IsCut r.stack A where
  lower h := r.cut_lower h A
  onto h same := r.cut_onto h same A
  through i := by
    let F := ({Test.tail A.cost} : Finset (Test (Cp p) M))
    let G := insert (.tail A.cost) ({A} : Finset _)
    have bill_eq : bill τ r.stack.width G = bill τ r.stack.width F := by
      rw [bill_insert_tail, bill_tail]
      simp
    have sub : F ⊆ G := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)
    obtain ⟨j, u, same, hi⟩ := high_exists i (G.image (surcharge μ a s))
    have eq : r.stack.strict j G = r.stack.strict j F := by
      apply eq_of_le_of_size_eq (r.stack.strict_anti _ sub)
      have col : colen len (r.stack.strict j G) = colen len (r.stack.strict j F) := by
        rw [r.price_high hi, r.price_high (hi.subset (Finset.image_mono _ sub)), bill_eq]
      exact sub_right_injective col
    have cut := inf_eq_left.mp (show r.stack.cut j (.tail A.cost) ⊓ r.stack.cut j A =
        r.stack.cut j (.tail A.cost) from by
      simpa only [F, G, Stack.strict, Finset.inf_insert, Finset.inf_singleton] using eq)
    rw [← r.cut_tail, ← r.cut_onto u same, ← r.cut_onto u same A]
    exact Subobject.push_mono _ cut

lemma tuned : Tuned τ r.stack where
  cut := r.cut
  tail := r.cut_tail
  lengths i F h := by
    have codim {X : C} (A : Subobject X) : colen len A = dirDist ⊤ A := by
      rw [dirDist, size_top, top_inf_eq]; rfl
    obtain ⟨j, u, same, hi⟩ := high_exists i (F.image (surcharge μ a s))
    have := r.win.epi u
    rw [same, ← r.price_high hi, codim, codim,
      ← dirDist_pull_of_epi (r.win.lower u), pull_strict r.cut u same h, Subobject.pull_top]

def trim : Trim S τ μ a s where
  U := r.win
  wt := rfl
  T := r.stack
  width := rfl
  tuned := r.tuned
  f := r.f
  mono := r.mono
  low h := (r.natural h).symm
  image := r.image
  tail := r.tail
  maps := r.maps
  high := r.cut_high
  foreign i A h := by rw [r.foreign_pull i A h, Subobject.push_pull]

end Root
end Vanishing
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
