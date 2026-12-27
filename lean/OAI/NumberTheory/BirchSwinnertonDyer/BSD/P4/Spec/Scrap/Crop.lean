module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Ticks

/-! # Finite decompositions through short stars -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap

open Rope CategoryTheory P3.Stars

abbrev Tiny := Slice.Test (base.Short (1/2))

lemma fits (P : Config) : base.Short (1/2) ≤ short P :=
  fun _ ha => ⟨ha.1,fun i hi => (ha.2 i hi).mono (by linarith [P.large])⟩

abbrev view (P : Config) (x : Tiny) := x.incl (fits P)
abbrev flash (P : Config) (x : BSDSpec.Ports.Test) := view P (rock x)

variable {P : Config}
variable (a : Test P)

section

variable (t : ℕ → ℝ) (r : ℝ)

def wind (i : ℕ) := a.wind i * Window.plateau (t i - t a.center - r) (t i - t a.center + r) 0.01

lemma wind_le (i : ℕ) : wind a t r i ≤ a.wind i :=
  fun _ => mul_le_of_le_one_right (Window.nonneg ..) (Window.plateau_le_one ..)

lemma wind_fixed (i : ℕ) (x) (h : |x - (t i - t a.center)| ≤ r) :
    wind a t r i x = a.wind i x := by
  rw [wind, Window.mul_apply, Window.plateau_one (by norm_num) _,mul_one]
  constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

lemma wind_pos (i : ℕ) (x) (h : 0 < wind a t r i x) :
    x ∈ Set.Ioo (t i - t a.center - r - 0.01) (t i - t a.center + r + 0.01) :=
  (Window.plateau_pos (by norm_num)).mp
    (pos_of_mul_pos_right h (Window.nonneg ..))

def small (hr : r ≤ 0.1) : Tiny :=
  ⟨⟨a.face, a.center, a.mem, fun i _ => wind a t r i⟩,
    ⟨Set.subset_univ _, fun _ => ⟨_,rfl⟩⟩,
    fun i _ => ⟨t i - t a.center - r - 0.01, t i - t a.center + r + 0.01, by linarith,
      fun _ _ h => Set.Ioo_subset_Icc_self (wind_pos _ _ _ i _ h)⟩⟩
lemma shrinks (hr) : a.Shrink (view P (small a t r hr)) :=
  ⟨⟨le_rfl,rfl,fun _ _ => wind_le a t r _⟩, rfl⟩

abbrev before := small a t 0.1 le_rfl
abbrev after := small a t 0.02 (by norm_num)

lemma to_after : a.Shrink (view P (after a t)) := shrinks ..
lemma to_before : a.Shrink (view P (before a t)) := shrinks ..

lemma close (x : Box ℕ Unit) (hx : x ∈ (after a t).1.mask) (i) (hi : i ∈ a.face) :
    |(x.t i - x.t a.center) - (t i - t a.center)| ≤ 0.03 := by
  rcases eq_or_ne i a.center with rfl|hne
  · norm_num
  have z : 0 < wind a t 0.02 i (x.t i - x.t a.center) :=
    lt_trans (add_pos (hx.1 i hi)
      (mul_pos (Real.exp_pos _) (hx.1 _ a.mem))) (hx.2 i ⟨hi,hne⟩)
  obtain ⟨h,k⟩ := wind_pos _ _ _ _ _ z
  rw [abs_le]
  constructor <;> linarith

lemma follows (b : Test P) (h : a ≤ b) :
    before a t ≤ after b t := by
  refine ⟨h.1,fun x hx => ?_⟩
  obtain ⟨p,w⟩ := h.2 ((to_after b t).le.2 hx)
  refine ⟨p,fun i hi => ?_⟩
  change x.a i + Real.exp (x.t a.center - x.t i) * x.a a.center <
    wind a t 0.1 i (x.t i - x.t a.center)
  rw [wind_fixed]
  · exact w i hi
  · obtain ⟨_,_⟩ := abs_le.mp (close b t x hx i (h.1 hi.1))
    obtain ⟨_,_⟩ := abs_le.mp (close b t x hx _ (h.1 a.mem))
    rw [abs_le]
    constructor <;> linarith

end

abbrev grid : Time.Ticks := ⟨0,0.01,by norm_num⟩
def code (t : ℕ → ℝ) (i : a.face) := grid.bin (t i - t a.center)

lemma span (i : a.face) :
    ∃ x y, ∀ t ∈ a.times, t i - t a.center ∈ Set.Icc x y := by
  rcases i with ⟨i,hi⟩
  rcases eq_or_ne i a.center with rfl|hne
  · exact ⟨0,0,fun _ _ => by simp⟩
  obtain ⟨x,y,_,h⟩ := a.2.2 i ⟨hi,hne⟩
  exact ⟨x,y,fun _ ht => h () _ (ht i ⟨hi,hne⟩)⟩

lemma keys_finite : (code a '' a.times).Finite := by
  choose x y h using span a
  apply (Set.Finite.pi' fun i => Set.finite_Icc (grid.bin (x i)) (grid.bin (y i))).subset
  rintro _ ⟨t,ht,rfl⟩
  exact fun i => ⟨grid.bin_mono (h i t ht).1,grid.bin_mono (h i t ht).2⟩

def Key := ↥(code a '' a.times)
instance : Fintype (Key a) := (keys_finite a).fintype

variable {a} (k : Key a)

def zone := {t | code a t = k.1}
def moment := k.2.choose
abbrev tiny := after a (moment k)
abbrev glass := rock.symm (tiny k)

lemma tiled : IsSector a.face (zone k) := by
  unfold zone
  simp_rw [funext_iff,code,grid.bin_eq,_root_.Set.ofPred_forall]
  exact IsSector.iInter fun i => IsSector.Ico i.2 a.mem _ _

lemma glaze : a.Clip (flash P (glass k)) (zone k) := by
  refine ⟨to_after .., tiled k, fun t ht i hi => wind_fixed _ _ _ _ _ ?_⟩
  have he := congrFun (show code a t = k.1 from ht) ⟨i,hi.1⟩
  have hm := congrFun (show code a (moment k) = k.1 from k.2.choose_spec.2) ⟨i,hi.1⟩
  obtain ⟨u,v⟩ := grid.bin_eq.mp he
  obtain ⟨u',v'⟩ := grid.bin_eq.mp hm
  have : grid.h = 0.01 := rfl
  rw [this] at v v'
  dsimp only at u u' v v'
  rw [abs_le]
  constructor <;> linarith!

variable {C : Type*} [Category* C] [Preadditive C]

lemma sum_glass (X : Sys P C) (l : X.Laws) (a : Test P) :
    ∑ k : Key a, X.arr (glaze k).le ≫ X.inv (glaze k) = 𝟙 _ := by
  simp_rw [l.arr_inv]
  refine ((l.proj a).biUnion (fun k _ => tiled k) ?_).symm.trans ?_
  · intro k _ j _ ne
    exact Set.disjoint_left.mpr fun t (ht : code a t = k.1) (hj : code a t = j.1) =>
      ne (Subtype.ext (ht.symm.trans hj))
  · exact l.cut_eq_id (.biUnion fun k _ => tiled k) fun t ht =>
      Set.mem_iUnion₂.mpr ⟨⟨_,t,ht,rfl⟩,Finset.mem_univ _,rfl⟩

variable {b : Test P} (h : a ≤ b) (k : Key b)

abbrev forward (a : Test P) := rock.symm (before a (moment k))

include h in
lemma leads : forward k a ≤ glass k :=
  rock.symm.monotone (follows a (moment k) b h)

lemma first : a.Shrink (flash P (forward k a)) := to_before ..

lemma flash_mono (P : Config) : Monotone (flash P) :=
  fun _ _ h => rock.monotone h

lemma sum_restrict (X : Sys P C) (l : X.Laws) :
    X.arr h = ∑ k : Key b,
      X.arr (first (a := a) k).le ≫ X.arr (flash_mono P (leads h k)) ≫ X.inv (glaze k) := by
  calc
    _ = X.arr h ≫ ∑ k : Key b, X.arr (glaze k).le ≫ X.inv (glaze k) := by
      rw [sum_glass X l, Category.comp_id]
    _ = _ := by
      simp only [Preadditive.comp_sum, l.arr_arr_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap
