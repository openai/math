module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Glyph

/-! # Section differential -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec

open P3.Paired Depth Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Shore

variable {R : P2.Realization}

variable {X : ℤ → Shore R}
variable {t u v : ℝ} {p q r : Profile}

section
variable (x : Blocks X)

def δ : Blocks X :=
  x - Blocks.basic X

def dB (i : ℤ) : (banks X).term i ⟶ (banks X).term (i+1) :=
  (x.map (betti R ⋙ fog R)).d (banks X).sum i

lemma dB_beat (i) :
    dB x i = (banks X).beat (banks X)
      (fun s n => (fog R).map (x.get s n).betti) i := by
  have e : (x.map (betti R ⋙ fog R)).get =
      fun s n => (fog R).map (x.get s n).betti :=
    funext fun s => funext fun n => Blocks.map_get ..
  rw [← e]; rfl

lemma dB_basic (i) :
    dB (Blocks.basic X) i = (banks X).d0 i := by
  unfold dB Slots.d0
  rw [Blocks.map_basic]
  rfl

lemma dB_δ (i) :
    dB (δ x) i = dB x i - (banks X).d0 i := by
  rw [← dB_basic]
  unfold dB δ
  rw [Blocks.map_sub, Blocks.sub_d]

lemma dB_sq (h : IsDiff x) (i) : dB x i ≫ dB x (i+1) = 0 :=
  (h.map _).d_sq ..

lemma whole_dB (i) : Whole (dB x i) := by
  rw [dB_beat]
  exact (int_banks X).beat (int_banks X) (fun _ _ => whole_fog _) i

end

/-- All blocks of the horizontal differential (or other block
family, e.g. the deviation) admit section crossings. -/
structure Admits (x : Blocks X) (t : ℝ) (p : Profile) (u : ℝ) (q : Profile) : Prop where
  pay (s : Tag) (n : ℤ) : (x.get s n).Pays t (p n) u (q (s.dst n))

namespace Admits

variable {x y : Blocks X} (h : Admits x t p u q)

lemma basic (X : ℤ → Shore R) (l : t ≤ u) (m : Profile.Below p q) :
    Admits (Blocks.basic X) t p u q where
  pay s n := by
    cases s
    · exact .zero
    · exact .zero
    · exact .zero
    · exact .id _ l (m n)

include h

lemma add (k : Admits y t p u q) :
    Admits (x+y) t p u q where
  pay s n := by rw [Blocks.add_get]; exact (h.pay s n).add (k.pay s n)

lemma sub (k : Admits y t p u q) :
    Admits (x-y) t p u q where
  pay s n := by rw [Blocks.sub_get]; exact (h.pay s n).sub (k.pay s n)

lemma to_dev (l : t ≤ u) (m : Profile.Below p q) :
    Admits (δ x) t p u q :=
  h.sub (.basic X l m)

omit h in
lemma of_dev (k : Admits (δ x) t p u q)
    (l : t ≤ u) (m : Profile.Below p q) :
    Admits x t p u q := by
  simpa only [δ, sub_add_cancel] using k.add (.basic X l m)

lemma pre (l : v ≤ t) (m : Profile.Below r p) :
    Admits x v r u q where
  pay s n := (h.pay s n).mono l (m _) le_rfl (.refl _)

lemma post (l : u ≤ v) (m : Profile.Below q r) :
    Admits x t p v r where
  pay s n := (h.pay s n).post l (m _)

/-- Mixed differential from Γ to Γ. -/
def dΓ (i : ℤ) : (waves X t p).term i ⟶ (waves X u q).term (i+1) :=
  (waves X t p).beat (waves X u q)
    (fun s n => (fog R).map (h.pay s n).sectionMap) i

@[reassoc] lemma dΓ_inc (i) :
    h.dΓ i ≫ inc X u q (i+1) =
      inc X t p i ≫ dB x i := by
  rw [dB_beat]
  apply Slots.beat_square
  intro s n
  rw [← Functor.map_comp, (h.pay s n).sectionMap_β, Functor.map_comp]

lemma dΓ_eq (i) :
    h.dΓ i =
      inc X t p i ≫ dB x i ≫ ((bord X u q).seat (i+1)).fst := by
  rw [← assoc, ← h.dΓ_inc, ← bord_seat_inl, assoc, SumFrame.inl_fst, comp_id]

@[reassoc] lemma dΓ_dΓ (hx : IsDiff x) (k : Admits x u q v r) (i) :
    h.dΓ i ≫ k.dΓ (i+1) = 0 := by
  rw [← cancel_mono (inc X v r _), assoc, dΓ_inc, dΓ_inc_assoc, dB_sq x hx, zero_comp, comp_zero]

lemma whole_dΓ (i) : Whole (h.dΓ i) :=
  (int_waves ..).beat (int_waves ..) (fun _ _ => whole_fog _) i

@[reassoc] lemma accrue_dΓ (l : v ≤ t) (m : Profile.Below r p) (i) :
    accrue X l m i ≫ h.dΓ i = (h.pre l m).dΓ i := by
  rw [← cancel_mono (inc X u q _), assoc, dΓ_inc, accrue_inc_assoc, dΓ_inc]

@[reassoc] lemma dΓ_accrue (l : u ≤ v) (m : Profile.Below q r) (i) :
    h.dΓ i ≫ accrue X l m (i+1) = (h.post l m).dΓ i := by
  rw [← cancel_mono (inc X v r _), assoc, accrue_inc, dΓ_inc, dΓ_inc]

lemma dΓ_dev (l : t ≤ u) (m : Profile.Below p q) (i) :
    (h.to_dev l m).dΓ i =
      h.dΓ i - (waves X t p).d0 i ≫ accrue X l m (i+1) := by
  rw [← cancel_mono (inc X u q _), dΓ_inc, dB_δ, comp_sub, sub_comp, dΓ_inc,
    assoc, accrue_inc, inc_d0]

lemma charge_dΓ (a : ℝ) (hx : Weather X)
    (hp : Profile.Tidy p) (hq : Profile.Tidy q)
    (k : ChargedLo a (dB x)) :
    ChargedLo a h.dΓ := by
  rw [funext h.dΓ_eq]
  exact (hx.inc t hp).start0 (k.then0 ((hx.bord_seat u hq).fst.plus 1))

end Admits

/-- A strictly priced perturbation of the Betti pivot,
at our uniform delay 1. -/
structure Tempo (x : Blocks X) : Prop where
  weather : Weather X
  charge (s : Tag) :
    ChargedLo 1 (fun n => (fog R).map ((δ x).get s n).betti)

namespace Tempo

variable {x : Blocks X} (h : Tempo x)
include h

lemma dev : ChargedLo 1 (dB (δ x)) :=
  let w := h.weather.banks.easy
  (w.beat w h.charge).congr fun i => (dB_beat _ i).symm

lemma sub : ChargedLo 1 (fun i => dB x i - (banks X).d0 i) :=
  h.dev.congr (dB_δ x)

lemma dB : ChargedLo 0 (dB x) :=
  ((h.sub.weaken zero_le_one).add h.weather.banks.easy.d0).congr fun _ => sub_add_cancel _ _

lemma dΓ (k : Admits x t p u q)
    (hp : Profile.Tidy p) (hq : Profile.Tidy q) :
    ChargedLo 0 k.dΓ :=
  k.charge_dΓ _ h.weather hp hq h.dB

lemma dΓ_dev (k : Admits (δ x) t p u q)
    (hp : Profile.Tidy p) (hq : Profile.Tidy q) :
    ChargedLo 1 k.dΓ :=
  k.charge_dΓ _ h.weather hp hq h.dev

end Tempo

/-! ## Raising the target profile -/

/-- Lane shift at each tag is injective. -/
lemma injective_dst (s : Tag) : Function.Injective (s.dst : ℤ → ℤ) := by
  cases s <;> intro i j h <;> simpa using h

def Along (x : Blocks X) (t u : ℝ) : Prop :=
  ∀ s n, (x.get s n).Reaches t u

namespace Along
variable {x y : Blocks X}

lemma basic (h : t ≤ u) : Along (Blocks.basic X) t u := by
  intro s n
  cases s
  · exact .zero
  · exact .zero
  · exact .zero
  · exact .id _ h

lemma add (h : Along x t u) (k : Along y t u) : Along (x+y) t u := by
  intro s n
  rw [Blocks.add_get]
  exact (h s n).add (k s n)

lemma of_dev (h : Along (δ x) t u) (k : t ≤ u) : Along x t u := by
  simpa only [δ, sub_add_cancel] using h.add (.basic k)

lemma mono (h : Along x t u) {t' u'} (l : t' ≤ t) (r : u ≤ u') :
    Along x t' u' :=
  fun _ _ => (h _ _).mono l r

/-- Given uniform clearance to a fixed target cutoff, find
finite meromorphic pole bounds at target lanes. -/
lemma admits (h : Along x t u) (p : Profile) :
    ∃ q, Admits x t p u q := by
  choose b hb using fun s n => (x.get s n).spends (p n)
  let c (i : ℤ) (s : Tag) := b s (Function.invFun s.dst i)
  let q (i : ℤ) := Finset.univ.sup' Finset.univ_nonempty (c i)
  refine ⟨q, ⟨fun s n => ⟨h s n, ?_⟩⟩⟩
  have le : c (s.dst n) s ≤ q (s.dst n) :=
    Finset.le_sup' _ (Finset.mem_univ s)
  unfold c at le
  rw [Function.leftInverse_invFun (injective_dst s)] at le
  exact (hb s n).mono (.refl _) (.of_le le)

end Along

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
