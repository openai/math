module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter

open Canvas

variable {K : Type} [Fintype K] {P : K → Pencil}
   {a b c : K → ℚ} {X Y Z : Rectangle K}
   {f g : ℕ → Sec P}

/-- Width rate of a sequence of homogeneous sections. -/
structure Girth (f : ℕ → Sec P) (a : K → ℚ) : Prop where
  nn : 0 ≤ a
  pure : ∀ᶠ n in atTop, (f n).Pure (degrees P a n)

lemma deg_plus (P : K → Pencil) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ n in atTop, degrees P (a+b) n = degrees P a n + degrees P b n := by
  filter_upwards [eventually_degrees P ha, eventually_degrees P hb,
    eventually_degrees P (add_nonneg ha hb)] with n ha hb he
  ext
  rw [← Nat.cast_inj (R:=ℝ)]
  simp only [he, Pi.add_apply, Nat.cast_add, Rat.cast_add, ha, hb]
  ring

lemma Girth.mul (hf : Girth f a) (hg : Girth g b) :
    Girth (f*g) (a+b) := by
  refine ⟨add_nonneg hf.nn hg.nn, ?_⟩
  filter_upwards [hf.pure, hg.pure, deg_plus P hf.nn hg.nn] with n hf hg h
  rw [h]; exact hf.mul hg

omit [Fintype K] in
@[simp] lemma deg_zero (P : K → Pencil) (n) : degrees P 0 n = 0 := by
  ext; simp [degrees, Pencil.power]

omit [Fintype K] in
lemma Girth.one : Girth (P:=P) 1 0 := by
  refine ⟨le_rfl, Eventually.of_forall fun n => ?_⟩
  rw [deg_zero]; exact Sec.pure_one _

/-- Restricted multiplication matrix between the boxes at `a` and `b`. -/
def ink (a b : K → ℚ) (f : ℕ → Sec P) (n) : Matrix (Box P b n) (Box P a n) Qbar :=
  .of fun i j =>
    (Sec.ofMon P (mon P (degrees P a n) j) * f n).coeff (mon P (degrees P b n) i)

lemma ink_add (a b : K → ℚ) (f g : ℕ → Sec P) :
    ink a b (f+g) = ink a b f + ink a b g := by ext; simp [ink, mul_add]

lemma ink_congr (a b : K → ℚ) (h : f =ᶠ[atTop] g) :
    ∀ᶠ n in atTop, ink a b f n = ink a b g n := by
  filter_upwards [h] with n h
  unfold ink;rw [h]

variable [DecidableEq K]

lemma ink_mulVec (a b : K → ℚ) (f : ℕ → Sec P) (n z) :
    (ink a b f n).mulVec z =
      restrict P (degrees P b n) (inflate P (degrees P a n) z * f n) := by
  ext
  simp [Matrix.mulVec, dotProduct, ink, inflate_def, Finset.sum_mul, mul_comm (z _)]

lemma Girth.inflate (hf : Girth f (b-a)) (ha : 0 ≤ a) :
    ∀ᶠ n in atTop, ∀z, inflate P (degrees P b n) ((ink a b f n).mulVec z) =
      inflate P (degrees P a n) z * f n := by
  filter_upwards [deg_plus P ha hf.nn, hf.pure] with n h hn z
  rw [ink_mulVec, inflate_restrict]
  rw [add_sub_cancel] at h; rw [h]
  exact (pure_inflate _ _ _).mul hn

variable (u : Factorial) (F : Level)

/-- Matrix action well-defined on the rooms. -/
structure Ready (X Y : Rectangle K) (f : ℕ → Sec P) : Prop where
  src : (std X.1).Valid F
  dst : (std Y.1).Valid F
  inkBound : MatBound ((cv u F).scale K) F (std Y.1-std X.1) (ink X.2 Y.2 f)

open Classical in
/-- Tape arrow. Zero fallback ensures unchanged by eventually equal inputs. -/
def stamp (X Y : Rectangle K) (f : ℕ → Sec P) : tape P u F X ⟶ tape P u F Y :=
  if Ready u F X Y f then roomMap _ _ F _ _ (ink X.2 Y.2 f) else 0

variable {u F}

lemma Ready.stamp_eq (h : Ready u F X Y f) :
    stamp u F X Y f = roomMap _ _ F _ _ (ink X.2 Y.2 f) := _root_.ite_eq_left h

omit [DecidableEq K] in
lemma Ready.congr (h : Ready u F X Y f) (e : f =ᶠ[atTop] g) : Ready u F X Y g :=
  ⟨h.src, h.dst, h.inkBound.congr (u.toFilter_le (ink_congr _ _ e))⟩

lemma stamp_congr (e : f =ᶠ[atTop] g) :
    stamp u F X Y f = stamp u F X Y g := by
  by_cases h : Ready u F X Y f
  · rw [h.stamp_eq, (h.congr e).stamp_eq]
    exact roomMap_congr h.src h.dst h.inkBound (u.toFilter_le (ink_congr _ _ e))
  · rw [stamp, stamp, _root_.ite_eq_right h, _root_.ite_eq_right (fun k => h (k.congr e.symm))]

lemma short_tape (hn : ¬ 0 ≤ X.2) : IsZero (tape P u F X) := by
  rw [← len_eq_zero, tape_len]
  exact le_antisymm (not_lt.mp fun h => hn fun i => (Rectangle.vol_pos.mp h).2 i |>.le) X.vol_nonneg

lemma Ready.stamp_mono (h : Ready u F X Y f) (d : Girth f (Y.2-X.2))
    (hne : ∀ᶠ n in atTop, f n ≠ 0) : Mono (stamp u F X Y f) := by
  by_cases hn : 0 ≤ X.2
  · rw [h.stamp_eq]
    apply mono_roomMap h.src h.dst h.inkBound
    apply u.toFilter_le
    filter_upwards [hne, d.inflate hn] with n hne dn x y he
    apply inflate_injective
    apply mul_right_cancel₀ hne
    rw [← dn, ← dn, he]
  · exact ⟨fun _ _ _ => (short_tape hn).eq_of_tgt _ _⟩

lemma Ready.stamp_comp (h : Ready u F X Y f) (d : Girth f (Y.2-X.2)) (k : Ready u F Y Z g) :
    stamp u F X Y f ≫ stamp u F Y Z g = stamp u F X Z (f*g) := by
  classical
  by_cases hn : 0 ≤ X.2
  swap; · exact (short_tape hn).eq_of_src _ _
  have hm := (k.inkBound.mul h.inkBound ((cv u F).coords P Y.2).slow).mono
    (sub_add_sub_cancel ..).le
  have e : ∀ᶠ n in u.f,
      ink Y.2 Z.2 g n * ink X.2 Y.2 f n = ink X.2 Z.2 (f*g) n := by
    apply u.toFilter_le
    filter_upwards [d.inflate hn] with n dn
    apply Matrix.ext_of_mulVec_single; intro
    rw [← Matrix.mulVec_mulVec, ink_mulVec, dn, ink_mulVec, mul_assoc, Pi.mul_apply]
  have t : Ready u F X Z (f*g) := ⟨h.src, k.dst, hm.congr e⟩
  rw [h.stamp_eq, k.stamp_eq, t.stamp_eq, roomMap_comp h.src h.dst k.dst h.inkBound k.inkBound]
  exact roomMap_congr h.src k.dst hm e

lemma stamp_zero : stamp u F X Y (P:=P) 0 = 0 := by
  unfold stamp; split
  · rename_i h
    rw [show ink X.2 Y.2 (P:=P) 0 = 0 by ext; simp [ink]]
    exact roomMap_zero h.src h.dst
  · rfl

omit [DecidableEq K] in
lemma Ready.add (h : Ready u F X Y f) (k : Ready u F X Y g) : Ready u F X Y (f+g) :=
  ⟨h.src, h.dst, by rw [ink_add]; exact h.inkBound.add k.inkBound⟩

lemma Ready.stamp_add (h : Ready u F X Y f) (k : Ready u F X Y g) :
    stamp u F X Y (f+g) = stamp u F X Y f + stamp u F X Y g := by
  rw [(h.add k).stamp_eq, h.stamp_eq, k.stamp_eq, ink_add]
  exact roomMap_add h.src h.dst h.inkBound k.inkBound

lemma stamp_sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → Sec P}
    (h : ∀ i ∈ s, Ready u F X Y (f i)) :
    stamp u F X Y (∑ i ∈ s, f i) = ∑ i ∈ s, stamp u F X Y (f i) := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp [stamp_zero]
  obtain ⟨i, hi⟩ := hn
  have hz : Ready u F X Y (P:=P) 0 := by
    refine ⟨(h i hi).src, (h i hi).dst, ?_⟩
    rw [show ink X.2 Y.2 (P:=P) 0 = 0 by ext; simp [ink]]
    exact MatBound.zero
  classical
  clear i hi
  induction s using Finset.induction_on with
  | empty => simp [stamp_zero]
  | insert i s hi ih =>
    have ha := h i (Finset.mem_insert_self ..)
    have hb := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hs := Finset.sum_induction f (Ready u F X Y) (fun _ _ => Ready.add) hz hb
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha.stamp_add hs, ih hb]

lemma stamp_sum_le {ι : Type*} {s : Finset ι} {f : ι → ℕ → Sec P}
    (h : ∀ i ∈ s, Ready u F X Y (f i))
    {T : Subobject (tape P u F Y)}
    (k : ∀ i ∈ s, imageSubobject (stamp u F X Y (f i)) ≤ T) :
    imageSubobject (stamp u F X Y (∑ i ∈ s, f i)) ≤ T := by
  rw [stamp_sum h, ← Subobject.pull_proj_bot T, Subobject.pull_bot, Subobject.image_le_kernel_iff,
    Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i hi => by
    rw [← Subobject.image_le_kernel_iff, ← Subobject.pull_bot, Subobject.pull_proj_bot]
    exact k i hi

lemma stamp_one (p q : Pole) (a : K → ℚ) (hp : (std p).Valid F) (hq : (std q).Valid F)
    (hle : std p ≤ std q) :
    stamp u F (p, a) (q, a) (P:=P) 1 = roomIncl _ _ _ _ := by
  classical
  have he : ink a a (P:=P) 1 = 1 := by
    funext n
    apply Matrix.ext_of_mulVec_single; intro i
    rw [Pi.one_apply, Matrix.one_mulVec, ink_mulVec]
    simp
  have h : Ready u F (p, a) (q, a) (P:=P) 1 := by
    refine ⟨hp, hq, ?_⟩
    rw [he]; exact MatBound.one.mono (sub_nonneg.mpr hle)
  let : ∀ n, DecidableEq (((cv u F).coords P a) n) := fun n =>
    (inferInstance : DecidableEq (Box P a n))
  rw [h.stamp_eq, he]; exact roomMap_one hp hq hle

lemma stamp_id (hp : (std X.1).Valid F) :
    stamp u F X X (P:=P) 1 = 𝟙 _ :=
  (stamp_one X.1 X.1 X.2 hp hp le_rfl).trans (roomIncl_refl hp)

/-- Mixed images are respected by field enlargement. -/
lemma Descends.anchor {S : ∀ F, Subobject (tape P u F X)}
    (h : Descends S) (hf : ∀ᶠ F in atTop, Ready u F X Y f) :
    Descends (fun F => (S F).push (Mixed.stamp u F X Y f)) := by
  apply (h.stamp _ (hf.mono fun _ h => h.inkBound)).congr
  filter_upwards [hf] with F h
  rw [h.stamp_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Mixed
