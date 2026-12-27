module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Bootstrap.Bootstrap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.BitTest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.DigitBall
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Splitting

/-!
# Caging by digit balls

Entropy tools in the language of finite modulus tests. We need privacy
subobjects only at a single modulus. The size (in bits) divided by
`bits m` gives their privacy width.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Masks.Cage
open P2 Realization P3 CoeffMod SharedCat Probe Stone RAb Bootstrap

variable {R : Realization} {m : ℕ} [NeZero m]

section
variable {X Y : R.TestCat 2} {A : Subobject X} {B : Subobject Y}
variable {U : R.sat.C} {x : X.obj U} {y : Y.obj U}

abbrev part (A : Subobject X) : X.obj.Part := (R.ambient A).part

lemma part_inf (A B : Subobject X) : part (A ⊓ B) = part A ⊓ part B := by
  simp [part, Subobject.part_inf]

lemma part_image (f : X ⟶ Y) :
    part (imageSubobject f) = Part.image ⊤ f.hom := by
  simp [part, Subobject.part_image]

lemma part_mem_img (f : X ⟶ Y) (le : imageSubobject f ≤ B)
    (x : X.obj U) : part B (f.hom x) := by
  apply Subobject.part_mono (R.ambient.monotone le)
  rw [ambient_image, Subobject.part_image]
  exact Part.mem_image _ trivial

lemma part_kernel (f : X ⟶ Y) :
    part (kernelSubobject f) x ↔ f.hom x = 0 := by
  simp [part, Subobject.part_kernel]

lemma part_mem_pull (f : X ⟶ Y) :
    part (B.pull f) x ↔ part B (f.hom x) := by
  simp [part, Subobject.part_pull]

lemma part_mem_of_le {A' : Subobject X} (le : A ≤ A') (hx : part A x) : part A' x :=
  Subobject.part_mono (R.ambient.monotone le) hx

lemma part_mem_sub {y : X.obj U} (hx : part A x) (hy : part A y) : part A (x-y) :=
  (R.ambient _).isGroup_part.sub hx hy

end

variable {D E : R.Rect} {U : R.sat.C} {r s : ℝ}

/-! ## Digit balls -/

variable (R m)

abbrev wt (D : R.Rect) := (R.bitTest m).obj (R.rectW.obj D)
abbrev incl {D E : R.Rect} (h : D ≤ E) : wt R m D ⟶ wt R m E :=
  (R.bitTest m).map (Box.inc R.rectW h)

def ball (D : R.Rect) (r : ℝ) : (wt R m D).obj.Part :=
  (R.digitBall D m r).preimage (R.evalRect (cyc m) D).hom

lemma ball_eq (D : R.Rect) (r) :
    ball R m D r = ((⊤ : R.B.up.Privacy).mbox R.q.up m ⌊r⌋₊).preimage (R.bitEmbed m D) := by
  rw [ball, digitBall_top, ← Part.preimage_comp]
  rfl

lemma ball_mono (D : R.Rect) : Monotone (ball R m D) :=
  fun _ _ le => Part.preimage_mono _ (R.digitBall_mono _ _ le)

lemma ball_add (D : R.Rect) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ball R m D r + ball R m D s ≤ ball R m D (r+s) := by
  rw [ball, ball, ← Part.preimage_add]
  exact Part.preimage_mono _ (R.digitBall_add _ _ hr hs)

lemma ball_neg (D : R.Rect) (r) : -ball R m D r = ball R m D r := by
  simp [ball, ← Part.preimage_neg]

lemma ball_large (D : R.Rect) (hr : m ≤ r) : ball R m D r = ⊤ := by
  rw [ball, digitBall_large R D m ((Nat.le_floor hr).trans (Nat.le_succ _)), Part.preimage_top]

variable {R m}

lemma ball_sub (hr : 0 ≤ r) (hs : 0 ≤ s) {x y : (wt R m D).obj U}
    (hx : ball R m D r x) (hy : ball R m D s y) : ball R m D (r+s) (x-y) := by
  apply ball_add R m D hr hs
  simpa [sub_eq_add_neg, ball_neg] using Part.mem_sub hx hy

lemma ball_incl (le : D ≤ E) (x : (wt R m D).obj U) (r) :
    ball R m E r ((incl R m le).hom x) ↔ ball R m D r x := by
  have : (ball R m E r).preimage (incl R m le).hom = ball R m D r := by
    rw [ball_eq, ← Part.preimage_comp, incl, inc_bitEmbed, ball_eq]
  rw [← this]
  rfl

lemma digitCost_bound (f : R.rectW.obj D ⟶ R.rectW.obj E)
    {a r s : ℝ}
    (hr : ∀ {U} (x : (wt R m D).obj U), ball R m D r x →
      Pay a (fun g => ball R m E s (((R.bitTest m).map f).hom ((wt R m D).obj.res g x)))) :
    R.digitCost (R.readLabel f) m r s ≤ ENNReal.ofReal a := by
  rw [digitCost, ← Part.image_preimage_of_epi (R.digitBall D m r) (R.evalRect (cyc m) D).hom,
    h_image, ← Part.preimage_comp, readLabel_app, ← evalRect_read, Part.preimage_comp]
  exact h_le fun _ _ hx => (hr _ hx).2

/-! ## Privacy cuts -/

structure Says (A : Subobject (wt R m D)) (a : R.B.up.Privacy) : Prop where
  lo : R.q.up ≤ a
  hi : a ≤ R.field D
  put : R.bitPut m A = a.group R.q.up (cyc m)

def Known (A : Subobject (wt R m D)) : Prop := ∃ a, Says A a

variable {A B : Subobject (wt R m D)} {a b : R.B.up.Privacy}

lemma Says.inf (ha : Says A a) (hb : Says B b) : Says (A ⊓ B) (a ⊓ b) where
  lo := le_inf ha.lo hb.lo
  hi := inf_le_of_left_le ha.hi
  put := by rw [bitPut_inf, ha.put, hb.put, Privacy.group_inf hb.lo]

lemma Known.inf (ha : Known A) (hb : Known B) : Known (A ⊓ B) :=
  ⟨_,ha.choose_spec.inf hb.choose_spec⟩

lemma Says.width (ha : Says A a) (m1 : 1 < m) : a.Width R.q.up (size A / bits m) := by
  obtain ⟨w,hw⟩ := (R.field_width D).exists_of_le ha.hi
  have hm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast m1.le)
  rw [size_bitPut, ha.put, hw.esize_group, show Nat.card (cyc m) = m from Nat.card_zmod m,
    ENNReal.toReal_ofReal (mul_nonneg hw.nonneg hm), mul_div_assoc, ← bits,
    mul_div_cancel_right₀ _ (bits_pos m m1).ne']
  exact hw

lemma Says.image_part (ha : Says A a) :
    (part A).image (R.bitEmbed m D) = (a.group R.q.up (cyc m)).part := by
  rw [← ha.put, bitPut, Subobject.part_push]

lemma Says.image_ball (ha : Says A a) (r) :
    (part A ⊓ ball R m D r).image (R.bitEmbed m D) = a.mbox R.q.up m ⌊r⌋₊ := by
  rw [ball_eq, Part.image_inf_preimage, ha.image_part, inf_comm]
  exact (Privacy.box_eq_inf_group ha.lo _).symm

private lemma h_embed (X Y : (wt R m D).obj.Part) :
    h X Y = h (X.image (R.bitEmbed m D)) (Y.image (R.bitEmbed m D)) := by
  rw [h_image, Part.preimage_image_of_mono]

private lemma pay_decompose (X Y : (wt R m D).obj.Part) {z : (wt R m D).obj U}
    {c : ℝ} (hc : 0 ≤ c) (hh : (X + Y).cost z ≤ ENNReal.ofReal c) :
    Pay c (fun f => ∃ x, X x ∧ Y ((wt R m D).obj.res f z - x)) := by
  rw [← add_zero c]
  apply Pay.bind (p := fun f => (X + Y) ((wt R m D).obj.res f z)) ⟨hc,hh⟩
  intro V f hf
  rw [Part.add_apply] at hf
  apply Pay.of_loc (hf.mono ?_)
  rintro W g ⟨x,y,hx,hy,e⟩
  exact ⟨x,hx,by rw [Pre.res_comp, ← e, add_sub_cancel_left]; exact hy⟩

/-- Split at a larger radius. Cost proportional to the size of the
first summand; no need for control of the full ambient wire width. -/
lemma split (m1 : 1 < m) (ha : Known A) (hb : Known B)
    (hr : 0 < r) (hs : 4*r ≤ s) {z : (wt R m D).obj U}
    (hz : (part A + part B) z) (hzr : ball R m D r z) :
    Pay (4*(size A / bits m)*(r/s)) (fun f => ∃ x,
      (part A ⊓ ball R m D s) x ∧
      (part B ⊓ ball R m D s) ((wt R m D).obj.res f z - x)) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hw := ha.width m1
  have hw0 := hw.nonneg
  have hs' : 0 < s := by linarith
  apply pay_decompose _ _ (by positivity)
  refine (cost_le_h _ (A := (part A + part B) ⊓ ball R m D r) ⟨hz,hzr⟩).trans ?_
  rw [h_embed, Part.image_add, ha.image_ball, hb.image_ball, ball_eq,
    Part.image_inf_preimage, Part.image_add, ha.image_part, hb.image_part, inf_comm]
  have f := Nat.floor_le hr.le
  have g := (Nat.lt_floor_add_one s).le
  have small : 4*⌊r⌋₊ ≤ ⌊s⌋₊+1 := by
    exact_mod_cast (show (4:ℝ)*⌊r⌋₊ ≤ ⌊s⌋₊+1 by linarith)
  apply (hw.split_mbox_small hb.lo _ small).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  gcongr

/-- Tighten a wire witness without changing its read. The cost only sees
the smaller size after reading. -/
lemma tighten (m1 : 1 < m) {X : R.TestCat 2} (p : wt R m D ⟶ X)
    (ha : Known A) (hk : Known (kernelSubobject p)) (hr : 0 < r) (hs : 0 < s)
    {z : (wt R m D).obj U} (hz : part A z) (hzr : ball R m D r z) :
    Pay (size (A.push p) / bits m * Real.log (1 + r/s))
      (fun f => ∃ x, ball R m D s x ∧ p.hom x = X.obj.res f (p.hom z)) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hk
  have hw := (ha.width m1).sub_inf ((ha.inf hb).width m1) hb.lo
  rw [← sub_div, ← size_inf_add_size_push p A, add_sub_cancel_left] at hw
  have hw0 := hw.nonneg
  apply (pay_decompose (part A ⊓ ball R m D s) (part (kernelSubobject p)) (z := z)
    (mul_nonneg hw0 (Real.log_nonneg (by simp; positivity))) ?_).map
  · rintro V f ⟨x,hx,he⟩
    rw [part_kernel, p.hom.app_sub, sub_eq_zero, ← p.hom.natural] at he
    exact ⟨x,hx.2,he.symm⟩
  refine (cost_le_h _ (A := part A ⊓ ball R m D r) ⟨hz,hzr⟩).trans ?_
  rw [h_embed, Part.image_add, ha.image_ball, ha.image_ball, hb.image_part]
  apply (hw.shrink_mbox_mod hb.lo ..).trans
  apply ENNReal.ofReal_le_ofReal
  have f := Nat.floor_le hr.le
  have g := (Nat.lt_floor_add_one s).le
  gcongr

/-! ## Crossings -/

lemma says_image_incl (le : D ≤ E) : Says (imageSubobject (incl R m le)) (R.field D) :=
  ⟨R.q_le_field D, R.field_mono le, R.bitPut_image m le⟩

lemma shrink (m1 : 1 < m) (hr : 0 < r) (hs : 0 < s)
    {z : (wt R m D).obj U} (hz : ball R m D r z) :
    Pay (len (wt R m D) / bits m * Real.log (1+r/s))
      (fun f => ball R m D s ((wt R m D).obj.res f z)) := by
  have ha := says_image_incl (m := m) (le_refl D)
  simp [incl, Box.inc] at ha
  rw [← Subobject.push_top, Subobject.push_id] at ha
  have hw := ha.width m1
  rw [size_top] at hw
  have := hw.nonneg
  refine ⟨mul_nonneg hw.nonneg (Real.log_nonneg (by simp; positivity)),
    (cost_le_h _ hz).trans ?_⟩
  have e := ha.image_ball
  simp [part] at e
  rw [h_embed, e, e]
  apply (hw.shrink_mbox ..).trans
  apply ENNReal.ofReal_le_ofReal
  have f := Nat.floor_le hr.le
  have g := (Nat.lt_floor_add_one s).le
  gcongr

lemma known_image_incl (le : D ≤ E) : Known (imageSubobject (incl R m le)) :=
  ⟨_,says_image_incl _⟩

lemma Known.pull {A : Subobject (wt R m E)} (ha : Known A) (le : D ≤ E) :
    Known (A.pull (incl R m le)) := by
  obtain ⟨a,ha⟩ := ha
  have hz := (says_image_incl le).inf ha
  exact ⟨_,hz.lo,inf_le_left,by rw [← R.bitPut_push m le, Subobject.push_pull]; exact hz.put⟩

/-- Crossing: inclusion followed by projection. -/
def Cross (p : wt R m D ⟶ wt R m E) : Prop :=
  ∃ (F : R.Rect) (d : D ≤ F) (e : E ≤ F) (q : wt R m F ⟶ wt R m E),
    incl R m e ≫ q = 𝟙 _ ∧ Known (kernelSubobject q) ∧ incl R m d ≫ q = p

variable {p : wt R m D ⟶ wt R m E}

lemma Cross.known (h : Cross p) : Known (kernelSubobject p) := by
  obtain ⟨F,d,_,q,_,hk,rfl⟩ := h
  rw [← Subobject.pull_bot, Subobject.pull_comp, Subobject.pull_bot]
  exact hk.pull d

lemma Cross.round (h : Cross p) (m1 : 1 < m)
    (hr : 0 < r) (hs : 4*r ≤ s) {z : (wt R m D).obj U} (hz : ball R m D r z) :
    Pay (4*(len (wt R m E) / bits m)*(r/s))
      (fun f => ball R m E s ((wt R m E).obj.res f (p.hom z))) := by
  obtain ⟨F,d,e,q,he,hk,rfl⟩ := h
  have i := mono_of_mono_fac he
  have cancel {V} (x : (wt R m E).obj V) : q.hom ((incl R m e).hom x) = x :=
    congr_apply (congrArg TestCat.Hom.hom he) x
  have ha w : (part (imageSubobject (incl R m e)) + part (kernelSubobject q))
      (U := U) w := by
    let y := (incl R m e).hom (q.hom w)
    rw [← add_sub_cancel y w]
    apply Part.mem_add (part_mem_img _ le_rfl _)
    rw [part_kernel, q.hom.app_sub, cancel, sub_self]
  rw [← rk_of_mono (incl R m e), ← size_imageSubobject]
  apply (split m1 (known_image_incl e) hk hr hs (ha _) ((ball_incl d z r).mpr hz)).map
  rintro V f ⟨x,⟨hx,hx'⟩,he',_⟩
  rw [part_kernel, q.hom.app_sub, sub_eq_zero, ← q.hom.natural] at he'
  rw [part_image, Part.image_apply_of_mono] at hx
  obtain ⟨y,_,rfl⟩ := hx
  rw [TestCat.comp_hom, RAb.comp_apply, he', cancel]
  exact (ball_incl e y s).mp hx'

/-! ## A display on wider wires -/

structure Veil (W : ℝ → R.Rect) (m : ℕ) [NeZero m] where
  cut (t u : ℝ) : Subobject (wt R m (W u))
  known {t u} (ht : 4 ≤ t) : Known (cut t u)
  pull {t u v} (_ : 4 ≤ u) (_ : u ≤ v) (le : W u ≤ W v) : (cut t v).pull (incl R m le) = cut t u
  anti {t u v} (ht : 4 ≤ t) (hu : t ≤ u) : cut u v ≤ cut t v

structure Display (p : wt R m D ⟶ wt R m E) (b : ℝ) where
  nonneg : 0 ≤ b
  W : ℝ → R.Rect
  mono {t u} (ht : 4 ≤ t) (hu : t ≤ u) : W t ≤ W u
  source (t) : D ≤ W t
  read (t) : wt R m (W t) ⟶ wt R m E
  cross (t) : Cross (read t)
  via {t u} (_ : 4 ≤ t) (_ : t ≤ u) (le : W t ≤ W u) : incl R m le ≫ read u = read t
  A : Veil W m
  B : Veil W m
  showRep {t} (ht : 4 ≤ t) :
    ∃ f, f ≫ read t = p ∧ imageSubobject f ≤ A.cut t t ∧
      imageSubobject (incl R m (source t) - f) ≤ B.cut t t
  target : len (wt R m E) / bits m ≤ b
  room {t} (ht : 4 ≤ t) : len (wt R m (W t)) / bits m ≤ b*scale t
  ambiguity {t u} (ht : 4 ≤ t) :
    size ((A.cut t u ⊓ B.cut t u).push (read u)) / bits m ≤ b/scale t

namespace Display

variable {b : ℝ} (G : Display p b)

private abbrev src (t) := incl R m (G.source t)

private def splitAt (t : ℝ) (x : (wt R m D).obj U) (y : (wt R m (G.W t)).obj U) : Prop :=
  part (G.A.cut t t) y ∧ part (G.B.cut t t) ((G.src t).hom x - y)

private lemma rep {t : ℝ} (ht : 4 ≤ t) (x : (wt R m D).obj U) :
    ∃ y, G.splitAt t x y ∧ (G.read t).hom y = p.hom x := by
  obtain ⟨f,e,ha,hb⟩ := G.showRep ht
  refine ⟨_,⟨part_mem_img _ ha x,?_⟩,congr_apply (congrArg TestCat.Hom.hom e) x⟩
  exact part_mem_img _ hb x

private lemma discrepancy {t u : ℝ} (ht : 4 ≤ t) (hu : t ≤ u)
    {x : (wt R m D).obj U} {y : _} {z : _}
    (hy : G.splitAt t x y) (hz : G.splitAt u x z) :
    part (G.A.cut t u ⊓ G.B.cut t u) (z - (incl R m (G.mono ht hu)).hom y) := by
  have le := G.mono ht hu
  let i := incl R m le
  have fac : G.src t ≫ i = G.src u := by
    unfold src i incl Box.inc
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [part_inf]
  constructor
  · apply part_mem_sub (part_mem_of_le (G.A.anti ht hu) hz.1)
    rw [← part_mem_pull, G.A.pull ht hu le]
    exact hy.1
  have q : part (G.B.cut t u) (i.hom ((G.src t).hom x - y)) := by
    rw [← part_mem_pull, G.B.pull ht hu le]
    exact hy.2
  rw [i.hom.app_sub, ← RAb.comp_apply, ← TestCat.comp_hom, fac] at q
  simpa using part_mem_sub q (part_mem_of_le (G.B.anti ht hu) hz.2)

include G in
private lemma hasSteps (m1 : 1 < m) (hr : 0 < r) :
    Nonempty (Steps p.hom (ball R m D r) (ball R m E) r (4*b)) := by
  have hb := G.nonneg
  refine ⟨{
    pos := hr
    nonneg := by positivity
    mono := ball_mono ..
    add := ball_add R m E
    W := fun t => (wt R m (G.W t)).obj
    π := fun t => (G.read t).hom
    ball := fun t => ball R m (G.W t)
    Witness := fun t => G.splitAt t
    res := ?_
    split := ?_
    round := ?_
    tighten := ?_
    exactRep := fun ht _ _ _ => Loc.pure fun _ => G.rep ht _
    pad := ?_
    cap := ⟨m,fun _ _ _ => ball_large _ _ _⟩ }⟩
  · rintro t U V g x y ⟨hy, hy'⟩
    refine ⟨(part _).res g hy,?_⟩
    rw [← (G.src t).hom.natural, ← PreAb.res_sub]
    exact (part _).res g hy'
  · intro t H ht hH U x hx
    have : (part (G.A.cut t t) + part (G.B.cut t t)) ((G.src t).hom x) := by
      obtain ⟨y,⟨hy, hy'⟩,_⟩ := G.rep ht x
      simpa using Part.mem_add hy hy'
    apply Pay.increase
    · apply (split m1 (G.A.known ht) (G.B.known ht) hr hH this ((ball_incl _ _ _).mpr hx)).map
      rintro V g ⟨y,⟨hy,hb⟩,hy',_⟩
      exact ⟨y, ⟨hy,by rwa [← (G.src t).hom.natural]⟩, hb⟩
    have hHp : 0 < H := by linarith
    rw [mul_assoc 4 b]
    gcongr
    exact (div_le_div_of_nonneg_right (size_le_len _) (bits_nonneg m)).trans (G.room ht)
  · intro t r H ht hr hH U x hx
    apply ((G.cross t).round m1 hr hH hx).increase
    have hHp : 0 < H := by linarith
    gcongr
    exact G.target
  · intro t r s L ht hr hs hL U x _ y z hy hz by' bz
    have hu : t ≤ 2*t := by linarith
    apply Pay.increase
    · apply (tighten m1 (G.read (2*t)) ((G.A.known ht).inf (G.B.known ht))
        (G.cross _).known (by positivity) hL (G.discrepancy ht hu hy hz)
        (?_ : ball _ _ _ (r+s) _)).map
      · intro V g
        rw [(G.read _).hom.app_sub, ← RAb.comp_apply, ← TestCat.comp_hom, G.via ht hu]
        exact id
      · rw [add_comm]
        exact ball_sub hs.le hr.le bz ((ball_incl _ _ _).mpr by')
    · apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by simp; positivity))
      have : 0 ≤ scale t := le_trans (by linarith) (le_scale (by linarith))
      exact (G.ambiguity ht).trans (by gcongr; linarith)
  · intro r H hr hH U x hx
    exact (shrink m1 hr hH hx).increase (mul_le_mul_of_nonneg_right
      (G.target.trans (by linarith)) (Real.log_nonneg (by simp; positivity)))

theorem digitCost (m1 : 1 < m) {f : R.rectW.obj D ⟶ R.rectW.obj E}
    (h : Nonempty (Display ((R.bitTest m).map f) b)) (hr : 0 < r) {t : ℝ} (ht : 1 ≤ t) :
    R.digitCost (R.readLabel f) m r (r*factor t) ≤ ENNReal.ofReal (8000*b/t) := by
  rw [show 8000*b = 2000*(4*b) by ring]
  exact digitCost_bound f (fun x => (h.some.hasSteps m1 hr).some.output ht x)

end Display

end BSD.P4.Masks.Cage

end OAI.NumberTheory.BirchSwinnertonDyer
