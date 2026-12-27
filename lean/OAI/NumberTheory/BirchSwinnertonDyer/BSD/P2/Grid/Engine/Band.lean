module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.SlotSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject SharedCat

universe v u

namespace Engine
open Chassis

variable {K : Type} [Fintype K] {pens : K → Pencil}
  {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}
  (G : Engine pens X)

/-! ## Two modular calculations at a cut -/

section
omit [LengthInf C]
variable {A B R D V S : Subobject X} {f : X ⟶ X}

/-- Pass to smaller component condition when there's reflection,
by lifting from the larger component space. -/
private lemma project
    (h : R ≤ push f A ⊔ S ⊔ D) (s : S ≤ V) (deep : D ≤ R)
    (reflect : A ⊓ pull f (R ⊔ V) ≤ B) :
    R ≤ push f B ⊔ S ⊔ D := by
  rw [sup_assoc] at h ⊢
  have le := push_mono f reflect
  rw [push_inf_pull, inf_comm] at le
  refine le_trans ?_ (sup_le_sup_right le _)
  rw [inf_sup_assoc_of_le _ (sup_le (s.trans le_sup_right) (deep.trans le_sup_left))]
  exact le_inf le_sup_left h

/-- If a condition is imposed on one component, reflection
for that condition follows from reflection of depth. -/
private lemma reflection
    (b : B ≤ A)
    (h : R ≤ push f B ⊔ V ⊔ D)
    (direct : A ⊓ pull f (D ⊔ V) ≤ B) :
    A ⊓ pull f (R ⊔ V) ≤ B := by
  have le : R ⊔ V ≤ D ⊔ V ⊔ push f B := by
    apply sup_le (h.trans _) (le_sup_right.trans le_sup_left)
    exact le_of_eq (by ac_rfl)
  refine (inf_le_inf_left _ (pull_mono _ le)).trans ?_
  rw [pull_sup_push, ← inf_sup_assoc_of_le _ b]
  exact sup_le direct le_rfl

end

/-! ## Cell tests -/

variable [SubobjectComplete C] [DecidableEq K]
  {F : Level} (L : Site F pens) (β : Tilt K)
  {a b : K → ℚ} {x y z : ℝ} {k : K} {d e : ℚ}

/-- Test the cell reached by one path of subdivision.
At a U-step we take the right (higher) slab; pass the other
slab entirely, and credit the new lower endpoint on this one.
At an E-step we take the left slab. -/
inductive Test : (K → ℚ) → ℝ → Subobject X → Prop
  | corner {a : _} {x : _} : Test a x (G.D L.S a (x - β.cap a))
  | right {a : _} {x : _} {k : _} {d e : _} {R} (p : Part k a d e) :
      Test (a-mark k d) (x-β k*d) R →
      Test a x
        ((G.U L k d).act R ⊔
          (G.E L k e).act (G.D L.S (a-mark k e) 0) ⊔ G.D L.S a x)
  | left {a : _} {x : _} {k : _} {d e : _} {R} (p : Part k a d e) :
      Test (a-mark k e) x R →
      Test a x
        ((G.E L k e).act R ⊔
          (G.U L k d).act (G.D L.S (a-mark k d) 0) ⊔ G.D L.S a x)

def band (a x) := ⨅ R, ⨅ _ : G.Test L β a x R, R

variable {R : Subobject X}

lemma le_band_iff : R ≤ G.band L β a x ↔ ∀ S, G.Test L β a x S → R ≤ S := by
  simp only [band, le_iInf_iff]

section
variable {G L β}

lemma Test.le (t : G.Test L β a x R) : G.band L β a x ≤ R :=
  (G.le_band_iff L β).mp le_rfl R t

lemma Test.deep (t : G.Test L β a x R) : G.D L.S a x ≤ R := by
  cases t with
  | corner =>
    by_cases ha : Wide a
    · exact G.D_anti (sub_le_self _ (β.cap_nonneg ha.nonneg))
    · simp [G.D_empty ha]
  | right | left => exact le_sup_right

lemma Test.over (t : G.Test L β a x R) : R ≤ G.D L.S a 0 := by
  induction t with
  | corner => exact G.D_bot₀
  | right p _ ih =>
    exact sup_le (sup_le ((Op.mono _ ih).trans ((G.shift_U _ _ p.hd).cut ..))
      ((G.shift_E _ _ p.he).cut ..)) G.D_bot₀
  | left p _ ih =>
    exact sup_le (sup_le ((Op.mono _ ih).trans ((G.shift_E _ _ p.he).cut ..))
      ((G.shift_U _ _ p.hd).cut ..)) G.D_bot₀

end

lemma D_band (a x) : G.D L.S a x ≤ G.band L β a x :=
  (G.le_band_iff L β).mpr fun _ t ↦ t.deep

lemma band_D (a x) : G.band L β a x ≤ G.D L.S a (x-β.cap a) :=
  Test.corner.le

lemma band₀ (a x) : G.band L β a x ≤ G.D L.S a 0 :=
  (G.band_D L β ..).trans G.D_bot₀

/-- Coinduction: enough to split the family and check its depth. -/
lemma band_coind (P : (K → ℚ) → ℝ → Subobject X)
    (depth : ∀ a x, P a x ≤ G.D L.S a (x-β.cap a))
    (step : ∀ {a k d e}, Part k a d e → ∀ x,
      P a x ≤ (G.U L k d).act (P (a-mark k d) (x-β k*d)) ⊔
              (G.E L k e).act (P (a-mark k e) x) ⊔ G.D L.S a x)
    (a x) : P a x ≤ G.band L β a x := by
  rw [le_band_iff]
  intro S t
  induction t with
  | corner => exact depth _ _
  | right p _ ih =>
    exact (step p _).trans (sup_le_sup_right (sup_le_sup (Op.mono _ ih)
      (Op.mono _ ((depth _ _).trans G.D_bot₀))) _)
  | left p _ ih =>
    rw [sup_comm ((G.E ..).act _)]
    exact (step p _).trans (sup_le_sup_right (sup_le_sup
      (Op.mono _ ((depth _ _).trans G.D_bot₀)) (Op.mono _ ih)) _)

/-! ## Reflection -/

structure Checked (P : (K → ℚ) → ℝ → Subobject X) : Prop where
  deep : ∀ a x, G.D L.S a x ≤ P a x
  depth : ∀ a x, P a x ≤ G.D L.S a (x-β.cap a)
  right : ∀ {a k d e}, Part k a d e → ∀ x,
    G.D L.S (a-mark k d) 0 ⊓ pull (G.U L k d).arr
      (P a x ⊔ (G.E L k e).act (G.D L.S (a-mark k e) 0)) ≤
    P (a-mark k d) (x-β k*d)
  left : ∀ {a k d e}, Part k a d e → ∀ x,
    G.D L.S (a-mark k e) 0 ⊓ pull (G.E L k e).arr
      (P a x ⊔ (G.U L k d).act (G.D L.S (a-mark k d) 0)) ≤
    P (a-mark k e) x

section
variable [SubobjectUpper C]

lemma checked : G.Checked L β (G.band L β) where
  deep := G.D_band L β
  depth := G.band_D L β
  right p x := by
    rw [le_band_iff]
    intro S t
    exact reflection t.over (Test.right p t).le
      ((G.reflect_U L p 0 x).trans ((G.D_anti (sub_le_self _
        (mul_nonneg (β.nonneg _) (Rat.cast_nonneg.mpr p.hd)))).trans t.deep))
  left p x := by
    rw [le_band_iff]
    intro S t
    exact reflection t.over (Test.left p t).le ((G.reflect_E L p 0 x).trans t.deep)

section
variable {G L β} {P : (K → ℚ) → ℝ → Subobject X}

lemma Checked.split (h : G.Checked L β P) (p : Part k a d e) (x y) :
    P a x ≤ (G.U L k d).act (P (a-mark k d) (x-β k*d)) ⊔
            (G.E L k e).act (P (a-mark k e) x) ⊔ G.D L.S a y := by
  refine le_trans ?_ (sup_le_sup_left (G.D_anti (le_max_right x y)) _)
  have deep := (G.D_anti (le_max_left x y)).trans (h.deep a x)
  rw [sup_comm ((G.U ..).act _)]
  refine project ?_ (Op.mono _ ((h.depth _ _).trans G.D_bot₀)) deep (h.left p x)
  rw [sup_comm (push ..)]
  exact project (((h.depth _ _).trans G.D_bot₀).trans (G.split_D L p 0 _))
    le_rfl deep (h.right p x)

lemma Checked.le (h : G.Checked L β P) (a x) : P a x ≤ G.band L β a x :=
  G.band_coind L β P h.depth (fun p t ↦ h.split p t t) a x

end

lemma band_left (h : ∀ t, t < x → R ≤ G.band L β a t) : R ≤ G.band L β a x := by
  let P b y := ⨅ ε : ℝ, ⨅ _ : 0 < ε, G.band L β b (y-ε)
  have le (b y) {t} (ht : 0 < t) : P b y ≤ G.band L β b (y-t) := iInf₂_le _ ht
  refine le_trans ?_ ((show G.Checked L β P from ?_).le a x)
  · exact le_iInf₂ (fun _ ht ↦ h _ (sub_lt_self _ ht))
  constructor
  · exact fun _ _ ↦ le_iInf₂ fun t ht ↦ (G.D_anti (sub_le_self _ ht.le)).trans
      (G.D_band L β ..)
  · refine fun b y ↦ G.D_left fun z hz ↦ ?_
    exact (le b y (sub_pos.mpr hz)).trans ((G.band_D L β ..).trans (G.D_anti (by linarith)))
  · refine fun p y ↦ le_iInf₂ fun t ht ↦ ?_
    rw [sub_right_comm]
    exact (inf_le_inf le_rfl (pull_mono _ (sup_le_sup (le _ _ ht) le_rfl))).trans
      ((G.checked L β).right p _)
  · exact fun p y ↦ le_iInf₂ fun t ht ↦
      (inf_le_inf le_rfl (pull_mono _ (sup_le_sup (le _ _ ht) le_rfl))).trans
        ((G.checked L β).left p _)

lemma band_anti (h : x ≤ y) : G.band L β a y ≤ G.band L β a x := by
  obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le h
  refine G.band_coind L β (fun b z ↦ G.band L β b (z+t)) ?_ ?_ a x
  · exact fun _ _ ↦ (G.band_D L β ..).trans (G.D_anti (by linarith))
  · intro b k d e p z
    rw [sub_add_eq_add_sub]
    exact (G.checked L β).split p _ _

end

/-! ## Lower-corner certificates -/

section
omit [SubobjectComplete C] [DecidableEq K]

def Us (a : K → ℚ) := ∏ k, G.U L k (a k)

@[simp] lemma Us_zero : G.Us L 0 = 1 := by simp [Us]

lemma Us_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    G.Near (G.Us L (a+b)) (G.Us L a * G.Us L b) := by
  rw [Us,Us,Us,← Finset.prod_mul_distrib]
  exact Near.prod (fun k _ ↦ G.U_add L k (ha k) (hb k))

@[simp] lemma Us_mark [DecidableEq K] (k : K) (d) :
    G.Us L (mark k d) = G.U L k d := by
  rw [Us,Finset.prod_eq_single k] <;> simp +contextual


end

lemma shift_Us (ha : 0 ≤ a) : G.Shift L.S (G.Us L a) a 0 := by
  rw [Us]
  nth_rw 2 [← sum_mark a]
  generalize (Finset.univ : Finset K) = s
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.one (G := G.toChassis)).keep L.S
  | @insert k s ne ih =>
    rw [Finset.prod_insert ne,Finset.sum_insert ne]
    simpa using (G.shift_U L k (ha k)).mul ih

omit [DecidableEq K] in
def gen (a : K → ℚ) (x : ℝ) (b : K → ℚ) :=
  (G.Us L b).act (G.D L.S (a-b) (x-β.cap b))

lemma gen_depth (hb : 0 ≤ b) :
    G.gen L β a x b ≤ G.D L.S a (x-β.cap a) := by
  by_cases h : Wide (a-b)
  · exact ((G.shift_Us L hb).cut ..).trans (G.D_anti
      (sub_le_sub_left (β.cap_mono (sub_nonneg.mp h.nonneg)) _))
  · simp [gen,G.D_empty h]

omit [DecidableEq K] in
lemma Us_gen {c} (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (G.Us L c).act (G.gen L β (a-c) (x-β.cap c) b) = G.gen L β a x (c+b) := by
  rw [gen,gen,(G.Us_add L hc hb).act_D,Op.mul_act,β.cap_add,
    ← sub_sub,← sub_sub]

lemma U_gen (hd : 0 ≤ d) (hb : 0 ≤ b) :
    (G.U L k d).act (G.gen L β (a-mark k d) (x-β k*d) b) =
    G.gen L β a x (mark k d+b) := by
  simpa using G.Us_gen (a := a) (x := x) L β (mark_nonneg k hd) hb

omit [DecidableEq K] in
lemma shift_gen {f : G.Op} {c} (hf : G.Shift L.S f c z) :
    f.act (G.gen L β (a-c) (x-z) b) ≤ G.gen L β a x b := by
  rw [gen,gen,Op.comm,sub_right_comm _ c,sub_right_comm _ z]
  apply Op.mono
  simpa using hf (a-b-c) (x-β.cap b-z)

variable [SubobjectUpper C]

lemma gen_band (hb : 0 ≤ b) : G.gen L β a x b ≤ G.band L β a x := by
  let P a x := ⨆ b, ⨆ _ : 0 ≤ b, G.gen L β a x b
  have le {a x b} (h : 0 ≤ b) : G.gen L β a x b ≤ P a x := le_iSup₂_of_le _ h le_rfl
  refine (le hb).trans (G.band_coind L β P (fun _ _ ↦ iSup₂_le fun _ ↦ G.gen_depth L β) ?_ a x)
  refine fun {a k d e} p x ↦ iSup₂_le fun b hb ↦ ?_
  have right {b} (h : mark k d ≤ b) :
      G.gen L β a x b ≤ (G.U L k d).act (P (a-mark k d) (x-β k*d)) := by
    obtain ⟨c,hc,rfl⟩ := exists_nonneg_add_of_le h
    rw [← G.U_gen L β p.hd hc]
    exact Op.mono _ (le hc)
  rcases le_total d (b k) with h|h
  · exact le_sup_of_le_left (le_sup_of_le_left (right (mark_le hb h)))
  let t := d - b k
  have q : Part k (a-b) t e :=
    ⟨sub_nonneg.mpr h,p.he,by simp [t,← p.eq]; abel⟩
  refine (Op.mono _ (G.split_D L q (x-β.cap b) x)).trans ?_
  rw [Op.act_sup,Op.act_sup]
  refine sup_le_sup (sup_le_sup ?_ ?_) ((G.shift_Us L hb).cut ..)
  · have ht := mark_nonneg k q.hd
    rw [← Op.mul_act,← G.Us_mark,← (G.Us_add L hb ht).act_D,sub_sub]
    exact (Op.mono _ (G.D_anti (sub_le_sub_left
      (β.cap_mono (le_add_of_nonneg_right ht)) _))).trans
      (right (mark_le (add_nonneg hb ht) (by simp [t])))
  · rw [Op.comm,sub_right_comm _ b]
    exact Op.mono _ (le hb)

/-! ## Fine mesh

Coinduction checked the generators really pass all tests; conversely a
finite mesh suffices to reach the generators if we give up an arbitrarily
small amount of precision. -/

omit [DecidableEq K] [SubobjectUpper C] in
@[simp] lemma gen_zero (a x) : G.gen L β a x 0 = G.D L.S a x := by simp [gen]

/-- The band at x is covered by a **finite** sum of lower-corner
certificates for the test at y, whenever y < x.
Expressed as induction principle on subobjects. -/
lemma mesh (h : y < x) (P : Subobject X → Prop)
    (weaken : ∀ {A B}, A ≤ B → P B → P A)
    (add : ∀ {A B}, P A → P B → P (A ⊔ B))
    (base : ∀ b, 0 ≤ b → P (G.gen L β a y b)) :
    P (G.band L β a x) := by
  obtain ⟨ε,he,rfl⟩ : ∃ ε, 0 < ε ∧ x = y+ε := ⟨_,sub_pos.mpr h,by abel⟩
  let δ := ε / (Fintype.card K + 1)
  have hd : 0 < δ := div_pos he (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (β.cap a / (δ/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  clear h
  induction n generalizing a y P with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn
    have h0 := base 0 le_rfl
    rw [gen_zero] at h0
    exact weaken ((G.band_D L β ..).trans (G.D_anti (by linarith))) h0
  | succ n ih =>
    have h0 := base 0 le_rfl
    rw [gen_zero] at h0
    by_cases hall : ∀ k, β k * a k ≤ δ
    · have le : β.cap a ≤ ε := by
        unfold Tilt.cap
        refine (Finset.sum_le_sum fun k _ ↦ hall k).trans ?_
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have e : δ * (Fintype.card K+1) = ε := div_mul_cancel₀ _ (by positivity)
        linarith
      exact weaken ((G.band_D L β ..).trans (G.D_anti (by linarith))) h0
    push Not at hall
    obtain ⟨k,hk⟩ := hall
    have p := Part.half k (show 0 ≤ a k from Rat.cast_nonneg.mp
      (pos_of_mul_pos_right (hd.trans hk) (β.nonneg k)).le)
    have hn' : β.cap (a-mark k (a k/2)) < n * (δ/2) := by
      rw [Tilt.cap_sub,Tilt.cap_mark]
      rw [Nat.cast_succ] at hn
      push_cast; linarith
    have child (f : G.Op) (z)
        (hf : ∀ b, 0 ≤ b → P (f.act (G.gen L β (a-mark k (a k/2)) z b))) :
        P (f.act (G.band L β (a-mark k (a k/2)) (z+ε))) :=
      ih (P := fun A ↦ P (f.act A))
        (fun hab ↦ weaken (f.mono hab))
        (fun ha hb ↦ by rw [Op.act_sup]; exact add ha hb) hf hn'
    refine weaken ((G.checked L β).split p _ y) (add (add ?_ ?_) h0)
    · rw [← sub_add_eq_add_sub]
      refine child _ _ (fun b hb ↦ ?_)
      rw [G.U_gen L β p.hd hb]
      exact base _ (add_nonneg (mark_nonneg k p.hd) hb)
    · refine child _ _ (fun b hb ↦ weaken ?_ (base _ hb))
      simpa using G.shift_gen (a := a) (x := y) (b := b) L β (G.shift_E L _ p.he)

lemma mesh_le (h : y < x) (base : ∀ b, 0 ≤ b → G.gen L β a y b ≤ R) :
    G.band L β a x ≤ R :=
  G.mesh L β h (· ≤ R) (fun e h ↦ e.trans h) (fun h₁ h₂ ↦ sup_le h₁ h₂) base

variable {β} {γ : Tilt K}

lemma band_tilt (h : ∀ k, β k ≤ γ k) :
    G.band L β a x ≤ G.band L γ a x :=
  G.band_left L γ fun _ ht ↦ G.mesh_le L β ht fun _ hb ↦
    (Op.mono _ (G.D_anti (sub_le_sub_left (Tilt.cap_le h hb) _))).trans (G.gen_band L γ hb)

/-- Changing weights downward: score loss bounded by the change at the
furthest corner of the box. -/
lemma band_diff (h : ∀ k, β k ≤ γ k) :
    G.band L γ a x ≤ G.band L β a (x - (γ.cap a - β.cap a)) := by
  refine G.band_left L β fun t ht ↦ G.mesh_le L γ (lt_sub_iff_add_lt.mp ht) fun b hb ↦ ?_
  by_cases w : Wide (a-b)
  · refine (Op.mono _ (G.D_anti ?_)).trans (G.gen_band L β hb)
    linarith [Tilt.cap_diff h (sub_nonneg.mp w.nonneg)]
  · simp [gen,G.D_empty w]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine
