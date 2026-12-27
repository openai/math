module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Currency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Coffee.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Recipe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Spyglass

/-!
# High test and enlargement for realizing Lie coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Tilt
open Probe P3 Vol Paired Rec Landing Local Parity Adic _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open Canister Filling Preadditive

section augment

variable {C : Type*} [Category* C] [Abelian C] {R : Stack C} (ρ : Reactor R) (c : ℝ)

/-- Augmentation by the identity-normalized residue lift. -/
def aug : ∀ i, (R.slot c).term i ⟶ (R.slot c).term (i+1) :=
  Function.update (ρ.d c) 0 ((Stack.foot R c).inv ≫ ρ.zeta c)

lemma aug_zero :
    aug ρ c 0 = (Stack.foot R c).inv ≫ ρ.zeta c := Function.update_self ..

lemma aug_ne {i : ℤ} (hi : i ≠ 0) :
    aug ρ c i = ρ.d c i := Function.update_of_ne hi ..

lemma aug_sq (i : ℤ) : aug ρ c i ≫ aug ρ c (i+1) = 0 := by
  rcases lt_trichotomy i 0 with h|rfl|h
  · exact (R.term_neg _ h).eq_of_src ..
  · erw [aug_zero, aug_ne _ _ (show (0:ℤ)+1≠0 by decide), assoc, ρ.zeta_d, comp_zero]
  · rw [aug_ne _ _ h.ne', aug_ne _ _ (by omega), ρ.sq]

lemma aug_p :
    (Blocks.ofD (R.slot c).sum (aug ρ c)).p 0 = 𝟙 _ := by
  rw [← cancel_mono (R.lie c).inv, id_comp]
  change (((R.slot c).sum 0).inr ≫ aug ρ c 0 ≫ πecho _ 0) ≫ _ = _
  erw [assoc, assoc, aug_zero, assoc, ρ.zeta_lieπ]
  simp [Stack.foot]

lemma aug_nil (i : ℤ) :
    IsNilpotent (show End _ from (Blocks.ofD (R.slot c).sum (aug ρ c)).p i - 𝟙 _) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (c - R.base)
  refine ⟨k+1, ?_⟩
  rcases lt_trichotomy i 0 with h|rfl|h
  · exact (R.neg c h).eq_of_src ..
  · erw [aug_p, sub_self]
    exact zero_pow (by omega)
  · have e : (Blocks.ofD (R.slot c).sum (aug ρ c)).p i = (ρ.pair c).blocks.p i := by
      change ((R.slot c).sum i).inr ≫ aug ρ c i ≫ _ = _
      rw [aug_ne _ _ h.ne']
      rfl
    erw [e, ← neg_sub]
    change (-ρ.turn c i) ^ (k+1) = 0
    rw [neg_pow, ρ.turn_pow _ h _ (by push_cast; linarith), mul_zero]

end augment

variable {P : Probe.{0}} {p : Nat.Primes}
  {D : Type*} [Category D] [Preadditive D]
  {K : Keel P.RAb D p} {R : Stack D} {q : Reactor R}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {r : Radius p} {j : ℕ} {a l : ℝ}
  {I : Type} [Finite I] {T : P.RAb}
  {w : Wharf H.complex A.term (q.image K.rev) a l}
  {z : I → (T ⟶ (R.image K.rev).J)}

local notation "R₀" => R.image K.rev
local notation "q₀" => q.image K.rev
local notation "s" => r.cut

def Watched (w : Wharf H.complex A.term (q.image K.rev) a l)
    (r : Radius p) (x : T ⟶ (R₀).J)
    (δ : T ⟶ (down.obj H.complex).homology 1) : Prop :=
  0 ≤ a ∧ ∃ test, Pitch H.complex A.term r test δ ∧
    ∀ k v, test k (v ≫ ((A.term 1).U r.cut 0).arrow) →
      (v ≫ w.read r.cut r.cut 1 + p.val ^ k • (x ≫ (q₀).zeta r.cut)) ≫
        spill R₀ a r.cut 1 = 0

lemma glanced (h : Afloat w r.cut (r.high j) r.q)
    {x : T ⟶ (R₀).J} {δ : T ⟶ (down.obj H.complex).homology 1}
    (t : Watched w r x δ)
    (u : Touch p (imageSubobject (x ≫ (q₀).zeta s)) (w.lat s 1)) :
    Glance (r := r) h.mooring δ (x ≫ (q₀).zeta s) := by
  obtain ⟨apos, test, pitch, e⟩ := t
  refine ⟨?_, ?_, test, pitch, spill R₀ a s 1, ?_, h.spy_low apos 1, ?_,
    fun z => w.swing_low h.lc 1 z⟩
  · erw [assoc, spool_d, (q₀).zeta_d, comp_zero]
  · obtain ⟨n, hn⟩ := u
    rw [scale_nat, ← image_comp, comp_nsmul, comp_id] at hn
    refine ⟨n, ?_⟩
    rw [MapsTo, push_top]
    exact hn
  · obtain ⟨d, -, hd⟩ := h.spy_safe.lighter.big.choose_poly
    refine ⟨-(d 1), ?_⟩
    rw [MapsTo, ← scale_nat_gc]
    exact hd 1
  · intro k v ht
    erw [Afloat.mooring, w.boundary]
    exact e k v ht

variable {h : Afloat w r.cut (r.high j) r.q}
  (c : Coffee (r := r) h.mooring (slipper w.ref r.cut))

lemma bark_close : Close p bill (w.lat s) c.bark :=
  (h.bed h.lc).close.trans ((h.close_slipper (w.al.trans h.lc)).symm.trans c.bark_close)

/-- Projection to the Lie splitting. -/
def Roots (u : block I T ⟶ c.S.cycles 1) (z : I → (T ⟶ (R₀).J)) : Prop :=
  u ≫ c.S.iCycles 1 ≫ (c.bark 1).arrow = biproduct.desc z ≫ (q₀).zeta s

lemma Roots.test {u : block I T ⟶ c.S.cycles 1}
    (root : Roots c u z) (i : I)
    (n : ℕ) (δ : T ⟶ (down.obj H.complex).homology 1)
    (t : Watched w r (p.val ^ n • z i) δ) :
    Glance (r := r) h.mooring δ
      (p.val ^ n • (inBlock T i ≫ u ≫ c.S.iCycles 1 ≫ (c.bark 1).arrow)) := by
  have eq : p.val ^ n • (inBlock T i ≫ u ≫ c.S.iCycles 1 ≫ (c.bark 1).arrow)
      = (p.val ^ n • z i) ≫ (q₀).zeta s := by
    rw [root, inBlock, biproduct.ι_desc_assoc, nsmul_comp]
  rw [eq]
  refine glanced h t ?_
  obtain ⟨d, -, hd⟩ := (bark_close c).2.big.choose_poly
  refine ⟨_, le_trans (scale_mono _ _ ?_) (hd 1)⟩
  rw [← eq, ← assoc, ← assoc, ← nsmul_comp, image_comp]
  exact (push_le_image ..).trans (by rw [imageSubobject_mono, mk_arrow])

lemma bark_blank : c.bark 0 = ⊥ :=
  Keel.blank_of_lighter ((bark_close c).2.trans (h.upper h.lc))

lemma bark_square (i) :
    (c.bark i).arrow ≫ aug q₀ s i = c.S.d i (i+1) ≫ (c.bark (i+1)).arrow := by
  have e : _ = _ := (c.bark_sub.ι.comm i (i+1))
  change (c.bark i).arrow ≫ (spool _ _).d _ _ = _ at e
  erw [← e, spool_d]
  by_cases hi : i = 0
  · subst i
    rw [bark_blank]
    simp
  · rw [aug_ne _ _ hi]

lemma bark_scale (i) (hi : i ≠ 0) :
    c.bark i = scale p (-c.swell i) (plate w.ref s i) := by
  rw [c.bark_eq]
  exact congrArg (scale p (-c.swell i)) (Function.update_of_ne hi ..)

variable (z)

local notation "wire" => biproduct.desc (shoe R₀ s z)

lemma wire_aug :
    wire ≫ aug q₀ s 0 = biproduct.desc z ≫ (q₀).zeta s := by
  erw [aug_zero, show wire = _ from (desc_post z _).symm, assoc, Iso.hom_inv_id_assoc]

abbrev creditPad :=
  pad ((R₀).slot s).sum c.bark wire

def residuePrice := altSum p (creditPad z c) (plate w.ref s)

lemma money_add (i) : money w z s i ≤ creditPad z c i := by
  rw [money, creditPad, pad, pad]
  by_cases hi : i = 0
  · subst i; simp
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    exact c.bark_le i

lemma close_credit (g : Treasury w z) :
    Close p bill (creditPad z c) (plate w.ref s) := by
  refine Close.trans ⟨?_, .of_le (money_add z c)⟩ (g.close_money h.lc)
  refine (bark_close c).2.big.mono fun i n e => ?_
  rw [creditPad, money, pad, pad]
  by_cases hi : i = 0
  · subst i; simpa using scale_nat_le p n (imageSubobject wire)
  · rwa [Function.update_of_ne hi, Function.update_of_ne hi]

def Room : Prop :=
  imageSubobject (wire ≫ aug q₀ s 0) ≤ c.bark 1

lemma room (h : Afloat w r.cut (r.high j) r.q) (g : Treasury w z) :
    ∃ k : ℕ, ∀ c : Coffee (r := r) h.mooring (slipper w.ref s),
      k ≤ c.swell 1 → Room z c := by
  obtain ⟨k, hk⟩ := g.admit_columns h.lc
  refine ⟨k, fun c high => ?_⟩
  change imageSubobject (wire ≫ aug q₀ s 0) ≤ (c.bark 1)
  erw [wire_aug, bark_scale _ 1 (by decide)]
  exact hk.trans (scale_anti _ (neg_le_neg high) _)

private lemma pad_cost_aux {C : Type*} [Category C] [Abelian C]
    {X : C} {A B U V : Subobject X}
    (h : A ≤ B) (k : U ≤ V) (e : (A = B ∧ U = V) ∨ (A = U ∧ B = V)) :
    Nonempty (cokernel (ofLE _ _ h) ≅ cokernel (ofLE _ _ k)) := by
  rcases e with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · rw [ofLE_refl, ofLE_refl]
    exact ⟨(isZero_cokernel_of_epi _).iso (isZero_cokernel_of_epi _)⟩
  · exact ⟨Iso.refl _⟩

lemma credit_change (i) :
    Nonempty (cokernel (ofLE _ _ (money_add z c i)) ≅ cokernel (ofLE _ _ (c.bark_le i))) := by
  apply pad_cost_aux
  by_cases hi : i = 0
  · subst i
    exact .inl ⟨by simp [money, pad, creditPad],
      ((h.bed h.lc).blank).trans (bark_blank c).symm⟩
  · exact .inr ⟨Function.update_of_ne hi .., Function.update_of_ne hi ..⟩

lemma Treasury.recipe [P.Saturated] (h : Afloat w r.cut (r.high j) r.q)
    (g : Treasury w z)
    (t : Plan r j A)
    (froth : Froth r A)
    (mute : ∀ i, i ≤ 0 → IsZero (H.R i))
    (large : 1001 ≤ r.Q) :
    Recipe t h.mooring (slipper w.ref s) := by
  refine Canister.recipe _ _ _ ⟨h.secure,
    (h.bed h.lc).close.trans (h.close_slipper (w.al.trans h.lc)).symm,
    mute, fun i hi => ?_⟩ froth (g.pc h.lc) large
  exact le_bot_iff.mp (le_of_comm (0 : _ ⟶ _) (((R₀).term_neg s hi).eq_of_tgt ..))

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
