module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Gates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Remote tail estimates for general gates

* Low: any permutation preserving digits above cut q moves a cool
  state little by peeling. Thus a shear translating by a tiny amount
  moves it little too: high-digit jump has small entropy and is
  relayed through a fresh hot register.
* High: a warm state allows controls into fresh hot registers if they
  are predictable from high digits.
-/

open Info Labels Set

namespace decay

/-- Combining errors at complementary depths by picking halfway. -/
def half (K L : ℝ) := plus (pull 2 2 K) (pull 2 2 L)

lemma half_le (K L : ℝ) {d e : ℝ} (h : |d-e| ≤ 2) :
    decay K d + decay L e ≤ decay (half K L) (d + e) :=
  (add_le_add
    (pull_of 2 2 K (by norm_num) (by linarith [(abs_le.mp h).2, (abs_le.mp h).1]))
    (pull_of 2 2 L (by norm_num) (by linarith [(abs_le.mp h).2, (abs_le.mp h).1]))).trans
    (add_le ..)

lemma low_half {p : ℤ} {h : ℝ} (hp : p ≤ h) :
    ∃ q : ℤ, p ≤ q ∧ q ≤ h ∧ |(q-p) - (h-q)| ≤ 2 := by
  refine ⟨⌊(h+p)/2⌋, Int.le_floor.mpr (by linarith), ?_, ?_⟩
  · linarith [Int.floor_le ((h+p)/2)]
  · rw [abs_le]
    constructor <;> linarith [Int.floor_le ((h+p)/2),Int.lt_floor_add_one ((h+p)/2)]

lemma high_half {p : ℤ} {h : ℝ} (hp : h ≤ p) :
    ∃ q : ℤ, h ≤ q ∧ |(p-q) - (q-h)| ≤ 2 := by
  refine ⟨⌈(h+p)/2⌉, ?_, ?_⟩
  · linarith [Int.le_ceil ((h+p)/2)]
  · rw [abs_le]
    constructor <;> linarith [Int.le_ceil ((h+p)/2),Int.ceil_lt_add_one ((h+p)/2)]

def viaPeel (α : Type) (K : ℝ) := scale (8 * √(Nat.card α)) (total K)

lemma viaPeel_le (α : Type) (K d : ℝ) :
    2 * (4 * decay (total K) d * √(Nat.card α)) ≤ decay (viaPeel α K) d :=
  (le_of_eq (by ring : _ = 8 * √(Nat.card α) * decay (total K) d)).trans (mul_le ..)

def viaRead (L : ℝ) := scale 2 (scale 2 L)

end decay

namespace World.Sky

variable {S : World} {I : Span} {t K h : ℝ}

lemma read_entropy {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [AddCommGroup Y]
    {x : S.Sky X} (hx : x.Lower I.lo) (ht : t ∈ Icc I.lo I.hi)
    (f : X → Y) {d : ℝ} (hf : shannon f ≤ decay K d) :
    x.disp f (S.beacon _ t) ≤ decay (decay.viaRead K) d := by
  refine ((hx.supplies f).rare Equiv.subRight ht.1).trans ?_
  have : 2*(t-I.lo) ≤ 2 := by linarith [ht.2,I.small]
  exact (mul_le_mul this ((Real.sqrt_le_sqrt hf).trans (decay.sqrt_le ..))
    (by positivity) (by positivity)).trans (decay.mul_le ..)

lemma relay_gate {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
    {x : S.Sky X} (hx : x.Upper t) {send : Y →+ X} {read : X → Y}
    (h : Trigger send read) :
    x.wobble h.gate ≤ 2 * x.disp read (S.beacon _ t) := by
  rw [← wobble_left x (S.beacon Y t), h.relay]
  refine (wobble_trans ..).trans ((add_le_add (wobble_trans ..) (wobble_trans ..)).trans ?_)
  rw [wobble_symm,wobble_symm, wobble_shearL, ← disp_eq,
    ((lower_beacon le_rfl).push hx _).disp]
  exact le_of_eq (by ring)

/-! ## Low -/

lemma quiet_low_gate {X Y V : Type} [Finite X] [Finite Y] [Finite V]
    [Nonempty X] [Nonempty Y] [Nonempty V]
    (e : V ≃ X × Y) {y : S.Sky Y} (hy : y.Lower t)
    {v : S.Sky V} (hv : e ◂ₛ v = S.beacon _ t ⊗ₛ y)
    {i : Equiv.Perm V} (hi : ∀ a, (e (i a)).2 = (e a).2) :
    v.Quiet i := by
  let j := e.symm.trans (i.trans e)
  obtain ⟨f,hf⟩ := PadPerm.preserves_second j (by
    intro w
    change (e (i _)).2 = _
    rw [hi,e.apply_symm_apply])
  rw [quiet_rewire (j:=j) e hv (by simp [j]), hf, quiet_controlL]
  exact hy f

variable {α : Type} [Finite α] {b : α → Band} {x : S.Sky (Labels b)}

lemma wobble_low_with {Y : Type} [Finite Y] [Nonempty Y]
    (hx : x.BoundedBy I) (hc : x.Cool I.lo K h)
    {y : S.Sky Y} (hy : y.Lower I.lo)
    {q : ℤ} (hq : q ≤ h)
    (i : Equiv.Perm (Y × Labels b))
    (hi : ∀ z, (i z).1 = z.1 ∧
      extract (above b q) b (i z).2 = extract (above b q) b z.2) :
    (y ⊗ₛ x).wobble i ≤ decay (decay.viaPeel α K) (h - q) := by
  have g := split_below b q
  have hd := (hc.peel hx g (sub_nonneg.mpr hq) (by
    rw [positions_below]
    intro j hj
    exact sub_le_sub le_rfl (by exact_mod_cast (Finset.mem_filter.mp hj).2.le))).1
  have hl := (caps_restrict g.right hx).lower
  have hi' : (y ⊗ₛ stack g (S.beacon _ I.lo) (x.restrict _)).Quiet i := by
    let e := (Equiv.prodComm Y _).trans
      ((g.equiv.prodCongr (.refl _)).trans (Equiv.prodAssoc ..))
    apply quiet_low_gate e (lower_ten.mpr ⟨hl,hy⟩)
    · unfold stack; dance
      intro u v w
      simp [e]
    · exact fun z => Prod.ext (hi z).2 (hi z).1
  refine (wobble_le _ _ (y ⊗ₛ stack g (S.beacon _ I.lo) (x.restrict _))).trans ?_
  rw [hi'.zero,zero_add,dist_ten_left]
  exact (mul_le_mul_of_nonneg_left hd (by norm_num)).trans (decay.viaPeel_le ..)

lemma wobble_low (hx : x.BoundedBy I) (hc : x.Cool I.lo K h)
    {q : ℤ} (hq : q ≤ h) (i : Equiv.Perm (Labels b))
    (hi : ∀ z, extract (above b q) b (i z) = extract (above b q) b z) :
    x.wobble i ≤ decay (decay.viaPeel α K) (h - q) := by
  rw [← wobble_right (S.beacon Unit I.lo)]
  exact wobble_low_with hx hc (lower_beacon le_rfl) hq _ (fun z => ⟨rfl,hi _⟩)

def tinyK (α : Type) (L : ℝ) :=
  decay.half (decay.scale 2 (decay.viaRead (errorRate α 2))) L

section
variable {Y : Type} [Finite Y] [AddCommGroup Y] {p : ℤ}

lemma wobble_tiny {z : S.Sky (Y × Labels b)} (hz : z.BoundedBy I) {L : ℝ}
    (hc : ∀ q : ℤ, q ≤ h → ∀ i : Equiv.Perm (Y × Labels b),
      (∀ a, (i a).1 = a.1 ∧ extract (above b q) b (i a).2 = extract (above b q) b a.2) →
      z.wobble i ≤ decay L (h - q))
    (hp : p ≤ h) (f : Y → Labels b) (hf : ∀ a, TinyMove p (f a)) :
    z.wobble (shear f) ≤ decay (tinyK α L) (h - p) := by
  obtain ⟨q,hpq,hq,he⟩ := decay.low_half hp
  obtain ⟨send,read,g,i,hs,hi,hr⟩ := factor_small hpq f hf
  have h₁ := (relay_gate hz.upper g).trans
    ((mul_le_mul_of_nonneg_left
      (read_entropy hz.lower ⟨I.le,le_rfl⟩ read hr) (by norm_num)).trans (decay.mul_le ..))
  rw [← wobble_symm,hs, show h - p = (q-p)+(h-q) by ring]
  exact (wobble_trans ..).trans ((add_le_add h₁ (hc q hq i hi)).trans (decay.half_le _ _ he))

lemma disp_tiny (hx : x.BoundedBy I) (hc : x.Cool I.lo K h)
    {y : S.Sky Y} (hy : y.BoundedBy I)
    (hp : p ≤ h) (f : Y → Labels b) (hf : ∀ a, TinyMove p (f a)) :
    y.disp f x ≤ decay (tinyK α (decay.viaPeel α K)) (h - p) :=
  wobble_tiny (hy.ten hx) (fun _ => wobble_low_with hx hc hy.lower) hp f hf

end

/-! ## High -/

lemma supplies_above (hx : x.BoundedBy I) (hc : x.Warm I.hi K h) (ht : t ≤ I.hi)
    {q : ℤ} (hq : h ≤ q) :
    ∃ y : S.Sky (Labels b), y.Supplies (extract (above b q) b) t ∧
      2 * dist x y ≤ decay (decay.viaPeel α K) (q - h) := by
  have g := split_below b q
  have hd := (hc.peel hx g (sub_nonneg.mpr hq) (by
    rw [positions_above]
    intro j hj
    exact sub_le_sub (by exact_mod_cast (Finset.mem_filter.mp hj).2) le_rfl)).1
  refine ⟨_,?_,(mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)).trans (decay.viaPeel_le ..)⟩
  rw [stack, supplies_perm]
  have he : (fun a => extract (above b q) b (g.equiv.symm a)) = Prod.snd :=
    funext fun a => congrArg Prod.snd (g.equiv.apply_symm_apply a)
  rw [he]
  exact (supplies_ten_right (f:=id) _).mpr (lower_beacon ht)

variable {Y : Type} [Finite Y] [AddCommGroup Y]

lemma disp_of_supply {X : Type} [Finite X] [Nonempty X]
    (z : S.Sky X) {z' : S.Sky X} {f : X → Y} (hs : z'.Supplies f t) :
    z.disp f (S.beacon _ t) ≤ 2 * dist z z' := by
  refine (disp_le _ _ _ z' (S.beacon _ t)).trans ?_
  rw [(supplies_iff_push.mp hs).disp,zero_add,dist_ten_right]

lemma read_above (hx : x.BoundedBy I) (hc : x.Warm I.hi K h) (ht : t ≤ I.hi)
    {q : ℤ} (hq : h ≤ q) (f : Labels (above b q) → Y) :
    x.disp (fun a => f (extract (above b q) b a)) (S.beacon _ t) ≤
      decay (decay.viaPeel α K) (q - h) := by
  obtain ⟨_,hs,hd⟩ := supplies_above hx hc ht hq
  exact (disp_of_supply x (hs.mono (fun {_ _} e => congrArg f e))).trans hd

def predictK (α : Type) (K L : ℝ) :=
  decay.half (decay.viaRead L) (decay.viaPeel α K)

variable {L : ℝ} {p : ℤ}

private lemma predict_aux {X : Type} [Finite X] [Nonempty X]
    {z : S.Sky X} (hz : z.Lower I.lo) (ht : t ∈ Icc I.lo I.hi) (hp : h ≤ p) (f : X → Y)
    (hf : ∀ q : ℤ, h ≤ q → ∃ g : X → Y,
      z.disp g (S.beacon _ t) ≤ decay K (q - h) ∧
      shannon (fun a => f a - g a) ≤ decay L (p - q)) :
    z.disp f (S.beacon _ t) ≤ decay (decay.half (decay.viaRead L) K) (p - h) := by
  obtain ⟨q,hq,he⟩ := decay.high_half hp
  obtain ⟨g,hd,hs⟩ := hf q hq
  conv_lhs => rw [show f = fun a => (f a - g a) + g a by simp]
  rw [show p - h = (p-q)+(q-h) by ring]
  exact (disp_add ..).trans
    ((add_le_add (read_entropy hz ht _ hs) hd).trans (decay.half_le _ _ he))

lemma read_predict (hx : x.BoundedBy I) (hc : x.Warm I.hi K h)
    (ht : t ∈ Icc I.lo I.hi) (hp : h ≤ p) (f : Labels b → Y)
    (hf : ∀ q : ℤ, shannon (fun a => f a - f (chop b q a)) ≤ decay L (p - q)) :
    x.disp f (S.beacon _ t) ≤ decay (predictK α K L) (p - h) := by
  apply predict_aux hx.lower ht hp
  intro q hq
  refine ⟨_,?_,hf q⟩
  simp_rw [chop_eq]
  exact read_above hx hc ht.2 hq (fun u => f (extract _ _ u))

lemma read_predict_with {X : Type} [Finite X] [Nonempty X]
    (hx : x.BoundedBy I) (hc : x.Warm I.hi K h) (ht : t ∈ Icc I.lo I.hi)
    (hp : h ≤ p) (f : Labels b × X → Y)
    (hf : ∀ q : ℤ, shannon (fun a => f a - f (chop b q a.1,a.2)) ≤ decay L (p - q)) :
    (x ⊗ₛ S.beacon X t).disp f (S.beacon _ t) ≤ decay (predictK α K L) (p - h) := by
  apply predict_aux (lower_ten.mpr ⟨hx.lower,lower_beacon ht.1⟩) ht hp
  intro q hq
  refine ⟨_,?_,hf q⟩
  obtain ⟨y,hs,hd⟩ := supplies_above hx hc ht.2 hq
  refine (disp_of_supply _ (z':=y ⊗ₛ S.beacon X t) ?_).trans (by rwa [dist_ten_right])
  refine (((supplies_ten_left _).mpr hs).pair
    ((supplies_ten_right (f:=id) _).mpr (lower_beacon le_rfl))).mono ?_
  intro u v e
  dsimp only
  rw [chop_eq,chop_eq]
  apply congrArg f
  have e' : (extract (above b q) b u.1, u.2) = (extract (above b q) b v.1, v.2) := e
  rw [(Prod.mk.inj e').1,(Prod.mk.inj e').2]

/-- Converting any far-tail bound with an offset to a standard tail rate. -/
def buffered (L K : ℝ) := max (decay.pull 1 L K) (decay.pull 1 L 2)

private lemma buffered_aux (α : Type) [Finite α] (r L K d : ℝ)
    (hu : r ≤ 2 * √(Nat.card α)) (h : L ≤ d → r ≤ decay K (d-L)) :
    r ≤ decay (buffered L K) d * √(Nat.card α) := by
  cases isEmpty_or_nonempty α
  · simpa using hu
  rcases le_total L d with hd | hd
  · refine (h hd).trans (((decay.shift K L (by linarith : d ≤ d-L+L)).trans
      (decay.mono (le_max_left ..) d)).trans
      (le_mul_of_one_le_right (decay.nonneg ..) (Real.one_le_sqrt.mpr ?_)))
    exact_mod_cast Nat.card_pos (α:=α)
  · exact hu.trans (mul_le_mul_of_nonneg_right
      ((decay.const 2 L hd).trans (decay.mono (le_max_right ..) d)) (Real.sqrt_nonneg _))

lemma cool_buffered (hx : x.BoundedBy I)
    (hf : ∀ (j : ℤ) m, L ≤ h - j → x.coolCost I.lo j m ≤ decay K (h-j-L)) :
    x.Cool I.lo (buffered L K) h :=
  fun j m => buffered_aux _ _ _ _ _ (coolCost_bound hx j m) (hf j m)

lemma warm_buffered (hx : x.BoundedBy I)
    (hf : ∀ (j : ℤ) m, L ≤ j - h → x.warmCost I.hi j m ≤ decay K (j-h-L)) :
    x.Warm I.hi (buffered L K) h :=
  fun j m => buffered_aux _ _ _ _ _ (warmCost_bound hx j m) (hf j m)

end World.Sky
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
