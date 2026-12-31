module
import OAI.NumberTheory.Langlands.SectorAPI

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk.Hammer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
import OAI.NumberTheory.Langlands.FirstReflect

/-! # Recognizing shots as predicates -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open EN Meters OrdFrame

variable [Fire] {o : OrdFrame} {T : PlaceTower} {B : Base}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]

namespace Console
variable (S : Console T N) {n : ℕ} {p : Nat.Primes} (v : AbovePrime (T.K n) p)
    {F : GField} {m : Axes o} {W : Width o} {t : ℝ}

abbrev Cut (c : Case o) := S.base.Slab c.F c.m c.W

abbrev ink (x : S.base.Slab F m W) :=
  S.rated.generic (wire F m W) x

lemma ink_rank (x : S.base.Slab F m W) : lon (S.ink x).state = rk x :=
  S.rated.indicators.rk_readWire (wire F m W) x

lemma ink_sq (x : S.base.Slab F m W) : dist (S.ink x).state 0 ^ 2 = rk x :=
  (S.rated.indicators.norm_readWire (wire F m W) x).trans (S.ink_rank x)

lemma ink_height (x : S.base.Slab F m W) :
    N.height (S.ink x).state = S.base.h x :=
  S.rated.height_generic T (wire F m W) x

local notation "R" => N.sun (B.place _ v.val.toPlace)

lemma ink_sp (x : S.base.Slab F m W) (t : ℝ) :
    R (dilate t (S.ink x).state) = ((S.disk v).face (S.base.sp n v.1 x 0 t)).state := by
  have a := S.rated.state_sp T (wire F m W) n v.1 x 0 t
  rw [warm_zero,sub_zero] at a
  exact a.symm

variable [BoxBranchAPI] {S} {c : Case o}

omit [Fire] in
lemma exact_gauge (ι : c.F →+* Cp p) :
    (bar ι c.b.profile).Exact (c.gauge p t) t :=
  ⟨ppow_pure p _,c.b.precise ι (ppow_pure p _) ((lt_add_one _).trans_le (le_max_left ..))⟩

local notation "L" => S.disk v

lemma cover_of_emits {r : Header p F} (e : (L).Works r) {x : S.base.Slab F m W}
    (h : ∀ t : ℝ, 0 < t →
      Emits _ (R (dilate t (S.ink x).state)) ((L).face ((L).entry r m W 0 t)).state)
    {a b : ℝ} (hab : a ≤ b) :
    (L).entry r m W a b ≤ S.base.sp n v.1 x a b := by
  rcases hab.eq_or_lt with rfl|hs
  · have z : ⊥ = (L).entry r m W a a := by
      apply eq_of_le_of_rk_ge bot_le
      simpa using e.size_le m W (le_refl a)
    exact z ▸ bot_le
  have ht := sub_pos.mpr hs
  have hu := h _ ht
  rw [S.ink_sp,Disk.emits_face] at hu
  have hm := ((L).W.clock _).mono a hu
  rw [e.move m W ht.le] at hm
  erw [(S.base.shift n).move_sp v.1 x a 0 (b-a)] at hm
  rwa [zero_add,sub_add_cancel] at hm

end Console

namespace Dial
variable [BoxBranchAPI] [B.R.Grouping] [B.R.GroupingEval] [N.Grouped]
  {D : Dial o T B N} {E : Set Nat.Primes} (h : D.On E)
  (i : Label D.P) {n : ℕ} {p : Nat.Primes}
include h

variable (hp : p ∈ E) (k : i.val.F ≤ T.K n) (v : AbovePrime (T.K n) p)
local notation "S" => D.S
local notation "z" => D.M.shot i
local notation "u" => B.place _ v.val.toPlace
local notation "L" => D.S.disk v
include hp

omit [B.R.Grouping] [B.R.GroupingEval] [BoxBranchAPI] in
lemma On.entry : (L).Works (bar (through T k v) i.val.b.profile) :=
  ⟨h.valid hp v,bar_good i.val.b.step⟩

lemma On.emits {t : ℝ} (ht : 0 < t) :
    Emits _ (N.sun u (dilate t z))
      ((L).face ((L).entry (bar (through T k v) i.val.b.profile) i.val.m i.val.W 0 t)).state :=
  ((h.entry i hp k v).entry_test ht.le (Console.exact_gauge _) _).mpr
    ⟨h.low hp v i ht, h.aim hp v i ht k⟩

attribute [local instance] Rated.goodWorld

lemma On.image (ha : i.val.b.active p ≤ i.val.W.w) :
    ∃ x : (S).Cut i.val, z = ((S).ink x).state := by
  obtain ⟨j,g,⟨v⟩⟩ := sector_exists T i.val.F p
  let u' := B.place _ v.val.toPlace
  let L' := D.S.disk v
  have hs := (h.entry i hp g v).strict i.val.m i.val.W
    (fun _ _ hab => (h.entry i hp g v).active _ hab
      ⟨i.val.b.cover p, by simpa [bar,i.val.b.cover_charge]⟩)
  rw [bar_size,Axes.r,mul_assoc,i.val.b.mass] at hs
  have ray (t : ℝ) (ht : 0 < t) :
      ∃ y : Em (N.loc u') i.val.tape,
        0 ≤ y ∧ y ≤ Em.c _ _ t ∧ N.sun u' (dilate t z) = y.state := by
    apply L'.W.strict_em (wire _ _ _) hs ht.le (h.emits i hp g v ht)
    have a := ((h.good_loc hp (B.subsector_prime v.prop)).shot i ⟨t,ht.le⟩).1
    rw [one_mul] at a
    exact a.le
  have hv : 0 < (Rated.world T N j).wt v.1 := by
    change 0 < (B.place _ v.val.toPlace).weight
    rw [Base.Regular.weight]
    exact v.val.toPlace.weight_pos
  obtain ⟨y,hl,hu,he⟩ := (Rated.world T N j).ray_em (x := z) hv (h.shot_finite i) ray
  have en : E.Nonempty := ⟨p,hp⟩
  have hy : dist y 0^2 = rk y := by
    change dist y.state 0^2 = lon y.state
    rw [← he]
    exact (h.shot_norm en i).trans (h.shot_lon en i).symm
  have hr := D.rated.indicators.range_readWire (wire i.val.F i.val.m i.val.W)
  obtain ⟨x,rfl⟩ : y ∈ Set.range _ := hr.ge ⟨hl,hu,hy⟩
  exact ⟨x,he⟩

lemma On.hit (ha : i.val.b.active p ≤ i.val.W.w) :
    (S).roller.Shot E D.C i.val := by
  obtain ⟨x,hx⟩ := h.image i hp ha
  refine ⟨x,?_,?_,?_⟩
  · rw [← D.S.ink_rank x, ← hx,Axes.r,mul_assoc,i.val.b.mass]
    exact (h.shot_lon ⟨p,hp⟩ i).trans (one_mul _)
  · rw [← D.S.ink_height x, ← hx]
    exact (h.height i _ (show i.val.cost D.C = _ from rfl)).trans_eq (by rw [one_mul])
  · intro q hq j g w a b hab
    apply Console.cover_of_emits w (h.entry i hq g w) _ hab
    intro t ht
    rw [← hx]
    exact h.emits i hq g w ht

end Dial
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
