module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ConsoleBasic

/-! # Testing or operating on a short interval

Using rewrites at one we can cover all frequencies by copies of arbitrarily
short initial intervals. `rack d` packages this as a formula that transports
an operator from frequencies ≤ d.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat FM Marker
attribute [-simp] End.one_def End.mul_def

namespace Rack

variable (u : Pitch)

def count (d : ℝ) : ℕ := ⌈u.aperture / d⌉₊
def offset (d : ℝ) (i : ℕ) : ℝ := min ((i : ℝ) * max d 0) u.aperture
def tile (d : ℝ) (i : ℕ) : NonemptyInterval ℝ :=
  ⟨(offset u d i, offset u d (i+1)),
    min_le_min (by gcongr; exact Nat.le_succ _) le_rfl⟩

lemma tile_le (d i) : tile u d i ≤ u.span :=
  ⟨le_min (by positivity) u.aperture_pos.le, min_le_right ..⟩

lemma tile_width {d} (hd : 0 < d) (i) : (tile u d i).length ≤ (u.head d).length := by
  change offset u d (i+1) - offset u d i ≤ _
  rw [Pitch.length_head, Pitch.clip]
  unfold offset
  rw [max_eq_left hd.le]
  have hn : 0 ≤ (i : ℝ) * d := by positivity
  apply le_max_of_le_right
  push_cast
  have := u.aperture_pos
  grind


lemma offset_count {d} (hd : 0 < d) : offset u d (count u d) = u.aperture :=
  min_eq_right (by rw [max_eq_left hd.le]; exact (div_le_iff₀ hd).mp (Nat.le_ceil _))

lemma offset_zero (d) : offset u d 0 = 0 := by simp [offset,u.aperture_pos.le]

lemma count_le {d} (hd : 0 < d) {n : ℕ} (h : u.aperture ≤ n * d) : count u d ≤ n :=
  Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr h)

end Rack

namespace Console
open Rack

variable {K : Type*} [Zero K] [One K] [Inv K] {u : Pitch}

section
variable {R : Type*} [Ring R] (k : Console K R u)

def down (d i) := k.shift (u.head d) * k.P (tile u d i)
def up (d i) := k.shift (tile u d i)

def rack (d) (a : R) :=
  ∑ i ∈ Finset.range (count u d), k.up d i * a * k.down d i

lemma down_mem (d i) : k.down d i ∈ k.ring :=
  mul_mem (k.shift_mem _) (k.P_mem _)
lemma up_mem (d i) : k.up d i ∈ k.ring :=
  k.shift_mem _

lemma rack_mem (d) {a} (ha : a ∈ k.ring) : k.rack d a ∈ k.ring :=
  sum_mem fun _ _ => mul_mem (mul_mem (k.up_mem _ _) ha) (k.down_mem _ _)

lemma up_down {d} (hd : 0 < d) (i) : k.up d i * k.down d i = k.P (tile u d i) := by
  rw [down,←mul_assoc]
  rw [up,k.shift_absorb (tile_le ..) (u.head_le d) (tile_width u hd i)]
  exact k.laws.repl_proj (tile_le ..) (.inr k.one)

lemma sum_up_down {d} (hd : 0 < d) :
    ∑ i ∈ Finset.range (count u d), k.up d i * k.down d i = 1 := by
  simp only [k.up_down hd, k.P_eq]
  have e := Finset.sum_range_sub (fun i => k.low (offset u d i)) (count u d)
  rw [offset_count u hd, offset_zero] at e
  exact e.trans ((k.P_eq u.span).symm.trans k.P_span)

lemma rack_one {d} (hd : 0 < d) : k.rack d 1 = 1 := by simp [rack,k.sum_up_down hd]

lemma rack_sub (d a b) : k.rack d (a-b) = k.rack d a - k.rack d b := by
  simp [rack,mul_sub,sub_mul]

lemma Central.rack_eq {k : Console K R u} {a} (h : k.Central a) {d} (hd : 0 < d) :
    k.rack d a = a := by
  rw [rack]
  simp only [show ∀ i, k.up d i * a = a * k.up d i from
    fun _ => (h _ (k.up_mem _ _)).symm.eq, mul_assoc, ← Finset.mul_sum,
    k.sum_up_down hd, mul_one]

end


variable {C : Type*} [Category* C] [Abelian C] {X : C}
    (k : Console K (End X) u)

lemma down_deg (d i x) : k.down d i ❯ x ∈ k.deg d := by
  rw [down,mul_act]
  exact k.apply_shift (u.head_le _) _

lemma sum_up_down_act {d} (hd : 0 < d) (x) :
    ∑ i ∈ Finset.range (count u d), k.up d i ❯ k.down d i ❯ x = x := by
  simp only [←mul_act,←sum_act,k.sum_up_down hd,one_act]

lemma rack_act (d a x) :
    k.rack d a ❯ x = ∑ i ∈ Finset.range (count u d), k.up d i ❯ a ❯ k.down d i ❯ x := by
  simp only [rack,sum_act,mul_act]

variable {k} {S T : Subobject X}

lemma rack_sends (hs : k.Stable S) (ht : k.Stable T) {d a}
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → a ❯ x ∈ T) :
    Sends (k.rack d a) S T := by
  intro x hx
  rw [k.rack_act]
  exact T.sum_mem fun _ _ => ht.mem (k.up_mem _ _)
    (h (hs.mem (k.down_mem _ _) hx) (k.down_deg _ _ _))

lemma test_sends (hs : k.Stable S) (ht : k.Stable T) {d a}
    (hd : 0 < d) (ha : k.Central a)
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → a ❯ x ∈ T) : Sends a S T :=
  ha.rack_eq hd ▸ rack_sends hs ht h


lemma rack_compare (hs : k.Stable S) (ht : k.Stable T) {d a b}
    (hd : 0 < d) (hb : k.Central b)
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → a ❯ x - b ❯ x ∈ T)
    {x} (hx : x ∈ S) : k.rack d a ❯ x - b ❯ x ∈ T := by
  rw [← hb.rack_eq hd, ← sub_act, ← rack_sub]
  exact rack_sends hs ht (fun _ hx hdx => by rw [sub_act]; exact h hx hdx) hx

lemma rack_value (hs : k.Stable S) {d a b} (hd : 0 < d) (hb : k.Central b)
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → a ❯ x = b ❯ x)
    {x} (hx : x ∈ S) : k.rack d a ❯ x = b ❯ x := by
  rw [← hb.rack_eq hd,k.rack_act,k.rack_act]
  exact Finset.sum_congr rfl (fun i _ => by rw [h (hs.mem (k.down_mem d i) hx) (k.down_deg ..)])

lemma test_value (hs : k.Stable S) {d a b} (hd : 0 < d)
    (ha : k.Central a) (hb : k.Central b)
    (h : ∀ ⦃x⦄, x ∈ S → x ∈ k.deg d → a ❯ x = b ❯ x)
    {x} (hx : x ∈ S) : a ❯ x = b ❯ x :=
  ha.rack_eq hd ▸ rack_value hs hd hb h hx


lemma test_le (hs : k.Stable S) (ht : k.Stable T)
    {d} (hd : 0 < d) (h : S ⊓ k.deg d ≤ T) : S ≤ T := by
  have he := test_sends hs ht hd (a := 1) (fun _ _ => Commute.one_left _)
    (fun _ hx hg => by rw [one_act]; exact mem_of_le h (mem_inf.mpr ⟨hx,hg⟩))
  exact FM.le_iff.mpr fun hx => by simpa using he hx

/-- Quantitative test. -/
lemma test_defect [Length C] (hs : k.Stable S) (ht : k.Stable T)
    {d} (hd : 0 < d) :
    dirDist S T ≤ Rack.count u d * dirDist (S ⊓ k.deg d) T := by
  let f (A : Subobject X) i := A.push (k.up d i).coeHom
  let r := Finset.range (count u d)
  have ha : S ≤ r.sup (f (S ⊓ k.deg d)) := by
    refine FM.le_iff.mpr fun {x} hx => ?_
    rw [← k.sum_up_down_act hd x]
    apply Subobject.sum_mem
    intro i hi
    exact mem_of_le (Finset.le_sup (f := f (S ⊓ k.deg d)) hi)
      ((mem_push ..).mpr ⟨_,mem_inf.mpr ⟨hs.mem (k.down_mem _ _) hx,k.down_deg _ _ _⟩,rfl⟩)
  have hb : r.sup (f T) ≤ T :=
    Finset.sup_le fun i _ => sends_push.mp (ht.mem (k.up_mem d i))

  refine (dirDist_mono ha hb).trans ((dirDist_finset_sup_le ..).trans ?_)
  exact (Finset.sum_le_sum (fun i _ =>
    dirDist_push_le (k.up d i).coeHom (S ⊓ k.deg d) T)).trans (by simp [r])

lemma Matches.rack {Y : C} {l : Console K (End Y) u} {f : X ⟶ Y}
    (h : k.Matches l f) (d) {a b} (he : Links f a b) :
    Links f (k.rack d a) (l.rack d b) :=
  Links.sum fun _ _ => ((h.shift _).mul he).mul ((h.shift _).mul (h.P _))


/-- Through a degree cutoff, test on short Taylor intervals at a center. -/
lemma short_test (hs : k.Stable S) (c : K) {D δ} (hδ : 0 < δ) (hD : 0 ≤ D)
    {P : El X → Prop} (hadd : ∀ x y, P x → P y → P (x+y))
    (h : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ a+δ → b ≤ D →
      ∀ x, x ∈ S → x ∈ k.deg b → x ∈ k.van c a → P x) :
    ∀ x, x ∈ S → x ∈ k.deg D → P x := by
  suffices ∀ (n : ℕ) (d : ℝ), 0 ≤ d → d ≤ D → d ≤ n*δ →
      ∀ x, x ∈ S → x ∈ k.deg d → P x by
    exact this _ _ hD le_rfl ((div_le_iff₀ hδ).mp (Nat.le_ceil _))
  intro n
  induction n with
  | zero =>
    intro d hd hdD hn x hx hxd
    simp only [Nat.cast_zero, zero_mul] at hn
    exact h 0 d le_rfl hd (by linarith) hdD x hx hxd
      (by simp [k.van_top c le_rfl])
  | succ n ih =>
    intro d hd hdD hn x hx hxd
    push_cast at hn
    let a := min d (n*δ)
    have ha : 0 ≤ a := le_min hd (by positivity)
    have hab : a ≤ d := min_le_left ..
    have hb : d ≤ a+δ := by
      rw [← sub_le_iff_le_add]
      exact le_min (by linarith) (by linarith)
    let y := k.tay c a ❯ x
    have hys := hs.tay c a hx
    have hy := k.apply_tay c a x

    rw [← sub_add_cancel x y]
    exact hadd _ _
      (h a d ha hab hb hdD _ (S.sub_mem hx hys)
        ((k.deg d).sub_mem hxd (mem_of_le (k.deg_mono hab) hy)) (k.sub_tay ..))
      (ih a ha (hab.trans hdD) (min_le_right ..) y hys hy)

namespace Sized
variable [Length C]


lemma continuous_chain {f : ℝ → Subobject X}
    (h : ∀ a b, f a ≤ f b ∨ f b ≤ f a)
    (hc : Continuous (fun a => size (f a))) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine (tendsto_iff_dist_tendsto_zero.mp (hc.tendsto x)).congr fun y => ?_
  rcases h x y with he|he
  · rw [dist_eq_size_sub he,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (size_mono he))]
  · rw [dist_comm,dist_comm (f y),dist_eq_size_sub he,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (size_mono he))]

lemma continuous_deg (h : k.Sized) : Continuous k.deg :=
  continuous_chain (fun a b => (le_total a b).imp (k.deg_mono ·) (k.deg_mono ·))
    (by simp only [h.deg, Pitch.clip]; fun_prop)

lemma continuous_van (h : k.Sized) (c) : Continuous (k.van c) :=
  continuous_chain (fun a b => (le_total b a).imp (k.van_anti c ·) (k.van_anti c ·))
    (by simp only [h.van, Pitch.clip]; fun_prop)

end Sized
end Console
end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
