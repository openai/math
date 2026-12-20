module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.SharpLoss

/-!
# Flow degree is affine

For a fixed flow and shift step its degree increment doesn't change if we
translate in width: compare two shifts in a square using an other-prime
shift, which is a local isomorphism at the first prime. Now increments are
additive nonnegative, hence linear.

Also for stable cuts: we restrict the flow, then apply the speed result to
get affine degrees. Thus rates turn supermodularity into modularity.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

/-! ## Affine functions -/

@[expose] def HasRate (f : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ u v, f v - f u = s * (v-u)

namespace HasRate
variable {f g : ℝ → ℝ} {s t : ℝ} (hf : HasRate f s)

theorem const (c : ℝ) : HasRate (fun _ ↦ c) 0 :=
  fun _ _ ↦ by simp

theorem id : HasRate (fun x ↦ x) 1 :=
  fun _ _ ↦ (one_mul _).symm

theorem mul_add (s b : ℝ) : HasRate (fun x ↦ s * x + b) s :=
  fun _ _ ↦ by ring

include hf

theorem zero_one : f 1 - f 0 = s := by simpa using hf 0 1

theorem eq (x : ℝ) : f x = s * x + f 0 := by linarith only [hf 0 x]

theorem add (hg : HasRate g t) : HasRate (fun x ↦ f x + g x) (s+t) := by
  intro x y; linarith only [hf x y, hg x y]

theorem sub (hg : HasRate g t) : HasRate (fun x ↦ f x - g x) (s-t) := by
  intro x y; linarith only [hf x y, hg x y]

theorem const_mul (c : ℝ) : HasRate (fun x ↦ c * f x) (c*s) := by
  intro x y; rw [← mul_sub, hf x y, mul_assoc]

theorem cong (e : ∀ x, f x = g x) : HasRate g s :=
  fun x y ↦ by rw [← e, ← e, hf x y]

theorem eq_of_le (hg : HasRate g t) (h : ∀ x, f x ≤ g x) : s = t := by
  by_contra ne
  let x := (g 0 - f 0 + 1) / (s-t)
  have : x*(s-t) = g 0 - f 0 + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  linarith only [this, h x, hf.eq x, hg.eq x]

theorem const_of_nonneg (h : ∀ x, 0 ≤ f x) (x y : ℝ) : f x = f y :=
  sub_eq_zero.mp (by rw [hf y x, ← (const 0).eq_of_le hf h, zero_mul])

omit hf

theorem sum {ι : Type*} {f : ι → ℝ → ℝ} {s : ι → ℝ} (A : Finset ι)
    (h : ∀ i ∈ A, HasRate (f i) (s i)) :
    HasRate (fun x ↦ ∑ i ∈ A, f i x) (∑ i ∈ A, s i) := by
  intro x y
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i hi ↦ h i hi x y)

private theorem linear_le (g : ℝ →+ ℝ) (mono : Monotone g) (x : ℝ) :
    g x ≤ g 1 * x := by
  have bound (y : ℝ) : g y ≤ g 1 * (y+1) := calc
    _ ≤ g (⌈y⌉ • 1) := mono (by simpa using Int.le_ceil y)
    _ = g 1 * ⌈y⌉ := by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    _ ≤ g 1 * (y+1) := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one y).le
      (by simpa using mono zero_le_one)
  by_contra! c
  obtain ⟨n,hn⟩ := Archimedean.arch (g 1 + 1) (sub_pos.mpr c)
  have h := bound (n • x)
  rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  rw [nsmul_eq_mul] at hn
  linarith only [h,hn]

theorem of_incr (mon : Monotone f)
    (inc : ∀ d, 0 ≤ d → ∀ x y, f (x+d) - f x = f (y+d) - f y) :
    HasRate f (f 1 - f 0) := by
  have all (d x y) : f (x+d) - f x = f (y+d) - f y := by
    rcases le_total 0 d with h|h
    · exact inc d h x y
    have := inc (-d) (by linarith) (x+d) (y+d)
    rw [add_neg_cancel_right, add_neg_cancel_right] at this
    linarith
  let G : ℝ →+ ℝ :=
    { toFun := fun x ↦ f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y ↦ by have := all y x 0; rw [zero_add] at this; linarith }
  have m : Monotone G := fun _ _ h ↦ sub_le_sub_right (mon h) _
  intro x y
  have e : f y - f x = G (y-x) := by rw [map_sub]; simp [G]
  rw [e]; change _ = G 1 * _
  refine le_antisymm (linear_le G m _) ?_
  simpa only [map_neg, mul_neg, neg_le_neg_iff] using linear_le G m (-(y-x))

end HasRate

namespace Sheet.Table

open Arr OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} [W.Here]
  {X Y : W.C.Radial} {Q : Set Nat.Primes} {B : Box}
  {u v : ℝ} {p : Nat.Primes} {x y : ℝ → W.G.Cut}


namespace IsFlow

variable (h : X.IsFlow Q)
include h

theorem r_eq (u v : ℝ) : W.r (X.obj u) = W.r (X.obj v) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  rcases le_total u v with l|l
  · exact (h.isogeny hp l).r_eq
  · exact (h.isogeny hp l).r_eq.symm

theorem localIso {q : Nat.Primes} (hp : p ∈ Q) (ne : q ≠ p) (le : u ≤ v) :
    (W.place q).LocalIso (X.rad p u v) :=
  (h.isSharp hp le).localIso (W.coprime (by simpa))

theorem d_mono : Monotone fun u ↦ W.d (X.obj u) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  exact fun _ _ le ↦ (h.isogeny hp le).d_le

theorem speed_nonneg : 0 ≤ X.speed :=
  sub_nonneg.mpr (h.d_mono zero_le_one)

private theorem incr (d : ℝ) (hd : 0 ≤ d) (le : u ≤ v) :
    W.d (X.obj (u+d)) - W.d (X.obj u) =
      W.d (X.obj (v+d)) - W.d (X.obj v) := by
  obtain ⟨p,hp,q,hq,ne⟩ := h.two
  have su := le_add_of_nonneg_right (a := u) hd
  have sv := le_add_of_nonneg_right (a := v) hd
  exact (h.isSharp hp su).d_square (h.isSharp hp sv) (by wt) (by wt)
    (h.localIso hq ne le) (h.localIso hq ne (by linarith))
    (h.rad_comm hp hq su le (by ring))

theorem hasRate : HasRate (fun u ↦ W.d (X.obj u)) X.speed := by
  refine HasRate.of_incr h.d_mono ?_
  intro d hd a b
  rcases le_total a b with le|le
  · exact h.incr d hd le
  · exact (h.incr d hd le).symm

end IsFlow

/-! ## Pass to stable cuts -/

section

omit [W.Here] in
theorem Valid.rad_pre (h : X.Valid) (x : ℝ → W.G.Cut) (p : Nat.Primes) (u v : ℝ) :
    (X.pre x).rad p u v = W.preMap (X.rad p u v) (x u) (x v) := by
  rw [preMap, (h.rad p u v).src, (h.rad p u v).tgt]
  rfl

namespace IsFlow

variable (h : X.IsFlow Q) (s : X.Stable Q x)
include h s

private theorem comp_rad_pre {q w} (hp : p ∈ Q) (hq : q ∈ Q) (hu : u ≤ v) (hv : v ≤ w) :
    (X.pre x).rad q v w ⊚ (X.pre x).rad p u v =
      W.preMap (X.rad q v w ⊚ X.rad p u v) (x u) (x w) := by
  rw [h.valid.rad_pre, h.valid.rad_pre]
  exact (W.preMap_comp (by wt) (by wt) (s.reg u) (s.reg v) (s.reg w)
    (s.map_eq hp hu).le (s.map_eq hq hv).le).symm

theorem pre : (X.pre x).IsFlow Q where
  valid := by
    intro e
    obtain ⟨p,u,v⟩ := e
    change (X.pre x).rad p u v :ₒ W.pre (X.obj u) (x u) ⟶ W.pre (X.obj v) (x v)
    rw [h.valid.rad_pre]
    wt
  two := h.two
  rad_self hp u := by rw [h.valid.rad_pre, h.rad_self hp, preMap_id, obj_pre]
  rad_comp hp _ _ _ hu hv := by
    rw [h.comp_rad_pre s hp hp hu hv, h.rad_comp hp hu hv, h.valid.rad_pre]
  rad_comm hp hq _ _ _ _ hu hu' diff := by
    rw [h.comp_rad_pre s hp hq hu (by linarith),
      h.comp_rad_pre s hq hp hu' (by linarith), h.rad_comm hp hq hu hu' diff]
  isSharp hp _ _ hu := by
    rw [h.valid.rad_pre]
    exact (h.isSharp hp hu).preMap (s.reg _) (s.map_eq hp hu)

end IsFlow

theorem FlowsIn.pre (h : X.FlowsIn Q B) (s : X.Stable Q x) :
    (X.pre x).FlowsIn Q B where
  toIsFlow := h.toIsFlow.pre s
  sharp hp _ _ hu := by
    rw [h.valid.rad_pre]
    exact (h.sharp hp hu).preMap (s.reg _) (s.map_eq hp hu)

end

section

omit [W.Here] in
theorem Valid.rad_post (h : X.Valid) (x : ℝ → W.G.Cut) (p : Nat.Primes) (u v : ℝ) :
    (X.post x).rad p u v = W.postMap (X.rad p u v) (x u) (x v) := by
  rw [postMap, (h.rad p u v).src, (h.rad p u v).tgt]
  rfl

namespace IsFlow

variable (h : X.IsFlow Q) (s : X.Stable Q x)
include h s

private theorem comp_rad_post {q w} (hp : p ∈ Q) (hq : q ∈ Q) (hu : u ≤ v) (hv : v ≤ w) :
    (X.post x).rad q v w ⊚ (X.post x).rad p u v =
      W.postMap (X.rad q v w ⊚ X.rad p u v) (x u) (x w) := by
  rw [h.valid.rad_post, h.valid.rad_post]
  exact (W.postMap_comp (by wt) (by wt) (s.reg u) (s.reg v) (s.reg w)
    (s.map_eq hp hu).le (s.map_eq hq hv).le).symm

theorem post : (X.post x).IsFlow Q where
  valid := by
    intro e
    obtain ⟨p,u,v⟩ := e
    change (X.post x).rad p u v :ₒ W.post (X.obj u) (x u) ⟶ W.post (X.obj v) (x v)
    rw [h.valid.rad_post]
    wt
  two := h.two
  rad_self hp u := by rw [h.valid.rad_post, h.rad_self hp, postMap_id, obj_post]
  rad_comp hp _ _ _ hu hv := by
    rw [h.comp_rad_post s hp hp hu hv, h.rad_comp hp hu hv, h.valid.rad_post]
  rad_comm hp hq _ _ _ _ hu hu' diff := by
    rw [h.comp_rad_post s hp hq hu (by linarith),
      h.comp_rad_post s hq hp hu' (by linarith), h.rad_comm hp hq hu hu' diff]
  isSharp hp _ _ hu := by
    rw [h.valid.rad_post]
    exact (h.isSharp hp hu).postMap (s.reg _) (s.map_eq hp hu)

end IsFlow

theorem FlowsIn.post (h : X.FlowsIn Q B) (s : X.Stable Q x) :
    (X.post x).FlowsIn Q B where
  toIsFlow := h.toIsFlow.post s
  sharp hp _ _ hu := by
    rw [h.valid.rad_post]
    exact (h.sharp hp hu).postMap (s.reg _) (s.map_eq hp hu)

end

omit [W.Here] in
theorem Stable.speed_pre (s : X.Stable Q x) : (X.pre x).speed = X.rate x := by
  rw [speed, obj_pre, obj_pre, (s.reg _).d_pre, (s.reg _).d_pre, rate]

omit [W.Here] in
theorem Stable.speed_post (s : X.Stable Q x) : (X.post x).speed = X.qrate x := by
  rw [speed, obj_post, obj_post, (s.reg _).d_post, (s.reg _).d_post]
  rfl

namespace IsFlow
variable (h : X.IsFlow Q) (s : X.Stable Q x)
include h s

theorem hasRate_deg :
    HasRate (fun w ↦ W.deg (X.obj w) (x w)) (X.rate x) := by
  rw [← s.speed_pre]
  exact (h.pre s).hasRate.cong (fun w ↦ (s.reg w).d_pre)

theorem hasRate_qdeg :
    HasRate (fun w ↦ W.qdeg (X.obj w) (x w)) (X.qrate x) := by
  rw [qrate_eq]
  exact h.hasRate.sub (h.hasRate_deg s)

theorem rate_nonneg : 0 ≤ X.rate x := by
  rw [← s.speed_pre]; exact (h.pre s).speed_nonneg

theorem qrate_nonneg : 0 ≤ X.qrate x := by
  rw [← s.speed_post]; exact (h.post s).speed_nonneg

theorem len_eq (u v : ℝ) : len (x u) = len (x v) := by
  rw [← (s.reg u).r_pre, ← (s.reg v).r_pre]
  exact (h.pre s).r_eq u v

theorem comap_eq (hp : p ∈ Q) (le : u ≤ v) :
    (W.η.arr (X.rad p u v)).comap (x v) = x u := by
  rwₒ [← s.map_eq hp le, (h.isogeny hp le).generic.mono.comap_map]

omit s

theorem stable_bot : X.Stable Q (fun _ ↦ ⊥) where
  reg w := (h.bundle w).reg_bot
  map_eq _ _ _ _ := map_bot _

theorem stable_full : X.Stable Q (fun w ↦ (W.η.ob (X.obj w)).full) where
  reg w := (h.bundle w).reg_full
  map_eq hp u v le := by
    rwₒ [map_full, (h.isogeny hp le).generic.epi.im,
      (W.η.arr_on (h.valid.rad _ u v)).tgt]

theorem rate_bot : X.rate (fun _ ↦ ⊥) = 0 := by
  rw [rate, (h.bundle 1).deg_bot, (h.bundle 0).deg_bot, sub_self]

variable (t : X.Stable Q y)
include s t

theorem stable_le_iff (u : ℝ) : x ≤ y ↔ x u ≤ y u := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  refine ⟨fun le ↦ le u, fun hu v ↦ ?_⟩
  rcases le_total u v with le|le
  · rw [← s.map_eq hp le, ← t.map_eq hp le]
    exact map_mono _ hu
  · rw [← h.comap_eq s hp le, ← h.comap_eq t hp le]
    exact comap_mono _ hu

theorem stable_ext (e : x u = y u) : x = y :=
  le_antisymm ((h.stable_le_iff s t u).mpr e.le) ((h.stable_le_iff t s u).mpr e.ge)

theorem stable_inf : X.Stable Q (fun w ↦ x w ⊓ y w) where
  reg w := (s.reg w).inf (t.reg w)
  map_eq hp u v le := by
    rwₒ [(h.isogeny hp le).generic.mono.map_inf, s.map_eq hp le, t.map_eq hp le]

-- Same arguments as stable_inf
set_option linter.unusedSectionVars false in
theorem stable_sup : X.Stable Q (fun w ↦ x w ⊔ y w) where
  reg w := (s.reg w).sup (t.reg w)
  map_eq hp u v le := by
    rwₒ [map_sup, s.map_eq hp le, t.map_eq hp le]

theorem rate_inf_add_sup :
    X.rate (fun w ↦ x w ⊓ y w) + X.rate (fun w ↦ x w ⊔ y w) =
      X.rate x + X.rate y :=
  ((h.hasRate_deg s).add (h.hasRate_deg t) |>.eq_of_le
    ((h.hasRate_deg (h.stable_inf s t)).add (h.hasRate_deg (h.stable_sup s t)))
    (fun w ↦ W.supermod (s.reg w) (t.reg w))).symm

theorem rate_mono (le : x ≤ y) : X.rate x ≤ X.rate y := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  rw [rate, rate, ← s.map_eq hp zero_le_one, ← t.map_eq hp zero_le_one]
  exact (h.isogeny hp zero_le_one).deg_map_diff_mono (s.reg 0) (t.reg 0) (le 0)

end IsFlow

omit [W.Here] in
theorem rate_full (X : W.C.Radial) :
    X.rate (fun w ↦ (W.η.ob (X.obj w)).full) = X.speed := by
  rw [rate, deg_full, deg_full, speed]

namespace FlowsIn

private theorem le_of_linear {a b c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → (a-b)*t ≤ c) : a ≤ b := by
  by_contra! hn
  obtain ⟨n,hn⟩ := Archimedean.arch (c+1) (sub_pos.mpr hn)
  rw [nsmul_eq_mul, mul_comm] at hn
  linarith only [hn, h n (Nat.cast_nonneg _)]

private theorem bounds (p : Nat.Primes) (r : ℝ) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ t : ℝ, 0 ≤ t → r*t ∈ Set.Icc (B.lowDepth p t * l) (B.highDepth p t * l)) :
    r ∈ Set.Icc (B.nuLo * l) (B.nuHi * l) := by
  constructor
  · refine le_of_linear (c := B.h * logPrime p * B.nuLo * l) ?_
    intro t ht
    have h' : (t - B.h * logPrime p) * B.nuLo ≤ B.lowDepth p t :=
      mul_le_mul_of_nonneg_right (le_max_left ..) B.nuLo_pos.le
    linarith only [(h t ht).1, mul_le_mul_of_nonneg_right h' hl]
  · refine le_of_linear (c := B.h * logPrime p * B.nuHi * l) ?_
    intro t ht
    have := (h t ht).2
    rw [Box.highDepth] at this
    linarith only [this]

variable (h : X.FlowsIn Q B) (s : X.Stable Q x)
include h

theorem speed_mem (u : ℝ) :
    X.speed ∈ Set.Icc (B.nuLo * W.r (X.obj u)) (B.nuHi * W.r (X.obj u)) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  refine bounds p _ (W.r_nonneg _) (fun t ht ↦ ?_)
  have := (h.sharp hp (le_add_of_nonneg_right (a := u) ht)).d_mem
  rwa [W.place_weight, one_mul, one_mul, h.hasRate u (u+t), add_sub_cancel_left] at this

include s

theorem rate_mem (u : ℝ) :
    X.rate x ∈ Set.Icc (B.nuLo * len (x u)) (B.nuHi * len (x u)) := by
  rw [← s.speed_pre, ← (s.reg u).r_pre]
  exact (h.pre s).speed_mem u

theorem qrate_mem (u : ℝ) :
    X.qrate x ∈ Set.Icc (B.nuLo * (W.r (X.obj u) - len (x u)))
      (B.nuHi * (W.r (X.obj u) - len (x u))) := by
  rw [← s.speed_post, ← (s.reg u).r_post]
  exact (h.post s).speed_mem u

theorem rate_interval (k : X.Stable Q y) (le : x ≤ y) (u : ℝ) :
    X.rate y - X.rate x ∈ Set.Icc (B.nuLo * (len (y u) - len (x u)))
      (B.nuHi * (len (y u) - len (x u))) := by
  obtain ⟨p,hp⟩ := h.two.nonempty
  refine bounds p _ (sub_nonneg.mpr (len_mono (le u))) (fun t ht ↦ ?_)
  have l := le_add_of_nonneg_right (a := u) ht
  have := (h.sharp hp l).deg_interval (s.reg u) (k.reg u) (le u)
    (s.map_eq hp l) (k.map_eq hp l)
  rwa [W.place_weight, one_mul, one_mul, h.hasRate_deg k u (u+t),
    h.hasRate_deg s u (u+t), add_sub_cancel_left, ← sub_mul] at this

end FlowsIn
end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
