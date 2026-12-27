module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ApiClip

/-!
# Uniform tail bounds on rolls

Thresholds in digit units (binary). `Cool` means cold tail up to
threshold, `Warm` hot tail above threshold, with some uniform rate,
eventually in macro filter.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Roll

variable {I : Type} {e : Macro I} {J K : Span}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {x y : e.Roll J α} {z : e.Roll J β} {h h' : I → ℝ}


lemma Cool.retarget (hx : x.Cool h) {d : ℝ}
    (hd : ∀ᶠ i in e.filter, h' i ≤ h i + d) : x.Cool h' :=
  let ⟨_,u⟩ := hx
  ⟨_,(u.and hd).mono fun _ hi => hi.1.retarget _ hi.2⟩

lemma Warm.retarget (hx : x.Warm h) {d : ℝ}
    (hd : ∀ᶠ i in e.filter, h i ≤ h' i + d) : x.Warm h' :=
  let ⟨_,u⟩ := hx
  ⟨_,(u.and hd).mono fun _ hi => hi.1.retarget _ hi.2⟩

lemma Cool.mono (hx : x.Cool h) (hd : ∀ᶠ i in e.filter, h' i ≤ h i) : x.Cool h' :=
  hx.retarget (d := 0) (by simpa)

lemma Warm.mono (hx : x.Warm h) (hd : ∀ᶠ i in e.filter, h i ≤ h' i) : x.Warm h' :=
  hx.retarget (d := 0) (by simpa)

lemma Cool.pair (hx : x.Cool h) (hz : z.Cool h) :
    ∃ K, ∀ᶠ i in e.filter, (x.p i).Cool K (h i) ∧ (z.p i).Cool K (h i) := by
  obtain ⟨C,u⟩ := hx
  obtain ⟨D,v⟩ := hz
  refine ⟨max C D, (u.and v).mono fun i hi => ?_⟩
  exact ⟨hi.1.mono (le_max_left ..) le_rfl, hi.2.mono (le_max_right ..) le_rfl⟩

lemma Cool.perm (hx : x.Cool h) (a : α ≃ β) : (x.perm a).Cool h :=
  let ⟨_,u⟩ := hx
  ⟨_,u.mono fun _ hi => hi.perm a⟩

lemma Cool.ten (hx : x.Cool h) (hz : z.Cool h) : (x.ten z).Cool h :=
  let ⟨_,u⟩ := hx.pair hz
  ⟨_,u.mono fun _ hi => hi.1.ten hi.2⟩

lemma Warm.pair (hx : x.Warm h) (hz : z.Warm h) :
    ∃ K, ∀ᶠ i in e.filter, (x.p i).Warm K (h i) ∧ (z.p i).Warm K (h i) := by
  obtain ⟨C,u⟩ := hx
  obtain ⟨D,v⟩ := hz
  refine ⟨max C D, (u.and v).mono fun i hi => ?_⟩
  exact ⟨hi.1.mono (le_max_left ..) le_rfl, hi.2.mono (le_max_right ..) le_rfl⟩

lemma Warm.perm (hx : x.Warm h) (a : α ≃ β) : (x.perm a).Warm h :=
  let ⟨_,u⟩ := hx
  ⟨_,u.mono fun _ hi => hi.perm a⟩

lemma Warm.ten (hx : x.Warm h) (hz : z.Warm h) : (x.ten z).Warm h :=
  let ⟨_,u⟩ := hx.pair hz
  ⟨_,u.mono fun _ hi => hi.1.ten hi.2⟩

lemma Cool.act (hx : x.Cool h) {g : I → Matrix α α ℝ} {C : ℝ}
    (hg : ∀ᶠ i in e.filter, (∀ r s, |g i r s| ≤ C) ∧ (∀ r s, |(g i)⁻¹ r s| ≤ C)) :
    (x.act g).Cool h := by
  obtain ⟨r,hx⟩ := hx
  obtain ⟨_,u⟩ := World.Pad.act_rate α C r
  exact ⟨_,(hx.and hg).mono fun _ hi => (u hi.2.1 hi.2.2).1 hi.1⟩

lemma Cool.dilate (hx : x.Cool h) (t : I → ℝ) :
    (x.dilate t).Cool (fun i => h i + t i / Real.log 2) := by
  obtain ⟨r,hx⟩ := hx
  obtain ⟨_,u⟩ := World.Pad.act_scalar_rate α r
  exact ⟨_,hx.mono fun _ hi => (u _).1 hi⟩

lemma Cool.low_left (hx : x.Cool h) (y : e.Roll J α) : (x.low y).Cool h := by
  obtain ⟨_,hx⟩ := hx; exact ⟨_,hx.mono fun _ hi => hi.low_left _⟩

lemma Cool.low_right (hy : y.Cool h) (x : e.Roll J α) : (x.low y).Cool h := by
  obtain ⟨_,hy⟩ := hy; exact ⟨_,hy.mono fun _ hi => hi.low_right _⟩

lemma Cool.high (hx : x.Cool h) (hy : y.Cool h) : (x.high y).Cool h := by
  obtain ⟨r,k⟩ := hx.pair hy
  obtain ⟨_,u⟩ := World.Pad.compare_rate α r
  exact ⟨_,k.mono fun _ hi => u.1 hi.1 hi.2⟩

lemma Cool.clip (hx : x.Cool h) (hk : K ≤ J) : (x.clip hk).Cool h := by
  obtain ⟨r,hx⟩ := hx
  obtain ⟨_,u⟩ := World.Pad.clip_rate α r
  exact ⟨_,hx.mono fun _ hi => (u hk).1 hi⟩

lemma Warm.act (hx : x.Warm h) {g : I → Matrix α α ℝ} {C : ℝ}
    (hg : ∀ᶠ i in e.filter, (∀ r s, |g i r s| ≤ C) ∧ (∀ r s, |(g i)⁻¹ r s| ≤ C)) :
    (x.act g).Warm h := by
  obtain ⟨r,hx⟩ := hx
  obtain ⟨_,u⟩ := World.Pad.act_rate α C r
  exact ⟨_,(hx.and hg).mono fun _ hi => (u hi.2.1 hi.2.2).2 hi.1⟩

lemma Warm.dilate (hx : x.Warm h) (t : I → ℝ) :
    (x.dilate t).Warm (fun i => h i + t i / Real.log 2) := by
  obtain ⟨r,hx⟩ := hx
  obtain ⟨_,u⟩ := World.Pad.act_scalar_rate α r
  exact ⟨_,hx.mono fun _ hi => (u _).2 hi⟩

lemma Warm.high_left (hx : x.Warm h) (y : e.Roll J α) : (x.high y).Warm h := by
  obtain ⟨_,hx⟩ := hx; exact ⟨_,hx.mono fun _ hi => hi.high_left _⟩

lemma Warm.high_right (hy : y.Warm h) (x : e.Roll J α) : (x.high y).Warm h := by
  obtain ⟨_,hy⟩ := hy; exact ⟨_,hy.mono fun _ hi => hi.high_right _⟩

lemma Warm.low (hx : x.Warm h) (hy : y.Warm h) : (x.low y).Warm h := by
  obtain ⟨r,k⟩ := hx.pair hy
  obtain ⟨_,u⟩ := World.Pad.compare_rate α r
  exact ⟨_,k.mono fun _ hi => u.2 hi.1 hi.2⟩

lemma Warm.clip (hx : x.Warm h) (hk : K ≤ J) : (x.clip hk).Warm h := by
  obtain ⟨r,hx⟩ := hx
  obtain ⟨_,u⟩ := World.Pad.clip_rate α r
  exact ⟨_,hx.mono fun _ hi => (u hk).2 hi⟩

/-! ## Peeking in a tail -/

omit [DecidableEq α] in
private lemma cool_length (J : Span) (K : ℝ) :
    ∃ C, ∀ {S : World} {b : α → Band} {x : S.Pad J α} {r : ℝ},
      x.Cool K r →
      (∀ t, (b t).lo = (b t).hi ∨ (b t).hi ≤ r) →
      (x.view b).len ≤ J.lo * Real.log (Nat.card (Labels b)) + C := by
  refine ⟨2 * decay (decay.total K) 0 * Nat.card α, ?_⟩
  intro S b x r hx hb
  have h (j) (hj : j ∈ Labels.positions b) : 0 ≤ r - j := by
    obtain ⟨t,ht⟩ := Labels.mem_positions.mp hj
    obtain ⟨hl,hh⟩ := Band.single_le_iff.mp ht
    rcases hb t with e | h
    · omega
    exact sub_nonneg.mpr ((Int.cast_mono hh.le).trans h)
  have hc := (World.Sky.Cool.peel (hx b) (x.caps_view _) (Labels.split_nil' b) le_rfl h).2
  rw [World.Sky.restrict_self] at hc
  exact sub_le_iff_le_add'.mp (abs_le.mp hc).2

omit [DecidableEq α] in
private lemma warm_length (J : Span) (K : ℝ) :
    ∃ C, ∀ {S : World} {b : α → Band} {x : S.Pad J α} {r : ℝ},
      x.Warm K r →
      (∀ t, (b t).lo = (b t).hi ∨ r ≤ (b t).lo) →
      J.hi * Real.log (Nat.card (Labels b)) ≤ (x.view b).len + C := by
  refine ⟨2 * decay (decay.total K) 0 * Nat.card α, ?_⟩
  intro S b x r hx hb
  have h (j) (hj : j ∈ Labels.positions b) : 0 ≤ (j:ℝ) - r := by
    obtain ⟨t,ht⟩ := Labels.mem_positions.mp hj
    obtain ⟨hl,hh⟩ := Band.single_le_iff.mp ht
    rcases hb t with e | h
    · omega
    exact sub_nonneg.mpr (h.trans (Int.cast_mono hl))
  have hc := (World.Sky.Warm.peel (hx b) (x.caps_view _) (Labels.split_nil b) le_rfl h).2
  rw [World.Sky.restrict_self] at hc
  rw [abs_sub_comm] at hc
  exact sub_le_iff_le_add'.mp (abs_le.mp hc).2

variable {A : Strip (I × ℕ) α}

lemma Cool.peek' (hx : x.Cool h)
    (hb : ∀ᶠ j in e.full.filter, ∀ t,
      (A j t).lo = (A j t).hi ∨ (A j t).hi ≤ h j.1) :
    x.peek A = e.full.anchor A.L J.lo := by
  obtain ⟨K,u⟩ := hx
  obtain ⟨C,hC⟩ := cool_length (α := α) J K
  refine (Obj.eq_of_len (x.caps_peek A).lo ?_).symm
  rw [(x.rep_peek A).len, Obj.len_anchor, Macro.span]
  conv_rhs => rw [← add_zero (_ • _), ← e.full.scale_const C]
  dscale
  filter_upwards [e.eventually_fst.mpr u,hb] with j hj bj
  exact hC hj bj

lemma Warm.peek' (hx : x.Warm h)
    (hb : ∀ᶠ j in e.full.filter, ∀ t,
      (A j t).lo = (A j t).hi ∨ h j.1 ≤ (A j t).lo) :
    x.peek A = e.full.anchor A.L J.hi := by
  obtain ⟨K,u⟩ := hx
  obtain ⟨C,hC⟩ := warm_length (α := α) J K
  refine Obj.eq_of_len (x.caps_peek A).hi ?_
  rw [(x.rep_peek A).len, Obj.len_anchor, Macro.span]
  conv_rhs => rw [← add_zero (e.full.scale _), ← e.full.scale_const C]
  dscale
  filter_upwards [e.eventually_fst.mpr u,hb] with j hj bj
  exact hC hj bj

lemma Cool.peek (hx : x.Cool h) (hb : ∀ᶠ j in e.full.filter, ∀ t, (A j t).hi ≤ h j.1) :
    x.peek A = e.full.anchor A.L J.lo :=
  hx.peek' (hb.mono fun _ hj t => .inr (hj t))

lemma Warm.peek (hx : x.Warm h) (hb : ∀ᶠ j in e.full.filter, ∀ t, h j.1 ≤ (A j t).lo) :
    x.peek A = e.full.anchor A.L J.hi :=
  hx.peek' (hb.mono fun _ hj t => .inr (hj t))

lemma Cool.restrict (hx : x.Cool h) {B : Strip I α}
    (hb : ∀ᶠ i in e.filter, ∀ t, (B i t).hi ≤ h i) :
    x.restrict B = e.full.anchor B.outer.L J.lo :=
  hx.peek (e.eventually_fst.mpr hb)

lemma Warm.restrict (hx : x.Warm h) {B : Strip I α}
    (hb : ∀ᶠ i in e.filter, ∀ t, h i ≤ (B i t).lo) :
    x.restrict B = e.full.anchor B.outer.L J.hi :=
  hx.peek (e.eventually_fst.mpr hb)

end BSD.Ad.Macro.Roll

end OAI.NumberTheory.BirchSwinnertonDyer
