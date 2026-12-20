module

public import OAI.NumberTheory.HeckeWeil.AR.Ultra
public import OAI.NumberTheory.HeckeWeil.AR.Flow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology

namespace Tra

variable {X : Type*} [Cat X]

/-- A curve on a tail, continued toward D with asymptotically no error. -/
def Good (D : Tits X) (p : ℝ → X) : Prop :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ t ≥ s, dist (flow D (p s) (t - s)) (p t) < ε

def sky : Ultrafilter ℝ := Ultrafilter.of atTop

lemma sky_le : (sky : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

private lemma escapes : ∃ f : ℝ → ℕ, Tendsto f atTop atTop := by
  choose f hf using (fun t : ℝ => exists_nat_gt t)
  exact ⟨f, tendsto_atTop.2 fun n => (eventually_ge_atTop (n : ℝ)).mono fun t ht =>
    Nat.cast_le (α := ℝ) |>.mp (ht.trans (hf t).le)⟩

instance : UL.Free sky := ⟨escapes.imp fun _ h => h.mono_left sky_le⟩

abbrev Ambient (D : Tits X) := UL sky D.path

def carrier (D : Tits X) : Set (Ambient D) :=
  {x | ∃ p, Good D p ∧ UL.Lim p x}

lemma good_ray (D : Tits X) : Good D D := fun ε hε =>
  (eventually_ge_atTop 0).mono fun s hs t ht => by
    rw [flow_apply D hs (sub_nonneg.mpr ht), add_sub_cancel, dist_self]
    exact hε

instance (D : Tits X) : Region.Pointed (carrier D) := ⟨⟨_, good_ray D, UL.lim_zero⟩⟩

variable {D : Tits X} {p q : ℝ → X}

lemma Good.approx (h : ∀ ε > 0, ∃ q, Good D q ∧ ∀ᶠ t in atTop, dist (q t) (p t) < ε) :
    Good D p := by
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨q, hq, hp⟩ := h _ hδ
  obtain ⟨T, hT⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop T, hq _ hδ] with s hs hq'
  intro t ht
  refine (dist_triangle4 _ (flow D (q s) (t - s)) (q t) _).trans_lt ?_
  have k := dist_flow_le D (p s) (q s) (t - s)
  rw [dist_comm (p s)] at k
  linarith [hT s hs, hT t (hs.trans ht), hq' t ht]

lemma Good.congr (hp : Good D p)
    (h : Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 0)) : Good D q :=
  .approx fun _ hε => ⟨_, hp, h.eventually_lt_const hε⟩

lemma Good.rel (hp : Good D p) (hq : Good D q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ t ≥ s, dist (p t) (q t) ≤ dist (p s) (q s) + ε := by
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε)] with s hps hqs
  intro t ht
  refine (dist_triangle4 _ (flow D (p s) (t - s)) (flow D (q s) (t - s)) _).trans ?_
  rw [dist_comm (p t)]
  linarith [hps t ht, hqs t ht, dist_flow_le D (p s) (q s) (t - s)]

lemma Good.near (hp : Good D p) : UL.Near sky p D.path := by
  obtain ⟨s, hs⟩ := (hp.rel (good_ray D) zero_lt_one).exists
  exact ⟨_, sky_le ((eventually_ge_atTop s).mono hs)⟩

lemma tendsto_final_dist (hp : Good D p) (hq : Good D q) {c : ℝ}
    (hc : Tendsto (fun t => dist (p t) (q t)) sky (𝓝 c)) :
    Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 c) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [hp.rel hq (half_pos (sub_pos.mpr hb))] with s hs
    have k := le_of_tendsto hc (show ∀ᶠ t in (sky : Filter ℝ),
      dist (p t) (q t) ≤ dist (p s) (q s) + (c - b) / 2 from
      sky_le ((eventually_ge_atTop s).mono hs))
    linarith
  · intro b hb
    obtain ⟨s, hs, hs'⟩ := (((hp.rel hq (half_pos (sub_pos.mpr hb))).filter_mono sky_le).and
      (hc.eventually_lt_const (show c < b - (b - c) / 2 by linarith))).exists
    exact (eventually_ge_atTop s).mono fun t ht => (hs t ht).trans_lt (by linarith)

-- Adapted from CAT.UL.diagonal as noted above (here atTop, not ultrafilter).
private lemma diag {P : ℕ → ℝ → Prop} (h : ∀ n, ∀ᶠ t in atTop, P n t) :
    ∃ d : ℝ → ℕ, Tendsto d atTop atTop ∧ ∀ᶠ t in atTop, P (d t) t := by
  classical
  obtain ⟨n, hn⟩ := escapes
  refine ⟨fun t => Nat.findGreatest (fun k => P k t) (n t), tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop j), h j] with _ hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le (n i)) hi

/-- For converging points represented by good paths, diagonalize slowly so
the new path stays eventually close to all sufficiently late paths (use actual
distance convergence, not just ultra). Thus it's good and represents the limit. -/
lemma isClosed_carrier (D : Tits X) : IsClosed (carrier D) := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨a, ha, ha'⟩ := exists_seq_forall_of_frequently hx
  choose p hp hp' using (fun n => show ∃ p, Good D p ∧ UL.Lim p (a n) from ha' n)
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ ∀ n, 0 < b n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => by positivity⟩
  have hd (n : ℕ) : ∀ᶠ t in atTop, ∀ m ∈ Finset.Iic n,
      dist (p m t) (p n t) < dist (a m) (a n) + b n :=
    (eventually_all_finset _).mpr fun m _ =>
      (tendsto_final_dist (hp m) (hp n) ((hp' m).dist (hp' n))).eventually_lt_const
        (lt_add_of_pos_right _ (hb' n))
  obtain ⟨d, hd₁, hd₂⟩ := diag hd
  let q t := p (d t) t
  have hrel (m : ℕ) {r : ℝ} (hr : dist (a m) x < r) :
      ∀ᶠ t in atTop, dist (p m t) (q t) < r := by
    have h := (((tendsto_const_nhds (x := a m)).dist ha).add hb).comp hd₁
    filter_upwards [hd₂, hd₁.eventually (eventually_ge_atTop m),
      h.eventually_lt_const (show _ < r by simpa using hr)] with t ht hm hk
    exact (ht m (Finset.mem_Iic.mpr hm)).trans hk
  have hq : Good D q := .approx fun ε hε => by
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp ha ε hε).exists
    exact ⟨_, hp m, hrel m hm⟩
  obtain ⟨z, hz⟩ := hq.near.lim
  have e : x = z := dist_le_zero.mp (le_of_tendsto_of_tendsto' (ha.dist tendsto_const_nhds)
    ((dist_self x) ▸ ha.dist (tendsto_const_nhds (x := x))) fun m => by
      apply le_of_forall_gt_imp_ge_of_dense
      intro r hr
      exact le_of_tendsto ((hp' m).dist hz)
        (sky_le ((hrel m hr).mono fun _ => le_of_lt)))
  exact ⟨_, hq, e.symm ▸ hz⟩

end Tra

namespace Tra
open scoped unitInterval

variable {X : Type*} [Cat X] {D : Tits X} {p q : ℝ → X}

/-- Tail pairs s ≤ t, s large. -/
private def tail : Filter (ℝ × ℝ) :=
  (atTop.comap Prod.fst) ⊓ 𝓟 {r | r.1 ≤ r.2}

private lemma event_tail {P : ℝ × ℝ → Prop} :
    (∀ᶠ r in tail, P r) ↔ (∀ᶠ s in atTop, ∀ t ≥ s, P (s, t)) := by
  rw [tail, eventually_inf_principal, eventually_comap]
  apply eventually_congr
  exact .of_forall fun s => ⟨fun h t => h (a := (s, t)) rfl, by
    rintro h ⟨s, t⟩ rfl; exact h t⟩

private lemma fst_tail : Tendsto Prod.fst tail atTop := fun _ h =>
  event_tail.mpr (Eventually.mono h fun _ hs _ _ => hs)

private lemma snd_tail : Tendsto Prod.snd tail atTop :=
  tendsto_atTop_mono' _ (event_tail.mpr (.of_forall fun _ _ h => h)) fst_tail

private lemma good_iff :
    Good D p ↔ Tendsto (fun r : ℝ × ℝ => dist (flow D (p r.1) (r.2 - r.1)) (p r.2))
      tail (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, event_tail]
  rfl

/-- Closure principle: a Lipschitz binary operation whose flow compatibility
error is controlled by the distance contraction slack preserves good paths.
Indeed that slack tends to zero since the distances converge. -/
lemma Good.combo (hp : Good D p) (hq : Good D q)
    (f : X → X → X)
    (h : ∀ x y z w, dist (f x y) (f z w) ≤ dist x z + dist y w)
    (hh : ∀ x y t, dist (flow D (f x y) t) (f (flow D x t) (flow D y t)) ^ 2 ≤
      dist x y ^ 2 - dist (flow D x t) (flow D y t) ^ 2) :
    Good D (fun t => f (p t) (q t)) := by
  obtain ⟨a, ha⟩ := hp.near.lim
  obtain ⟨b, hb⟩ := hq.near.lim
  have k := tendsto_final_dist hp hq (ha.dist hb)
  have k₁ := k.comp fst_tail
  let g (r : ℝ × ℝ) x := flow D x (r.2 - r.1)
  have E := (good_iff.mp hp).add (good_iff.mp hq)
  rw [zero_add] at E
  have k₂ : Tendsto (fun r : ℝ × ℝ => dist (g r (p r.1)) (g r (q r.1))) tail (𝓝 (dist a b)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (sub_zero (dist a b) ▸ (k.comp snd_tail).sub E) k₁ ?_ (fun _ => dist_flow_le ..)
    intro r
    have l := dist_triangle4 (p r.2) (g r (p r.1)) (g r (q r.1)) (q r.2)
    rw [dist_comm (p r.2) (g ..)] at l
    simp only [Function.comp_apply]
    linarith
  have k₃ := (((k₁.pow 2).sub (k₂.pow 2)).sqrt).add E
  rw [sub_self, Real.sqrt_zero, zero_add] at k₃
  apply good_iff.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) k₃
  exact (dist_triangle _ (f (g r (p r.1)) (g r (q r.1))) _).trans
    (add_le_add (Real.le_sqrt_of_sq_le (hh ..)) (h ..))

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.chord_map_slack {Y : Type*} [Cat Y] (f : X → Y)
    (h : ∀ x y, dist (f x) (f y) ≤ dist x y) (x y : X) (u : I) :
    dist (f (chord x y u)) (chord (f x) (f y) u) ^ 2 ≤
      dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have hu := u.property.1
  have hv := sub_nonneg.mpr u.property.2
  apply (cn ..).trans
  calc
    _ ≤ (1 - (u : ℝ)) * dist (chord x y u) x ^ 2 + u * dist (chord x y u) y ^ 2 -
        (1 - (u : ℝ)) * u * dist (f x) (f y) ^ 2 := by
      gcongr <;> apply h
    _ = (1 - (u : ℝ)) * u * (dist x y ^ 2 - dist (f x) (f y) ^ 2) := by
      rw [dist_chord_left, dist_chord_right]; ring
    _ ≤ _ := mul_le_of_le_one_left (sub_nonneg.mpr (by gcongr; apply h)) (by
      nlinarith [u.property.2])

lemma Good.chord (hp : Good D p) (hq : Good D q) (u : I) :
    Good D (fun t => chord (p t) (q t) u) :=
  hp.combo hq (fun x y => AR.chord x y u) (fun _ _ _ _ => (dist_chord_le ..).trans
      (add_le_add (mul_le_of_le_one_left dist_nonneg (sub_le_self _ u.property.1))
        (mul_le_of_le_one_left dist_nonneg u.property.2)))
    fun x y t => chord_map_slack (fun z => flow D z t) (fun _ _ => dist_flow_le ..) x y u

instance : Region.Geo (carrier D) where
  closed := isClosed_carrier _
  convex := by
    rintro a ⟨p, hp, hp'⟩ b ⟨q, hq, hq'⟩ u
    exact ⟨_, hp.chord hq u, hp'.chord hq' tendsto_const_nhds⟩

end Tra

/-- Transverse CAT space in direction D. -/
def Tra {X : Type*} [Cat X] (D : Tits X) :=
  Region (Tra.carrier D)

namespace Tra

open scoped unitInterval

variable {X : Type*} [Cat X] {D : Tits X} {a b : Tra D} {p q : ℝ → X}

instance : Cat (Tra D) :=
  inferInstanceAs (Cat (Region (carrier D)))

def ambient (a : Tra D) : Ambient D := Region.val a

lemma ambient_isometry : Isometry (ambient (D := D)) :=
  Isometry.of_dist_eq fun _ _ => rfl

/-- Path represents given point. -/
structure Lim (p : ℝ → X) (a : Tra D) : Prop where
  good : Good D p
  ultra : UL.Lim p a.ambient

lemma exists_lim (a : Tra D) : ∃ p, Lim p a := by
  obtain ⟨_, hp, hp'⟩ := Region.mem a
  exact ⟨_, hp, hp'⟩

def rep (a : Tra D) : ℝ → X := a.exists_lim.choose
lemma lim_rep (a : Tra D) : Lim a.rep a := a.exists_lim.choose_spec

lemma Good.lim (hp : Good D p) : ∃ a : Tra D, Lim p a := by
  obtain ⟨a, ha⟩ := hp.near.lim
  exact ⟨⟨a, _, hp, ha⟩, hp, ha⟩

lemma lim_zero : Lim D (0 : Tra D) := ⟨good_ray D, UL.lim_zero⟩

lemma Lim.unique (hp : Lim p a) (hq : Lim p b) : a = b :=
  ambient_isometry.injective (hp.ultra.unique hq.ultra)

lemma Lim.congr_dist (hp : Lim p a)
    (h : Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 0)) : Lim q a :=
  ⟨hp.good.congr h, hp.ultra.congr_dist (h.mono_left sky_le)⟩

lemma Lim.congr (hp : Lim p a) (h : ∀ᶠ t in atTop, p t = q t) : Lim q a :=
  hp.congr_dist (tendsto_const_nhds.congr' (h.mono fun _ ht => (dist_eq_zero.mpr ht).symm))

lemma Lim.eq (hp : Lim p a) (hq : Lim q b) (h : ∀ t, p t = q t) : a = b :=
  (hp.congr (.of_forall h)).unique hq

lemma Lim.dist (hp : Lim p a) (hq : Lim q b) :
    Tendsto (fun t => dist (p t) (q t)) atTop (𝓝 (dist a b)) :=
  tendsto_final_dist hp.good hq.good (hp.ultra.dist hq.ultra)

lemma Lim.size (hp : Lim p a) :
    Tendsto (fun t => Dist.dist (p t) (D t)) atTop (𝓝 (size a)) :=
  hp.dist lim_zero

/-- Point represented by path p (if good). -/
def point (D : Tits X) (p : ℝ → X) : Tra D := by
  classical
  exact if h : Good D p then h.lim.choose else 0

lemma Good.lim_point (hp : Good D p) : Lim p (point D p) := by
  unfold point
  rw [dite_eq_left hp]
  exact hp.lim.choose_spec

lemma Lim.dist_zero (hp : Lim p a) (hq : Lim q a) :
    Tendsto (fun t => Dist.dist (p t) (q t)) atTop (𝓝 0) := by simpa using hp.dist hq

lemma Lim.point_eq (hp : Lim p a) : point D p = a :=
  hp.good.lim_point.unique hp

lemma Lim.chord (hp : Lim p a) (hq : Lim q b) (u : I) :
    Lim (fun t => chord (p t) (q t) u) (chord a b u) :=
  ⟨hp.good.chord hq.good u, by
    rw [ambient_isometry.map_chord]
    exact hp.ultra.chord hq.ultra tendsto_const_nhds⟩

lemma Lim.approx (h : ∀ ε > 0, ∃ q b, Lim q b ∧ Dist.dist b a < ε ∧
    ∀ᶠ t in atTop, Dist.dist (q t) (p t) < ε) : Lim p a := by
  apply a.lim_rep.congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, b, hq, hb, hp⟩ := h _ (half_pos hε)
  filter_upwards [(hq.dist a.lim_rep).eventually_lt_const hb, hp] with t ht ht'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle_left ..).trans_lt (by simpa using add_lt_add ht ht')

end Tra

end OAI.NumberTheory.HeckeWeil.AR
