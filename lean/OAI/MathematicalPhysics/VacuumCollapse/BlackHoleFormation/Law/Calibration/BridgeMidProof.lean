module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Calibration.BridgeMid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Transit.BridgeSeams

/-!
# Transport through the middle slabs

Proof of the transport interface. Working with any approach to
the axis, we get an asymptotic price comparison by transferring
twice through a slab (ending with the deck price). The matching of
depths and labels at each seam ensures that the comparisons change
only by harmless constants and lower-order terms.

Thus we get uniform, ordinary constants for a fixed positive
depth collar sufficiently close to the axis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Law.Calibration
open SmoothBranching
open Filter Set Physical Pulse Transit Transport SmoothBranching.Ultra
open scoped Topology

section
variable {x y q e s : Hy ℝ} {p : Hy Prop}

lemma of_rate (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y))
    {K : ℝ} (r : Ev (x ≤ K * y)) : x ≲ y := by
  refine .of_at K ?_
  filter_upwards [hx, hy, r] with _ h g k
  rwa [abs_of_nonneg h, abs_of_nonneg g]

lemma to_rate (hy : Ev (0 ≤ y)) (r : x ≲ y)
    {M : Hy ℝ} (m : Near atTop M) : Ev (x ≤ M * y) := by
  obtain ⟨C, _, r⟩ := r
  filter_upwards [hy, r, near_atTop.mp m C] with _ hy r g
  rw [abs_of_nonneg hy] at r
  exact (le_abs_self _).trans (r.trans (mul_le_mul_of_nonneg_right g hy))

lemma of_compare (hq : Ev (0 ≤ q)) (hs : Ev (0 ≤ s))
    {K : ℝ} (k : Ev (Compare K q (s + e^2) p)) : Compared p q e s :=
  have hy := hs.mono (q := 0 ≤ s + e^2) fun h => add_nonneg h (sq_nonneg _)
  ⟨fun y => of_rate hy hq (y.mp k.left), fun n => of_rate hq hy (n.mp k.right)⟩

lemma to_compare (hq : Ev (0 ≤ q)) (hs : Ev (0 ≤ s))
    (c : Compared p q e s) {M : Hy ℝ} (m : Near atTop M) :
    Ev (Compare M q (s + e^2) p) :=
  (ev_imp.mpr fun y => to_rate hq (c.1 y) m).and
    (ev_imp.mpr fun n => to_rate (hs.mono fun h => add_nonneg h (sq_nonneg _)) (c.2 n) m)

end

lemma exp_ok {d : Hy ℝ} : Ev (0 ≤ Real.exp (-d)) := .of_forall (Real.exp_pos _).le

variable {a : Hearth} {L : Beacon} {z : V 3}
  {I : Set ℝ} {F : ℝ → Ferry} {u : ∀ x, Setup a L (F x)}

attribute [local irreducible] Old.Web.addr

section
variable [Lor.PathTheory] [Deck.API] (h : Trunk I u)
  {b d : Hy ℝ} (i : Ev (b ∈ I)) {T : Ultra.Family (Set (u b).scene.N)} {K : ℝ}
  (pay : Ev (Priced (u b).scene (F b).f (F b).addr (u b).foot.ff z K d T))
include h i pay

lemma across_ferry {x : Hy (V 4)} (hx : Start I (channel ∘ F) b x) :
    Result (channel ∘ F) b (newTest (u b) T) z (Real.exp (-d)) x := by
  refine transfer h.new_regular (h.new_trial i (pay.mono Priced.target)) exp_ok ?_ hx
  intro y hy top
  obtain ⟨n, q, land, scale, err⟩ := h.at_deck hy top
  have small := scale.2.trans_strict (h.new_regular.small hy.1)
  have c : Compared ((newTest (u b) T).yes y) q (dist ((F b).addr n) z) (Real.exp (-d)) := by
    refine of_compare (land.right.mono fun r => r.pos.le) exp_ok (K := K) ?_
    filter_upwards [land, pay, (near_zero_iff.mpr small).ev (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 4))] with _ ⟨e, r⟩ pay small
    have k := pay.compare _ rfl r.deck
    dsimp only at k
    rw [r.angle, r.depth, sub_sub_cancel, ← r.eq, ← e] at k
    exact k r.pos small
  have e : dist ((F b).addr n) ((F b).label y) ≲ q :=
    .trans (.of_ev_eq (.of_forall (dist_comm ..))) err
  exact (c.shift exp_ok small ((dist_shift _ _ z).trans e)).change exp_ok
    (.of_forall Iff.rfl) scale.symm .rfl

variable [Old.AddressAPI] (unit : rad z = 1)
include unit

lemma across_loft {x : Hy (V 4)} (hx : Start I (fun _ => loft a) b x) :
    Result (fun _ => loft a) b (oldTest (u b) T) (a.foldAddr z) (Real.exp (-d)) x := by
  refine transfer h.old_regular (h.old_trial i (pay.mono Priced.target)) exp_ok ?_ hx
  intro y hy top
  obtain ⟨w, n, hw, cut, scale, left, right⟩ := h.at_cut hy top
  have c := across_ferry h i pay hw
  have e : Ev ((newTest (u b) T).yes w ↔ (oldTest (u b) T).yes y) := by
    filter_upwards [i, cut] with _ i k
    change Accepted (u b).scene T ((u b).foot.pp w) ↔
      Accepted (u b).scene T ((u b).seat.future y)
    rw [k.2.2 b i]
  have ang : dist n z ≐ dist (a.foldAddr n) (a.foldAddr z) := by
    obtain ⟨_, _, _, r⟩ := h.seed
    obtain ⟨_, _, v⟩ := r.addr_iso.bounds
    have k := cut.mono fun k => v k.2.1 unit
    exact ⟨of_rate (.of_forall dist_nonneg) (.of_forall dist_nonneg) k.right,
      of_rate (.of_forall dist_nonneg) (.of_forall dist_nonneg) k.left⟩
  have f := Compared.shift c exp_ok (h.new_regular.small hw.1) ((dist_shift _ _ z).trans right)
  have g := f.change exp_ok e scale.symm ang
  exact g.shift exp_ok (h.old_regular.small hy.1) ((dist_shift _ _ _).trans
    (.trans (.of_ev_eq (.of_forall (dist_comm ..))) (left.trans scale.2)))

lemma across_fold {M : Hy ℝ} (nm : Near atTop M) :
    Ev (Rate (u b).scene a.c (u b).seat.panel (a.foldAddr z) M⁻¹ M d T) := by
  have cmp : Ev (∀ p ∈ Chamber.pre a.c, p 0 = 0 → -a.c.h.gap p ≤ M⁻¹ →
      Compare M (-a.c.h.gap p)
        (Real.exp (-d) + dist (angle (sp p)) (a.foldAddr z) ^ 2)
        (p ∈ arrivalSet (u b).scene (u b).seat.panel T)) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      ev_imp.mpr fun t => ev_imp.mpr fun l => ?_
    have pos := hp.mono fun g => (neg_pos.mpr g.2).le
    obtain ⟨y, hy, scale, join⟩ := h.at_fold i (hp.and t)
      ((Bound.of_le pos l).trans_strict (near_zero_iff.mp (nm.map tendsto_inv_atTop_zero)))
    refine to_compare pos exp_ok
      (Compared.change (across_loft h i pay unit hy) exp_ok ?_ scale ?_) nm
    · filter_upwards [i, join] with _ i j
      change Accepted (u b).scene T ((u b).seat.future y) ↔
        Accepted (u b).scene T ((u b).rear p)
      rw [j.2 b i]
    · exact .of_ev_eq (join.left.mono fun e => by rw [e])
  filter_upwards [pay, cmp] with _ pay c
  refine ⟨pay.target, fun p k t l => (c p k t l).1, ?_⟩
  intro p k t l ang lt
  by_contra no
  apply lt.not_ge
  simpa [ang] using (c p k t l).2 no

end

public theorem uniformProvider [Lor.PathTheory] [Deck.API] [Old.AddressAPI] : MidAPI where
  uniform {I _} compact sub {_} s {_ _ u} ready {z} unit K := by
    have ev : ∀ᶠ M in atTop, ∀ x ∈ I, Transfer (u x) z K M⁻¹ M := by
      refine eventually_iff_near.mpr fun _ m => ev_forall.mpr fun _ => ev_imp.mpr fun i => ?_
      have ne : I.Nonempty := let ⟨_, k⟩ := i.exists_point; ⟨_, k⟩
      have h : Trunk I u := ⟨compact, ne, restrict_series s sub, fun k => ready _ k⟩
      exact ev_forall.mpr fun _ => ev_forall'.mpr fun _ => ev_imp.mpr fun pay =>
        across_fold h i pay unit m
    obtain ⟨_, pos, ok⟩ := ((eventually_gt_atTop 0).and ev).exists
    exact ⟨_, inv_pos.mpr pos, _, pos, ok⟩

end Law.Calibration
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Law.Calibration.uniformProvider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
