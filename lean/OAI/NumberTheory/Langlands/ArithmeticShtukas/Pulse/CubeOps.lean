module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Voice
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
import OAI.NumberTheory.Langlands.PathGap
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Feed
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pad
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Size
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.WatchOps

/-!
# Endpoint stability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

  {Z : Sheet ι κ} {δ : ℝ}

namespace Booth

variable [Panel] {p : Nat.Primes} {v : AbovePrime E p}
  {G : Geo finiteKit} {M : PhysicalModel p G} {w t : ℝ}
  {P : PlaceTower} (k : Booth s P v M w) {b : GL ι ℚ_[p.val]}

include k

omit [Panel] [Fintype κ] in
lemma change {κ' : Type} (Z : Sheet ι κ') : Booth (s.change Z) P v M w :=
  ⟨k.player,k.good.change Z⟩

lemma digit_dist {κ' : Type} [Fintype κ'] {Z : Sheet ι κ'} (h : Z.count ≤ s.S.count)
    (ht : 0 ≤ t) (hs : s.through P v b t) (hz : (s.change Z).through P v b t) :
    dist (s.digit P v M b t) ((s.change Z).digit P v M b t) ^ 2
      = w * (t^2 * (s.S.total - Z.total)) := by
  have e := k.player.point_dist (s.env b)
    (show Fr.SubTo t (s.path P v) ((s.change Z).path P v)
      from (FoldAPI.laws (s.θ v) (k.good.frSplit P)).ordered h t) hs hz ht
  rw [show (s.env b).g = s.Λ.fin p.val from rfl, k.rate,
     show s.Λ = (s.change Z).Λ from rfl,(k.change Z).rate] at e
  exact e

private lemma leg (h : s.S.Near Z δ) (ht : 0 ≤ t) (hs : s.through P v b t) :
    dist (s.digit P v M b t) ((s.change (s.S.meet Z)).digit P v M b t)
      ≤ t * √(w * (Fintype.card κ * (2 * δ))) := by
  have le := s.S.count_meet_le Z
  have hz : (s.change (s.S.meet Z)).through P v b t :=
    ⟨Scene.step ..,hs.le, hs.lower.trans ((FoldAPI.laws _ (k.good.frSplit P)).ordered le t),
       (k.change _).good.upper P t⟩
  rw [← sqrt_sq ht, ← sqrt_mul (sq_nonneg _)] -- affects lhs
  rw [sqrt_sq ht]
  apply le_sqrt_of_sq_le
  rw [k.digit_dist le ht hs hz, mul_left_comm]
  gcongr
  · exact k.player.model.pos.le
  · linarith [h.to_meet.total]

lemma edge_digit (h : s.S.Near Z δ)
    (ht : 0 ≤ t) (hs : s.through P v b t) (hz : (s.change Z).through P v b t) :
    dist (s.digit P v M b t) ((s.change Z).digit P v M b t) ≤ t * edge κ w δ := by
  have u := (k.change Z).leg h.symm ht hz
  change dist _ ((s.change (Z.meet s.S)).digit ..) ≤ _ at u
  erw [← h.meet_comm, dist_comm] at u
  apply (dist_triangle _ _ _).trans ((add_le_add (k.leg h ht hs) u).trans_eq ?_)
  rw [edge, ← mul_add, ← two_mul]

lemma edge_spoken (h : s.S.Near Z δ) (ht : 0 ≤ t)
    {x y : State G A} (hx : s.Spoken P v M z t x)
    (hy : (s.change Z).Spoken P v M z t y) :
    dist x y ≤ t * edge κ w δ := by
  obtain ⟨_,bs,bz⟩ := ((k.often t).and ((k.change Z).often t)).exists
  have := k.control
  exact (Heard.dist_le (k.through_heard ht bs hx) ((k.change Z).through_heard ht bz hy)).trans
    ((dist_listen ..).trans_le (k.edge_digit h ht bs bz))

end Booth

namespace Arena

variable {D : Arena E} [D.Good] [Panel] {x y : State D.gen A}

lemma Ticket.edge_at (h : s.S.Near Z δ)
    (hx : D.Ticket s z x) (hy : D.Ticket (s.change Z) z y)
    (j : Post E) (g : s.Good j.2) (m : s.Even z j.2) (n : (s.change Z).Even z j.2) :
    dist x y ≤ edge κ D.w δ :=
  Good.recognize j _ _ _ fun t ht =>
    (D.booth j g).edge_spoken h ht.le (hx j g m t ht) (hy j (g.change _) n t ht)

lemma Ticket.dist (h : s.S.Near Z δ) {r : ℝ} (fed : s.FedAt z r) (hr : 0 ≤ r)
    (len : ∀ i, Z.len i ≤ s.S.len i + r)
    (hx : D.Ticket s z x) (hy : D.Ticket (s.change Z) z y) :
    dist x y ≤ edge κ D.w δ := by
  obtain ⟨p,v,m⟩ := fed.monitor
  have m' : (s.change Z).Monitor z v := m.adjust h.1 (by simpa using len)
  exact hx.edge_at h hy ⟨p,v⟩ m.1 (m.even hr) (m'.even le_rfl)

end Arena

open Filter Topology in
lemma small_edge (κ : Type) [Fintype κ] (w : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ δ > 0, edge κ w δ < e := by
  have h : Continuous (edge κ w) := by unfold edge; fun_prop
  have a : ∀ᶠ x in 𝓝[>] (0 : ℝ), edge κ w x < e :=
    h.continuousWithinAt.eventually (gt_mem_nhds (by simpa [edge] using he))
  exact ((eventually_mem_nhdsWithin.and a)).exists

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Cube estimate to approximation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open MeasureTheory

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

  {J : Finset κ} {D : Arena E}

section
omit [Fintype κ]

open Classical in
lemma roll_apply (J : Finset κ) (r : Dice κ) (i : κ) :
    roll J r i = if i ∈ J then (r i : ℝ) else 0 := by
  simp [roll, Finset.sum_apply, Pi.single_apply]

@[simp] lemma roll_zero (J : Finset κ) : roll J 0 = 0 := by
  ext; simp [roll_apply]

@[simp] lemma roll_empty (r : Dice κ) : roll ∅ r = 0 := by simp [roll]

namespace Scene

@[simp] lemma translate_zero (s : Scene ι E κ) : s.translate 0 = s := by
  simp [translate, change]

lemma translate_add (s : Scene ι E κ) (x y) : s.translate (x+y) = (s.translate x).translate y := by
  simp [translate, change, Sheet.translate_add]

@[simp] lemma cube_zero (s : Scene ι E κ) (J) : s.cube J 0 = s := by simp [cube]
@[simp] lemma cube_empty (s : Scene ι E κ) (r) : s.cube ∅ r = s := by simp [cube]

end Scene
end

namespace Scene

lemma near_cube (s : Scene ι E κ) (J) {x y : Dice κ} {δ : ℝ} (h : dist x y ≤ δ) :
    (s.cube J x).S.Near (s.cube J y).S δ := by
  have le (i : κ) : |roll J x i - roll J y i| ≤ δ := by
    rw [roll_apply, roll_apply]
    split
    · exact (dist_le_pi_dist x y i).trans h
    · simpa using dist_nonneg.trans h
  refine ⟨rfl, ?_, ?_⟩ <;> simpa [cube, translate, change, Sheet.translate]

lemma free_univ (s : Scene ι E κ) : s.Free Finset.univ :=
  fun _ a _ h => False.elim (h (Finset.mem_univ a))

lemma FedAt.cube {d} (h : s.FedAt z d) (J) (r) : (s.cube J r).FedAt z d :=
  h.translate _

end Scene

namespace Arena

@[simp] lemma row_zero (D : Arena E) (s : Scene ι E κ) (J) (z : Watch s.Λ A) :
    D.row s J z 0 = D.sit s z := by
  unfold row Scene.cube Scene.translate
  rw [roll_zero, Sheet.translate_zero]
  rfl

variable {C : ℝ}

lemma Crew.base (h : D.Crew s J C) : D.Seats s := by
  rw [← s.cube_zero J]
  exact h.seats 0

lemma Crew.mono {C' : ℝ} (h : D.Crew s J C) (le : C ≤ C') : D.Crew s J C' where
  seats := h.seats
  mean fed _ _ hb size := (h.mean fed hb size).trans (by
    have := size.1
    gcongr)

lemma Installed.seats (h : D.Installed) (s : Scene ι E κ) : D.Seats s :=
  let ⟨_,_,c⟩ := h (κ := κ) s.key
  (c s rfl s.free_univ).base

variable [Panel] [D.Good] (h : ∀ r, D.Seats (s.cube J r)) (fed : s.Fed z)
include h fed

lemma row_dist {x y : Dice κ} {δ : ℝ} (le : dist x y ≤ δ) :
    dist (D.row s J z x) (D.row s J z y) ≤ edge κ D.w δ :=
  Ticket.dist (s.near_cube J le) (fed.cube J x) le_rfl
    (by simp [Scene.cube,Scene.translate,Scene.change])
    (D.seated (h x) (fed.cube J x)) (D.seated (h y) (fed.cube J y))

lemma continuous_row : Continuous (D.row s J z) := by
  rw [Metric.continuous_iff]
  intro x ε he
  obtain ⟨δ,hδ,lt⟩ := small_edge κ D.w he
  exact ⟨δ,hδ,fun _ hy => (row_dist h fed hy.le).trans_lt lt⟩

end Arena

open Set in
lemma open_volume : Measure.IsOpenPosMeasure (volume : Measure unitInterval) where
  open_pos U h ne := by
    rcases h with ⟨S,hS,rfl⟩
    rw [unitInterval.volume_apply]
    obtain ⟨x,hx⟩ := ne
    have : x.val ∈ closure (Ioo (0:ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact x.property
    apply ne_of_gt
    refine ((hS.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.mp this _ hS hx)).trans_le
      (measure_mono fun y hy => ⟨⟨y,Ioo_subset_Icc_self hy.2⟩,hy.1,rfl⟩)
attribute [scoped instance] open_volume

private lemma cheap_ball (κ : Type) [Fintype κ] {δ : ℝ} (hδ : 0 < δ) (r₀ : Dice κ) :
    ∃ A ≥ 1, ∀ (f : Dice κ → ENNReal) (C : ℝ), 0 < C →
      (∫⁻ r, f r) ≤ ENNReal.ofReal C →
      ∃ r, dist r r₀ ≤ δ ∧ f r ≤ ENNReal.ofReal (A * C) := by
  let U : Set (Dice κ) := Metric.ball r₀ δ
  have hu : 0 < volume U := Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hδ)
  let m := (volume U).toReal
  have mp : 0 < m := ENNReal.toReal_pos hu.ne' (measure_ne_top _ _)
  refine ⟨1 + m⁻¹, le_add_of_nonneg_right (by positivity),fun f C hc le => ?_⟩
  by_contra! h
  let y := ENNReal.ofReal ((1 + m⁻¹) * C)
  have : y * volume U ≤ ENNReal.ofReal C := calc
    _ = ∫⁻ _ in U, y := by simp
    _ ≤ ∫⁻ r in U, f r := setLIntegral_mono' Metric.isOpen_ball.measurableSet
      fun r hr => (h r (Metric.mem_ball.mp hr).le).le
    _ ≤ ∫⁻ r, f r := setLIntegral_le_lintegral ..
    _ ≤ _ := le
  have lt : C < ((1 + m⁻¹) * C) * m := by
    rw [mul_right_comm, add_mul, inv_mul_cancel₀ mp.ne']
    nlinarith
  apply this.not_gt
  rw [← ENNReal.ofReal_toReal (measure_ne_top volume U)]
  unfold y
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).mpr lt

namespace Arena

lemma price_le (D : Arena E) {x : State D.gen A} {y : ℝ} (hy : 0 ≤ y) :
    D.price x ≤ ENNReal.ofReal y ↔ D.W.height x ≤ y := by
  exact ⟨fun le => le_of_not_gt fun lt =>
    le.not_gt (EReal.toENNReal_lt_toENNReal (by positivity) lt), EReal.toENNReal_le_toENNReal⟩

variable [Panel] [D.Good]

lemma rehearsal (κ : Type) [Fintype κ] (D : Arena E) [D.Good] {ε : ℝ} (he : 0 < ε)
    (r₀ : Dice κ) :
    ∃ K ≥ 1, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {s : Scene ι E κ} {C J}, 1 ≤ C → D.Crew s J C →
      ∀ {A : Lab finiteKit} {z : Watch s.Λ A}, s.Fed z →
      ∀ {b d}, s.Before b → s.Size z d →
      ∃ r, dist (D.row s J z r) (D.row s J z r₀) ≤ ε ∧
        D.W.height (D.row s J z r) ≤ ↑(K * C * d * exp b : ℝ) := by
  obtain ⟨δ,hδ,lt⟩ := small_edge κ D.w he
  obtain ⟨K,hK,B⟩ := cheap_ball κ hδ r₀
  refine ⟨K,hK,fun hc h _ _ fed _ _ hb sz => ?_⟩
  have := sz.1
  obtain ⟨r,e,le⟩ := B _ _ (by positivity) (h.mean fed hb sz)
  exact ⟨r, (row_dist h.seats fed e).trans lt.le,
    (D.price_le (by positivity)).mp (by simpa only [mul_assoc] using le)⟩

omit [Panel] [D.Good] in
lemma Installed.uniform (h : D.Installed) {K : Set (Scene.Key ι E)} (f : K.Finite)
    (κ : Type) [Fintype κ] :
    ∃ C ≥ 1, ∀ s : Scene ι E κ, s.key ∈ K → D.Crew s Finset.univ C := by
  choose c _ g using h (ι := ι) (κ := κ)
  obtain ⟨R,hR⟩ := (f.image c).bddAbove
  exact ⟨max 1 R,le_max_left ..,fun s hs => (g _ s rfl s.free_univ).mono
    (le_max_of_le_right (hR ⟨_,hs,rfl⟩))⟩

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Common pad beneath a prime ceiling
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open LatticeModifications Period Real

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Period ι} {R : ℝ}

lemma exists_net (Λ : Period ι) : ∃ R ≥ 0, Λ.Net R := by
  obtain ⟨d,h⟩ := Λ.exists_match
  obtain ⟨L,f⟩ : ∃ L, Λ.ml.IsBasis L := ⟨_,h.isBasis⟩
  let C := L.toLinearMap.toContinuousLinearMap
  refine ⟨‖C‖, norm_nonneg _, ?_⟩
  intro x
  obtain ⟨x,rfl⟩ := L.surjective x
  let y : ι → ℝ := fun i => ⌊x i⌋
  obtain ⟨q,hq,e⟩ := Λ.mem_ml.mp ((mem_ml_proj ..).mp ((f y).mpr fun i => ⟨_,rfl⟩))
  refine ⟨q,hq,?_⟩
  change Λ.phys q = L y at e
  rw [e, dist_eq_norm_sub, ← map_sub]
  apply (C.le_opNorm _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  exact abs_le.mpr ⟨(neg_nonpos_of_nonneg zero_le_one).trans (Int.fract_nonneg (x i)),
    (Int.fract_lt_one (x i)).le⟩

private lemma net_uniform (h : Λ.Net R) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (Λ.atP (uniform p ι ^ n * Λ.fin p)).Net ((p : ℝ)^n * R) := by
  have hp : 0 < (p : ℝ)^n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  intro x
  obtain ⟨y,hy,e⟩ := h (((p:ℝ)^n)⁻¹ • x)
  refine ⟨p^n • y, fun q _ => ?_, ?_⟩
  · rw [map_nsmul]
    by_cases he : q = p
    · subst q
      rw [fin_atP,mem_lat]
      have hi := hy p
      rw [mem_lat] at hi
      convert hi using 2
      apply (lin (uniform p ι ^ n * Λ.fin p)).injective
      rw [LinearEquiv.apply_symm_apply, lin_apply, Units.val_mul, ← Matrix.mulVec_mulVec,
        ← lin_apply (Λ.fin p), LinearEquiv.apply_symm_apply, Units.val_pow_eq_pow_val, uniform_val,
        ← Nat.cast_pow, Matrix.natCast_mulVec, Nat.cast_smul_eq_nsmul]
    · rw [fin_atP_of_ne _ _ he]
      exact nsmul_mem (hy q) _
  · rw [phys_atP, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
    nth_rw 1 [← smul_inv_smul₀ hp.ne' x]
    rw [dist_smul₀, Real.norm_of_nonneg hp.le]
    gcongr

end

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period Real

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Scene

omit [Fintype κ] in
private lemma arch (s : Scene ι E κ) :
    ∃ (e : E →+* ℂ) (R : ℝ), 0 ≤ R ∧
      ∀ x i, ‖e (s.L.coord x i)‖ ≤ R * ‖s.Λ.phys x‖ := by
  let e := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  let N (i : ι) : (ι → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun y => ∑ j, (y j : ℂ) * e (s.L.coeff i j)
      map_add' := by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by simp [mul_assoc, ← Finset.mul_sum, Complex.real_smul] }
  let C (i : ι) := ((N i).comp (lin s.Λ.real).symm.toLinearMap).toContinuousLinearMap
  obtain ⟨r,h⟩ := (Set.finite_range fun i => ‖C i‖).bddAbove
  refine ⟨e,max r 0,le_max_right ..,fun x i => ?_⟩
  have eq : e (s.L.coord x i) = C i (s.Λ.phys x) := by
    change _ = N i ((lin s.Λ.real).symm _)
    rw [phys_apply, LinearEquiv.symm_apply_apply]
    simp [N,Lines.coord,Matrix.mulVec,dotProduct,place_apply,mul_comm]
  rw [eq]
  exact ((C i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (h ⟨i,rfl⟩)) (norm_nonneg _))

open Digit

private lemma primes (H : ℝ) :
    ∃ s : Finset Nat.Primes, (s.card : ℝ) ≤ exp H ∧ ∀ p, p ∈ s ↔ logP p.val ≤ H := by
  let N := ⌊exp H⌋₊
  let t := Finset.Ioc 0 N
  let s : Finset Nat.Primes := t.subtype Nat.Prime
  have hc : s.card ≤ t.card := Finset.card_le_card_of_injOn Subtype.val
    (fun _ hx => Finset.mem_subtype.mp hx) Subtype.val_injective.injOn
  simp [t] at hc
  refine ⟨s, (Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le),fun p => ?_⟩
  have hp := p.property.pos
  rw [show p ∈ s ↔ p.val ∈ t from Finset.mem_subtype]
  simp [t,N,hp, logP, log_le_iff_le_exp (show 0 < (p.val : ℝ) by positivity),
    Nat.le_floor_iff (exp_pos _).le]

lemma ceiling (s : Scene ι E κ) (z : Watch s.Λ A) :
    ∃ K ≥ 1, ∀ H ≥ (0 : ℝ), ∃ (B : Lab finiteKit) (w : Watch s.Λ B),
      s.Size (z.join w) (K * (H+1)) ∧
      ∀ j : Post E, s.Good j.2 → logP j.1.val ≤ H → s.Monitor (z.join w) j.2 := by
  obtain ⟨n,l⟩ := s.exists_large_uniform 0
  obtain ⟨R,hr,net⟩ := exists_net s.Λ
  let b (p : Nat.Primes) := uniform p.val ι ^ n * s.Λ.fin p.val
  choose u rep bound using fun p : Nat.Primes =>
    Watch.reps (Arena.onto s.Λ (b p)) (lat_uniform_pow ..) (net_uniform net p.val n)
  obtain ⟨Z,hz⟩ := z.bound
  obtain ⟨e,C,hc,arch⟩ := arch s
  have := hz.nonneg
  let K : ℝ := C * (Z+R) + (n+1)
  have ko : 1 ≤ K := by dsimp [K]; nlinarith
  refine ⟨K,ko,fun H hh => ?_⟩
  obtain ⟨S,small,mem⟩ := primes H
  obtain ⟨B,w,bb,grow⟩ := Watch.combine u _ bound S
  refine ⟨B,w,?_,fun j hj le => ⟨hj,b j.1,l _ hj,(z.grows_join' w).even
      ((grow _ ((mem _).mpr le)).even (Watch.even_reps (rep _)))⟩⟩
  have wd : w.Bound (R * exp ((n+1:ℝ)*H)) := by
    apply bb.mono
    calc
      _ ≤ ∑ _ ∈ S, exp H ^ n * R := Finset.sum_le_sum fun p hp => by
        have : (p.val:ℝ) ≤ exp H :=
          (log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp ((mem p).mp hp)
        gcongr
      _ = S.card * (exp H ^ n * R) := by simp
      _ ≤ exp H * (exp H ^ n * R) := by gcongr
      _ = _ := by rw [add_mul, exp_add, exp_nat_mul, one_mul]; ring
  have put : C * (Z + R * exp ((n+1:ℝ)*H)) ≤ exp (K * (H+1)) := calc
    _ ≤ C * (Z+R) * exp ((n+1:ℝ)*H) := by
      rw [mul_assoc, add_mul Z]
      gcongr
      exact le_mul_of_one_le_right this (one_le_exp (by positivity))
    _ ≤ exp (C * (Z+R)) * exp ((n+1:ℝ)*H) := by gcongr; linarith [add_one_le_exp (C * (Z+R))]
    _ ≤ _ := by rw [← exp_add]; gcongr; dsimp [K]; linarith [show 0 ≤ C*(Z+R)*H by positivity]
  refine ⟨by nlinarith,fun _ => _, ⟨e,fun a i =>
    (arch _ _).trans ((mul_le_mul_of_nonneg_left (hz.join wd a) hc).trans put)⟩,fun i => ?_⟩
  rw [Lines.avg_const]
  exact le_add_of_nonneg_right ((s.L.avg_const 0 i).symm.trans_le
    (s.L.avg_mono s.S.mass_nonneg i))

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
