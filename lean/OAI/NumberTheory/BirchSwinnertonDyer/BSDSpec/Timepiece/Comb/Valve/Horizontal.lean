module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Newton
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Interpolate
public import OAI.NumberTheory.BirchSwinnertonDyer.Arrows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Cyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.ValveAPI

/-!
# Horizontal families and cyclic steps
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Valve

open BSD BSD.P3 BSD.P3.Timepiece
open Common.Hodge Cyc WeilGroup Hub Recognition

open scoped Classical

variable {p : Nat.Primes} {A : Type*} [Ring A] {G : Grid A} (V : Valve (enamel p) G)
variable {P Q : Finset G.Axis} {H K : Level p} {σ : J p}

lemma strong_hor (x : V.hor P H) (a : ℝ) :
    Strong a x ↔ Strong a (x : V.Fam P) := by
  constructor
  · intro h
    exact h.map ((V.hor P H).subtype) (fun _ _ h => h)
  rintro ⟨h, y, u, v, g⟩
  exact ⟨h, ⟨y, V.inverse_mem x.property u v⟩, Subtype.ext u, Subtype.ext v, g⟩

lemma hor_gap : Gap (V.hor P H) (pitch H) :=
  fun _ x b e => V.gap x.property e b

def Ready (P : Finset G.Axis) :=
  ∀ H : Level p, ∃ t : V.hor P H, Strong (pitch H) t

lemma ready_nonempty (e : P.Nonempty) : V.Ready P := by
  intro H
  obtain ⟨x, h, s⟩ := V.parameter e H
  exact ⟨⟨x, h⟩, (V.strong_hor ..).mpr s⟩

def constant (P : Finset G.Axis) (H : Level p) : G.bank P →+* V.hor P H :=
  (V.C P).codRestrict _ (V.C_mem P H)

lemma unique_residue (t : V.Fam P) {c d} (hc : Fil (pitch H) (t - V.C P c))
    (hd : Fil (pitch H) (t - V.C P d)) : c = d := by
  refine sub_eq_zero.mp (V.C_detect ?_ (pitch_pos H))
  rw [map_sub]
  exact hc.symm.trans hd

lemma residues : Residues (V.constant P H) (pitch H) := by
  refine ⟨V.C_fil P, fun t ht => ?_⟩
  obtain ⟨c, hc⟩ := V.residue t.property ht
  exact ⟨c, hc, fun _ hd => V.unique_residue t hd hc⟩

def restrict (H : Level p) (e : P ⊆ Q) : V.hor P H →+* V.hor Q H :=
  ((V.res e).comp (V.hor P H).subtype).codRestrict _ (fun x => V.res_mem e x.property)

def stereo (H : Level p) :
    Stereo G.Axis (fun i => V.hor {i} H) (fun i j => V.hor {i, j} H) where
  left i j := V.restrict _ (by simp)
  right i j := V.restrict _ (by simp)
  fil_left _ _ := fun _ _ h => V.res_fil _ h
  fil_right _ _ := fun _ _ h => V.res_fil _ h

/-- Shared residues descend to empty auxiliary support. -/
lemma common (x : ∀ i, V.hor {i} H) (hx : ∀ i, Fil 0 (x i))
    (fx : (V.stereo H).Focus (pitch H) x) :
    ∃ c, ∀ i, Fil (pitch H) ((x i : V.Fam {i}) - V.res (Finset.empty_subset {i}) (V.C ∅ c)) := by
  choose c hc using fun i => V.residue (x i).property (hx i)
  have e (i j) : (c i).val = (c j).val := by
    have l : ({i} : Finset _) ⊆ {i, j} := by simp
    have r : ({j} : Finset _) ⊆ {i, j} := by simp
    have hl := V.res_fil l (hc i)
    have hr := V.res_fil r (hc j)
    rw [map_sub, V.res_C] at hl hr
    have f : Fil (pitch H) (V.res l (x i) - V.res r (x j)) := fx i j
    exact congrArg Subtype.val (V.unique_residue (H := H) _ hl (f.trans hr))
  have := G.infinite
  let j : G.Axis := Classical.ofNonempty
  have m : (c j).val ∈ G.bank ∅ := Grid.mem_bank_of_fresh fun i _ => by rw [e j i]; exact (c i).property
  refine ⟨⟨_, m⟩, fun i => ?_⟩
  rw [V.res_C]
  convert! hc i using 3
  exact Subtype.ext (e j i)

lemma digits (H : Level p) : (V.stereo H).Digits (pitch H) := by
  intro x hx fx
  obtain ⟨c, hc⟩ := V.common x hx fx
  refine ⟨fun i => V.restrict _ (Finset.empty_subset {i}) (V.constant _ H c), ?_, hc⟩
  exact fun _ _ => Subtype.ext ((V.res_res ..).trans (V.res_res ..).symm)

variable {g : WeilGroup p}

def carry (P : Finset G.Axis) (h : Cross ⊤ g H K) : V.hor P H →+* V.hor P K :=
  ((V.φ P g).comp (V.hor P H).subtype).codRestrict _
    (fun x => V.φ_mem h.negative h.restricts x.property)

lemma move_fil (h : Cross ⊤ g H K) {x : V.hor P H} (n : ℝ)
    (hx : Fil (n*pitch H) x) :
    Fil (((spanDeg g H K : ℝ)*n)*pitch K) (V.carry _ h x) := by
  rw [mul_comm (spanDeg g H K : ℝ), mul_assoc, h.price, mul_left_comm]
  exact V.φ_fil P g hx

lemma move_strong (h : Cross ⊤ g H K) {x : V.hor P H} (hx : Strong (pitch H) x) :
    Strong ((spanDeg g H K : ℝ)*pitch K) (V.carry _ h x) := by
  rw [h.price]
  exact hx.mapScale _ (fun _ _ t => V.φ_fil P g t)

/-! Cyclic step calculations -/

lemma cross_step (h : Step H K) (s : σ ∈ H) : Cross ⊤ σ.val K K :=
  Admits.cross_stable (fun _ _ => trivial) ((under_step h).stable s)

variable (P)

lemma iterate_step (h : Step H K) (s : σ ∈ H) (n : ℕ) (x : V.hor P K) :
    (((V.carry P (cross_step h s) : _ → _)^[n] x : V.hor P K) : V.Fam P) =
      V.φ P ((σ ^ n).val) x := by
  induction n with
  | zero => rw [pow_zero]; exact (V.φ_one ..).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    change V.φ _ _ _ = V.φ _ (_ * _) _
    rw [V.φ_mul, ← ih]; rfl

lemma period (h : Step H K) (s : σ ∈ H) (x : V.hor P K) :
    (V.carry P (cross_step h s) : _ → _)^[rel H K] x = x :=
  Subtype.ext ((V.iterate_step P h s ..).trans (V.invariant x.property _ ((under_step h).pow s)))

variable {P}

lemma fixed_step (h : Step H K) (s : σ ∈ H) (gen : σ ∉ K) (x : V.hor P K)
    (e : V.carry P (cross_step h s) x = x) :
    x.val ∈ V.hor P H := by
  apply V.of_invariant h.le x.property
  intro τ t
  obtain ⟨n, k⟩ := step_generates h s gen τ t
  calc
    _ = V.φ P τ.val (V.φ P ((τ⁻¹ * σ^n).val) x) := by rw [V.invariant x.property _ k]
    _ = V.φ P ((τ * (τ⁻¹ * σ^n)).val) x := (V.φ_mul ..).symm
    _ = _ := by rw [mul_inv_cancel_left, ← V.iterate_step P h s, Function.iterate_fixed e]

lemma gap_step (r : V.Ready P) (h : Step H K) (s : σ ∈ H) (gen : σ ∉ K)
    {x : V.hor P K} (e : V.carry P (cross_step h s) x = x) (n : ℤ)
    (ne : ¬ (rel H K : ℤ) ∣ n) (f : Fil (n*pitch K) x) :
    Fil ((n+1)*pitch K) x := by
  obtain ⟨_, ht⟩ := r H
  have g := V.hor_gap (P := P) (H := H)
  rw [← pitch_mul_rel h.le, mul_comm] at g ht
  exact g.between (rel_pos ..) (pitch_pos _) ht n ne (x := ⟨_, V.fixed_step h s gen x e⟩) f

open Difference
lemma cp {R : Type*} [Ring R] [CharP R p] (T : Subring R) : CharP T p := by
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff R p, Subtype.ext_iff, Subring.coe_zero, SubringClass.coe_natCast]

attribute [local instance] cp

lemma tame [CharP A p] (r : V.Ready ∅) (h : Step H K) (s : σ ∈ H) (gen : σ ∉ K)
    (l : rel H K ≠ p)
    {t : V.hor ∅ K} (ht : Strong (pitch K) t) :
    Strong (pitch K) (V.carry ∅ (cross_step h s) t - t) := by
  refine tame_difference (pitch_pos K) V.residues _
    (fun _ => Subtype.ext (V.φ_C ..)) ?_ ?_ _ ?_ (V.period ∅ h s) ht
  · intro b x f
    have g := V.φ_fil ∅ σ.val (x := x.val) (b := b) f
    have k0 : (enamel p).k σ.val = 0 := σ.property.1
    rw [k0, neg_zero, zpow_zero, one_mul] at g
    exact g
  · intro x e f
    have q := V.gap_step r h s gen e 1
      (by exact_mod_cast (show ¬ rel H K ∣ 1 by rw [Nat.dvd_one]; exact h.prime.ne_one))
    rw [Int.cast_one, add_mul, one_mul] at q
    exact q f
  · have ne : (rel H K : ZMod p) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff _ p, (Nat.prime_dvd_prime_iff_eq p.2 h.prime)]
      exact Ne.symm l
    simpa using (isUnit_iff_ne_zero.mpr ne).map (zmap p (R := G.bank ∅))

/-- Additive-coordinate data with prime-to-characteristic break as provided
by the ramification facts. -/
structure Flight (H K : Level p) (ψ : J p → ZMod p) (B : ℕ) : Prop where
  wild : (enamel p).Wild H K ψ B
  step : Step H K
  degree : rel H K = p
  prime : ¬ (p : ℕ) ∣ B

variable {ψ : J p → ZMod p} {B : ℕ}

namespace Flight

lemma pitch (w : Flight H K ψ B) : Hub.pitch H / p = Hub.pitch K :=
  (div_eq_iff (by exact_mod_cast p.2.pos.ne')).mpr (by rw [← w.degree, pitch_mul_rel w.step.le])

lemma pos (w : Flight H K ψ B) : 0 < B :=
  Nat.pos_of_ne_zero fun e => w.prime (e.symm ▸ dvd_zero _)

lemma exists_generator (w : Flight H K ψ B) : ∃ σ : J p, σ ∈ H ∧ σ ∉ K := by
  obtain ⟨σ, s, e⟩ := w.wild.onto 1
  exact ⟨σ, s, fun t => one_ne_zero (e.symm.trans ((w.wild.kernel σ).mp t).2)⟩

end Flight

structure Solution (P : Finset G.Axis) (H K : Level p) (ψ : J p → ZMod p)
    (B : ℕ) (x : V.Fam P) : Prop where
  mem : x ∈ V.hor P K
  strong : Strong (-B*pitch K) x
  shift (σ : J p) : σ ∈ H → V.φ P σ.val x = x - (ψ σ).val

lemma solution (hp : P.Nonempty) (w : Flight H K ψ B) : ∃ x, V.Solution P H K ψ B x := by
  obtain ⟨x, m, s, f⟩ := V.solve hp w.wild
  exact ⟨x, m, by rw [neg_mul, ← w.pitch]; exact s, f⟩

lemma jump (hp : P.Nonempty) (w : Flight H K ψ B)
    (s : σ ∈ H) (gen : σ ∉ K) :
    Nonempty (Jump p (pitch K) B (V.carry P (cross_step w.step s))) := by
  obtain ⟨x, m⟩ := V.solution hp w
  let y : V.hor P K := ⟨_, m.mem⟩
  have ne : ψ σ ≠ 0 := fun e => gen ((w.wild.kernel σ).mpr ⟨s, e⟩)
  have e : V.carry P (cross_step w.step s) y = y - (ψ σ).val :=
    Subtype.ext ((m.shift σ s).trans (by
      change _ = x - ((↑(ψ σ).val : V.hor P K) : V.Fam P)
      rw [SubringClass.coe_natCast]))
  obtain ⟨z, hz, t⟩ := normalize_shift ne e ((V.strong_hor ..).mpr m.strong)
  exact ⟨{
    hpos := pitch_pos K
    pos := by exact_mod_cast w.pos
    ne := by rw [Int.cast_natCast, Ne, CharP.cast_eq_zero_iff _ p]; exact w.prime
    period := by rw [← w.degree]; exact V.period P w.step s
    Y := z
    translate := t
    sharp := by simpa using hz
    gap := by
      intro x n e n0 f
      exact V.gap_step (V.ready_nonempty hp) w.step s gen e n
        (by rw [w.degree, ← CharP.intCast_eq_zero_iff (ZMod p) p]; exact n0) f }⟩

lemma displacement (w : Flight H K ψ B) (s : σ ∈ H) (gen : σ ∉ K)
    {t : V.hor ∅ K} (ht : Strong (pitch K) t) :
    Strong ((B+1)*pitch K) (V.carry ∅ (cross_step w.step s) t - t) := by
  apply (V.strong_hor ..).mpr
  apply V.reflect
  intro i
  change Strong _ (V.res _ (V.φ ∅ σ.val t - (t : V.Fam ∅)))
  rw [map_sub, V.res_φ]
  obtain ⟨j⟩ := V.jump (Finset.singleton_nonempty i) w s gen
  have st := ht.map (V.restrict K (Finset.empty_subset {i})) (fun _ _ x => V.res_fil _ x)
  rw [← one_mul (pitch K), ← Int.cast_one (R := ℝ)] at st
  have e := j.gainStrong 1 (by simp) st
  rw [Int.cast_one, Int.cast_natCast, add_comm] at e
  exact (V.strong_hor ..).mp e

/-! Trace and variation -/

def trace (σ : J p) (P : Finset G.Axis) : AddMonoid.End (V.Fam P) :=
  D (V.φ P σ.val) ^ ((p : ℕ) - 1)

lemma trace_coe (h : Step H K) (s : σ ∈ H) (x : V.hor P K) :
    (((D (V.carry P (cross_step h s)) ^ ((p : ℕ) - 1)) x : V.hor P K) : V.Fam P) =
    V.trace σ P x :=
  D_pow_map (V.hor P K).subtype (fun _ => rfl) _ _

lemma res_trace (pq : P ⊆ Q) (x : V.Fam P) :
    V.res pq (V.trace σ P x) = V.trace σ Q (V.res pq x) :=
  D_pow_map _ (V.res_φ pq _) _ _

lemma trace_gain (hp : P.Nonempty) (w : Flight H K ψ B) (s : σ ∈ H) (g : σ ∉ K)
    (r : ℝ) {x : V.Fam P} (m : x ∈ V.hor P K) (hx : Fil (r*pitch K) x) :
    Fil ((r+(p-1)*B)*pitch K) (V.trace σ P x) := by
  obtain ⟨j⟩ := V.jump hp w s g
  obtain ⟨_, st⟩ := V.ready_nonempty hp K
  have e := j.iterate_real V.hor_gap st (p-1) r (x := ⟨x, m⟩) hx
  rw [Int.cast_natCast, Nat.cast_sub p.2.pos, Nat.cast_one] at e
  rw [← V.trace_coe w.step s ⟨x, m⟩]
  exact e

lemma trace_strong (hp : P.Nonempty) (w : Flight H K ψ B) (s : σ ∈ H) (g : σ ∉ K)
    (n : ℤ) (tie : (n : ZMod p) = B)
    {x : V.Fam P} (m : x ∈ V.hor P K) (hx : Strong (n*pitch K) x) :
    V.trace σ P x ∈ V.hor P H ∧ Strong ((n+(p-1)*B)*pitch K) (V.trace σ P x) := by
  obtain ⟨j⟩ := V.jump hp w s g
  rw [← V.trace_coe w.step s ⟨x, m⟩]
  refine ⟨V.fixed_step w.step s g _ (invariant_trace _ (j.period _)), ?_⟩
  have e := j.iterateStrong n (by simpa) _ (Nat.sub_one_lt p.2.pos.ne')
    ((V.strong_hor ⟨x, m⟩ _).mpr hx)
  rw [Int.cast_natCast, Nat.cast_sub p.2.pos, Nat.cast_one] at e
  exact (V.strong_hor ..).mp e

variable {V}

lemma Solution.res (pq : P ⊆ Q) {x} (h : V.Solution P H K ψ B x) :
    V.Solution Q H K ψ B (V.res pq x) where
  mem := V.res_mem _ h.mem
  strong := h.strong.map _ (V.res_fil _)
  shift σ s := by rw [← V.res_φ, h.shift σ s, map_sub, map_natCast]

lemma Solution.sub {U L : Level p} {x y} (h : V.Solution P H K ψ B x)
    (k : V.Solution P U L ψ B y) (le : U ≤ H) :
    x - y ∈ V.hor P U := by
  let M := K ⊓ L ⊓ U
  apply V.of_invariant (show M ≤ U from inf_le_right)
  · exact sub_mem (V.hor_anti P (inf_le_left.trans inf_le_left) h.mem)
      (V.hor_anti P (inf_le_left.trans inf_le_right) k.mem)
  intro σ s
  rw [map_sub, h.shift σ (le s), k.shift σ s, sub_sub_sub_cancel_right]

structure Couple (H K : Level p) (ψ : J p → ZMod p) (B : ℕ)
    (L : Level p) (χ : J p → ZMod p) (b : ℕ) : Prop where
  high : Flight H K ψ B
  low : Flight H L χ b
  restricted : Flight K (L ⊓ K) χ b
  tie : (p : ℕ) ∣ (b+B)

variable {L : Level p} {χ : J p → ZMod p} {b : ℕ}
    (d : Couple H K ψ B L χ b)

include d

lemma Couple.result (hp : P.Nonempty) (s : σ ∈ H) (g : σ ∉ K)
    {x y} (u : V.Solution P H L χ b x) (v : V.Solution P K (L⊓K) χ b y) :
    V.trace σ P (x - y) ∈ V.hor P H ∧
    Strong ((-b+(p-1)*B)*pitch K) (V.trace σ P (x - y)) := by
  rw [← Int.cast_natCast (R := ℝ) b, ← Int.cast_neg]
  apply V.trace_strong hp d.high s g _ _ (u.sub v d.high.step.le)
  · push_cast
    have t := u.strong
    rw [← d.low.pitch, d.high.pitch] at t
    apply t.sub v.strong.fil
    rw [← d.restricted.pitch]
    exact mul_lt_mul_of_neg_left
      (div_lt_self (pitch_pos K) (by exact_mod_cast p.2.one_lt))
      (neg_neg_of_pos (by exact_mod_cast d.low.pos))
  · rw [Int.cast_neg, Int.cast_natCast, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
        CharP.cast_eq_zero_iff _ p]
    exact d.tie

lemma Couple.variation (hp : P.Nonempty) (s : σ ∈ H) (g : σ ∉ K)
    {x y z w} (u : V.Solution P H L χ b x) (v : V.Solution P K (L⊓K) χ b y)
    (u' : V.Solution P H L χ b z) (v' : V.Solution P K (L⊓K) χ b w) :
    Fil ((-(b:ℝ)/p+(p-1)*B)*pitch K) (V.trace σ P (x-y) - V.trace σ P (z-w)) := by
  have zero : V.trace σ P (x-z) = 0 :=
    D_pow_eq_zero (Nat.sub_pos_of_lt p.2.one_lt) (V.invariant (u.sub u' le_rfl) σ s)
  rw [← map_sub, sub_sub_sub_comm, map_sub, zero, zero_sub]
  refine (V.trace_gain hp d.high s g _ (v.sub v' le_rfl) ?_).neg
  rw [div_mul_eq_mul_div, mul_div_assoc, d.restricted.pitch]
  exact v.strong.fil.sub v'.strong.fil

variable (V)

lemma Couple.resolution :
    (V.stereo H).Resolution ((-b+(p-1)*B)*(pitch H/p)) ((-(b:ℝ)/p+(p-1)*B)*(pitch H/p)) := by
  rw [d.high.pitch]
  obtain ⟨σ, s, g⟩ := d.high.exists_generator
  have e := @Finset.singleton_nonempty G.Axis
  choose x hx using fun i => V.solution (e i) d.low
  choose y hy using fun i => V.solution (e i) d.restricted
  have r (i) := d.result (e i) s g (hx i) (hy i)
  refine ⟨fun i => ⟨_, (r i).1⟩, fun i => (V.strong_hor ..).mpr (r i).2, ?_⟩
  intro i j
  have l : ({i} : Finset _) ⊆ {i, j} := by simp
  have r : ({j} : Finset _) ⊆ {i, j} := by simp
  change Fil _ (V.res l (V.trace σ _ (x i - y i)) - V.res r (V.trace σ _ (x j - y j)))
  rw [V.res_trace, V.res_trace, map_sub (V.res l), map_sub (V.res r)]
  exact d.variation (by simp) s g ((hx i).res l) ((hy i).res l) ((hx j).res r) ((hy j).res r)

omit d

structure Ramified (p : Nat.Primes) : Prop where
  exists_flight (H : Level p) (B) : ¬ (p : ℕ) ∣ B → ∃ K ψ, Flight H K ψ B
  restrict {H K L : Level p} {ψ χ B b} :
    Flight H K ψ B → Flight H L χ b → b < B → Flight K (L ⊓ K) χ b
  lower {H K : Level p} {σ : J p} {b} :
    Step H K → σ ∈ H → σ ∉ K → Lower K σ b →
    (∃ ψ, Flight H K ψ b) ∨ rel H K ≠ p ∧ b = 0

lemma parameter_empty (r : Ramified p) : V.Ready ∅ := by
  intro H
  have build := (V.digits H).compatible_of_trace (pitch_pos H) p p.2.one_lt (by
    intro B Bp
    obtain ⟨K, ψ, u⟩ := r.exists_flight H B Bp
    intro b lt bp tie
    obtain ⟨L, χ, v⟩ := r.exists_flight H b bp
    exact Couple.resolution V ⟨u, v, r.restrict u v lt, tie⟩)
  obtain ⟨t, s, f⟩ := build
  obtain ⟨y, m, g, _⟩ := V.descend _ (fun i => (t i).property)
    (fun i => (V.strong_hor ..).mp (s i)) (fun i j => congrArg Subtype.val (f i j))
  exact ⟨⟨y, m⟩, (V.strong_hor ..).mpr g⟩

lemma breaks [CharP A p] (r : Ramified p) (h : Step H K) (s : σ ∈ H) (gen : σ ∉ K)
    (lo : Lower K σ b) {t : V.hor ∅ K} (ht : Strong (pitch K) t) :
    Strong ((b+1)*pitch K) (V.carry ∅ (cross_step h s) t - t) := by
  rcases r.lower h s gen lo with ⟨ψ, w⟩ | ⟨l, rfl⟩
  · exact V.displacement w s gen ht
  · simpa using V.tame (V.parameter_empty r) h s gen l ht

end Valve
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
