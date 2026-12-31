module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Joint

/-!
## Denominator estimates for gauges

Uniform p-power bounds, stable on shifting cutoff toward the boundary.
Moving between branches has additional costs assessed separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {A : Type*} [CommRing A]
section
variable {ι κ μ : Type*}

def Cost (D : Subring A) (c : A) (M : Matrix ι κ A) := ∀ i j, c * M i j ∈ D

namespace Cost
variable {D : Subring A} {c d e : A} {M : Matrix ι κ A} (h : Cost D c M)
include h

lemma scale (hd : d ∈ D) : Cost D (d * c) M :=
  fun i j => by rw [mul_assoc]; exact mul_mem hd (h i j)

lemma smul (hd : d ∈ D) : Cost D c (d • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]; exact mul_mem hd (h i j)

lemma shift (x : A) (eq : d * e = x * c) (hx : x ∈ D) : Cost D d (e • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, eq, mul_assoc]; exact mul_mem hx (h i j)

lemma mul [Fintype κ] {N : Matrix κ μ A} (g : Cost D d N) : Cost D (c * d) (M * N) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun _ _ => by rw [mul_mul_mul_comm]; exact mul_mem (h ..) (g ..)

lemma mul_right [Fintype κ] {N : Matrix κ μ A} (g : Cost D 1 N) : Cost D c (M * N) := by simpa using h.mul g

lemma mul_left [Fintype ι] {N : Matrix μ ι A} (g : Cost D 1 N) : Cost D c (N * M) := by simpa using g.mul h
omit h

lemma sum {σ : Type*} [Fintype σ] {X : σ → Matrix ι κ A} (hx : ∀ s, Cost D c (X s)) : Cost D c (∑ s, X s) := by
  intro i j
  rw [Matrix.sum_apply, Finset.mul_sum]; exact sum_mem fun _ _ => hx ..

lemma map {R : Type*} [CommRing R] {x : R →+* A} (hx : ∀ r, x r ∈ D) (N : Matrix ι κ R) : Cost D 1 (N.map x) :=
  fun _ _ => by rw [one_mul]; exact hx _

end Cost
end

variable {p : ℕ} [Fact p.Prime] {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma common_nat {κ : Type*} [Finite κ] {P : κ → ℕ → Prop}
    (h : ∀ i, ∃ k, ∀ n ≥ k, P i n) : ∃ k, ∀ n ≥ k, ∀ i, P i n := by
  let := Fintype.ofFinite κ
  choose f hf using h
  exact ⟨Finset.univ.sup f, fun n le i => hf i n ((Finset.le_sup (Finset.mem_univ i)).trans le)⟩

lemma poly_nat {R : Type*} [CommRing R] {P : R → ℕ → Prop} (z : ∀ n, P 0 n)
    (h : ∀ x, ∃ k, ∀ n ≥ k, P x n) (q : Polynomial R) : ∃ k, ∀ n ≥ k, ∀ i, P (q.coeff i) n := by
  obtain ⟨k, g⟩ := common_nat (fun i : q.support => h (q.coeff i))
  refine ⟨k, fun n le i => ?_⟩
  by_cases e : q.coeff i = 0
  · rw [e]; exact z n
  exact g n le ⟨i, Polynomial.mem_support_iff.mpr e⟩

lemma Guards.zero (D : Subring A) : Guards D 0 1 := fun k => mul_mem (one_mem D) (pow_mem (zero_mem D) k)

lemma Guards.eval {D : Subring A} {c d x : A} (h : Guards D x d)
    {R : Type*} [CommRing R] {a : R →+* A} (q : Polynomial R)
    (hq : ∀ i, c * a (q.coeff i) ∈ D) : c * d * ev a x q ∈ D := by
  change _ * q.eval₂ a x ∈ D
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  exact sum_mem fun _ _ => by rw [mul_mul_mul_comm]; exact mul_mem (hq _) (h _)

namespace Packet.Frame
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

def face (s : Bool) (g) := if s then back (F.gauge g) else F.gauge g

lemma face_congr (b) {g g'} (e : V.P g = V.P g') : F.face b g = F.face b g' := by
  rw [face, face, F.gauge_congr e]

def Meter (D : Subring A) (k : ℕ) (a : S.shore →+* A) : Prop :=
  ∀ b g i j n, (p : A) ^ k * a (((F.face b g) i j).coeff n) ∈ D

variable {F} {D : Subring A} {a : S.shore →+* A} {k : ℕ}

lemma Meter.eval (h : F.Meter D k a) (b g) {x d : A} (hx : Guards D x d) :
    Cost D ((p : A) ^ k * d) ((F.face b g).map (ev a x)) :=
  fun _ _ => hx.eval _ (h _ _ _ _)

lemma Meter.eval_zero (h : F.Meter D k a) (b g) :
    Cost D ((p : A) ^ k) ((F.face b g).map (ev a 0)) := by
  simpa using h.eval b g (Guards.zero D)

variable (F)

lemma meter (d : S.Sees) : ∃ k, F.Meter ((board p).ball p) k d.map := by
  let D := (board p).ball p
  let P x k := (p : (board p).B p) ^ k * d.map x ∈ D
  have h x : ∃ k, ∀ n ≥ k, P x n := by
    obtain ⟨k, hk⟩ := (board p).clear (d.map x)
    refine ⟨k, fun n le => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
    unfold P
    rw [add_comm, pow_add, mul_assoc]
    exact mul_mem (pow_mem (natCast_mem ..) _) hk
  obtain ⟨k, g⟩ := common_nat fun b => common_nat fun s : V.Shade => common_nat fun i => common_nat fun j =>
    poly_nat (by simp [P]) h (F.face b s.pick i j)
  refine ⟨k, fun b x i j n => ?_⟩
  obtain ⟨w, t, _⟩ := V.partition x
  rw [F.face_congr b (Shade.match_pick t)]
  exact g k le_rfl b w i j n

variable {F} {B : Type*} [CommRing B] {D' : Subring B}

lemma Meter.over (h : F.Meter D k a) {l : ℕ} (f : A →+* B)
    (hf : ∀ x ∈ D, (p : B) ^ l * f x ∈ D') : F.Meter D' (l + k) (f.comp a) :=
  fun b g i j n => by
    rw [pow_add, mul_assoc]
    simpa using hf _ (h b g i j n)

lemma Meter.map (h : F.Meter D k a) (f : A →+* B)
    (hf : ∀ x ∈ D, f x ∈ D') : F.Meter D' k (f.comp a) :=
  fun b g i j n => by simpa using hf _ (h b g i j n)

end Packet.Frame

namespace Bench
variable {R : Type*} [CommRing R] (b : Bench p R)

abbrev page (m : ℕ) := b.B (rad p m)
abbrev skin (m : ℕ) := b.ball (rad p m)
abbrev put (m : ℕ) := b.i (rad p m)
abbrev view (m : ℕ) := b.expn (rad p m)

def NearAxis (y : AinfC p →+* R) (d : ℕ) := ∀ k : ℕ, b.z ^ k ∣ y (BKF.z p) ^ (k + d)

variable {b} {d : ℕ} {y : AinfC p →+* R}

lemma near_axis (e : y (BKF.z p) = b.z) (d) : b.NearAxis y d :=
  fun k => by rw [e]; exact pow_dvd_pow _ (Nat.le_add_right ..)

lemma NearAxis.roll (h : b.NearAxis y d) (m : ℕ) :
    ∃ l : (board p).B p →+* b.page m,
      (∀ r, l ((board p).i p r) = b.put m (y (phi p m r))) ∧
      ∀ x ∈ (board p).ball p, (p : b.page m) ^ d * l x ∈ b.skin m := by
  let q := y.comp (phi p m).toRingHom
  have eq : q (board p).z = y (BKF.z p) ^ p ^ m := by
    change y (phi p _ (BKF.z p)) = _
    rw [phi_nat_z, map_pow]
  obtain ⟨f, g⟩ := (board p).extend b q ⟨1 + d, by
    rw [eq, ← pow_mul]
    have := h 1; rw [pow_one] at this
    exact this.trans (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _)))⟩
  obtain ⟨l, _, a, e⟩ := (board p).disk_map b f q g (n := p) (m := rad p m) (d := d) (fun k => by
    rw [eq, ← pow_mul, ← mul_assoc, ← pow_succ]
    exact (h _).trans (pow_dvd_pow _ (by
      rw [mul_add]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (rad_pos ..)) _)))
  exact ⟨l, a, e⟩
end Bench

namespace Packet.Frame
variable {R : Type*} [CommRing R] {b : Bench p R} {d : ℕ} {x : AinfC p →+* R}
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

variable {F}

lemma Meter.drill {v : S.Sees} {k} (h : F.Meter ((board p).ball p) k v.map)
    (hx : b.NearAxis x d) (m : ℕ) :
    ∃ a : S.shore →+* b.page m, S.Drilled m ((b.put m).comp x) a ∧ F.Meter (b.skin m) (d + k) a := by
  obtain ⟨f, g, e⟩ := hx.roll m
  exact ⟨_, fun _ => by rw [RingHom.comp_apply, v.inlet, g]; rfl, h.over f e⟩

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
