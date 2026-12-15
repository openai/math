module

public import OAI.NumberTheory.Beal.Calibration.MoveBounds
public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import OAI.NumberTheory.Beal.SectorTap.Exact
import OAI.NumberTheory.Beal.SectorTap.Interpolation

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.PolarAux
open ProbeCalculus Cone Spectral
open Matrix NumberField Real Module

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} {A : Env X}

public structure Row (s : Input K) (A : Env X) where
  c : Cut
  sig : X → Letter s.m → 𝓞 K
  typed : A.Typed c.I sig
  d : ℝ
  U : ℝ
  t : ℝ
  H : ℝ
  T : Trans s
  m : ℕ
  M : ℕ
  ht : 0 ≤ t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : M ≠ 0
  hm : m * T.N ∣ M

namespace Row

variable (r : Row s A)

@[expose] public section

def ans (a : Act K s.m) (x : X) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ r.sig x

def fwd := Act.pure s r.U r.t
def bwd := Act.neg s r.U r.t r.T

section
variable [Finite X] [Nonempty X]

def taps (a : Act K s.m) (h : Letter s.m → ℝ) (m : ℕ) : Read L (fun _ => A) :=
  Finset.univ.sup fun i => Read.tapMod r.c (h i) m (fun x => r.ans a x i)

def path (a : Act K s.m) : Read L (fun _ => A) :=
  r.taps a (fun i => r.d + a.h i) 0

def endpt (a : Act K s.m) (m : ℕ) : Read L (fun _ => A) :=
  r.path a ⊔ r.taps a (fun _ => r.H) m

end

def price (a : Act K s.m) (m : ℕ) : ℝ :=
  ∑ i, r.c.J.mass * ((r.H - (r.d + a.h i)) * (finrank ℚ K * log m))

end

lemma trans_eq (x : X) (i : Fin 2) :
    r.ans r.bwd x (.inl (.inr i)) =
      r.T.N * r.ans r.fwd x (.inl (.inr i)) +
        ∑ j, r.T.A i j * r.ans r.fwd x (.inl (.inl j)) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma z_eq (x : X) (i : Coord s.m) :
    r.ans r.fwd x (.inr i) = r.ans r.bwd x (.inr i) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, Sum.elim_inr]

/-- Cipher rows forward, transverse rows backward. -/
def hybrid (x : X) (i : Letter s.m) : 𝓞 K :=
  match i with
  | .inl (.inr _) => r.ans r.bwd x i
  | _ => r.ans r.fwd x i

lemma fwd_unit : IsUnit r.fwd.mat := Act.pure_unit ..
lemma bwd_unit : IsUnit r.bwd.mat := Act.neg_unit ..

lemma typed_ans (a : Act K s.m) (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.ans a x i) :=
  r.typed.post (fun v => (a.mat *ᵥ v) i)

lemma typed_hybrid (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.hybrid x i) := by
  rcases i with ((i | i) | i) <;> exact r.typed_ans _ _

def mult : Letter s.m → ℕ
  | .inl (.inr _) => r.T.N
  | _ => 1

lemma mult_dvd (i : Letter s.m) : r.mult i ∣ r.T.N := by
  rcases i with ((i | i) | i) <;> simp [mult]

lemma bwd_h (i : Letter s.m) : r.bwd.h i = -r.fwd.h i := Act.neg_h ..

lemma fwd_h (i : Letter s.m) : r.fwd.h i ∈ Set.Icc 0 r.U :=
  Act.pure_h_mem _ r.ht r.hU _

section

open World

variable {W : World L} {x : W.Val (fun _ => X)}

/-- The key transverse residue/tap supply. -/
lemma has_trans (i : Fin 2) {t : ℝ} {m : ℕ}
    (hy : W.HasTapMod r.c t m
      (fun k w => r.ans r.fwd (x k w) (.inl (.inr i))))
    (hc : ∀ j, W.HasTapMod r.c t 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j)))) :
    W.HasTapMod r.c t (m * r.T.N) (fun k w => r.ans r.bwd (x k w) (.inl (.inr i))) := by
  simp only [r.trans_eq]
  exact (hy.natCast_mul _).add
    (hasTapMod_pointwise_sum fun j _ => ((hc j).dvd (dvd_zero _)).mul_left _)

lemma basis_change {a : Act K s.m} (ha : IsUnit a.mat) {t : ℝ} {m : ℕ}
    (h : ∀ i, W.HasTapMod r.c t m (fun k w => r.ans a (x k w) i))
    (b : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t m (fun k w => r.ans b (x k w) i) :=
  hasTapMod_mulVec b.mat ((hasTapMod_mulVec_iff ha).mp h) i

/-- Hybrid recoverability at any exact depth. -/
lemma recover {t : ℝ}
    (h : ∀ i, W.HasTapMod r.c t 0 (fun k w => r.hybrid (x k w) i))
    (a : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t 0 (fun k w => r.ans a (x k w) i) := by
  refine r.basis_change r.fwd_unit ?_ a i
  rintro ((j | j) | j)
  · exact h (.inl (.inl j))
  · have hj := h (.inl (.inr j))
    simp only [hybrid, r.trans_eq] at hj
    apply HasTapMod.of_mul (a := (r.T.N : 𝓞 K)) _ (by exact_mod_cast r.T.pos.ne')
    have hc := hasTapMod_pointwise_sum (s := Finset.univ)
      (fun k _ => (h (.inl (.inl k))).mul_left (r.T.A j k))
    simp only [hybrid] at hc
    refine (hj.sub hc).congr (.of_forall fun _ => funext fun _ => ?_)
    exact add_sub_cancel_right ..
  · exact h (.inr j)

end

variable [Finite X] [Nonempty X]
open World

/-- The three interpolated supplies for one letter. -/
def bundle (i : Letter s.m) (d y z : ℝ) : Read L (fun _ => A) :=
  Read.tapMod r.c d 0 (fun x => r.hybrid x i) ⊔
    Read.tapMod r.c y r.m (fun x => r.ans r.bwd x i) ⊔
    Read.tapMod r.c z (r.m * r.mult i) (fun x => r.ans r.bwd x i)

variable [Fact (¬ CountableInterFilter u.toFilter)] {W : World L} {x : W.Val (fun _ => X)}

lemma sees_bundle (ha : W.Assigns (fun _ => A) x) {i : Letter s.m} {d y z : ℝ} :
    W.Sees (r.bundle i d y z) x ↔
      W.HasTapMod r.c d 0 (fun k w => r.hybrid (x k w) i) ∧
      W.HasTapMod r.c y r.m (fun k w => r.ans r.bwd (x k w) i) ∧
      W.HasTapMod r.c z (r.m * r.mult i) (fun k w => r.ans r.bwd (x k w) i) := by
  simp only [bundle, sees_sup, sees_tapMod (r.typed_hybrid _), sees_tapMod (r.typed_ans _ _),
    ha, true_and, and_assoc]

lemma sees_taps (ha : W.Assigns (fun _ => A) x)
    {a : Act K s.m} {t : Letter s.m → ℝ} {m : ℕ} :
    W.Sees (r.taps a t m) x ↔
      ∀ i, W.HasTapMod r.c (t i) m (fun k w => r.ans a (x k w) i) := by
  simp [taps, sees_finset_sup, sees_tapMod (r.typed_ans _ _), ha]

lemma bundle_fwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.fwd.h i) r.H (r.d + r.U) ≤ r.endpt r.fwd r.m := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [endpt, path, sees_sup, r.sees_taps ha, r.sees_taps ha] at hx
  obtain ⟨hp, hm⟩ := hx
  have hz := r.basis_change r.fwd_unit hm r.bwd i
  rw [r.sees_bundle ha]
  have hc (j) : W.HasTapMod r.c (r.d + r.U) 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j))) :=
    hp (.inl (.inl j))
  refine ⟨?_, hz, ?_⟩
  · rcases i with ((i | i) | i)
    · exact hp _
    · have hi := r.has_trans i (hp _) (fun j => (hc j).mono (add_le_add le_rfl r.hU))
      rw [zero_mul] at hi
      exact hi
    · exact hp _
  · rcases i with ((i | i) | i)
    · simpa [mult] using hz.mono r.hH
    · exact r.has_trans i ((hm _).mono r.hH) hc
    · simpa [mult] using hz.mono r.hH

lemma bundle_bwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.bwd.h i) (r.d + r.bwd.h i) (r.d + r.bwd.h i) ≤ r.path r.bwd := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [path, r.sees_taps ha] at hx
  rw [r.sees_bundle ha]
  refine ⟨?_, (hx _).dvd (dvd_zero _), (hx _).dvd (dvd_zero _)⟩
  rcases i with ((i | i) | i)
  · refine r.basis_change r.bwd_unit ?_ r.fwd (.inl (.inl i))
    intro j
    apply (hx j).mono
    rw [r.bwd_h, r.bwd_h]
    exact add_le_add le_rfl (neg_le_neg (r.fwd_h j).2)
  · exact hx _
  · simp only [hybrid, r.z_eq]
    exact hx _

/-- Midpoint heights for m. -/
def hi (i : Letter s.m) : ℝ :=
  r.d + (r.H - (r.d + r.fwd.h i)) / 2

/-- Midpoint heights for m * mult. -/
def lo (i : Letter s.m) : ℝ :=
  r.d + (r.U - r.fwd.h i) / 2

def mid : Read L (fun _ => A) :=
  Finset.univ.sup fun i => r.bundle i r.d (r.hi i) (r.lo i)

lemma interp_mid :
    Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) (r.mid (L := L)) := by
  refine (Read.interp_finset_sup ?_).mono
    (Finset.sup_le fun i _ => r.bundle_fwd i)
    (Finset.sup_le fun i _ => r.bundle_bwd i) le_rfl
  intro i _
  exact ((Read.interp_tapMod (r.typed_hybrid _) (by rw [r.bwd_h]; ring)).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, hi]; ring))).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, lo]; ring))

omit [Fact (¬ CountableInterFilter u.toFilter)] in
lemma bundle_le_mid (i : Letter s.m) :
    r.bundle i r.d (r.hi i) (r.lo i) ≤ r.mid (L := L) :=
  Finset.le_sup (f := fun i => r.bundle i r.d (r.hi i) (r.lo i)) (Finset.mem_univ i)

lemma base_le_mid (a : Act K s.m) (m : ℕ) (i : Letter s.m) :
    Read.tapMod r.c r.d m (fun x => r.ans a x i) ≤ r.mid (L := L) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tapMod_of (r.typed_ans _ _) hx.assigns ?_
  refine (r.recover ?_ a i).dvd (dvd_zero _)
  intro j
  exact ((r.sees_bundle hx.assigns).mp (hx.mono (r.bundle_le_mid j))).1

def testPrice (i : Letter s.m) : ℝ :=
  r.c.J.mass * ((r.H - r.d) * (finrank ℚ K * log r.M)) -
  (r.c.J.mass * ((r.H - (r.d + r.fwd.h i)) * (finrank ℚ K * log r.m)) +
    r.c.J.mass * ((r.U - r.fwd.h i) * (finrank ℚ K * log (r.mult i)))) / 2

lemma ub_letter (i : Letter s.m) :
    (Read.tapMod r.c r.H r.M (fun x => r.ans r.bwd x i)).UB
      (r.mid (L := L)) (Asymptotic.const u (r.testPrice i)) := by
  obtain ⟨hl, hu⟩ := r.fwd_h i
  have hH := r.hH
  have hlo : r.d ≤ r.lo i := by rw [lo]; linarith
  have hmid : r.lo i ≤ r.hi i := by rw [lo, hi]; linarith
  have hhi : r.hi i ≤ r.H := by rw [hi]; linarith
  have hd : r.m * r.mult i ∣ r.M := (mul_dvd_mul_left _ (r.mult_dvd i)).trans r.hm
  have hd' : r.m ∣ r.M := (dvd_mul_right ..).trans hd
  have t := r.typed_ans r.bwd i
  -- Raise from the recovered baseline in three intervals, using
  -- precision m*mult, m, and finally no side precision.
  have raise₁ := Read.tapMod_upgrade (L := L) t hlo r.hM hd
  have raise₂ := Read.tapMod_upgrade (L := L) t hmid r.hM hd'
  have raise₃ := Read.tapMod_grow (L := L) t hhi r.hM
  have raise := raise₃.trans (raise₂.trans (raise₁.sup_right _))
  refine (raise.mono le_rfl ?_).weaken ?_
  · have hmid := r.bundle_le_mid (L := L) i
    rw [bundle, sup_le_iff, sup_le_iff] at hmid
    exact sup_le (sup_le (r.base_le_mid _ _ _) hmid.2) hmid.1.2
  have hn : (r.m : ℝ) * r.mult i ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero r.hM hd
  rw [← map_add, ← map_add, Asymptotic.const_le,
    Nat.cast_mul, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  apply le_of_eq
  unfold lo hi testPrice
  ring

lemma ub_mid :
    (r.endpt .idle r.M).UB (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
  have hu : (r.taps r.bwd (fun _ => r.H) r.M).UB
      (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
    rw [map_sum]
    exact (Read.ub_finset_sup fun i _ => r.ub_letter i).mono le_rfl
      (Finset.sup_le fun _ _ => le_rfl)
  refine (hu.sup_left (r.path .idle)).mono (sup_le_sup le_rfl ?_) (sup_le ?_ le_rfl)
  · refine Read.le_iff.mpr fun W x hx => ?_
    have ha := hx.assigns
    rw [r.sees_taps ha] at hx ⊢
    exact r.basis_change r.bwd_unit hx _
  · unfold path taps
    refine Finset.sup_le fun i _ => ?_
    simp only [Act.idle, add_zero]
    exact r.base_le_mid _ _ _

omit [Finite X] [Nonempty X] in
lemma sum_testPrice :
    ∑ i, r.testPrice i =
      r.price .idle r.M -
        (r.price r.fwd r.m +
          r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2 := by
  simp only [testPrice, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    price, Act.idle, add_zero]
  congr 3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [mult, fwd, Act.pure, Act.xOnly, pureH]
  ring

/-- Row form of the polar estimate, with an interpolation witness to
permit summing over the rows. -/
public theorem polar :
    ∃ S : Read L (fun _ => A),
      Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) S ∧
      (r.endpt .idle r.M).UB S
        (Asymptotic.const u (r.price .idle r.M -
          (r.price r.fwd r.m + r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2)) := by
  rw [← r.sum_testPrice]
  exact ⟨_, r.interp_mid, r.ub_mid⟩

end Row
end OAI.NumberTheory.Beal.Calibration.PolarAux
