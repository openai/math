module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Aggregate
import Mathlib.Data.Fin.Tuple.Sort
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral

/-!
# Detection estimate at one setting of parameters

We bound thin-slot leakage using the two-place signal lemma.
The input is kept purely numerical; see `Test`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset Filter Real
open BSD.H.Mat

namespace BSD.P2.Detection
open Collision

@[expose] public section

/-- Number of samples N and subsample size J. -/
structure Groups where
  N : ℕ
  J : ℕ
  enough : J ≤ N
  many : 2 ≤ J

namespace Groups

variable (g : Groups)

abbrev Seat := Fin g.N

def center (i : g.Seat) := i.val + 1

lemma distinct : Function.Injective g.center :=
  fun _ _ h => Fin.ext (Nat.succ.inj h)

lemma J_pos : 0 < g.J := lt_of_lt_of_le (by decide) g.many
lemma N_pos : 0 < g.N := g.J_pos.trans_le g.enough

def h : ℝ := (g.J:ℝ)⁻¹

lemma h_bounds : g.h ∈ Set.Ioc (0:ℝ) (2⁻¹) :=
  let h : (2:ℝ) ≤ g.J := by exact_mod_cast g.many
  ⟨inv_pos.mpr (zero_lt_two.trans_le h),(inv_anti₀ zero_lt_two h)⟩

def a : ℝ := 1 - g.h
lemma h_le : g.h ≤ g.a := by unfold a; linarith only [g.h_bounds.2]
lemma a_bounds : g.a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨g.h_bounds.1.le.trans g.h_le,sub_le_self _ g.h_bounds.1.le⟩

end Groups

/-- Numerical parameters for a test. -/
structure Test (r : Probe) (v : IPlace r.F) (s δ w : ℝ) where
  /-- Width is `w`; tested place `v`, depth `s`, slack `δ`. -/
  s_pos : 0 < s
  target : Valid (r.drop (.infinite v) s δ)
  /-- Rational width on line axis. -/
  η : ℚ
  pos : 0 < η
  g : Groups
  /-- Narrow width for spanning. -/
  u : ℝ
  narrow : u ∈ Set.Ioc (0:ℝ) w
  small (i) : η * pad (g.center i) ≤ u^2
  /-- Signal. -/
  p : BudgetPlan r.F g.Seat
  b : ℕ
  res : Resources p b
  d : p.d = r.price (.infinite v) s
  e_pos : 0 < p.e.width
  /-- Collision parameter. -/
  D : Qbar
  D_ne : D ≠ 0
  pay (i) : (η:ℝ) • ((Pole.growth D)⁺ + pad (g.center i) • Pole.H) ≤
    r.drop (.infinite v) s δ
  /-- At every spot with strictly positive signal-entry budget
  (measured in the image sector), a finite collision in the
  corresponding preimage sector, with strict duration margin. -/
  collision (i j z) (hz : 0 < (p.w i j).down r.F (r.image z)) :
    (∃ z', z = Place.finite z') ∧
    ∃ t : ℝ, 0 < t ∧ t * (Cell.place r.F z).pole.width + η * pad (g.center j) < w ∧
      (p.w i j).down r.F (r.image z) < r.ρ*((g.a-g.h)*t) ∧
      ∀ v : AbsPlace, v.res _ = z →
        v.abs (node (g.center i) D - g.center j) ≤ exp (-(t/η))

/-- The upper bound to be proved (arbitrary strict slack). -/
def Test.score {r v s δ w} (t : Test r v s δ w) :=
  t.g.J * (t.b / (t.g.N:ℝ) + (r.ρ*w)/t.p.e.width) * t.p.d.width +
    (2*t.u*t.p.d.width + t.g.J*(r.ρ*t.u))

end

open _root_.CategoryTheory CategoryTheory Limits _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat
open scoped Classical

variable {A : Arith} [Shifts A]

/-- Select J smallest in a sample of N. -/
lemma sample {J N : ℕ} (h : J ≤ N) (f : Fin N → ℝ) :
    ∃ j : Fin J → Fin N, Function.Injective j ∧ N * (∑ i, f (j i)) ≤ J * ∑ i, f i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  let t := Tuple.sort f
  refine ⟨t ∘ Fin.castAdd n,t.injective.comp (Fin.castAdd_injective ..),?_⟩
  rw [← Equiv.sum_comp t f,Fin.sum_univ_add, Nat.cast_add, add_mul, mul_add]
  refine add_le_add le_rfl ?_
  rw [mul_sum]
  apply le_trans (sum_le_sum (g := fun _ => ∑ k : Fin n, f (t (Fin.natAdd J k))) ?_)
  · simp
  · intro i _
    have cross (k : Fin n) : f (t (Fin.castAdd n i)) ≤ f (t (Fin.natAdd J k)) :=
      Tuple.monotone_sort f (Fin.le_def.mpr (by simp; omega))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using!
      (sum_le_sum (s := univ) fun k _ => cross k)

namespace Test
variable {r : Probe} {v : IPlace r.F} {s δ w : ℝ}
variable (t : Test r v s δ w) {T : Tape A} (G : Lens T t.η)

def V (i : t.g.Seat) := G.glass w (node (t.g.center i) t.D) t.g.a
def Y (u) (i : t.g.Seat) := G.glass u (t.g.center i) t.g.h
def X (_ : Test r v s δ w) (T : Tape A) := T.cut w (r.drop (.infinite v) s δ)

include t in
lemma positive : 0 < w := t.narrow.1.trans_le t.narrow.2

variable [T.Good]

lemma first (i) : t.X T ≤ t.Y G w i ⊔ t.V G i :=
  G.infinity _ t.D_ne t.target (t.pay i) _

lemma bridges : r.Bridges t.p (t.V G) (t.Y G w) := by
  rintro i j z c hc
  obtain ⟨⟨z,rfl⟩,a,ha,small,price,meet⟩ := t.collision i j z hc
  let P := (Cell.place r.F (.finite z)).pole
  have hP : 0 < P := Cell.pole_pos _
  have hp : Valid (a • P) := ⟨(Cell.isPin_place _ _).smul _,
    (smul_nonneg ha.le hP.le).lt_of_ne (smul_ne_zero ha.ne' hP.ne').symm⟩
  refine ⟨⟨_,rfl⟩,(G.collision _ _ t.g.a_bounds hp
    (by rwa [Pole.width_smul]) ?_ t.g.h_le).trans (sup_le_sup le_rfl ?_)⟩
  · intro v hv
    simp only [P,Pole.smul_apply,Cell.place_pole_inl] at hv ⊢
    split at hv
    · rw [_root_.ite_eq_left ‹_›,mul_one]
      exact ⟨AbsPlace.not_isArch_of_res ‹_›, meet _ ‹_›⟩
    · simp at hv
  · rw [smul_smul]
    exact T.cut_antitone _ (smul_nonneg (div_pos hc r.ρ_pos).le hP.le)
      (smul_le_smul_of_nonneg_right ((div_le_iff₀' r.ρ_pos).mpr price.le) hP.le)

lemma upper (j : Fin t.g.J → t.g.Seat) :
    ∑ i, dirDist ⊤ (t.Y G t.u (j i)) ≤ t.u + t.u^2 := by
  have h : t.g.h ∈ Set.Icc (0:ℝ) 1 :=
    ⟨t.g.h_bounds.1.le,t.g.h_le.trans t.g.a_bounds.2⟩
  refine (sum_le_sum (g := fun _ => t.g.h * (t.u + t.u^2))
    (fun i _ => (G.upper t.narrow.1 _ h).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (t.small (j i))) h.1))).trans_eq ?_
  simp [Groups.h,mul_inv_cancel_left₀ (show (t.g.J:ℝ) ≠ 0 by have := t.g.J_pos; positivity)]

lemma lower (j : Fin t.g.J → t.g.Seat) {n} (hn : r.vol n ≤ w) :
    r.vol n ≤ ∑ i, dirDist ⊤ (r.K T w n ⊔ t.Y G w (j i)) := by
  have h : t.g.h ∈ Set.Icc (0:ℝ) 1 :=
    ⟨t.g.h_bounds.1.le,t.g.h_le.trans t.g.a_bounds.2⟩
  apply le_trans _ (sum_le_sum (fun i _ =>
    G.lower t.positive (t.g.center (j i)) h (r.tag_nn n) ⟨r.vol_pos n,hn⟩))
  simp [Groups.h,Probe.vol,mul_inv_cancel_left₀ (show (t.g.J:ℝ) ≠ 0 by have := t.g.J_pos; positivity)]

def charge (n : ℕ) (i : t.g.Seat) :=
  (A.depth t.p.d).leak (r.e T w n ≫ r.readout n (t.Y G w i)) (t.V G i)

variable [Good A]

lemma packed (data : Data A.depth r.F) {n} (hn : r.vol n ≤ t.u) :
    r.leak T (.infinite v) s δ w n ≤ t.g.J / (t.g.N:ℝ) * ((∑ i, t.charge G n i) / r.vol n) +
      (2*t.u*t.p.d.width + t.g.J * (r.fee T t.u n / r.vol n)) := by
  obtain ⟨q,hq⟩ := Probe.far A _ t.p.d_eff.nonneg t.p.d_eff.valid.1
  obtain ⟨j,inj,avg⟩ := sample t.g.enough (t.charge G n)
  have hd : A.depth t.p.d = r.line A (.infinite v) (r.ρ*s) := by
    rw [t.d]; exact A.depth_place _ _ (mul_pos r.ρ_pos t.s_pos).le
  rw [Probe.leak, ← hd, div_le_iff₀ (r.vol_pos n)]
  have wide := r.spanning _ hq hn t.narrow.2
    (fun i => t.Y G t.u (j i)) (fun i => t.Y G w (j i))
    (fun _ => G.clear ..) (fun _ => G.clear ..)
    (fun _ => G.push t.narrow.1.le (Pole.radix_drop q t.narrow.2) _ _)
    (G.joint t.g.J_pos _ (t.g.distinct.comp inj))
    (t.upper G j) (t.lower G j (hn.trans t.narrow.2)) (t.X T)
  rw [Fintype.card_fin,data.cost t.p.d_eff] at wide
  have step (i) :
      (A.depth t.p.d).leak (r.e T w n ≫ r.readout n (t.Y G w i)) (t.X T) ≤ t.charge G n i := by
    have hy : Clear (t.Y G w i) := G.clear ..
    have := r.read_bundle n hy.rational
    rw [charge, Depth.leak_eq,Depth.leak_eq]
    exact size_mono (Depth.thru_split _ _ hy (G.clear ..) (t.first G i)
      (r.read_kills n hy.rational))
  rw [← le_div_iff₀' (Nat.cast_pos.mpr t.g.N_pos)] at avg
  refine wide.trans ((add_le_add ((sum_le_sum fun i _ => step (j i)).trans avg) le_rfl).trans_eq ?_)
  have := r.vol_pos n
  field_simp

include G in
public theorem bound (data : Data A.depth r.F) (c : ℝ) (h : t.score < c) :
    ∀ᶠ n in atTop, r.leak T (.infinite v) s δ w n < c := by
  let k := t.g.J / (t.g.N:ℝ)
  let total := (t.b + t.g.N*(r.ρ*w)/t.p.e.width)*t.p.d.width
  let excess := 2*t.u*t.p.d.width + t.g.J*(r.ρ*t.u)
  have k0 : 0 < k := div_pos (Nat.cast_pos.mpr t.g.J_pos) (Nat.cast_pos.mpr t.g.N_pos)
  have eq : t.score = k*total + excess := by
    have := t.g.N_pos
    dsimp [score,total,k,excess]
    congr 1
    field_simp
  rw [eq, ← lt_sub_iff_add_lt, ← lt_div_iff₀' k0] at h
  obtain ⟨x,hx,h⟩ := exists_between h
  rw [lt_div_iff₀' k0, lt_sub_comm] at h
  have he := ((r.fee_limit T t.u).const_mul (t.g.J:ℝ)).const_add (2*t.u*t.p.d.width)
  obtain ⟨sig⟩ := t.res.exists_signal
  have m : ∀ᶠ n in atTop, (∑ i, t.charge G n i) / r.vol n < x :=
    r.total t.p _ _ (t.bridges G) data (fun _ => G.clear ..) t.d t.s_pos
      (fun _ => G.clear ..) sig t.e_pos t.positive (by rwa [Fintype.card_fin])
  filter_upwards [m,he.eventually (gt_mem_nhds h), r.vol_small t.narrow.1] with n hn he hu
  exact (t.packed G data hu).trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hn k0) he).trans_eq
    (add_sub_cancel _ _))

end Test
end BSD.P2.Detection

end OAI.NumberTheory.BirchSwinnertonDyer
