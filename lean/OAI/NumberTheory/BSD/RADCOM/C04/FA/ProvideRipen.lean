module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Ripe
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring.Charts
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Triangle estimate and conclusion of second-side transfer

At the special diagonal width, the tagged witness lands in the desired
wall and lies in every cross-join. In the second lattice the intersection
of these joins has rank at most the triangle area, hence the witness
captures every cross-meet.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

open OAI.NumberTheory.HeckeWeil.AR

namespace Triangle

open Filter
open scoped Topology

structure Good (t : ℝ) : Prop where
  rat : RatReal t
  lo : 0 ≤ t
  hi : t ≤ 1

variable {x y : ℝ}
lemma Good.zero : Good 0 := ⟨.zero, le_rfl, zero_le_one⟩
lemma Good.one : Good 1 := ⟨.one, zero_le_one, le_rfl⟩

lemma Good.compl (hx : Good x) : Good (1-x) :=
  ⟨.sub .one hx.rat, sub_nonneg.mpr hx.hi, sub_le_self _ hx.lo⟩

lemma Good.mid (hx : Good x) (hy : Good y) : Good ((x+y)/2) :=
  ⟨.div (hx.rat.add hy.rat) (.ofNat 2),
    by linarith only [hx.lo, hy.lo], by linarith only [hx.hi, hy.hi]⟩

/-- Triangle rule on rational mesh via bisection. -/
lemma area_bound (f : ℝ → ℝ) (r : ℝ)
    (h : ∀ x y, Good x → Good y → x ≤ y → f y - f x ≤ r * (y-x) * (1-x)) :
    f 1 - f 0 ≤ r/2 := by
  let g (x : ℝ) := f x + (r/2)*(1-x)^2
  have hstep (n : ℕ) (x y : ℝ) (hx : Good x) (hy : Good y) (hle : x ≤ y) :
      g y - g x ≤ (r/2)*(1/2)^n*(y-x)^2 := by
    induction n generalizing x y with
    | zero =>
      dsimp only [g]
      linear_combination h x y hx hy hle
    | succ n ih =>
      have hm := hx.mid hy
      rw [pow_succ]
      linear_combination
        ih _ _ hx hm (by linarith only [hle]) + ih _ _ hm hy (by linarith only [hle])
  have hlim : Tendsto (fun n : ℕ => (r/2)*(1/2)^n*(1-0)^2) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (r/2)
  have hh := ge_of_tendsto hlim (.of_forall fun n => hstep n 0 1 .zero .one zero_le_one)
  dsimp only [g] at hh
  linear_combination hh

variable {L : Type*} [RankLat L]

lemma stripe {J u v w : L} (hj : J ≤ u ⊔ w) (hu : u ≤ v) :
    len (J ⊓ v) - len (J ⊓ u) ≤
      len (u ⊔ w) + len v - len (v ⊔ w) - len u := by
  have hle : u ⊔ (J ⊓ v) ≤ (u ⊔ w) ⊓ v :=
    sup_le (le_inf le_sup_left hu) (inf_le_inf_right _ hj)
  have h₁ := len_val (u ⊔ w) v
  have h₂ := len_val u (J ⊓ v)
  rw [sup_right_comm, sup_of_le_right hu] at h₁
  rw [inf_left_comm, inf_of_le_left hu] at h₂
  linarith only [h₁, h₂, len_mono hle]

structure Table (b : L) (Y Z : ℝ → L) (r : ℝ) : Prop where
  y0 : Y 0 = b
  z0 : Z 0 = b
  ymono {x y : ℝ} : Good x → Good y → x ≤ y → Y x ≤ Y y
  zmono {x y : ℝ} : Good x → Good y → x ≤ y → Z x ≤ Z y
  join {x y : ℝ} : Good x → Good y →
    len (⊤ : L) - len (Y x ⊔ Z y) = r * (4-x) * (4-y)

variable {b : L} {Y Z : ℝ → L} {r : ℝ}

lemma Table.with_zero (h : Table b Y Z r) (hx : Good x) : Y x ⊔ Z 0 = Y x := by
  rw [h.z0, ← h.y0, sup_of_le_left (h.ymono .zero hx hx.lo)]

lemma Table.len_y (h : Table b Y Z r) (hx : Good x) :
    len (⊤ : L) - len (Y x) = r * (4-x) * (4-0) := by
  simpa only [h.with_zero hx] using h.join hx .zero

lemma Table.bound (h : Table b Y Z r) (J : L) (hj : ∀ t, Good t → J ≤ Y t ⊔ Z (1-t)) :
    len J - len b ≤ r/2 := by
  have harea : len (J ⊓ Y 1) - len (J ⊓ Y 0) ≤ r/2 := by
    refine area_bound (fun t => len (J ⊓ Y t)) r ?_
    intro x y hx hy hxy
    refine (stripe (hj x hx) (h.ymono hx hy hxy)).trans (le_of_eq ?_)
    linear_combination
      - h.join hx hx.compl - h.len_y hy + h.join hy hx.compl + h.len_y hx
  have he := hj 1 .one
  rw [sub_self, h.with_zero .one] at he
  rw [inf_of_le_left he, h.y0] at harea
  exact (sub_le_sub le_rfl (len_mono inf_le_right)).trans harea

lemma Table.capture (h : Table b Y Z r) (hx : Good x) (J : L)
    (hj : ∀ t, Good t → J ≤ Y t ⊔ Z (1-t)) (hl : r/2 ≤ len J - len b) :
    Y x ⊓ Z (1-x) ≤ J := by
  have hu : len (Y x ⊓ Z (1-x) ⊔ J) - len b ≤ r/2 := by
    refine h.bound _ fun t ht => sup_le ?_ (hj t ht)
    rcases le_total x t with hle|hle
    · exact (inf_le_left.trans (h.ymono hx ht hle)).trans le_sup_left
    · exact (inf_le_right.trans (h.zmono hx.compl ht.compl
        (sub_le_sub le_rfl hle))).trans le_sup_right
  rw [← sup_eq_right]
  symm
  exact of_not_not fun hn => (strictMono_len (lt_of_le_of_ne le_sup_right hn)).not_ge
    ((sub_le_sub_iff_right _).mp (hu.trans hl))

open QMat

lemma det_pair {s : Finset ℕ} {i j}
    (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (hx : Good x) (hy : Good y) :
    let A := HMat.diagId s + (3 : ℝ) • HMat.diagId {i,j} -
      x • (unitRow i).sq - y • (unitRow j).sq
    (A.restr s).detP = (4-x)*(4-y) := by
  rw [sq_unitRow, sq_unitRow]
  intro A
  have ha : A.Diagonal :=
    (((HMat.Diagonal.diagId _).add ((HMat.Diagonal.diagId _).smul _)).sub
      ((HMat.Diagonal.diagId _).smul _)).sub ((HMat.Diagonal.diagId _).smul _)
  have hd : (A.restr s).Diagonal := by
    intro m n hmn
    rw [HMat.restr_apply]; exact ha (mt Subtype.ext hmn)
  rw [hd.eq_diag, HMat.detP_diag]
  calc
    _ = ∏ k : s, (if k = ⟨i, hi⟩ then (4-x) else 1) *
        (if k = ⟨j, hj⟩ then (4-y) else 1) := by
      refine Finset.prod_congr rfl ?_
      rintro ⟨k, hk⟩ _
      rcases eq_or_ne k i with rfl|hi'
      · simp [A, HMat.diagonal_diagId, hne]
        rw [show (1:ℝ)+3=4 by norm_num]
        exact max_eq_left (by linarith only [hx.hi])
      rcases eq_or_ne k j with rfl|hj'
      · simp [A, HMat.diagonal_diagId, hi']
        rw [show (1:ℝ)+3=4 by norm_num]
        exact max_eq_left (by linarith only [hy.hi])
      · simp [A, HMat.diagonal_diagId, hi', hj']
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

lemma sup_wall {i j : ℕ} (hne : i ≠ j) (k l : ℤ) (hx : Good x) (hy : Good y) :
    TI.wall (unitRow i) k x ⊔ TI.wall (unitRow j) l y =
      TI.wall (unitRow i) k x + TI.wall (unitRow j) l y := by
  classical
  have hpair : (unitRow i, k) ≠ (unitRow j, l) := by
    intro h
    simpa [unitRow_apply, hne] using congrArg (fun a : QRow ℕ × ℤ => a.1 () i) h
  apply Prod.ext
  · apply Finsupp.ext
    intro a
    rw [Prod.fst_sup, Prod.fst_add, Finsupp.sup_apply, Finsupp.add_apply, TI.wall_fst,
      TI.wall_fst, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : (unitRow i, k) = a
    · subst a
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hpair), sup_of_le_left hx.lo, add_zero]
    rw [ite_eq_right h, zero_add]
    exact sup_of_le_right (by split <;> [exact hy.lo; exact le_rfl])
  · simp

end Triangle

open Triangle QMat

variable [OAI.NumberTheory.ShaFiniteness.FlagTheory.{1}] {E : Curve} {p : Triple} {T : Tariff E} {M : Bay}

namespace Station

variable {G : Bridge M p T} (s : Station G) {i j : ℕ} {x y : ℝ}

omit [OAI.NumberTheory.ShaFiniteness.FlagTheory] in
lemma index_wall (hi : i ∈ p.axes) (k : ℤ) (hx : Good x) :
    p.Index E (TI.wall (unitRow i) k x) :=
  TI.legal_wall (normed_unitRow _) (cols_unitRow hi) k hx.lo hx.rat

lemma idx (hi : i ∈ p.axes) (k : ℤ) (hx : Good x) :
    p.Index E (s.x + TI.wall (unitRow i) k x) :=
  s.live.index.add (index_wall hi k hx)

lemma wall_mono (hi : i ∈ p.axes) (k : ℤ) (hx : Good x) (hy : Good y) (hxy : x ≤ y) :
    G.out.wall s.x (unitRow i) k x ≤ G.out.wall s.x (unitRow i) k y :=
  G.stem_le (s.idx hi k hx) (s.idx hi k hy)
    (add_le_add le_rfl (TI.wall_mono _ k hxy))

omit [OAI.NumberTheory.ShaFiniteness.FlagTheory] in
lemma wall_zero (D : Diagram E M.L) (x v k) : D.wall x v k 0 = D.stem x := by
  simp [Diagram.wall]

lemma table (hi : i ∈ p.axes) (hj : j ∈ p.axes) (hne : i ≠ j) (k l : ℤ)
    (hA : p.A s.x = HMat.diagId p.axes + (3 : ℝ) • HMat.diagId {i,j}) :
    Table s.R'.base (G.out.wall s.x (unitRow i) k) (G.out.wall s.x (unitRow j) l)
      (p.scale * p.w s.x) where
  y0 := wall_zero ..
  z0 := wall_zero ..
  ymono := s.wall_mono hi k
  zmono := s.wall_mono hj l
  join {x y} hx hy := by
    rw [Diagram.wall, Diagram.wall,
      ← G.stem_sup (s.idx hi k hx) (s.idx hj l hy),
      ← add_sup, sup_wall hne k l hx hy, ← add_assoc,
      G.stem_len ((s.idx hi k hx).add (index_wall hj l hy)), Triple.ρ]
    simp only [Triple.w_add, Triple.A_add, hA, TI.wall_fst, TI.wall_snd,
      map_zero, WI.wt_single, sub_zero]
    rw [det_pair hi hj hne hx hy, max_eq_left s.live.pos.le]
    ring

lemma triangle (k : ℤ) (hi : i ∈ p.axes) (hj : j ∈ p.axes) (hne : i ≠ j)
    (hA : p.A s.x = HMat.diagId p.axes + (3 : ℝ) • HMat.diagId {i,j}) (hx : Good x) :
    G.out.wall s.x (unitRow i) k x ⊓ G.out.wall s.x (unitRow j) (-k) (1-x) ≤
      G.out.wall s.x (unitRow i + unitRow j) 0 1 := by
  obtain ⟨J, tag, -, low, wall, joins⟩ := s.here.triangle k hi hj hne hA
  have hJ := G.cuts tag
  have ht := s.table hi hj hne k (-k) hA
  refine (ht.capture hx (G.mate J) ?_ ?_).trans ?_
  · intro t hg
    exact (hJ.le_iff ((G.cuts_stem (s.idx hi k hg)).sup
      (G.cuts_stem (s.idx hj (-k) hg.compl)))).mp (joins t hg.rat hg.lo hg.hi)
  · have h := ht.len_y Good.zero
    rw [wall_zero, G.stem_len s.live.index, max_eq_left s.live.pos.le] at h
    rw [← hJ.len_eq, ← s.base.len_eq]
    exact le_trans (le_of_eq (by rw [h]; ring)) low
  · have legal := s.live.index.add (TI.legal_wall (normed_unitRow_add hne)
      ((cols_unitRow hi).add (cols_unitRow hj)) 0 zero_le_one .one)
    exact (hJ.le_iff (G.cuts_stem legal)).mp wall

lemma ripeHere : G.out.RipeHere p M.cost M.δ T s.x where
  root := s.ripe_root
  shoot := s.ripe_shoot
  pair := s.ripe_pair
  grid := s.ripe_grid
  triangle k _ hi hj hne hA hrat hlo hhi :=
    s.triangle k hi hj hne hA ⟨hrat, hlo.le, hhi.le⟩
  local_wall σ := s.local_wall σ

end Station

lemma Bridge.ripe (G : Bridge M p T) : G.out.Ripe p M.cost M.δ T where
  stem_sup := G.stem_sup
  stem_cost := G.stem_cost
  stem_len := G.stem_len
  here hx := (G.atTape hx).ripeHere
  bare_le := G.bare_le
  cone_le := G.cone_le

end OAI.NumberTheory.BSD.RADCOM.C04.FA.Spring

namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

public theorem provideRipen : Ripen := by
  constructor
  intro _ M E p T h
  obtain ⟨G⟩ := Spring.exists_bridge h
  exact ⟨G.out, G.ripe⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA
