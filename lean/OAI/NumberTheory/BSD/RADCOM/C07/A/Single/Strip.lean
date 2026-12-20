module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Balance

/-!
# A strip between two parallel pulses

A lower bound by sweeping opposite-axis depth, by localization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Single
open Set

variable {Λ L : Type*} [Lattice L]

def Frame.miss (F : Frame Λ L) (r : L → ℝ) (x y : Box → L) (D : Cell) :=
  rankGap r (F.onCell x D) (F.onCell y D)

lemma Frame.miss_eq (F : Frame Λ L) (r : L → ℝ) (x y : Box → L) (D : Cell) :
    F.miss r x y D = F.amount r (fun A => x A ⊓ y A) D - F.amount r x D := by
  rw [Grid.amount,Grid.amount,Grid.onCell_inf, sub_sub_sub_cancel_left]
  rfl

def Side.flip : Side → Side
  | .vert => .horiz
  | .horiz => .vert

namespace Frame.Regular
variable [SupSet L] [InfSet L] [Infinite Λ] [IsModularLattice L]
  {F : Frame Λ L} {B : Box} {D : Cell} {r : L → ℝ} {m a c : ℝ}
  {s : Side} {u v t : ℝ} {P : Price}
  (f : F.Regular B r m a c) (hD : D.box ≤ B)

include f hD

lemma miss_slab_super {g} {x : Box → L} (hx : F.Nested B x)
    (hu : u ∈ Icc 0 (s.width a c)) :
    D.Super (F.miss r (F.slab s g u) x) := by
  intro C l r le sp
  have b := le.1.trans hD
  rw [miss_eq, miss_eq, miss_eq, f.amount_slab b _ hu]
  rw [f.amount_slab (sp.left.1.trans b) _ hu, f.amount_slab (sp.right.1.trans b) _ hu,
    sp.area, mul_add, add_mul, ← add_sub_add_comm]
  exact sub_le_sub_right (Grid.amount_super f.grid f.val (f.nested_slab.inf hx)
    ⟨b,C.u_nonneg⟩ sp) _

omit [Infinite Λ] in
private lemma flip_fans :
    CompatibleFans (F.box D.box) (F.box D.floor) (s.width a c) (s.flip.width a c)
      (F.pulse D s) (F.pulse D s.flip) := by
  cases s
  · exact f.cell_fans hD
  · exact (f.cell_fans hD).symm

private lemma pulse_gap (g) (hu : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ s.width a c)
    (ht : t ∈ Icc 0 (s.flip.width a c)) :
    rankGap r (F.pulse D s g u) (F.pulse D s g v ⊔ F.pulse D s.flip g t) =
      D.area * (m * ((v-u)/(s.width a c)) * (t/(s.flip.width a c))) := by
  have h := f.flip_fans hD (s := s)
  have r0 := (f.cell_rank hD).toIsValOn
  rw [r0.gap_eq_sup (h.left.mem ..) (sup_mem_Icc (h.left.mem ..) (h.right.mem ..)),
    ← sup_assoc, sup_eq_left.mpr (h.left.anti g uv),
    ← sub_sub_sub_cancel_left _ _ (r (F.box D.floor)),
    h.right.rank_sup r0 (h.stable_left ..), h.right.rank_sup r0 (h.stable_left ..),
    h.left.rank r0 g ⟨hu.trans uv,vw⟩, h.left.rank r0 g ⟨hu,uv.trans vw⟩,
    max_eq_left ht.1, min_eq_left ht.2, f.cell_mass hD]
  ring

private lemma strip_test (g) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (price : ∀ x ∈ D.closed, s.flip.scale x.1 * t ≤ P.surplus x) :
    F.onCell (F.strip (bump P s v) s g v) D ≤
      F.pulse D s g v ⊔ F.pulse D s.flip g t := by
  cases s
  · rw [Side.flip, ← f.cell_rect hD]
    refine Grid.onCell_mono (f.strip_le_rect hD le_rfl le_rfl ⟨hv,ht,?_⟩)
    intro x hx
    have le := price (x,D.h) ⟨hx,D.u_le,le_rfl⟩
    rw [bump_surplus]
    simp only [Side.flip,Side.scale] at *
    linarith only [le]
  · rw [sup_comm, Side.flip, ← f.cell_rect hD]
    refine Grid.onCell_mono (f.strip_le_rect hD le_rfl le_rfl ⟨ht,hv,?_⟩)
    intro x hx
    have le := price (x,D.h) ⟨hx,D.u_le,le_rfl⟩
    rw [bump_surplus]
    simp only [Side.flip,Side.scale] at *
    linarith only [le]

open Filter

theorem strip_lower (hp : P.Valid D.band) (bal : Balance P D a c)
    (g) (hu : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ s.width a c) :
    (v-u) * rate P s D m a c ≤
      F.miss r (F.slab s g u) (F.strip (bump P s v) s g v) D := by
  rw [← rate_mul, ← D.integral_const_mul]
  refine Cell.integral_le_of_local
    (f.miss_slab_super hD f.nested_strip ⟨hu,uv.trans vw⟩)
    ((continuous_touchDensity hp f.a_pos f.c_pos).const_mul _).continuousOn ?_
  intro x hx z hz
  rcases le_or_gt (P.surplus x) 0 with neg | pos
  · have nonpos : z ≤ 0 := by
      simpa [touchDensity, Price.q, max_eq_right neg] using hz.le
    refine ⟨_,univ_mem, fun C le _ _ => (mul_nonpos_of_nonneg_of_nonpos C.area_nonneg nonpos).trans
      (f.val.gap_nonneg (f.nested_slab.onCell_mem f.grid (le.1.trans hD))
        (f.nested_strip.onCell_mem f.grid (le.1.trans hD)))⟩
  let d := P.q x / s.flip.scale x.1
  have q : P.q x = P.surplus x := max_eq_left pos.le
  have dp : 0 < d := div_pos (q.symm ▸ pos) (s.flip.scale_pos _)
  have dw : d ≤ s.flip.width a c := by
    refine (div_le_iff₀' (s.flip.scale_pos _)).mpr ?_
    apply (bal x hx).trans ((half_le_self (cap_pos f.a_pos f.c_pos _).le).trans ?_)
    cases s
    · rw [Side.flip, Side.scale, one_mul]
      exact (cap_lt_horiz f.a_pos f.c_pos _).le
    · exact (cap_lt_vert f.a_pos f.c_pos _).le
  let cost (t : ℝ) := m * ((v-u) / s.width a c) * (t / s.flip.width a c)
  have value : z < cost d := by
    refine hz.trans_eq ?_
    cases s <;>
      simp only [touchDensity, cost,d,Side.scale,Side.flip,Side.width,Side.coord]
    · field_simp
    · ring
  have op : IsOpen {t | z < cost t} :=
    isOpen_lt continuous_const (by unfold cost; fun_prop)
  obtain ⟨l,w,⟨hl,hw⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (op.mem_nhds (x := d) value)
  obtain ⟨t,ht,td⟩ := exists_between (max_lt dp hl)
  rw [max_lt_iff] at ht
  have n : IsOpen {x | s.flip.scale x.1 * t < P.surplus x} :=
    isOpen_lt ((s.flip.continuous_scale.comp continuous_fst).mul continuous_const) hp.surplus
  refine ⟨_,n.mem_nhds (x := x) (((lt_div_iff₀' (s.flip.scale_pos _)).mp td).trans_eq q), ?_⟩
  intro C le _ sub
  have cB := le.1.trans hD
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_lt (@inc t ⟨ht.2,td.trans hw⟩))
    C.area_nonneg) ?_
  unfold cost
  rw [← f.pulse_gap cB g hu uv vw ⟨ht.1.le,td.le.trans dw⟩]
  have mem (s : Side) (d : ℝ) : F.pulse C s g d ∈ Icc F.lo F.hi :=
    f.nested_slab.onCell_mem f.grid cB
  exact f.val.gap_mono (mem ..) (sup_mem_Icc (mem ..) (mem ..)) (mem ..)
    (f.nested_strip.onCell_mem f.grid cB) le_rfl
    (f.strip_test cB _ (hu.trans uv) ht.1.le (fun _ hy => le_of_lt (sub hy)))

omit hD [Infinite Λ] [IsModularLattice L] in
lemma triangle_le_strip {g} {A} (hA : A ≤ B) :
    F.triangle P g A ≤ F.strip P s g u A :=
  f.span_anti hA (fun _ _ _ h => h.1)

lemma amount_increment {T} (hp : P.Valid D.band) (bal : Balance P D a c)
    (g) (hu : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ s.width a c)
    (eq : bump P s v = T) :
    (v-u) * rate P s D m a c ≤
      F.amount r (F.strip T s g v) D - F.amount r (F.strip T s g u) D := by
  have b := f.strip_lower hD hp bal g hu uv vw
  rw [eq] at b
  apply b.trans
  have m' (d) : F.onCell (F.strip T s g d) D ∈ Icc F.lo F.hi :=
    f.nested_strip.onCell_mem f.grid hD
  have le : F.onCell (F.strip T s g v) D ≤ F.onCell (F.strip T s g u) D :=
    Grid.onCell_mono (f.span_anti hD (fun _ _ _ h => ⟨h.1,h.2.trans uv⟩))
  rw [Grid.amount,Grid.amount,sub_sub_sub_cancel_left, ← rankGap_of_ge _ le]
  exact f.val.gap_mono (f.nested_slab.onCell_mem f.grid hD) (m' v)
    (m' u) (m' v) (Grid.onCell_mono (f.slab_le_strip hD)) le_rfl

lemma earn_increment {T} (hp : P.Valid D.band) (bal : Balance P D a c)
    (g) (hu : 0 ≤ u) (uv : u ≤ v) (vw : v ≤ s.width a c)
    (eq : bump P s v = bump T s u) (discount : F.Discount D T s g u) :
    (v-u) * rate P s D m a c ≤ F.earn r T s g v D - F.earn r T s g u D := by
  have b := f.strip_lower hD hp bal g hu uv vw
  rw [eq] at b
  apply b.trans
  let x (d) := F.onCell (F.slab s g d) D
  let K := F.onCell (F.cone T) D
  let y := F.onCell (F.strip (bump T s u) s g v) D
  have le : x v ≤ x u := Grid.onCell_mono (f.slab_anti uv)
  have m' : x u ∈ Icc F.lo F.hi := f.nested_slab.onCell_mem f.grid hD
  have k : K ⊔ x v ∈ Icc F.lo F.hi := f.touch_mem hD
  have s' : y ∈ Icc F.lo F.hi := f.nested_strip.onCell_mem f.grid hD
  rw [earn,earn,sub_sub_sub_cancel_left]
  change r (x u) - r (x u ⊓ y) ≤ r (K ⊔ x u) - r (K ⊔ x v)
  have vl := f.val.val k m'
  rw [sup_assoc, sup_eq_right.mpr le] at vl
  have le' : (K ⊔ x v) ⊓ x u ≤ y := by
    rw [sup_comm,sup_inf_assoc_of_le _ le]
    exact sup_le (Grid.onCell_mono (f.slab_le_strip hD))
      (discount.trans (Grid.onCell_mono (f.triangle_le_strip hD)))
  linarith only [vl, f.val.mono (inf_mem_Icc k m') (inf_mem_Icc m' s') (le_inf inf_le_right le')]

end Frame.Regular
end OAI.NumberTheory.BSD.RADCOM.Cones.Single
