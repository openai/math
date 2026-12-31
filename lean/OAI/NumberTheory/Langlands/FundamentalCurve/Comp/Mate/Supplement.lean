module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Integrate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Fiber

/-!
# Filling lower bound

Two sweeps. Suppose x cheap on a cell. Use a vertical
stencil of total depth width−x/L made of shallow
packets. Each shallow horizontal packet (fresh site)
is hit by that stencil plus a depth x/L tile. Thus
modulo diagonal the stencil suffices. On each of its
packets we in turn have horizontal depth x cheap;
thus need only supplement there by some horizontal
depth width−x.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate

open Combinatorics.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

variable {D : Ac} [Abel D] {Y : D} [Ranked (Sb Y)]
variable {f : RankMono (Sb X) (Sb Y)} {S : Set Station} {q : Station}

variable {i a : Strip} {H x t : ℝ}

/-- Joint vertical and horizontal sweeps. -/
structure Sweep (m : Mate b) (i : Strip) (H t x : ℝ) (S : Set Station) (q : Station) where
  n : ℕ
  P : Bool → Fin n → Station
  inj : Function.Injective (Function.uncurry P)
  mem b j : P b j ∈ S
  nonzero (j) : (P false j).s ≠ q.s
  y : ℝ
  dy : ℝ
  dz : ℝ
  gy : 0 ≤ y
  cost : i.hi*y = x
  yn : 0 ≤ dy
  zn : 0 ≤ dz
  v_sum : y + n*dy = m.v.w
  h_sum : n*dz = m.h.w
  cheap_y : i.hi*(H+dy)+x < t
  cheap_z : i.hi*(H+y)+dz < t

open Filter _root_.Topology

lemma sweep (hi : i ≤ b.freq) (many : S.Infinite) (q : Station)
    (hx : x ∈ Set.Icc 0 (m.limit i)) (lt : i.hi*H+x < t) :
    Nonempty (Sweep m i H t x S q) := by
  let y := x/i.hi
  have gy : 0 ≤ y := div_nonneg hx.1 (b.pos_hi hi).le
  have cost : i.hi*y = x := mul_div_cancel₀ _ (b.pos_hi hi).ne'
  have yw : y ≤ m.v.w := (div_le_iff₀' (b.pos_hi hi)).mpr (le_min_iff.mp hx.2).1
  let δ := t-(i.hi*H+x)
  have g : 0 < δ := sub_pos.mpr lt
  obtain ⟨n,yn,zn,gn⟩ := ((tendsto_const_div_atTop_nhds_zero_nat (m.v.w-y)).eventually
    (gt_mem_nhds (div_pos g (b.pos_hi hi)))).and (((tendsto_const_div_atTop_nhds_zero_nat
      m.h.w).eventually (gt_mem_nhds g)).and (eventually_gt_atTop 0)) |>.exists
  have gp : (0:ℝ) < n := by exact_mod_cast gn
  have : Infinite (S \ {q} : Set Station) := (many.sdiff (Set.finite_singleton _)).to_subtype
  let f : Bool × Fin n ↪ (S \ {q} : Set Station) := (Encodable.encode' _).trans (Infinite.natEmbedding _)
  refine ⟨⟨n,fun b j => f (b,j),Subtype.val_injective.comp f.injective,
    fun _ _ => (f _).property.1,
    fun j e => (f (false,j)).property.2 (site_injective e), y,(m.v.w-y)/n,m.h.w/n,gy,cost,
    div_nonneg (sub_nonneg.mpr yw) gp.le,div_nonneg m.h.pos.le gp.le,
    ?_,mul_div_cancel₀ _ gp.ne',?_,?_⟩⟩
  · rw [mul_div_cancel₀ _ gp.ne']; ring
  · have : i.hi * ((m.v.w-y)/n) < t-(i.hi*H+x) := (lt_div_iff₀' (b.pos_hi hi)).mp yn
    linarith only [this]
  · have : m.h.w/n < t-(i.hi*H+x) := zn
    linarith only [this,cost]

namespace Sweep
variable {m} (s : Sweep m i H t x S q)

def vertical (j : Fin s.n) : Stencil m.v.w (Option (Fin s.n)) where
  pt k := (Function.uncurry s.P (k.elim (true,j) (Prod.mk false))).s
  inj := by
    refine site_injective.comp (s.inj.comp (f:=fun k : Option _ =>
      k.elim (true,j) (Prod.mk false)) ?_)
    rintro (_|_) (_|_) <;> simp
  d k := k.elim s.y (fun _ => s.dy)
  nn := by rintro (_|_); exact s.gy; exact s.yn
  sum := by simpa [Fintype.sum_option] using s.v_sum

def horizontal : Stencil m.h.w (Fin s.n) where
  pt j := (s.P true j).s
  inj := fun _ _ e => (Prod.mk.inj (s.inj (a₁:=(_, _)) (a₂:=(_, _)) (site_injective e))).2
  d _ := s.dz
  nn _ := s.zn
  sum := by simpa using s.h_sum

def corner (k : Fin s.n) :=
  m.rect i H (s.P false k).s q.s s.dy (m.h.w-x)

section

attribute [local instance] Ranked.completeLattice
variable [RankCC (Sb Y)]

lemma pieces {ι : Type} (p : Facets X ι)
    (g : p.Persists f) {U} (h : p.Holds U)
    {V} (take : ∀ i, f (p.part i ⊓ U) ≤ V) :
    f U ≤ V :=
  (g.after.pieces (g.holds h)).ge.trans (iSup_le fun i =>
    ((g i).map_inf (h i)).ge.trans (take i))

/-- Coverage modulo the residual corner. -/
lemma cover (g : m.Fiber f S) (hq : q ∈ S) {V}
    (take : ∀ P ∈ S, ∀ y z, i.hi*(H+y)+z < t → f (m.tile i H P.s y z) ≤ V) :
    f (b.box i H) ≤ V ⊔ Finset.univ.sup (fun k => f (s.corner k)) := by
  refine pieces _ (g.h s.horizontal (fun _ => ⟨_,s.mem ..,rfl⟩)) (m.fh.box i H _) (fun j => ?_)
  refine pieces _ (g.v (s.vertical j) ?_)
    (((m.cross (s.P true j).s s.dz).inf (m.fv.box i H)) _) ?_
  · rintro (_|_) <;> exact ⟨_,s.mem ..,rfl⟩
  rintro (_|k)
  · exact le_sup_of_le_left (take _ (s.mem true j) _ _ s.cheap_z)
  refine (f.monotone (inf_le_inf le_rfl inf_le_right)).trans ?_
  have c := ((m.cross.symm (s.P false k).s s.dy).inf (m.fh.box i H)).flip (s.nonzero k) x
  erw [←c.split,(g.flip (s.mem false k) hq (s.nonzero k) x).map_pieces inf_le_left inf_le_left]
  apply sup_le
  · rw [inf_left_comm]
    exact le_sup_of_le_left (take _ (s.mem false k) _ _ s.cheap_y)
  · rw [inf_left_comm]
    exact le_sup_of_le_right (Finset.le_sup (f:=fun k => f (s.corner k)) (Finset.mem_univ k))

end

lemma general (s : Sweep m i H t x Set.univ q) (nn : 0 ≤ H) :
    b.box i H ≤ m.freeze i H t ⊔ Finset.univ.sup s.corner :=
  s.cover (m.fiber_id Set.infinite_univ) (Set.mem_univ _) (fun P _ _ _ lt =>
    m.freeze_tile ⟨nn,le_rfl⟩ P lt)

end Sweep

public lemma supplement (hi : i ≤ b.freq) (nn : 0 ≤ H)
    (hx : x ∈ Set.Icc 0 (m.limit i)) (lt : i.hi*H+x < t) :
    b.box i H ≤ m.freeze i H t ⊔ (m.h.pkt Station.zero.s (m.h.w-x) ⊓ b.box i H) := by
  obtain ⟨s⟩ := m.sweep hi Set.infinite_univ Station.zero hx lt
  exact (s.general nn).trans (sup_le_sup le_rfl (Finset.sup_le fun _ _ => inf_le_right))

public lemma saturated (hi : i ≤ b.freq) (nn : 0 ≤ H)
    (lt : i.hi*H+m.limit i < t) :
    m.freeze i H t = b.box i H := by
  obtain ⟨s⟩ := m.sweep hi Set.infinite_univ Station.zero ⟨(m.limit_pos hi).le,le_rfl⟩ lt
  refine m.freeze_box.antisymm ((s.general nn).trans (sup_le le_rfl (Finset.sup_le fun k _ => ?_)))
  rcases min_choice (m.A i) m.h.w with v|h
  · have eq : s.y = m.v.w := mul_left_cancel₀ (b.pos_hi hi).ne' (s.cost.trans v)
    have prod : ↑s.n*s.dy = 0 := by linarith only [s.v_sum,eq]
    have dy := (mul_eq_zero.mp prod).resolve_left
      (by exact_mod_cast ((Nat.zero_le _).trans_lt k.isLt).ne')
    simp [Sweep.corner,rect,m.v.bot _ dy.le]
  · have e := sub_nonpos.mpr (show m.h.w ≤ m.limit i from h.ge)
    simp [Sweep.corner,rect,m.h.bot _ e]

public lemma lower [RankCC (Sb Y)] (g : m.Fiber f S)
    (hi : i ≤ b.freq) (hx : x ∈ Set.Icc 0 (m.limit i)) (lt : i.hi*a.hi+x < t)
    {V} (take : ∀ P ∈ S, ∀ y z, i.hi*(a.hi+y)+z < t → f (m.tile i a.hi P.s y z) ≤ V) :
    f.scale * (m.fraction i x * b.mass i a) ≤ gap V (f (b.box i a.lo)) := by
  obtain ⟨q,hq⟩ := g.many.nonempty
  obtain ⟨s⟩ := m.sweep hi g.many q hx lt
  let p := fun d => d/m.v.w * ((m.h.w-x)/m.h.w * b.mass i a)
  have each (k) : gap (s.corner k) (b.box i a.lo) ≤ p s.dy := by
    unfold Sweep.corner
    have hy : s.dy ∈ Set.Icc 0 m.v.w := ⟨s.yn,(s.vertical k).le (some k)⟩
    have hz : m.h.w-x ∈ Set.Icc 0 m.h.w :=
      ⟨sub_nonneg.mpr (le_min_iff.mp hx.2).2,sub_le_self _ hx.1⟩
    apply le_trans (gap_anti_right (m.rect_box (P:=(s.P false k).s)
      (Q:=q.s) (y:=s.dy) (z:=m.h.w-x)) _)
    rw [gap_diff (m.rect_mono le_rfl a.ok le_rfl le_rfl),
      m.rect_rank _ _ _ _ hy hz,m.rect_rank _ _ _ _ hy hz]
    exact le_of_eq (by unfold p BaseGeo.mass; ring)
  have eq : ∑ _k : Fin s.n, p s.dy = (1 - m.fraction i x)*b.mass i a := by
    have v : s.n * s.dy = m.v.w - x/i.hi := by
      conv_rhs => rw [←s.cost,mul_div_cancel_left₀ _ (b.pos_hi hi).ne']
      linarith only [s.v_sum]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,p]
    rw [←mul_assoc,←mul_div_assoc, v]
    unfold fraction extent A
    field_simp [(b.pos_hi hi).ne',m.v.pos.ne',m.h.pos.ne']
    ring
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (f.gap_le ..).trans
    (mul_le_mul_of_nonneg_left (each j) f.scale_nonneg))
  rw [←Finset.mul_sum,eq] at sum
  have cg := (gap_sup_left ..).trans sum
  have ge : f.scale * b.mass i a ≤ gap V (f (b.box i a.lo)) +
      f.scale * ((1-m.fraction i x)*b.mass i a) := by
    rw [BaseGeo.mass,mul_sub,←f.rk_apply,←f.rk_apply]
    exact (sub_rk_le_gap ..).trans ((gap_mono_left (s.cover g hq take) _).trans
      ((gap_sup₂_left ..).trans (add_le_add le_rfl cg)))
  linarith only [ge]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
