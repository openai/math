module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Master
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Poly


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Spectrum

variable {d : Type} {N : ℕ}

def SpansIndex (N : ℕ) (B : Box d) (a : Addr d) : Prop :=
  ∀ i, ⌊(B i).fst * N⌋ ≤ a i ∧ a i ≤ ⌈(B i).snd * N⌉

/-- Finite set of allowed indices. -/
def spanIndices [Fintype d] (N : ℕ) (B : Box d) : Finset (Addr d) := by
  classical exact Fintype.piFinset fun i => Finset.Icc ⌊(B i).fst * N⌋ ⌈(B i).snd * N⌉

section
variable {B : Box d} {a : Addr d}

lemma mem_spanIndices [Fintype d] : a ∈ spanIndices N B ↔ SpansIndex N B a := by
  classical simp [spanIndices,SpansIndex]

section
open NonemptyInterval

lemma Board.W_span [Fintype d] {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
    (g : Board (d:=d) Finset.univ A L) (hN : 0 < N) (B) :
    g.W (tile N 0 + B) ≤ (spanIndices N B).sup (fun a => g.W (tile N a)) := by
  refine g.W_cover_open _ _ (fun x hx =>
    ⟨idx N x, mem_spanIndices.mpr (fun i => ?_), fun i _ => mem_cell hN _⟩)
  obtain ⟨h₁,h₂⟩ := hx i (Finset.mem_univ _)
  simp only [Pi.add_apply,fst_add,snd_add,tile_apply,cell_toProd,
    Pi.zero_apply,Int.cast_zero,zero_div,zero_add] at h₁ h₂
  refine ⟨index_mono h₁.le, (index_le hN).mpr (h₂.trans_le ?_)⟩
  rw [add_comm, add_div]
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (Int.le_ceil _)) le_rfl

variable (hN : 0 < N)
include hN

lemma SpansIndex.loc_le (h : SpansIndex N B a) :
    pointBox (loc N a) ≤ B + window N 1 := by
  have he : 0 < (N:ℝ) := by positivity
  intro i
  rw [Pi.add_apply,le_def,fst_add,snd_add,window,Box.ball,seg_toProd,
    Nat.cast_one,max_eq_left (neg_le_self (by positivity))]
  change _ ≤ a i / (N:ℝ) ∧ a i / (N:ℝ) ≤ _
  field_simp
  have hlo := (Int.cast_le (R:=ℝ)).mpr (h i).1
  have hhi := (Int.cast_le (R:=ℝ)).mpr (h i).2
  constructor
  · linarith only [hlo, Int.lt_floor_add_one ((B i).fst * N)]
  · linarith only [hhi, Int.ceil_lt_add_one ((B i).snd * N)]

lemma SpansIndex.loc_window {k : ℕ} (h : SpansIndex N (window N k) a) :
    pointBox (loc N a) ≤ window N k := by
  rw [loc_le_window hN]
  intro i
  rw [← mem_slots,slots,Finset.mem_Icc]
  have hm : -(k/(N:ℝ)) ≤ k/N := neg_le_self (by positivity)
  simpa only [window,Box.ball,seg_toProd,max_eq_left hm,
    neg_mul,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0),
    Int.floor_neg, Int.ceil_natCast] using h i

lemma SpansIndex.loc_tile {b : Addr d} (h : SpansIndex N (tile N b) a) :
    pointBox (loc N a) ≤ tile N b := by
  intro i
  have ne : (N:ℝ) ≠ 0 := by positivity
  have hi : b i ≤ a i ∧ a i ≤ b i + 1 := by
    simpa only [tile_apply,cell_toProd,div_mul_cancel₀ _ ne,Int.floor_intCast,
      Int.ceil_add_one,Int.ceil_intCast] using h i
  rw [le_def,tile_apply,cell_toProd]
  change (b i : ℝ)/N ≤ a i / (N:ℝ) ∧ a i / (N:ℝ) ≤ (b i+1)/(N:ℝ)
  simp only [div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < N)]
  exact_mod_cast hi

end
end

open _root_.CategoryTheory CategoryTheory SharedCat FM AddMonoidAlgebra
open scoped ENNReal

variable {I K : Type} [Fintype I] [Fintype K] {z : Ribbon}
variable {C : Type} [SmallCategory C] [Abelian C] [LengthInf C] {m : Medium C}

namespace Company

variable (c : Company z I K m)

local notation "Λ" => Addr (Coord I K)

def origin (N : ℕ) := c.board.W (tile N 0)

/-- The object for Laurent coefficients. -/
abbrev fiber (N) := (c.origin N).chart.obj

abbrev FiberPoly (N) := Laurent (Coord I K) (End (c.fiber N))

lemma fiber_pos (hN : 0 < N) : 0 < elen (c.fiber N) := by
  suffices hs : 0 < (c.origin N).size from (ENNReal.toReal_pos_iff.mp hs).1
  rw [← c.board_size, origin, c.board.size_W, board_density, one_mul,
    tile_zero, Box.volOn_pos]
  intro i _
  rw [Box.cube_apply,seg_length,sub_zero]; positivity

lemma fiber_fin : elen (c.fiber N) ≠ ∞ := (c.origin N).fin


/-- A commuting family of mesh translations; in application built
from the chosen distinguished translations. -/
structure Stride (N : ℕ) where
  pos : 0 < N
  zt : Λ → c.A
  zt_zero : zt 0 = 1
  zt_add (a b) : zt (a+b) = zt a * zt b
  bounds (a) : c.board.Bounds (zt a) (pointBox (loc N a))

namespace Stride

variable {c} (s : c.Stride N)

lemma unit (a) : IsUnit (s.zt a) := by
  exact ⟨⟨_, s.zt (-a), by rw [← s.zt_add, add_neg_cancel, s.zt_zero],
    by rw [← s.zt_add, neg_add_cancel, s.zt_zero]⟩, rfl⟩

open Medium.Patch

def leg (a : Λ) : El (c.fiber N) →ₗ[FM.R C] m.M :=
  (c.act (s.zt a)).comp (c.origin N).chart.inc

lemma push_origin (a) :
    c.board.push (s.zt a) (c.origin N) = c.board.W (tile N a) := by
  conv_rhs => rw [tile_loc, add_comm]
  exact (s.bounds a).push_point (s.unit a) _

lemma mem_tile (a) (x : m.M) :
    x ∈ c.board.W (tile N a) ↔ ∃ y, s.leg a y = x := by
  rw [← s.push_origin, c.mem_push]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [← mem_space, ← chart_space] at hu
    obtain ⟨y,rfl⟩ := hu
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩; exact ⟨_,chart_mem _ y,rfl⟩

lemma leg_inj (a) : Function.Injective (s.leg a) :=
  fun _ _ h => (c.origin N).chart.inj (c.pure_unit (s.unit a) h)

lemma leg_mem (a) (y) : s.leg a y ∈ c.board.W (tile N a) :=
  (s.mem_tile ..).mpr ⟨_,rfl⟩

lemma leg_zero : s.leg 0 = (c.origin N).chart.inc := by
  unfold leg
  rw [s.zt_zero,map_one]; rfl

lemma leg_add (a b x) :
    s.leg (a+b) x = c.act (s.zt b) (s.leg a x) := by
  unfold leg
  rw [add_comm,s.zt_add,map_mul]; rfl

variable {t : Finset (Addr (Coord I K))}

lemma leg_independent {x : Λ → El (c.fiber N)}
    (h : ∑ a ∈ t, s.leg a (x a) = 0) :
    ∀ a ∈ t, x a = 0 := by
  classical
  intro a ha
  apply s.leg_inj a
  have he : c.board.W (tile N a) ⊓
      (t.erase a).sup (fun j => c.board.W (tile N j)) = ⊥ :=
    c.board.W_disjoint_sup _ fun j hj => c.board.W_tile_sep (Finset.mem_erase.mp hj).1.symm
  rw [map_zero, ← Medium.Patch.mem_bot, ← he, Medium.Patch.mem_inf]
  refine ⟨s.leg_mem .., ?_⟩
  rw [← Finset.add_sum_erase _ _ ha, add_eq_zero_iff_eq_neg] at h
  rw [h]
  exact Medium.Patch.neg_mem _ (Medium.Patch.sum_mem _ fun j hj =>
    le_iff_mem.mp (Finset.le_sup hj) (s.leg_mem ..))

lemma leg_unique {x y : Λ → El (c.fiber N)}
    (h : ∑ a ∈ t, s.leg a (x a) = ∑ a ∈ t, s.leg a (y a)) : ∀ a ∈ t, x a = y a :=
  fun _ ha => sub_eq_zero.mp (s.leg_independent (x:=x-y) (by simp [Finset.sum_sub_distrib,h]) _ ha)


lemma expand {v : m.M} (h : v ∈ t.sup (fun a => c.board.W (tile N a))) :
    ∃ x : Λ → El (c.fiber N), ∑ a ∈ t, s.leg a (x a) = v := by
  obtain ⟨w,hw,e⟩ := (Medium.Patch.mem_finset_sup ..).mp h
  choose! x hx using fun a ha => (s.mem_tile ..).mp (hw a ha)
  exact ⟨x,(Finset.sum_congr rfl hx).trans e⟩

lemma decompose (v : m.M) :
    ∃ (t : Finset Λ) (x : Λ → El (c.fiber N)), ∑ a ∈ t, s.leg a (x a) = v := by
  obtain ⟨B,hB⟩ := c.cover v
  have le := c.board.W_cover (B:=B) (rangeTiles N B) (tile N) (fun x hx =>
    ⟨idx N x,idx_mem_range hx,le_tile_idx s.pos x⟩)
  exact ⟨_,s.expand (le_iff_mem.mp le hB)⟩

-- For rewriting through `End X` and `X ⟶ X`.
set_option backward.isDefEq.respectTransparency false

/-- Assemble an operator on the fiber from a polynomial, placing
each coefficient in the indicated tile. -/
def assemble (x : El (c.fiber N)) : c.FiberPoly N →+ m.M :=
  (Finsupp.liftAddHom fun a => (show End _ →+ _ from {
    toFun := fun g => s.leg a (ap g x)
    map_zero' := by rw [ap_zero,map_zero]
    map_add' := fun _ _ => by rw [ap_add,map_add]
  })).comp coeffAddEquiv.toAddMonoidHom

lemma assemble_eq (x) (p : c.FiberPoly N) :
    s.assemble x p = ∑ a ∈ p.coeff.support, s.leg a (ap (p.coeff a) x) := rfl

lemma assemble_single (x a g) :
    s.assemble x (single a g) = s.leg a (ap g x) := by simp [assemble]

lemma assemble_z (x a) : s.assemble x (Laurent.z a) = s.leg a x := by
  rw [Laurent.z,s.assemble_single,show (1 : End _) = 𝟙 (c.fiber N) from rfl,ap_id]

lemma assemble_ext {p q} (h : ∀ x, s.assemble x p = s.assemble x q) : p = q := by
  let r := p-q
  have hr (x) : s.assemble x r = 0 := by simp [r,h]
  refine sub_eq_zero.mp (AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_))
  change r.coeff a = 0
  by_cases ha : a ∈ r.coeff.support
  · refine ap_ext fun x => ?_
    have hx := hr x
    rw [s.assemble_eq] at hx
    rw [ap_zero]
    exact s.leg_independent hx _ ha
  · exact Finsupp.notMem_support_iff.mp ha

lemma assemble_mul_single (x) (p : c.FiberPoly N) (a) (g : End (c.fiber N)) :
    s.assemble x (p * single a g) =
      c.act (s.zt a) (s.assemble (ap g x) p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [add_mul,map_add,map_add,map_add,hp,hq]
  | single b r =>
    rw [single_mul_single,s.assemble_single,s.assemble_single,s.leg_add]
    congr 2
    exact ap_comp ..

lemma assemble_mul {p : c.FiberPoly N} {u}
    (hp : ∀ x, s.assemble x p = c.act u ((c.origin N).chart.inc x)) (x) (q : c.FiberPoly N) :
    s.assemble x (p*q) = c.act u (s.assemble x q) := by
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add q r hq hr => rw [mul_add,map_add,map_add,map_add,hq,hr]
  | single a g =>
    rw [s.assemble_mul_single,hp,s.assemble_single]
    exact DFunLike.congr_fun ((Commute.all (s.zt a) u).map c.act).eq _


lemma rep_exists {u B} (hu : c.board.Bounds u B) :
    ∃ p : c.FiberPoly N, (∀ x, s.assemble x p = c.act u ((c.origin N).chart.inc x)) ∧
      p.coeff.support ⊆ spanIndices N B := by
  classical
  let t := spanIndices N B
  let f := (c.act u).comp (c.origin N).chart.inc
  have hf (x) : f x ∈ t.sup (fun a => c.board.W (tile N a)) :=
    le_iff_mem.mp ((hu _).trans (c.board.W_span s.pos B)) ((c.mem_push ..).mpr
      ⟨_,chart_mem _ x,rfl⟩)
  choose y hy using fun x => s.expand (hf x)
  let q (a) (ha : a ∈ t) : Module.End (FM.R C) (El (c.fiber N)) :=
    { toFun := fun x => y x a
      map_add' := fun x z => s.leg_unique (y:=fun a => y x a + y z a)
        (by simp [Finset.sum_add_distrib,hy]) a ha
      map_smul' := fun r x => s.leg_unique (y:=fun a => r • y x a)
        (by simp [← Finset.smul_sum,hy]) a ha }
  let g (a) : End (c.fiber N) := if h : a ∈ t then ofEl (q a h) else 0
  refine ⟨∑ a ∈ t, single a (g a), fun x => ?_, fun a ha => ?_⟩
  · rw [map_sum]
    refine (Finset.sum_congr rfl (fun a ha => ?_)).trans (hy x)
    rw [s.assemble_single]
    dsimp only [g]
    rw [_root_.dite_eq_left ha,ap_ofEl]
    rfl
  · by_contra he
    apply Finsupp.mem_support_iff.mp ha
    rw [coeff_sum,Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun b hb => by simp [ne_of_mem_of_not_mem hb he]

def repFn (u : c.A) := (s.rep_exists (c.bounded_board u).choose_spec).choose

lemma assemble_repFn (u x) :
    s.assemble x (s.repFn u) = c.act u ((c.origin N).chart.inc x) :=
  (s.rep_exists (c.bounded_board u).choose_spec).choose_spec.1 x

variable [Linear ℚ C]

/-- Embedding of the algebra into Laurent operators. -/
def rep : c.A →ₐ[ℚ] c.FiberPoly N :=
  RingHom.toRatAlgHom {
    toFun := s.repFn
    map_zero' := s.assemble_ext fun _ => by rw [assemble_repFn,map_zero,map_zero]; rfl
    map_one' := s.assemble_ext fun x => by
      rw [assemble_repFn,map_one]
      exact ((s.assemble_z x 0).trans (by rw [s.leg_zero]; rfl)).symm
    map_add' := fun _ _ => s.assemble_ext fun _ => by
      rw [map_add, assemble_repFn, assemble_repFn, assemble_repFn,map_add]; rfl
    map_mul' := fun _ _ => s.assemble_ext fun _ => by
      rw [s.assemble_mul (s.assemble_repFn _), assemble_repFn, assemble_repFn,map_mul]
      rfl
  }

lemma assemble_rep (u x) :
    s.assemble x (s.rep u) = c.act u ((c.origin N).chart.inc x) :=
  s.assemble_repFn u x

lemma rep_zt (a) : s.rep (s.zt a) = Laurent.z a :=
  s.assemble_ext fun _ => by rw [assemble_rep,assemble_z]; rfl

lemma rep_inj : Function.Injective s.rep := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine c.inj (LinearMap.ext fun v => ?_)
  rw [map_zero]
  obtain ⟨t,x,rfl⟩ := s.decompose v
  rw [map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  have e := s.assemble_rep (u * s.zt a) (x a)
  rw [map_mul,hu,zero_mul,map_zero,map_mul] at e
  exact e.symm

/-- Precise Laurent bound in terms of box shift. -/
lemma rep_support {u B} (hu : c.board.Bounds u B)
    {a} (ha : a ∈ (s.rep u).coeff.support) : SpansIndex N B a := by
  obtain ⟨p,hp,h⟩ := s.rep_exists hu
  have he : s.rep u = p := s.assemble_ext fun x => (s.assemble_rep u x).trans (hp x).symm
  rw [he] at ha
  exact mem_spanIndices.mp (h ha)

end Stride
end Company


/-- Filtration pulled back from a Laurent representation:
location of a monomial is its exponent vector divided by N. -/
def supportFilter {A R : Type*} [CommRing A] [Ring R] [Algebra ℚ A] [Algebra ℚ R]
    (N : ℕ) (φ : A →ₐ[ℚ] Laurent d R) : Filtration d A where
  Has x B := ∀ a ∈ (φ x).coeff.support, pointBox (loc N a) ≤ B
  zero _ := by simp
  rat q := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul,map_one]
    intro a ha
    have : a = 0 := by
      by_contra h
      apply Finsupp.mem_support_iff.mp ha
      rw [coeff_smul,Finsupp.smul_apply,show (1 : Laurent d R) = single 0 1 from rfl]
      simp [Ne.symm h]
    simp [this]
  add hx hy a ha := by
    classical
    rw [map_add,coeff_add] at ha
    exact (Finset.mem_union.mp (Finsupp.support_add ha)).elim (hx a) (hy a)
  mul hx hy a ha := by
    classical
    rw [map_mul] at ha
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ ha)
    rw [loc_add, ← pointBox_add_pointBox]
    exact add_le_add (hx _ hi) (hy _ hj)
  mono h he a ha := le_trans (h a ha) he
  clip h h' a ha i := mem_clipInto (h a ha i) (h' a ha i)

namespace Master

variable (s : Master z I K m)

def stride (hN : 0 < N) : s.toCompany.Stride N where
  pos := hN
  zt := (s.step N).z
  zt_zero := (s.step N).z_zero
  zt_add := (s.step N).z_add
  bounds := (s.step N).has_z

variable [Linear ℚ C]

/-- Laurent support filtration on the master algebra. -/
def g (hN : 0 < N) := supportFilter N (s.stride hN).rep

variable (hN : 0 < N) {x : s.A}

lemma g_add_window {B} (h : s.board.Bounds x B) :
    (s.g hN).Has x (B + window N 1) :=
  fun _ ha => ((s.stride hN).rep_support h ha).loc_le hN

lemma g_window {k} (h : s.f.Has x (window N k)) :
    (s.g hN).Has x (window N k) :=
  fun _ ha => ((s.stride hN).rep_support h ha).loc_window hN

lemma g_tile {b} (h : s.board.Bounds x (tile N b)) :
    (s.g hN).Has x (tile N b) :=
  fun _ ha => ((s.stride hN).rep_support h ha).loc_tile hN

def strideStep (hN : 0 < N) : Step (s.g hN) N where
  z := (s.stride hN).zt
  z_zero := (s.stride hN).zt_zero
  z_add := (s.stride hN).zt_add
  has_z a b hb := by
    rw [Company.Stride.rep_zt] at hb
    have e : a = b := by
      by_contra h
      apply Finsupp.mem_support_iff.mp hb; simp [Laurent.z,h]
    exact le_of_eq (by rw [e])

lemma step_eval {G : Type} (D : Dictionary G s.A) :
    D.eval (s.strideStep hN) = D.eval (s.step N) := rfl

end Master
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
