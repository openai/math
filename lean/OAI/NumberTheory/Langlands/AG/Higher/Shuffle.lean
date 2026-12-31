module

public import OAI.NumberTheory.Langlands.AG.Higher.Forge
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Transfer along finite configurations

Generic proof (`Shuffle`) of homological surjectivity for coinvariants.
The map is surjective already on chains; a chain-level lift can be
averaged to give a cycle-level lift, taking account of push weights.

General covering case (`Covered` criterion) by further lift to configuration
cover with symmetric group. Build `rows` functor of tuples over a point.
Its distinct-coordinate locus is closed by diagonal-open hypothesis, so
also proper.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open scoped RatTopology
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k]

open CycleAPI

variable {X Y : Space k}

structure Shuffle (f : X ⟶ Y) (G : Type) [Group G] where
  proper : BProper f
  onto : OntoK f
  rot (σ : G) : X ⟶ X
  over (σ : G) : rot σ ≫ f = f
  mult (σ τ : G) : rot σ ≫ rot τ = rot (σ*τ)
  fiber {x y : X.BasePts} : f.app x = f.app y → ∃ σ, (rot σ).app x = y

namespace Shuffle

variable {f : X ⟶ Y} {G : Type} [Group G] (s : Shuffle f G)

def along (n) : Shuffle (along f n) G where
  proper := s.proper.base (along_pb _ _).flip
  onto := s.onto.along _
  rot σ := Higher.along (s.rot σ) n
  over σ := (along_comp _ _ _).trans (by rw [s.over])
  mult σ τ := (along_comp _ _ _).trans (by rw [s.mult])
  fiber := by
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    obtain ⟨p,rfl⟩ := Prod.mk.inj e
    obtain ⟨σ,h⟩ := s.fiber p
    exact ⟨σ,Prod.ext h rfl⟩

variable [Good X] [Good Y] [Fintype G]

include s

omit [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y] in
lemma small : SmallK f := by
  intro y; obtain ⟨x,rfl⟩ := s.onto y
  exact (Set.finite_range (fun σ => (s.rot σ).app x)).subset fun _ h => s.fiber h.symm

omit [Good X] [Good Y] [Fintype G] in
lemma p_rot (σ) : BProper (s.rot σ) :=
  .of_comp (by rw [s.over]; exact s.proper) s.proper.rep

lemma rotate {x y : X.Pt} (h : ptMap f x = ptMap f y) :
    ∃ σ, ptMap (s.rot σ) x = y := by
  have c := (isClosed_closure (s:={y})).cstr
  have u := isClosed_iUnion_of_finite (fun σ =>
    isClosed_closure (s:={y}) |>.preimage (continuous_ptMap (s.rot σ)))
  have v := of_tr_sub ((PlotAPI.image f c).pre_noeth (continuous_ptMap f)) u.cstr (by
    rw [tr_pre,tr_image _ c]
    rintro z ⟨w,q,e⟩
    obtain ⟨σ,rfl⟩ := s.fiber e.symm
    exact Set.mem_iUnion.mpr ⟨σ,q⟩)
  obtain ⟨σ,a⟩ := Set.mem_iUnion.mp (v (show ptMap f x ∈ ptMap f '' closure {y} from
    ⟨y,subset_closure rfl,h.symm⟩))
  refine ⟨σ,?_⟩
  by_contra ne
  have := PlotAPI.t0 X
  have := iDim_lt (PlotAPI.finite X) ((pt_le_iff.mpr a).lt_of_ne (Ne.symm ne))
  rw [← s.small.dim,← ptMap_comp,s.over,h,s.small.dim] at this
  exact lt_irrefl _ this

def total := ∑ σ : G, Cy.push (s.rot σ)

omit [Good Y] in
lemma invariant (z) (σ) : s.total (Cy.push (s.rot σ) z) = s.total z := by
  rw [total,LinearMap.sum_apply,LinearMap.sum_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => by
    rw [← Cy.push_comp (s.p_rot _) (s.p_rot _),s.mult]; rfl

lemma total_zero (z) (h : Cy.push f z = 0) : s.total z = 0 := by
  choose r hr using (fun y => s.onto.pt y)
  have nz (x) := (pushWeight_pos s.proper (s.small.dim x)).ne'
  let L := Finsupp.linearCombination ℚ fun y =>
    (pushWeight f (r y))⁻¹ • s.total (Cy.gen (r y))
  suffices key : ∀ u, s.total u = L (Cy.push f u) by rw [key,h,map_zero]
  intro u
  induction u using Cy.inductionOn with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | smul c a h => simp [h]
  | gen x =>
    rw [Cy.push_gen,map_smul]
    obtain ⟨σ,e⟩ := s.rotate (hr (ptMap f x)).symm
    have w := pushWeight_comp (s.p_rot σ) s.proper x
    rw [s.over,e] at w
    simp only [L,Cy.gen,Finsupp.linearCombination_single,one_smul]
    rw [w,mul_smul,smul_inv_smul₀ (nz _), ← e]
    exact (s.invariant (Cy.gen x) σ).symm.trans (by rw [Cy.push_gen,map_smul]; rfl)

lemma onto_higher (i t) : (script X i).Onto (script Y i) (send f) t := by
  intro y hy
  have nz : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨x,hx,e⟩ := onto_send s.proper s.small s.onto hy.1
  let w := ∑ σ, send (s.rot σ) _ x
  have p : send f _ w = (Fintype.card G : ℚ) • y := by
    simp [w,map_sum,send_send (s.p_rot _) s.proper (s.over _),e]
    exact (Nat.cast_smul_eq_nsmul ℚ _ _).symm
  refine ⟨_, ((script X i).z t).smul_mem (Fintype.card G : ℚ)⁻¹ (show w ∈ _ from
    Tape.mem_z.mpr ⟨Submodule.sum_mem _ (fun σ _ => send_chain (s.p_rot σ) hx),?_⟩),
    by rw [map_smul,p,inv_smul_smul₀ nz,sub_self]; exact Submodule.zero_mem _⟩
  have z := (s.along t).total_zero ((script X i).d x) (by
    change send f t _ = 0
    rw [← (send_map s.proper i).comm hx,e]
    exact (Tape.mem_z.mp hy).2)
  simp only [total,LinearMap.sum_apply] at z
  simp only [w,map_sum,(send_map (s.p_rot _) i).comm hx]
  exact z

end Shuffle

def rows (f : X ⟶ Y) (n : ℕ) : Space k where
  obj A := { p : Y A × (Fin n → X A) // ∀ i, f.app (p.2 i) = p.1 }
  map g p := ⟨⟨Y.map g p.val.1,fun i => X.map g (p.val.2 i)⟩,fun i =>
    (f.naturality g _).trans (congrArg _ (p.prop i))⟩
  map_id _ := Subtype.ext (Prod.ext (Y.map_id _) (funext fun _ => X.map_id _))
  map_comp _ _ _ := Subtype.ext (Prod.ext (Y.map_comp ..) (funext fun _ => X.map_comp ..))

namespace rows

variable (f : X ⟶ Y) {n : ℕ}

def π (n) : rows f n ⟶ Y := ⟨fun x => x.val.1,fun _ _ => rfl⟩
def read (i : Fin n) : rows f n ⟶ X := ⟨fun x => x.val.2 i,fun _ _ => rfl⟩
def act {m} (σ : Fin m → Fin n) : rows f n ⟶ rows f m :=
  ⟨fun x => ⟨(x.val.1,x.val.2 ∘ σ),fun _ => x.prop _⟩,fun _ _ => rfl⟩

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] in
lemma read_f (i : Fin n) : read f i ≫ f = π f n :=
  Space.hom_ext fun _ x => x.prop i

omit [Orientation k] [Desk k] in
lemma proper_rows (h : BProper f) (n : ℕ) : BProper (π f n) := by
  induction n with
  | zero =>
    have : IsIso (π f 0) := by
      rw [Space.isIso_iff_bijective]; intro A
      exact ⟨fun _ _ e => Subtype.ext (Prod.ext e (funext fun x => x.elim0)),
        fun y => ⟨⟨(y,Fin.elim0),fun x => x.elim0⟩,rfl⟩⟩
    exact BProper.iso _
  | succ n ih =>
    let g : rows f (n+1) ⟶ pb f (π f n) :=
      pb.lift (read f 0) (act f Fin.succ) (read_f f 0)
    have : IsIso g := by
      rw [Space.isIso_iff_bijective]; intro A
      constructor
      · intro p q e
        obtain ⟨e₀,e'⟩ := Prod.mk.inj (congrArg Subtype.val e)
        obtain ⟨b,t⟩ := Prod.mk.inj (congrArg Subtype.val e')
        refine Subtype.ext (Prod.ext b (funext fun i => ?_))
        cases i using Fin.cases
        · exact e₀
        · exact congrFun t _
      · rintro ⟨⟨x,⟨⟨y,v⟩,a⟩⟩,e⟩
        refine ⟨⟨(y,Fin.cases x v),?_⟩,rfl⟩
        exact Fin.cases e a
    exact (BProper.iso g).comp ((h.base (pb.isPullback _ _)).comp ih)

def Diff (n : ℕ) : Set (rows f n).BasePts :=
  {p | Function.Injective p.val.2}

variable [Good X] [Good Y]

lemma diff_closed (h : Covered f) (n : ℕ) : IsClosed (Diff f n) := by
  have r (i j : Fin n) : IsOpen {p : (rows f n).BasePts | p.val.2 i = p.val.2 j} := by
    let d : X ⟶ pb f f := pb.lift (𝟙 _) (𝟙 _) rfl
    let g : rows f n ⟶ pb f f := pb.lift (read f i) (read f j) (by rw [read_f,read_f])
    have o : IsOpen (Set.range (d.app : X.BasePts → (pb f f).BasePts)) := by
      rw [← tr_range]; exact h.diag.preimage (rat_cont _)
    convert o.preimage (rat_app g) using 1
    ext p
    change _ ↔ ∃ x, d.app x = g.app p
    exact ⟨fun e => ⟨_,Subtype.ext (Prod.ext rfl e)⟩,
      fun ⟨x,e⟩ => (congrArg (pb.fst f f).app e.symm).trans (congrArg (pb.snd f f).app e)⟩
  convert isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
    (fun (_ : i ≠ j) => (r i j).isClosed_compl))) using 1
  ext; simp [Diff,Function.Injective]
  exact forall_congr' fun _ => forall_congr' fun _ => not_imp_not.symm

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y] in
lemma bij_fiber (p : (rows f n).BasePts) (hp : p ∈ Diff f n)
    (hn : 0 < n) (y : Y.BasePts) (hy : p.val.1 = y)
    (h : (f.app ⁻¹' {y}).ncard = n) :
    ∃ e : Fin n ≃ (f.app ⁻¹' {y}), ∀ i, (e i).val = p.val.2 i := by
  rw [← Nat.card_coe_set_eq] at h
  have : Finite (f.app ⁻¹' {y}) := Nat.finite_of_card_ne_zero (by rw [h];exact hn.ne')
  let e : Fin n → (f.app ⁻¹' {y}) := fun i => ⟨_, (p.prop i).trans hy⟩
  have inj : Function.Injective e := fun _ _ h => hp (congrArg Subtype.val h)
  let c := Finite.equivFinOfCardEq h
  have onto : Function.Surjective e := fun x =>
    let ⟨i,hi⟩ := Finite.surjective_of_injective (c.injective.comp inj) (c x)
    ⟨i,c.injective hi⟩
  exact ⟨Equiv.ofBijective e ⟨inj,onto⟩,fun _ => rfl⟩

omit [ChowBM k] [Biv (Space k)] [Orientation k] [Desk k] [Good X] [Good Y] in
lemma onto_diff (hn : 0 < n) (y : Y.BasePts) (h : (f.app ⁻¹' {y}).ncard = n) :
    ∃ p ∈ Diff f n, p.val.1 = y := by
  rw [← Nat.card_coe_set_eq] at h
  have : Finite (f.app ⁻¹' {y}) := Nat.finite_of_card_ne_zero (by rw [h];exact hn.ne')
  let c := (Finite.equivFinOfCardEq h).symm
  exact ⟨⟨(y,fun i => (c i).val),fun i => (c i).prop⟩,
    Subtype.val_injective.comp c.injective,rfl⟩

lemma cover_onto (h : Covered f) (i t) :
    (script X i).Onto (script Y i) (send f) t := by
  obtain ⟨n,hn,count⟩ := h.count
  have hf := (ChowModelAPI.proper_good _).mpr h.uc
  have p := proper_rows f hf n
  have := p.rep.source
  have c := diff_closed f h n
  let j := co (Diff f n)
  have := loc_good c.isLocallyClosed
  have patch : Patch j (Diff f n) := Higher.patch c.cstr
  have pj := (ChowModelAPI.proper_good _).mpr (patch.uc c)
  choose r e using (fun σ : Equiv.Perm (Fin n) =>
    patch.lifts (j ≫ act f σ) (fun x =>
      show Function.Injective ((j.app x).val.2 ∘ σ) from Function.Injective.comp (patch.mem x) σ.injective))
  have per (σ) : r σ ≫ j = j ≫ act f σ := e σ
  have m (σ τ) : r σ ≫ r τ = r (σ*τ) := by
    have := patch.mono
    apply (cancel_mono j).mp
    rw [Category.assoc,per,← Category.assoc,per,per]
    rfl
  have g := pj.comp p
  have onto : OntoK (j ≫ π f n) := by
    intro y
    obtain ⟨u,hu,rfl⟩ := onto_diff f hn y (count y)
    rw [← patch.range c.isLocallyClosed] at hu
    obtain ⟨x,rfl⟩ := hu
    exact ⟨x,rfl⟩
  let q := read f (⟨0,hn⟩ : Fin n)
  have readq := read_f f (⟨0,hn⟩ : Fin n)
  have b : (j ≫ q) ≫ f = j ≫ π f n := by rw [Category.assoc,show q ≫ f = _ from readq]
  have proper : BProper (j ≫ q) := BProper.of_comp (by rw [b]; exact g) hf.rep
  refine Tape.Onto.right (send_map proper i)
    (Shuffle.onto_higher (G:=Equiv.Perm (Fin n)) ⟨g,onto,r,?_,m,?_⟩ i t)
    (fun x _ => send_send proper hf b x)
  · intro σ; rw [← Category.assoc,per]; rfl
  · intro x y hxy
    obtain ⟨ex,hx⟩ := bij_fiber f (j.app x) (patch.mem _) hn _ hxy (count _)
    obtain ⟨ey,hy⟩ := bij_fiber f (j.app y) (patch.mem _) hn _ rfl (count _)
    let σ := ey.trans ex.symm
    refine ⟨σ,patch.inj ?_⟩
    change (r σ ≫ j).app x = _
    rw [per]
    refine Subtype.ext (Prod.ext hxy (funext fun a => ?_))
    show (j.app x).val.2 (σ a) = _
    rw [← hx,← hy]; exact congrArg Subtype.val (ex.apply_symm_apply _)

end rows

theorem Bridge_proved : Bridge k where
  onto := rows.cover_onto _
