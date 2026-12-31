module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowBasic
public import OAI.NumberTheory.Langlands.BlochKato.Square.Inside
public import OAI.NumberTheory.Langlands.BlochKato.Square.Bouquet
public import OAI.NumberTheory.Langlands.CutMetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Internal leaf at a width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
set_option linter.unusedSectionVars false
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}

/-- Internal evaluation pattern. Section orientation. -/
structure Leaf (A : Slots G ι S) (w : Width) where
  eval {P : Post G ι} : Inside P → P.w = w → Cut S
  has {P : Post G ι} i e : (P.box A).Has (@eval P i e)
  pkt_eq {P : Post G ι} i e (g : Sym) :
    pkt.mapSym g • @eval P i e = eval (i.smul g) (by simp [e])
  twin {P Q : Post G ι} i e j d {a} :
    Twin A P Q a → Inside a → a.image (@eval P i e) = @eval Q j d

class Bench (A : Slots G ι S) : Prop where
  seams : A.Seams
  twins {P Q : Post G ι} : P.w = Q.w → ∃ a, Twin A P Q a

theorem bs [Bench A] : A.Seams := Bench.seams

namespace Leaf

@[ext] theorem ext {x y : Leaf A w}
    (h : ∀ {P : Post G ι} (i : Inside P) e, x.eval i e = y.eval i e) : x = y := by
  cases x; cases y; congr; exact funext fun _ => funext fun _ => funext fun _ => h _ _

instance : PartialOrder (Leaf A w) where
  le x y := ∀ (P : Post G ι) (i : Inside P) e, y.eval i e ≤ x.eval i e
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h k _ _ _ := (k ..).trans (h ..)
  le_antisymm _ _ h k := ext fun _ _ => (k ..).antisymm (h ..)

theorem le_def (x y : Leaf A w) :
    x ≤ y ↔ ∀ (P : Post G ι) (i : Inside P) e, y.eval i e ≤ x.eval i e := Iff.rfl

theorem eval_anti (i : Inside P) (e) :
    Antitone (fun x : Leaf A w => x.eval i e) := fun _ _ h => (le_def _ _).mp h _ i e

instance : Lattice (Leaf A w) where
  sup x y := {
    eval i e := x.eval i e ⊓ y.eval i e
    has i e := (x.has i e).inf (y.has i e)
    pkt_eq i e g := by rw [Cut.smul_inf, pkt_eq, pkt_eq]
    twin i e j d _ u t := by rw [u.iso.image_inf (x.has i e), x.twin i e j d u t, y.twin i e j d u t]
  }
  inf x y := {
    eval i e := x.eval i e ⊔ y.eval i e
    has i e := (x.has i e).sup (y.has i e)
    pkt_eq i e g := by rw [Cut.smul_sup, pkt_eq, pkt_eq]
    twin i e j d _ u t := by rw [u.iso.image_sup (x.has i e), x.twin i e j d u t, y.twin i e j d u t]
  }
  le_sup_left _ _ _ _ _ := inf_le_left
  le_sup_right _ _ _ _ _ := inf_le_right
  sup_le _ _ _ h k _ i e := le_inf (h _ i e) (k _ i e)
  inf_le_left _ _ _ _ _ := le_sup_left
  inf_le_right _ _ _ _ _ := le_sup_right
  le_inf _ _ _ h k _ i e := sup_le (h _ i e) (k _ i e)

variable [Bench A]

instance : BoundedOrder (Leaf A w) where
  top := {
    eval {P} _ _ := (P.box A).lo
    has _ _ := Ivl.has_lo _
    pkt_eq _ _ _ := by rw [← Post.smul_box _ bs]; rfl
    twin _ _ _ _ _ u _ := u.iso.image_lo
  }
  bot := {
    eval {P} _ _ := (P.box A).hi
    has _ _ := Ivl.has_hi _
    pkt_eq _ _ _ := by rw [← Post.smul_box _ bs]; rfl
    twin _ _ _ _ _ u _ := u.iso.image_hi
  }
  le_top x _ i e := (x.has i e).1
  bot_le x _ i e := (x.has i e).2

@[simp] theorem eval_top (i : Inside P) (e) : (⊤ : Leaf A w).eval i e = (P.box A).lo := rfl
@[simp] theorem eval_bot (i : Inside P) (e) : (⊥ : Leaf A w).eval i e = (P.box A).hi := rfl

@[simp] theorem eval_sup (x y : Leaf A w) (i : Inside P) (e) :
    (x ⊔ y).eval i e = x.eval i e ⊓ y.eval i e := rfl
@[simp] theorem eval_inf (x y : Leaf A w) (i : Inside P) (e) :
    (x ⊓ y).eval i e = x.eval i e ⊔ y.eval i e := rfl

end Leaf

theorem Post.exists_inside (w : Width) : ∃ P : Post G ι, Inside P ∧ P.w = w := by
  obtain ⟨P,e⟩ := Post.exists_w (G:=G) (ι:=ι) w
  obtain ⟨g,i,_⟩ := Inside.place P.supported P.supported
  exact ⟨_,i, by simp [e]⟩

variable [Bench A]

theorem inside_twin (e : P.w = Q.w) (i : Inside P) (j : Inside Q) :
    ∃ a, Twin A P Q a ∧ Inside a := by
  obtain ⟨a,u⟩ := Bench.twins (A:=A) e
  obtain ⟨g,f,k⟩ := (i.prod j).move a.supported
  obtain ⟨f,f'⟩ := Prod.mk.inj f
  exact ⟨_, f ▸ f' ▸ u.smul bs g, k⟩

namespace Leaf

open Langlands

theorem eval_gap_eq (x y : Leaf A w)
    (i : Inside P) (e) (j : Inside Q) (d) :
    (x.eval i e).gap (y.eval i e) = (x.eval j d).gap (y.eval j d) := by
  obtain ⟨_,u,k⟩ := inside_twin (A:=A) (e.trans d.symm) i j
  rw [← x.twin i e j d u k, ← y.twin i e j d u k, u.iso.gap_image (x.has ..) (y.has ..)]


@[simp] theorem eval_le (x y : Leaf A w) (i : Inside P) (e) :
    x.eval i e ≤ y.eval i e ↔ y ≤ x := by
  refine ⟨fun h _ j d => ?_, fun h => eval_anti i e h⟩
  rw [← Cut.gap_eq_zero, ← eval_gap_eq x y i e, Cut.gap_eq_zero]; exact h

@[simp] theorem eval_inj (x y : Leaf A w) (i : Inside P) (e) :
    x.eval i e = y.eval i e ↔ x = y := by
  simp [le_antisymm_iff, and_comm]

theorem r_exists (x : Leaf A w) :
    ∃ r : ℝ, ∀ {P : Post G ι} (i : Inside P) e,
      r = (P.box A).hi.rk - (x.eval i e).rk := by
  obtain ⟨_,j,d⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  exact ⟨((⊥ : Leaf A w).eval j d).gap (x.eval j d), fun i e => by
    rw [eval_gap_eq ⊥ x j d i e, eval_bot, Cut.gap_of_ge (x.has ..).2]⟩

def r (x : Leaf A w) := (r_exists x).choose

theorem r_eq (x : Leaf A w) (i : Inside P) (e) :
    x.r = (P.box A).hi.rk - (x.eval i e).rk := (r_exists x).choose_spec i e

instance : Ranked (Leaf A w) where
  rk := r
  rk_strictMono := by
    obtain ⟨_,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) w
    intro x y h
    rw [r_eq x i e, r_eq y i e, sub_lt_sub_iff_left]
    exact rk_strictMono (show y.eval i e < x.eval i e from by simpa [lt_iff_le_not_ge] using h)
  rk_sup_add_rk_inf := by
    obtain ⟨_,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) w
    intro x y
    simp only [r_eq _ i e, eval_sup, eval_inf, Cut.rk_sup]
    abel

theorem rk_eq (x : Leaf A w) (i : Inside P) (e) :
    rk x = (P.box A).hi.rk - (x.eval i e).rk := (r_exists x).choose_spec i e

@[simp] theorem gap_eval (x y : Leaf A w) (i : Inside P) (e) :
    (x.eval i e).gap (y.eval i e) = gap y x := by
  simp only [gap, rk_eq _ i e, inf_comm, eval_inf, Cut.gap, Cut.rk_sup]
  abel

instance : MetricSpace (Leaf A w) := Ranked.metricSpace _
instance : RankMetric (Leaf A w) := ⟨fun _ _ => rfl⟩

theorem isometry_eval (i : Inside P) (e) :
    Isometry (fun x : Leaf A w => x.eval i e) := by
  apply Isometry.of_dist_eq; intro x y
  rw [Cut.dist_eq_gap, dist_eq_rdist, gap_eval, gap_eval]
  exact add_comm ..

open _root_.Filter Topology

instance : CompleteSpace (Leaf A w) where
  complete {f} hf := by
    have := hf.1
    have ex (P : Post G ι) (i : Inside P) (e : P.w = w) :
        ∃ X, (P.box A).Has X ∧ Tendsto (fun x => x.eval i e) f (𝓝 X) :=
      isComplete_Icc_rk _ _ _ (hf.map (isometry_eval i e).uniformContinuous)
        (le_principal_iff.mpr (mem_map.mpr (mem_of_superset univ_mem fun x _ => x.has i e)))
    choose E h k using ex
    let x : Leaf A w := {
      eval i e := E _ i e
      has := h _
      pkt_eq i e g := by
        apply tendsto_nhds_unique _ (k ..)
        exact (((Cut.isometry_smul _).continuous.tendsto _).comp
          (k _ i e)).congr' (Eventually.of_forall fun _ => pkt_eq ..)
      twin i e j d _ u t := by
        apply tendsto_nhds_unique _ (k ..)
        exact (tendsto_const_nhds.cut_image (k _ i e)).congr'
          (Eventually.of_forall fun x => x.twin i e j d u t)
    }
    obtain ⟨_,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) w
    exact ⟨x,tendsto_id'.mp ((isometry_eval i e).isEmbedding.tendsto_nhds_iff.mpr (k _ i e))⟩

instance : RankCC (Leaf A w) := RankMetric.rankCC_of_completeSpace _
instance : CompleteLattice (Leaf A w) := Ranked.completeLattice _
instance : CutOK (Leaf A w) where
  rk_bot := by
    obtain ⟨_,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) w
    rw [rk_eq _ i e, eval_bot, sub_self]

end Leaf

abbrev Fronds (A : Slots G ι S) := ∀ w, Leaf A w

abbrev bouquet (A : Slots G ι S) [Bench A] : Bouquet where
  Leaf := Leaf A
  whole w := by
    obtain ⟨P,i,e⟩ := Post.exists_inside (G:=G) (ι:=ι) w
    rw [Leaf.rk_eq _ i e, Leaf.eval_top]
    exact (P.rk_box bs).trans (congrArg vol e)

def ev (x : Fronds A) (i : Inside P) : Cut S := (x _).eval i rfl

theorem ev_eq (x : Fronds A) (i : Inside P) (e : P.w = w) : ev x i = (x w).eval i e := by
  cases e; rfl

theorem ev_has (x : Fronds A) (i : Inside P) : (P.box A).Has (ev x i) := Leaf.has ..

@[simp] theorem ev_le (x y : Fronds A) (i : Inside P) :
    ev x i ≤ ev y i ↔ y P.w ≤ x P.w := Leaf.eval_le ..

@[simp] theorem ev_inj (x y : Fronds A) (i : Inside P) :
    ev x i = ev y i ↔ x P.w = y P.w := Leaf.eval_inj ..

theorem ev_pkt (x : Fronds A) (i : Inside P) (g) :
    pkt.mapSym g • ev x i = ev x (i.smul g) := by
  rw [ev_eq _ (i.smul g) (Post.w_smul ..)]
  exact Leaf.pkt_eq ..

theorem ev_twin (x : Fronds A) (i : Inside P) (j : Inside Q) (e : P.w = Q.w)
    (u : Twin A P Q a) (k : Inside a) : a.image (ev x i) = ev x j := by
  rw [ev_eq _ _ e]
  exact Leaf.twin _ i e j rfl u k

@[simp] theorem gap_ev (x y : Fronds A) (i : Inside P) :
    (ev x i).gap (ev y i) = gap (y P.w) (x P.w) := Leaf.gap_eval ..

theorem fronds_ext {x y : Fronds A}
    (h : ∀ {P : Post G ι} (i : Inside P), ev x i = ev y i) : x = y := by
  funext w; obtain ⟨_,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) w
  exact (ev_inj ..).mp (h i)

@[simp] theorem ev_top (i : Inside P) : ev (⊤ : Fronds A) i = (P.box A).lo := rfl
@[simp] theorem ev_bot (i : Inside P) : ev (⊥ : Fronds A) i = (P.box A).hi := rfl

@[simp] theorem ev_sup (x y : Fronds A) (i : Inside P) :
    ev (x ⊔ y) i = ev x i ⊓ ev y i := rfl
@[simp] theorem ev_inf (x y : Fronds A) (i : Inside P) :
    ev (x ⊓ y) i = ev x i ⊔ ev y i := rfl

end OAI.NumberTheory.Langlands.BlochKato.Square
