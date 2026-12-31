module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Session
import OAI.NumberTheory.Langlands.AF.ScalesBasic

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-!
## Constant gate stepped pointwise
-/

namespace Gate
open Filter
open scoped Ac Topology

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  {S : Store.{0}} {W : Stock A S} {w : W.F.Scales 1}
  {I : Type} {D : UFrame I} [Serre.Available.{0}]
variable {B : Ac.{0}} [Abel B] [Measured B] [Tensor B] [TensorMeasured B]
  {T : Store.{0}} {V : Stock B T} {v : V.F.Scales 1}
  [W.Sound] [V.Sound]
  (g : Gate W V) (s : Session D W w) (t : Session D V v)
  (X Y Z : (Stack D A).cat)



omit [TensorMeasured A] [TensorMeasured B] [Serre.Available.{0}] in
theorem passive_scales (w : W.F.Scales 1) (v : V.F.Scales 1) : g.j.Scales 1 :=
  AF.scales_one_iff_rk.mpr fun _ _ f => by
    rw [← v.rk_eq, ← passive, map_rank,w.rk_eq]

-- The `s t` arguments select the frame and supply the scale hypotheses.
@[instance_reducible]
def jump (_ : Session D W w) (_ : Session D V v) :
    TFun (Stack D A).cat (Stack D B).cat :=
  D.rankedFamilyT (fun _ => g.j) (fun _ => g.passive_scales w v)

def hop (f : s.stock.arr X Y) :
    t.stock.arr (g.jump s t X) (g.jump s t Y) :=
  t.roll _ _ (fun i => g.map ((s.roll_surj X Y f).choose i))

theorem hop_roll (f : ∀ i, W.arr (X.rep i) (Y.rep i)) :
    g.hop s t X Y (s.roll X Y f) = t.roll _ _ (fun i => g.map (f i)) := by
  unfold hop
  apply (t.roll_eq_iff _ _ _ _).mpr
  let e := s.roll_surj X Y (s.roll X Y f)
  apply ((s.roll_eq_iff X Y _ _).mp e.choose_spec).congr'
  exact Eventually.of_forall fun i => by
    change (len W.C).rk (e.choose i - f i) =
      (len V.C).rk (g.map (e.choose i) - g.map (f i))
    rw [sub_eq_add_neg,sub_eq_add_neg,←map_neg,←map_add,map_rank]

theorem hop_seq (f : s.stock.arr X Y) (e : s.stock.arr Y Z) :
    g.hop s t X Z (f ≫ₐ e) = g.hop s t X Y f ≫ₐ g.hop s t Y Z e := by
  obtain ⟨f,rfl⟩ := s.roll_surj X Y f
  obtain ⟨e,rfl⟩ := s.roll_surj Y Z e
  rw [← Session.roll_seq,hop_roll,hop_roll,hop_roll,← Session.roll_seq]
  exact t.congr _ _ (fun _ => g.map_seq _ _)

theorem hop_add (f e : s.stock.arr X Y) :
    g.hop s t X Y (f + e) = g.hop s t X Y f + g.hop s t X Y e := by
  obtain ⟨f,rfl⟩ := s.roll_surj X Y f
  obtain ⟨e,rfl⟩ := s.roll_surj X Y e
  rw [← Session.roll_add,hop_roll,hop_roll,hop_roll,← Session.roll_add]
  exact t.congr _ _ (fun _ => g.map_add _ _)

theorem jump_raw (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (g.jump s t).map ((Stack D A).map X Y f) =
      (Stack D B).map _ _ (fun i => g.j.map (f i)) :=
  D.rankedFamily_map _ _ X Y f

theorem hop_passive (f : Mor X Y) :
    g.hop s t X Y (s.stock.F.map f) = t.stock.F.map ((g.jump s t).map f) := by
  have h (X Y) (r : ∀ i, Mor (X.rep i) (Y.rep i)) :
      g.hop s t X Y (s.stock.F.map ((Stack D A).map X Y r)) =
        t.stock.F.map ((g.jump s t).map ((Stack D A).map X Y r)) := by
    rw [s.raw,jump_raw,hop_roll,t.raw]
    exact t.congr _ _ (fun _ => g.passive _)
  obtain ⟨Z,a,b,ha,hf⟩ := (Stack D A).roof f
  apply (t.stock.F.map_isIso ((g.jump s t).map_isIso ha)).cancel_left.mp
  rw [← AF.map_seq, ← AF.map_seq,hf,← h, ← hop_seq, ← AF.map_seq,hf,h]

theorem jump_mul :
    ((g.jump s t).mul X Y).hom =
      (Stack D B).map _ _ (fun i => (g.j.mul (X.rep i) (Y.rep i)).hom) :=
  D.rankedFamily_mul _ _ X Y

theorem jump_unit :
    (g.jump s t).unit.hom = (Stack D B).map _ _ (fun _ => g.j.unit.hom) :=
  D.rankedFamily_unit _ _

theorem hop_wr (f : s.stock.arr X Y) :
    t.stock.A.wr (g.hop s t X Y f) (g.jump s t Z) ≫ₐ t.stock.F.map ((g.jump s t).mul Y Z).hom =
      t.stock.F.map ((g.jump s t).mul X Z).hom ≫ₐ g.hop s t _ _ (s.stock.A.wr f Z) := by
  obtain ⟨f,rfl⟩ := s.roll_surj X Y f
  rw [hop_roll,t.wr,s.wr,hop_roll,jump_mul,jump_mul,t.raw,t.raw,←t.roll_seq,←t.roll_seq]
  exact t.congr _ _ (fun _ => g.wr _ _)

theorem jump_rank : s.stock.rank X = t.stock.rank (g.jump s t X) := by
  rw [s.rank_eq,t.rank_eq]
  exact ((D.rankedFamily_scales _ _).len_eq X).symm

@[instance_reducible]
def step : Gate s.stock t.stock :=
  build (g.jump s t) (fun f => g.hop s t _ _ f)
    (fun _ _ => g.hop_seq s t _ _ _ _ _) (fun _ _ => g.hop_add s t _ _ _ _)
    (fun _ => g.hop_passive s t _ _ _) (fun _ _ => g.hop_wr s t _ _ _ _) (g.jump_rank s t)

theorem step_roll (f : ∀ i, W.arr (X.rep i) (Y.rep i)) :
    (g.step s t).map (s.roll X Y f) = t.roll _ _ (fun i => g.map (f i)) :=
  g.hop_roll s t X Y f

theorem step_unit :
    (g.step s t).j.unit.hom = (Stack D B).map _ _ (fun _ => g.j.unit.hom) :=
  g.jump_unit s t

theorem step_send (x : I → Shelf W) :
    (g.step s t).send (entry s x) = entry t (fun i => g.send (x i)) := by
  apply (t.stock.F.map_isIso (g.step s t).j.unit.hom_isIso).cancel_right.mp
  rw [send_unit,step_unit,t.raw,s.entry_roll,step_roll,t.entry_roll,← t.roll_seq,← t.roll_seq]
  exact t.congr _ _ (fun _ => (g.send_unit _).symm)

theorem step_moves (m : I → S.Move) (n : I → T.Move) (h : ∀ i, g.Moves (m i) (n i)) :
    (g.step s t).Moves (D.cls m) (D.cls n) := by
  intro X Y f
  obtain ⟨f,rfl⟩ := s.roll_surj X Y f
  rw [step_roll,t.move,s.move,step_roll]
  exact t.congr _ _ (fun i => h i _)

variable {Λ : Type}

theorem step_natural (x : I → Λ → Shelf V) (h : ∀ i, g.Natural (x i)) :
    (g.step s t).Natural (fun l => entry t (fun i => x i l)) := by
  intro X Y l f
  obtain ⟨f,rfl⟩ := s.roll_surj X Y f
  rw [step_roll,t.action_entry,t.action_entry,← t.roll_seq,← t.roll_seq]
  exact t.congr _ _ (fun i => h i _ _)

theorem step_run (x : I → Λ → Shelf V)
    {J : Type} [Fintype J] (p : J → List Λ)
    (f : J → ∀ i, W.arr (X.rep i) (Y.rep i)) :
    (g.step s t).run (fun l => entry t (fun i => x i l)) p (fun j => s.roll X Y (f j)) =
      t.roll _ _ (fun i => g.run (x i) p (fun j => f j i)) := by
  simp only [run,step_roll, Session.line_entry, ← Session.roll_seq]
  exact (t.roll_sum _ _ _ _).symm

theorem step_paired (x y : I → Λ → Shelf V) (h : ∀ i, g.Paired (x i) (y i)) :
    (g.step s t).Paired (fun l => entry t (fun i => x i l)) (fun l => entry t (fun i => y i l)) := by
  refine ⟨g.step_natural s t x (fun i => (h i).left), g.step_natural s t y (fun i => (h i).right), ?_⟩
  intro J _ p X Y f
  choose c hc using fun j => s.roll_surj X Y (f j)
  rw [← funext hc,step_run,step_run]
  apply tendsto_nhds_unique (t.roll_rank _ _ _)
  exact (t.roll_rank _ _ _).congr' (Eventually.of_forall fun i => ((h i).test _ _).symm)

end Gate

namespace Gate
open Filter
open scoped Ac Topology

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
  {S : Store.{0}} {W : Stock A S} {w : W.F.Scales 1}
  {I : Type} {D : UFrame I} [Serre.Available.{0}]
variable {T : Store.{0}} {V : Stock A T} {v : V.F.Scales 1}
  [W.Sound] [V.Sound]
  (e : W.Fuse V) (s : Session D W w) (t : Session D V v)
  (X Y Z : (Stack D A).cat)

def spin (f : s.stock.arr X Y) : t.stock.arr X Y :=
  (ofFuse e).hop s t X Y f

theorem spin_roll (f : ∀ i, W.arr (X.rep i) (Y.rep i)) :
    spin e s t X Y (s.roll X Y f) = t.roll X Y (fun i => e.map (f i)) :=
  (ofFuse e).hop_roll s t X Y f

theorem spin_seq (f : s.stock.arr X Y) (g : s.stock.arr Y Z) :
    spin e s t X Z (f ≫ₐ g) = spin e s t X Y f ≫ₐ spin e s t Y Z g :=
  (ofFuse e).hop_seq s t X Y Z f g

theorem spin_pas (f : Mor X Y) :
    spin e s t X Y (s.stock.F.map f) = t.stock.F.map f := by
  have h (X Y) (r : ∀ i, Mor (X.rep i) (Y.rep i)) :
      spin e s t X Y (s.stock.F.map ((Stack D A).map X Y r)) =
        t.stock.F.map ((Stack D A).map X Y r) := by
    rw [s.raw,spin_roll,t.raw]
    exact t.congr _ _ (fun _ => e.passive _)
  obtain ⟨Z,a,b,ha,hf⟩ := (Stack D A).roof f
  apply (t.stock.F.map_isIso ha).cancel_left.mp
  rw [← AF.map_seq,hf,← h,← spin_seq,← AF.map_seq,hf,h]

def fuseStep (e : W.Fuse V) (s : Session D W w) (t : Session D V v) :
    s.stock.Fuse t.stock where
  map f := spin e s t _ _ f
  map_seq f g := spin_seq e s t _ _ _ f g
  map_add f g := (ofFuse e).hop_add s t _ _ f g
  passive f := spin_pas e s t _ _ f
  map_wr {X Y} f Z := by
    obtain ⟨f,rfl⟩ := s.roll_surj X Y f
    rw [s.wr,spin_roll,spin_roll,t.wr]
    exact t.congr _ _ (fun _ => e.map_wr _ _)
  rank X := by rw [s.rank_eq,t.rank_eq]

theorem fuseStep_roll (f : ∀ i, W.arr (X.rep i) (Y.rep i)) :
    (fuseStep e s t).map (s.roll X Y f) = t.roll X Y (fun i => e.map (f i)) :=
  spin_roll e s t X Y f

end Gate
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
