module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spool
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ultra
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Board
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Lower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Convergence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Triple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

namespace PairSheet

open _root_.CategoryTheory CategoryTheory SharedCat Filter Topology Rx
attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

/-- Candidate inner spaces. -/
abbrev Liner (W : PairSheet C) := ∀ D, Rx → Subobject (W.obj D)

/-- Inner spaces test correctly, are antitone, pull exactly under decreases
of the box (for pure seams), and satisfy both lower bounds. -/
structure Holds (W : PairSheet C) (J : W.Liner) (D : Pole × Pole) : Prop where
  kernel {F P} (r : Steps F P) : J D P ≤ W.kernel D P
  anti {P Q} (nn : 0 ≤ P) (le : P ≤ Q) : J D Q ≤ J D P
  seam {E} (e : E ≤ D) p : (J D (ofSeam p)).pull (W.incl e) = J E (ofSeam p)
  single {F p} (r : Steps F (ofSeam p)) (hw : (ofSeam p).Wide D) :
    (ofSeam p).B D ≤ size (J D (ofSeam p))
  triple {F P Q p V}
    (r : Steps F P) (s : Steps F Q) (apart : P ⊓ Q = 0) (g : Guards P Q V)
    (l : Steps F (ofSeam p)) (sep : Q.seam ⊓ p = 0)
    (hw : (P + Q + ofY V + ofSeam p).Wide D) :
    P.tripleB Q V (ofSeam p) D ≤ tripleSize
      (W.lower D (0,V)) (J D (P + ofSeam p)) (J D Q)

theorem Converges.holds
    {I : Type*} {A : I → Type*} [∀ i, Category* (A i)] [∀ i, Abelian (A i)]
    [∀ i, Length (A i)] [∀ i, Length.Complete (A i)]
    {l : Filter I} [l.NeBot] {W : ∀ i, PairSheet (A i)} {V : PairSheet C}
    (c : Converges l W V) {J : ∀ i, (W i).Liner} {D}
    (h : ∀ᶠ i in l, (W i).Holds (J i) D) :
    V.Holds (fun E P => c.cut E fun i => J i E P) D where
  kernel r := le_trans (c.mono (h.mono fun _ hi => hi.kernel r)) (c.kernels ..)
  anti nn le := c.mono (h.mono fun _ hi => hi.anti nn le)
  seam e p := (c.pull e _).symm.trans (c.congr (h.mono fun _ hi => hi.seam e p))
  single r hw := ge_of_tendsto (c.sizes D _) (h.mono fun _ hi =>
    (hi.single r hw).trans (one_mul _).ge)
  triple r s apart g a sep hw := by
    rw [← c.lowers]
    exact ge_of_tendsto (c.triples D _ _ _) (h.mono fun _ hi =>
      (hi.triple r s apart g a sep hw).trans (one_mul _).ge)

variable {F : Level} {P Q : Rx} {f g : ℕ → Rx}

private structure Ramp (F : Level) (P : Rx) (f : ℕ → Rx) : Prop extends P.Riser F f where
  step : ∀ n, (f n).Steps F
  mono : Monotone f
  point z : Tendsto (fun n => (f n).seam z) atTop (𝓝 (P.seam z))

private lemma Ramp.add (h : Ramp F P f) (k : Ramp F Q g) :
    Ramp F (P + Q) (fun n => f n + g n) :=
  ⟨h.toRiser.add k.toRiser, fun n => (h.step n).add (k.step n),
    fun _ _ l => add_le_add (h.mono l) (k.mono l), fun z => (h.point z).add (k.point z)⟩

private def grid := Fence.dyadic (show (0:ℝ) < 1 by norm_num)

private lemma ramp (r : P.Reg F) : Ramp F P (fun n => P.lower (grid n)) :=
  ⟨r.riser _,fun _ => r.lower _,fun _ _ l => ⟨Fence.mono_lower _ r.reg.lsc l,le_rfl⟩,
    Fence.tendsto_lower _ r.reg.lsc⟩

private lemma Ramp.qual (h : Ramp F P f) {x y} (q : P.seam.Qual x y) :
    ∃ n, (f n).seam.Qual x y := by
  obtain ⟨ε,he,m⟩ := q
  let a (z : TimeAxis × TimeAxis) :=
    (z.1.R * x.depth + z.2.R * y.depth + ε/2) / z.1.R
  have ca : Continuous a :=
    let b := (TimeType.continuous_R (G := GQ))
    (((b.comp continuous_fst).mul continuous_const).add
      ((b.comp continuous_snd).mul continuous_const) |>.add continuous_const).div
        (b.comp continuous_fst) (fun z => z.1.R_pos.ne')
  let U (n : ℕ) := {z | 0 < (f n).seam (z.1 / z.2) - a z}
  have op n : IsOpen (U n) :=
    (((h.step n).reg.lsc.lsc.comp (continuous_fst.div' continuous_snd)).add
      ca.neg.lowerSemicontinuous).isOpen_preimage 0
  have inc : Monotone U := fun _ _ l z hz => sub_pos.mpr
    ((sub_pos.mp hz).trans_le ((h.mono l).1 _))
  have cv : closure x.cell.set ×ˢ closure y.cell.set ⊆ ⋃ n, U n := by
    intro z hz
    have w : a z < P.seam (z.1 / z.2) := by
      apply (div_lt_iff₀' z.1.R_pos).mpr
      exact lt_of_lt_of_le (add_lt_add_right (half_lt_self he) _) (m _ hz.1 _ hz.2)
    obtain ⟨n,hn⟩ := ((h.point _).eventually (lt_mem_nhds w)).exists
    exact Set.mem_iUnion.mpr ⟨n,sub_pos.mpr hn⟩
  obtain ⟨n,hn⟩ := (x.cell.isCompact_closure_set.prod
    y.cell.isCompact_closure_set).elim_directed_cover U op cv inc.directed_le
  exact ⟨n,ε/2,half_pos he,fun u hu v hv => (div_le_iff₀' u.R_pos).mp
    (sub_pos.mp (hn (show (u,v) ∈ _ from ⟨hu,hv⟩))).le⟩

private lemma reg (h : P.Good) (y : P.y = 0) : ∀ᶠ F in atTop, P.Reg F :=
  P.eventually_atLevel.mono fun _ l =>
    ⟨h.nonneg,h.pinned.x,y,⟨⟨⟨h.nonneg.1,h.compact⟩,
      h.smooth.continuous.lowerSemicontinuous⟩,h.smooth.bv,l.seam⟩,l⟩

private lemma bare {p : Profile} (hn : 0 ≤ p) (s : p.Smooth) (k : p.Compact) :
    ∀ᶠ F in atTop, (ofSeam p).Reg F :=
  reg ⟨⟨hn,le_rfl⟩,⟨.zero,.zero⟩,s,k⟩ rfl

variable {W : PairSheet C} {J : W.Liner} {D : Pole × Pole}

private lemma Ramp.inside (a : Ramp F P f) (h : W.Holds J D) :
    ⨅ n, J D (f n) ≤ W.kernel D P := by
  rw [kernel_eq, le_inf_iff,le_vanish]
  constructor
  · intro x y q
    obtain ⟨n,qn⟩ := a.qual q
    exact iInf_le_of_le n ((h.kernel (a.step n)).trans
      (inf_le_left.trans (vanish_le_test _ _ qn)))
  · rw [← a.pins 0]
    exact iInf_le_of_le 0 ((h.kernel (a.step 0)).trans inf_le_right)

private lemma Ramp.frost (a : Ramp F P f) (h : W.Holds J D) :
    Tendsto (fun n => J D (f n)) atTop (𝓝 (⨅ n, J D (f n))) :=
  tendsto_atTop_iInf (fun _ _ l => h.anti (a.step _).nonneg (a.mono l))

theorem holds_lower (h : ∀ B, W.Holds J B)
    {p : Profile} (hn : 0 ≤ p) (s : p.Smooth) (k : p.Compact) :
    ∃ L, W.Pocket 1 p L := by
  obtain ⟨F,r⟩ := (bare hn s k).exists
  let f n := ofSeam ((grid n).lower p)
  have a : Ramp F (ofSeam p) f := ramp r
  refine ⟨fun D => ⨅ n, J D (f n),fun D =>
    (a.inside (h D)).trans inf_le_left,fun {D E} e => ?_,fun {D} hw => ?_⟩
  · simp_rw [Subobject.pull_iInf,f,(h D).seam e]
  · rw [one_mul]
    exact le_of_tendsto_of_tendsto (a.predLen _ _)
      (continuous_size.tendsto _ |>.comp (a.frost (h D)))
      (.of_forall fun n => (h D).single (a.step n) (hw.of_le (a.le n)))

private lemma meet {L : Type*} [Lattice L] [Zero L] {x y u v : L}
    (h : u ⊓ v = 0) (a : 0 ≤ x) (b : x ≤ u) (c : 0 ≤ y) (d : y ≤ v) : x ⊓ y = 0 :=
  le_antisymm ((inf_le_inf b d).trans h.le) (le_inf a c)

omit [Length.Complete C] in
private lemma length {u v : ℕ → Subobject (W.obj D)} {B C}
    (x : Tendsto u atTop (𝓝 B)) (y : Tendsto v atTop (𝓝 C)) (A) :
    Tendsto (fun n => tripleSize A (u n) (v n)) atTop (𝓝 (tripleSize A B C)) :=
  ((tendsto_const_nhds.add ((continuous_size.tendsto _).comp x)).add
    ((continuous_size.tendsto _).comp y)).sub
      ((continuous_size.tendsto _).comp ((tendsto_const_nhds.sup_nhds x).sup_nhds y))

theorem Holds.lowerTriple (h : W.Holds J D) : W.LowerTriple 1 D := by
  intro P Q V p sp hn s k _ sep hw
  rw [one_mul]
  obtain ⟨F,r,r',r''⟩ := ((reg sp.left sp.y_left).and
    ((reg sp.right sp.y_right).and (bare hn s k))).exists
  have a := ramp r
  have b := ramp r'
  have c : Ramp _ _ (fun n => ofSeam ((grid n).lower p)) := ramp r''
  refine le_trans ?_ (tripleSize_mono le_rfl ((a.add c).inside h) (b.inside h))
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.add ((a.add b).predLen _ _)).sub
      (a.predLen _ _)).add ((a.add c).predLen _ _))
    (length ((a.add c).frost h) (b.frost h) _) (.of_forall fun n => ?_)
  exact h.triple (a.step n) (b.step n)
    (meet sp.disj (a.step n).nonneg (a.le n) (b.step n).nonneg (b.le n))
    (sp.guards.weaken (a.le n) (b.le n)) (c.step n)
    (meet sep (b.step n).nonneg.1 (b.le n).1 (c.step n).nonneg.1 (c.le n).1)
    (hw.of_le (add_le_add (add_le_add ((a.add b).le n) le_rfl) (c.le n)))

end PairSheet

end BSD.P2

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter Topology

namespace BSD.P2

open SharedCat H Rx
attribute [local instance 2000] Preorder.smallCategory

variable {A : Arith.{0}}
namespace Tape
variable (T : Tape A)

/-- Exhibit a pair sheet on the board, accurately below the cap. -/
structure Dock (W : PairSheet A.G) (H : Pole × Pole) where
  map D : W.obj D ⟶ A.η.obj (T.obj H.2.width ⊗ T.obj H.1.width)
  mono D : Mono (map D)
  comm {D E} (e : E ≤ D) : W.incl e ≫ map D = map E
  image {D} (h : D ≤ H) : imageSubobject (map D) = T.board H D

attribute [local instance] Dock.mono

namespace Dock
variable {W : PairSheet A.G} {T} {H : Pole × Pole} (d : T.Dock W H)
variable {D E : Pole × Pole} {P : Rx} {F : Level}

lemma lower (h : D ≤ H) {M} (m : 0 ≤ M) :
    (W.lower D M).push (d.map D) = T.board H (D-M) := by
  rw [PairSheet.lower_eq_cut _ _ _ m,Sheet.cut_eq_image,
    ← Subobject.image_comp,d.comm,d.image ((sub_le_self _ m).trans h)]

lemma test (h : D ≤ H) (x y) :
    (W.test D x y).push (d.map D) = (T.board H).test D x y := by
  rw [PairSheet.test,PairSheet.testOn,Subobject.push_sup,
    d.lower h (M := (x.pole,0)) ⟨x.nonneg,le_rfl⟩,d.lower h (M := (0,y.pole)) ⟨le_rfl,y.nonneg⟩]
  rfl

lemma triples (D) (x y z : Subobject (W.obj D)) :
    tripleSize (x.push (d.map D)) (y.push (d.map D)) (z.push (d.map D)) =
      tripleSize x y z := by
  simp only [tripleSize, ← Subobject.push_sup, size_push_of_mono]

def liner : W.Liner := fun D P => (T.boxInner H D P).pull (d.map D)

variable [Shifts A] [P2.H.Good A] [T.Good]

lemma inner (h : D ≤ H) (r : P.Steps F) :
    (d.liner D P).push (d.map D) = T.boxInner H D P := by
  rw [liner,Subobject.push_pull,d.image h,inf_eq_right.mpr (T.boxInner_le h r.mixed)]

theorem holds [T.Detection] (h : D ≤ H) : W.Holds d.liner D where
  kernel {_ P} r := by
    have k := T.boxInner_kernel h r.mixed
    rw [PairSheet.kernel_eq,le_inf_iff,PairSheet.le_vanish]
    constructor
    · intro x y q
      rw [← Subobject.push_le_push_iff (d.map D),d.inner h r,d.test h]
      exact k.trans (inf_le_left.trans (RectModel.vanish_le_test _ _ _ q))
    · rw [← Subobject.push_le_push_iff (d.map D),d.inner h r,d.lower h (M := P.pins) r.nonneg.2]
      exact k.trans inf_le_right
  anti nn le := Subobject.pull_mono _ (T.boxInner_anti h nn le)
  seam {E} e p := by
    rw [liner,← Subobject.pull_comp,d.comm,liner]
    apply Subobject.push_injective (d.map E)
    rw [Subobject.push_pull,Subobject.push_pull,d.image (e.trans h),
      inf_comm,T.boxInner_seam e h p,inf_comm (T.board H E),
      T.boxInner_seam le_rfl (e.trans h) p]
  single r hw := by
    rw [← size_push_of_mono (d.map D),d.inner h r]
    exact T.boxInner_lower h r hw
  triple {_ _ _ _ V} r s apart g l sep hw := by
    rw [← d.triples,d.lower h (M := (0,V)) ⟨le_rfl,g.nonneg⟩,
      d.inner h (r.add l),d.inner h s]
    exact T.boxInner_triple h r s apart g l sep hw

end Dock
end Tape

namespace Screen

open Functor.LaxMonoidal

variable {ι : Type} {u : Factorial} {P : ι → Pencil} {a : ι → ℚ}

private theorem mono_ports (s : Screen u P a) (D p q) : Mono (s.port D p ⊗ₘ s.port D q) :=
  inferInstance

private lemma port_natural (s : Screen u P a) (D) {p q} (h : p ≤ q) :
    (s.spool D).incl h ≫ s.port D q = s.port D p :=
  s.inclusion_arrow D h

variable {T : Tape A} {J : T.Jets P}
    (j : J.Valid u a) (D : Pole)

def capFlip : T.Dock ((tape j).spool D).square.swap (D,D) where
  map E := ((tape j).port D E.2 ⊗ₘ (tape j).port D E.1) ≫
    μ A.η (T.obj D.width) (T.obj D.width)
  mono E := by
    have := mono_ports (tape j) D E.2 E.1
    exact @mono_comp _ _ _ _ _ _ this _ _
  comm e := by
    change (((tape j).spool D).incl e.2 ⊗ₘ ((tape j).spool D).incl e.1) ≫ _ = _
    erw [tensorHom_comp_tensorHom_assoc,port_natural,port_natural]
  image {E} h := by
    rw [Subobject.image_comp]
    change (Subobject.tensor ((tape j).room D E.2) ((tape j).room D E.1)).push _ = _ ⊗ₖ _
    rw [tensorCut_eq_push,room,room,posPart_eq_self.mpr (sub_nonneg.mpr h.1),
      posPart_eq_self.mpr (sub_nonneg.mpr h.2)]
    rfl

private def twist (E : Pole × Pole) :
    ((tape j).spool D).square.obj E ≅ ((tape j).spool D).square.swap.obj E :=
  β_ (((tape j).spool D).obj E.1) (((tape j).spool D).obj E.2)

private theorem nat {E F} (e : E ≤ F) :
    ((tape j).spool D).square.incl e ≫ (twist j D F).hom =
    (twist j D E).hom ≫ ((tape j).spool D).square.swap.incl e :=
  BraidedCategory.braiding_naturality (((tape j).spool D).incl e.1)
    (((tape j).spool D).incl e.2)

def capped : T.Dock ((tape j).spool D).square (D,D) where
  map E := (twist j D E).hom ≫ (capFlip j D).map E
  mono E := by
    have := (capFlip j D).mono E
    infer_instance
  comm e := by
    rw [← Category.assoc,nat,Category.assoc,(capFlip j D).comm]
  image h := by
    rw [imageSubobject_iso_comp,(capFlip j D).image h]

variable [Shifts A] [H.Good A] [T.Good] [T.Detection]

private lemma holds_limit {L : Index → PairSheet A.G}
    {V : PairSheet (tape j).last.UL}
    (c : PairSheet.Converges net L V)
    (dock : ∀ i, T.Dock (L i) (i.2,i.2)) : ∃ J, ∀ D, V.Holds J D := by
  refine ⟨_,fun D => c.holds (J := fun i => (dock i).liner) ?_⟩
  filter_upwards [eventually_cap D.1,eventually_cap D.2] with i h k
  exact (dock i).holds ⟨h,k⟩

public theorem sharp_final : (tape j).wire.square.IsSharp 1 := by
  let c : PairSheet.Converges net (fun i : Index => ((tape j).spool i.2).square)
      (tape j).wire.square :=
    Wire.convergesSquare _ (tape j).bounded
  obtain ⟨_,h⟩ := holds_limit j c (fun i => capped j i.2)
  obtain ⟨_,k⟩ := holds_limit j c.swap (fun i => capFlip j i.2)
  apply PairSheet.PCrit.isSharp
  refine ⟨fun E => ?_, PairSheet.holds_lower h, fun E => (h E).lowerTriple,
    fun E => (k E).lowerTriple⟩
  rw [Wire.square_obj, len_tensor, (tape j).hasLengths, (tape j).hasLengths]
  simp

end Screen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
