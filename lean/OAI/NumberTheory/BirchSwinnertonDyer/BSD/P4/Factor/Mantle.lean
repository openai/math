module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Shadow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cloud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins

/-!
# Shadow for a kit's wide diagram
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

namespace Job
variable (j)

omit [Finite I] in
lemma payment :
    Payment j.ok.margin j.margin j.Δ.val j.π.val where
  half := congrArg Subtype.val j.π_eq
  nonneg := j.Δ.2
  silent := fun _ _ => (nulls _).zero_mem
  margin i := by
    rw [Pi.add_apply, Δ, iarch_eq, val_archMark, width_heft, margin_apply]
    simp [eq_comm]

abbrev downDiagram :=
  includePred j.Wide ⋙ Γ (slope (j.original C).X j.Δ.val)

abbrev marked (s) := QSlot (j.pale C).X (j.panel s).cuts

abbrev leaf (s) := includePred j.Wide ⋙ Γ (j.marked C s)

@[instance_reducible]
def downPlay :
    Played (saw R b j.A) (j.downDiagram C) (fun d => j.o (wire d.val)) :=
  ⟨fun d => (j.ow C d.val).iso⟩

@[instance_reducible]
def leafPlay (s) :
    Played (saw R b j.B) (j.leaf C s) (fun d => j.p (mark j.x d.val s)) :=
  ⟨fun d => (j.pm C d.val s).iso⟩

lemma down_rep : (j.downPlay C).TrueRep :=
  fun d => d.prop.early.ow_repr C

lemma leaf_rep (s) : (j.leafPlay C s).TrueRep :=
  fun d => d.prop.pm_repr C s

lemma leaf_marked (s) : Outputs (j.leaf C s) (RΓ (j.marked C s)) :=
  Outputs.of_Γ (fun _ hd => hd.pale_mark C s) (.refl _)

variable {j} {d e : j.Wides}

lemma down_hop (l : d ⟶ e) :
    (j.downPlay C).hop l = j.o.hop (wi (show d.val ≤ e.val from l.le)) :=
  without_expected_type j.ow_ap C (show d.val ≤ e.val from l.le)

lemma leaf_hop (s) (l : d ⟶ e) :
    (j.leafPlay C s).hop l = j.p.hop (mi j.x (show d.val ≤ e.val from l.le) s) :=
  without_expected_type j.pm_ap C (show d.val ≤ e.val from l.le) s

variable (j)
lemma down_plume :
    Plume FrameRule j.ok.margin j.Δ.val (Dial.ord b I).rays (j.downDiagram C) :=
  ⟨_,(j.original C).scan.pm.toIsSheaf,j.old_frame C,
   Outputs.of_Γ (fun _ hd => hd.early.old_wire C) (.refl _)⟩

private lemma wrapCut {I T B : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [Category* B] [Abelian B] (Z : Sh I T B) (q : Cut T)
    (h : QSlot.Regular Z [q]) :
    Wrap Z (slope Z q.val) (slope Z q.val) (slope (QSlot Z [q]) q.val) := by
  let f : Z ⟶ slope Z q.val :=
    { app := fun _ => Z.map (homOfLE (le_add_of_nonneg_right q.2))
      naturality := fun {x y} a => by
        let h t : t ≤ t + q.val := le_add_of_nonneg_right q.2
        exact (Z.map_comp a (homOfLE (h y))).symm.trans (Z.map_comp (homOfLE (h x))
          (homOfLE (add_le_add_left a.le q.val))) }
  let g : slope Z q.val ⟶ slope (QSlot Z [q]) q.val :=
    Functor.whiskerLeft _ (QSlot.π Z [q])
  exact .of_ses (f := f) (k := g) (.of_app (fun _ => h.head.ses_app' le_rfl le_rfl))

private lemma slope_iso {I T B : Type*} [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* B] (X : Sh I T B) (q : Cut T) (z : T)
    (e : ∀ d, IsIso (QSlot.inc X q d)) :
    Nonempty (slope X z ≅ slope (slope X z) q.val) := by
  have g {x y : T} (l : x ≤ y) (eq : x = y - q.val) : IsIso (X.map (homOfLE l)) := by
    subst x
    exact e y
  have l (d : T) : d + z ≤ d + q.val + z :=
    add_le_add_left (le_add_of_nonneg_right q.2) _
  have h (d : T) : IsIso (X.map (homOfLE (l d))) := g _ (by abel)
  refine ⟨NatIso.ofComponents (fun d => @asIso _ _ _ _ _ (h d)) ?_⟩
  intro d v f
  change X.map (homOfLE (add_le_add_left f.le _)) ≫ X.map _ =
    X.map _ ≫ X.map (homOfLE (add_le_add_left (add_le_add_left f.le _) _))
  rw [← X.map_comp, ← X.map_comp]
  rfl

open scoped Cut in
private lemma swings (j : Job R M n b I S) :
    Swings j.Δ.val (slope (QSlot (j.pale C).X [j.π]) j.π.val) := by
  let v : Place ℚ := .finite (ratPlace ⟨2,Nat.prime_two⟩)
  let f : Cut (Ctrl b.u Pole) :=
    ⟨heftPole b.u v j.delta.val, map_nonneg _ j.delta.2⟩
  let q : Cut (OTb b I) := unaryCut j.x f
  refine ⟨q.val, ?_, fun _ _ => (nulls _).zero_mem, slope_iso _ q _ ?_⟩
  · funext y
    change (Twist.unary j.x (heftPole b.u v j.delta.val)).width y = _
    rw [Twist.width_unary, mass_heftPole, Δ, iarch_eq, val_archMark, width_heft]
  · refine (j.slot₀ C j.H).reg.iso_of_mem (j.pale C).scan.pm.toIsSheaf
      (p := j.π) List.mem_cons_self ?_
    rw [π,iarch_eq,archMark_eq]
    refine (j.pale_frame C).cr j.x (fun i => ?_)
    exact RefinesPole.apart_pinCut Pole (show .infinite ratInf ≠ v by simp [v])
      ⟨_, j.H.2 i⟩ ⟨_, j.delta.2 i⟩

omit [Finite I] [LinearOrder I] in
lemma keeps : Keeps j.Wide j.π.val := fun _ d => d.shift

lemma up_tip :
    Tip FrameRule j.ok.margin j.Δ.val j.π.val (Dial.ord b I).rays (j.keeps.shift (j.leaf C j.H)) :=
  ⟨_,_, ((j.pale C).scan.pm.toIsSheaf.qslot (j.panel j.H).cuts).translate j.π.val,
   j.pale_frame C,
   j.keeps.outputs (j.leaf_marked C _),
   wrapCut _ _ (j.slot₀ C j.H).reg, swings C j⟩

end Job

omit [Finite I] [LinearOrder I] in
instance grows_add {H : Horizon.{u,v} R} (X : Dawn H) (B : α → AxBlock ℝ I) :
    (X.unfolds b B).Additive := by
  unfold Dawn.unfolds Dawn.grows
  constructor
  intro _ _ f g
  exact (congrArg (Ovate.stem (tracer X.sys X.plot b (X.palette B))).map
    ((X.alter b.bump (B ∘ Prod.fst)).map_add (f := f) (g := g))).trans
      ((Ovate.stem (tracer X.sys X.plot b (X.palette B))).map_add)

variable (j) in
abbrev Job.extend := House.rise j.B ⋙ Obj.change (X.unfolds b j.B)

namespace Job
variable (j)

abbrev sunlit (s) :=
  (j.leafPlay C s).rise.glass X (Played.TrueRep.rise _ (j.leaf_rep C s))

abbrev blade (s) :=
  (j.leafPlay C s).rise.hi X (Played.TrueRep.rise _ (j.leaf_rep C s))

def bladeIso (s) : j.blade X C s ⋙ reps _ ≅ j.leaf C s ⋙ j.extend X :=
  (j.leafPlay C s).rise.groundGlass X _ ≪≫ Functor.associator ..

instance : PreservesFiniteLimits (j.extend X) := by unfold extend House.rise; infer_instance
instance : PreservesFiniteColimits (j.extend X) := by unfold extend House.rise; infer_instance

variable {j}

lemma sunlight {d e : j.Wides} (s) (l : d ⟶ e) :
    (j.sunlit X C s).hop l = j.pq.hop (mi j.x (show d.val ≤ e.val from l.le) s) :=
  ((j.leafPlay C s).rise.glass_hop X _ l).trans (by
    erw [(j.leafPlay C s).rise_hop l, leaf_hop]; rfl)

end Job

namespace Kit

variable {X C} (z : Kit X C j)

abbrev W₀ :=
  ((j.downPlay C).rise.tensor j.bump.fork z.r.coat)

lemma rw₀ : z.W₀.TrueRep :=
  Played.TrueRep.tensor _ _ (Played.TrueRep.rise _ (j.down_rep C)) z.r.repr

abbrev sails := z.W₀.hi X z.rw₀

private abbrev W :
    Played (j.lim X) z.sails (fun d => z.v.wq (wire d.val)) :=
  z.W₀.glass X z.rw₀

abbrev canvas := z.near.diagram (by infer_instance)

abbrev voice : Played (j.lim X) z.canvas (fun d => j.pq (wire d.val)) :=
  ⟨fun d => (z.near.tie d.prop).iso⟩

variable {d e : j.Wides}

private lemma w_hop (l : d ⟶ e) :
    z.W.hop l = z.v.wq.hop (wi (show d.val ≤ e.val from l.le)) := by
  refine (z.W₀.glass_hop X _ l).trans ?_
  unfold W₀
  erw [Played.tensor_hop, Played.rise_hop, Job.down_hop]
  rfl

lemma p_hop (l : d ⟶ e) :
    z.voice.hop l = j.pq.hop (wi (show d.val ≤ e.val from l.le)) :=
  z.near.ap_map _ l

lemma line_r (h : s ≤ z.time) :
    z.voice.Line (j.sunlit X C s) (fun _ => j.pq.hop (rd ..)) where
  lift d := z.read d.prop h
  nat l := by erw [p_hop, Job.sunlight, Trail.hop_hop, Trail.hop_hop]

private abbrev shifted : Played (j.lim X) (j.keeps.shift z.canvas)
    (fun d => j.pq (wire (j.up d.val))) := z.voice.pre j.keeps.hop

private lemma shift_hop (l : d ⟶ e) :
    z.shifted.hop l = j.pq.hop (wi (j.up_mono (show d.val ≤ e.val from l.le))) :=
  z.p_hop (j.keeps.hop.map l)

private lemma line_f :
    z.voice.Line z.W (fun d => z.u.f d.prop) where
  lift d := Rig.LSM.lift (z.good d.prop)
  nat {d e} l := by rw [p_hop,w_hop]; exact z.u.nat_f d.prop e.prop l.le

private lemma line_g :
    z.W.Line z.shifted (fun d => z.u.g d.prop) where
  lift d := z.g d.prop
  nat {d e} l := by rw [shift_hop,w_hop]; exact z.u.nat_g d.prop e.prop l.le

lemma fg_ses (d : j.Wide D) :
    (z.near.tie d).LSES (z.near.tie d.shift) (j.pmark X C d.shift j.H)
      (z.u.f d ≫ z.u.g d) (j.pq.hop (rd ..)) := by
  refine ⟨z.u.ses d, ?_, z.read_lse d.shift z.high ?_⟩
  · rw [Wing.fg]; exact z.near.rise d d.shift (j.le_up _)
  · simpa [Job.before, Job.up, Job.π] using d

private lemma wrap :
    Wrap (z.canvas ⋙ reps _) (z.sails ⋙ reps _) (j.keeps.shift (z.canvas ⋙ reps _))
      (j.keeps.shift (j.blade X C j.H ⋙ reps _)) := by
  let k := z.line_r z.high
  have r : z.shifted.Line ((j.sunlit X C j.H).pre j.keeps.hop)
      (fun _ => j.pq.hop (rd ..)) :=
    ⟨fun _ => k.lift _, fun l => k.nat (j.keeps.hop.map l)⟩
  exact Played.wrap (Q := reps _) z.line_f z.line_g r (fun d => z.fg_ses d.prop)

omit [Finite I] [LinearOrder I] in
private lemma colimit {v : Sail j} (r : Suit v) :
    PreservesColimitsOfShape (Cut (Ctrl b.u ℝ))
      ((House.tensor j.bump.fork).day.left r.coat.rep) := by
  obtain ⟨x,⟨e⟩⟩ := r.repr
  let F := House.tensor (R := R) (b := b.bump) j.bump.fork
  exact preservesColimitsOfShape_of_natIso ((F.dayLeftReps x).symm ≪≫ F.day.toFunctor.mapIso e)

open scoped Cut in
lemma shadow : Shadow FrameRule j.margin (Dial.ord b I).rays (z.canvas ⋙ reps _) := by
  let w := z.wrap.of_iso (.refl _) (z.W₀.groundGlass X z.rw₀) (.refl _)
    (Functor.isoWhiskerLeft j.keeps.hop (j.bladeIso X C _) ≪≫ (Functor.associator ..).symm)
  refine ⟨_,_,_,_,_,j.keeps,j.payment,?_,(j.up_tip C).push _,w⟩
  obtain ⟨limits,colimits⟩ := day_left_exact (House.tensor j.bump.fork) z.r.repr
  have := colimit z.r
  exact (((j.down_plume C).push (House.rise j.A)).push
      ((House.tensor j.bump.fork).day.left z.r.coat.rep)).push _

end Kit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
