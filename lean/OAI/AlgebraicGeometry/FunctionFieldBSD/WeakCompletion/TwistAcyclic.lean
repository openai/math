module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.LowMonomial

/-!
# Dagger GAGA on negative twists

The monomials are partitioned by a choice of variable in which the exponent
is nonnegative, plus the remaining all-negative chamber. On each former
piece of the cone there is a Čech contraction; the latter comparison is
already an isomorphism. Adapted from OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling.Operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open Scaling

variable {p : ℕ} {k : Kit} {s t u v : Face k.ι}

namespace Partition

open Kit Box

local notation "U" => DaggerRing.unit

structure Op (p : ℕ) (s t : Face k.ι) where
  alg : k.Lin s t
  dag : W p s →+ W p t
  vert (x) : dag (U p _ x) = U p _ (alg x)

def Op.comp (g : Op p t u) (f : Op p s t) : Op p s u :=
  ⟨g.alg.comp f.alg,g.dag.comp f.dag,by intro; rw [AddMonoidHom.comp_apply,f.vert,g.vert]; rfl⟩

def Op.zero : Op p s t := ⟨0,0,by simp⟩

lemma Op.ext {f g : Op p s t} (h : ∀ y, f.alg (k.mono y) = g.alg (k.mono y)) : f = g := by
  have alg : f.alg = g.alg := by
    refine LinearMap.ext fun x => ?_
    induction x using AddMonoidAlgebra.induction_on with
    | of => exact h _
    | add _ _ a b => rw [map_add,map_add,a,b]
    | smul _ _ a => rw [map_smul,map_smul,a]
  have dag : f.dag = g.dag := Weak.add_ext (fun x => by rw [← DaggerRing.unit,f.vert,g.vert,alg])
  cases f
  cases g
  congr

def Op.map (f : Op p s t) :
    Band 0 (U p (k.R s)).toAddMonoidHom ⟶ₖ Band 0 (U p (k.R t)).toAddMonoidHom :=
  Band.map 0 f.alg.toAddMonoidHom f.dag f.vert

lemma Op.map_comp (g : Op p t u) (f : Op p s t) :
    (g.comp f).map = g.map.comp f.map :=
  Cx.Hom.ext (fun _ _ => Band.ext rfl rfl)

lemma Op.map_zero : (Op.zero (p := p) (s := s) (t := t)).map = 0 :=
  Cx.Hom.ext (fun _ _ => Band.ext rfl rfl)

variable (p) {n : ℕ} {o : Option k.ι} (d : k.Path n o s t)

abbrev row (n : ℕ) : Box k.ι := (twist p n).box

def cut : Op p s t := ⟨d.cut 1, (extendCut p d).choose, (extendCut p d).choose_spec⟩

def res (n : ℕ) (a : s ≤ t) : Op p s t :=
  ⟨k.along n a, ((twist p n).res a).toAddMonoidHom, (twist p n).res_vert a⟩

lemma square (e : k.Path n o u v) (a : s ≤ u) (b : t ≤ v) :
    (res p n b).comp (cut p d) = (cut p e).comp (res p n a) :=
  Op.ext (d.square 1 e a b)

lemma map_square (e : k.Path n o u v) (a : s ≤ u) (b : t ≤ v) :
    ((row p n).map b).comp (cut p d).map = (cut p e).map.comp ((row p n).map a) :=
  (Op.map_comp (res p n b) _).symm.trans
    ((congrArg Op.map (square p d e a b)).trans (Op.map_comp _ _))

def piece (n : ℕ) (o : Option k.ι) : (row (k := k) p n).Hom (row p n) where
  app s := (cut p (Path.stay n o s)).map
  nat _ := map_square ..

lemma after (a : t ≤ s) :
    (cut p d).comp (res p n a) = cut p (Path.stay n o t) :=
  Op.ext (d.after 1 a)

lemma kill (i : k.ι) (pos : 0 < n) (d : k.Path n (some i) s t)
    (a : grow i ∅ ≤ s) :
    (cut p d).comp (res p n a) = Op.zero :=
  Op.ext (fun y => by
    change d.cut 1 (k.along n a (k.mono y)) = 0
    rw [along_mono,d.no]
    rw [move_label]
    exact k.not_singleton n pos i (by simp [grow]) y)

lemma some_zero (i : k.ι) (pos : 0 < n) (m : ℤ) :
    (piece p n (some i)).ce.H m = 0 := by
  have back (s : Face k.ι) : k.Path n (some i) (grow i s.val) s :=
    Path.back _ _ (Kit.Mod.add_grow ..)
  refine hinge i _ (fun s => (cut p (back s)).map)
    (fun _ => map_square ..) ?_ ?_ m
  · intro s
    let a := grow_mono i (Finset.empty_subset s.val)
    exact (Op.map_comp _ (res p n a)).symm.trans
      ((congrArg Op.map (kill p i pos (back s) a)).trans Op.map_zero)
  · intro s
    exact (Op.map_comp _ (res p n (le_grow i s))).symm.trans
      (congrArg Op.map (after p (back s) (le_grow i s)))

/-- Identity band on algebraic twist. -/
def mid (n : ℕ) : Box k.ι where
  obj s := Band 0 (.id (k.R s))
  map a := Band.map _ (k.along n a).toAddMonoidHom (k.along n a).toAddMonoidHom (fun _ => rfl)
  id _ := Cx.Hom.ext (fun _ x => Band.ext
    ((k.twist n).id (Band.left x)) ((k.twist n).id (Band.right x)))
  comp a b := Cx.Hom.ext (fun _ x => Band.ext
    ((k.twist n).comp a b (Band.left x)) ((k.twist n).comp a b (Band.right x)))

def fromMid (n : ℕ) : (mid (k := k) n).Hom (row p n) where
  app s := Band.map _ (.id _) (U p (k.R s)).toAddMonoidHom (fun _ => rfl)
  nat a := Cx.Hom.ext (fun _ x => Band.ext rfl ((res p n a).vert (Band.right x)))

lemma image_zero {ι : Type} [Fintype ι] [LinearOrder ι] {X Y Z : Box ι}
    (f : X.Hom Y) (g : Z.Hom Y) (inj : ∀ s q, Function.Injective ((g.app s).f q))
    (lift : ∀ s, ∃ l : X.obj s ⟶ₖ Z.obj s, (g.app s).comp l = f.app s)
    (acyc : Z.ce.Acyclic) (m : ℤ) : f.ce.H m = 0 := by
  choose l hl using lift
  have nat {s t : Face ι} (a : s ≤ t) :
      (Z.map a).comp (l s) = (l t).comp (X.map a) := by
    suffices e : (g.app t).comp ((Z.map a).comp (l s)) =
        (g.app t).comp ((l t).comp (X.map a)) from
      Cx.Hom.ext (fun q x => inj t q (congrArg (fun u => u.f q x) e))
    rw [← Cx.Hom.comp_assoc _ (l t),hl,← Cx.Hom.comp_assoc,
      ← g.nat,Cx.Hom.comp_assoc,hl,f.nat]
  let h : X.Hom Z := ⟨l,nat⟩
  rw [← ce_comp (f := h) (g := g) hl,Cx.Hom.comp_H,
    show h.ce.H m = 0 from DFunLike.ext _ _ (fun _ => (acyc m).elim ..)]
  simp

lemma none_zero [IsEmpty k.ν] (h : WC p k.O) (n : ℕ) (m : ℤ) :
    (piece (k := k) p n none).ce.H m = 0 := by
  refine image_zero _ (fromMid p n) ?_ ?_ (acyclic_ce _ fun _ =>
    Cx.fiber.acyclic_iff.mpr (Band.qiso_single Function.bijective_id)) m
  · intro s q x y e
    have el := congrArg Band.left e
    exact Band.ext el (unit_inj h s (congrArg Band.right e))
  · intro s
    let f := cut p (Path.stay n none s)
    obtain ⟨g,l⟩ := reverseCut h n s
    have r : (U p _).toAddMonoidHom.comp g = f.dag :=
      Weak.add_ext (fun x => by
        change U p _ (g (U p _ x)) = f.dag (U p _ x)
        rw [l,f.vert]; rfl)
    exact ⟨Band.map _ f.alg.toAddMonoidHom g l,
      Cx.Hom.ext (fun _ x => Band.ext rfl (DFunLike.congr_fun r (Band.right x)))⟩

lemma cut_sum (n : ℕ) (x : k.R s) :
    ∑ o : Option k.ι, (cut p (Path.stay n o s)).alg x = x := by
  induction x using AddMonoidAlgebra.induction_on with
  | add _ _ a b => simp only [map_add,Finset.sum_add_distrib,a,b]
  | smul _ _ a => simp only [map_smul,← Finset.smul_sum,a]
  | of x =>
    refine (Path.sum 1 n x).trans ?_
    rw [scale_mono,one_pow,map_one,one_mul]
    rfl

lemma dag_sum (n : ℕ) (x : W p s) :
    ∑ o : Option k.ι, (cut p (Path.stay n o s)).dag x = x := by
  rw [← AddMonoidHom.finsetSum_apply]
  refine DFunLike.congr_fun (g := AddMonoidHom.id _) (Weak.add_ext (fun y => ?_)) x
  rw [← DaggerRing.unit,AddMonoidHom.finsetSum_apply,AddMonoidHom.id_apply]
  simp only [Op.vert,← map_sum,cut_sum]

theorem twists [IsEmpty k.ν] (h : WC p k.O) : TwistsAcyclic p k := by
  intro n pos
  refine box_acyclic (piece p n) (fun s q x => ?_) ?_
  · filter_upwards [Filter.eventually_ge_atTop Finset.univ] with v hv
    rw [le_antisymm (Finset.subset_univ v) hv]
    apply Band.ext
    · erw [map_sum]
      exact cut_sum p n (Band.left x)
    · erw [map_sum]
      exact dag_sum p n (Band.right x)
  · rintro (_|i)
    · exact none_zero p h n
    · exact some_zero p i pos

end Partition

theorem Enhanced.acyclic [IsEmpty k.ν] (h : DagFinite p k.O) {X : k.Mod}
    (M : Enhanced p X) (q : X.QC) : M.box.ce.Acyclic :=
  Enhanced.ofTwists h (Partition.twists p h.wc) M q

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
