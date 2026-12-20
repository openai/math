module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Modules
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PointCoeff
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.DossierOps

/-! # The middle coefficient and the comparison diagram -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Sel

variable {p : ℕ} [Fact p.Prime]
  {A : AGp (Sp (G p))} {U : A.UVE} {m : Model p (rGW p) U}


variable (c : Crystal.Package m) (n : ℕ)

abbrev middle : Crystal.Coeff p (rGW p) where
  obj X := .of (c.Qbar X n)
  map := c.mapBar n
  id _ _ := c.mapBar_id ..
  comp _ _ _ := (c.mapBar_mapBar ..).symm

namespace Middle

abbrev ins : (modules m n).Hom (middle c n) where
  app X := c.insBar X n
  natural _ _ := c.mapBar_insBar ..

abbrev point : (middle c n).Hom (points A) where
  app X := c.pointBar X n
  natural _ _ := (c.pointBar_mapBar ..).symm

omit [Fact p.Prime] in
lemma triple (X) : Crystal.Coeff.Triple ((ins c n).app X) ((point c n).app X) :=
  ⟨c.insBar_injective .., c.exact_pointBar _ _, c.pointBar_surjective _ _⟩

end Middle

structure Span (d : Condition A) (n j : ℕ) where
  side (v : Bool) : TailSide c v (d.geo v) n j

namespace Span
variable [EtIntegralBC.{0}] [QCEt]
  {c n} {d : Condition A} {j : ℕ}
  (W : Span c d n j)

abbrev Q : Dossier p where
  c := middle c n
  valid := (Modules.valid m n).ext (Points.valid A) (Middle.ins ..) (Middle.point ..)
    (Middle.triple c n)
  deep v := (W.side v).B
  φ_mem v := (W.side v).φ_mem

abbrev ins : (mFile m n j).Hom W.Q :=
  ⟨Middle.ins .., fun v _ => (W.side v).ins_mem.mpr⟩

abbrev point : W.Q.Hom (pointFile d) :=
  ⟨Middle.point .., fun v _ => (W.side v).point_mem⟩

lemma ses_point : Dossier.SES W.ins W.point where
  stalk X := Middle.triple c n X.probe
  deep v := by
    refine ⟨?_, fun q => ⟨?_, ?_⟩, fun a => ?_⟩
    · intro x y e
      exact Subtype.ext (c.insBar_injective (localProbe p v) n (congrArg Subtype.val e))
    · intro h
      obtain ⟨x,hx⟩ := (c.exact_pointBar (localProbe p v) n q.val).mp (congrArg Subtype.val h)
      exact ⟨⟨x,(W.side v).ins_mem.mp (hx.symm ▸ q.property)⟩,Subtype.ext hx⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext (c.pointBar_insBar (localProbe p v) n x.val)
    · obtain ⟨q,hq,e⟩ := (W.side v).point_surj a.property
      exact ⟨⟨q,hq⟩,Subtype.ext e⟩

abbrev lift : (pointFile d).Hom W.Q :=
  ⟨⟨fun X => c.liftP X n, fun _ _ => c.mapBar_liftP ..⟩, fun v _ ha => by
    obtain ⟨q,hq,rfl⟩ := (W.side v).point_surj ha
    change c.liftP (localProbe p v) n _ ∈ _
    rw [c.liftP_pointBar]
    exact AddSubgroup.nsmul_mem _ hq _⟩

lemma point_lift : W.point.comp W.lift = p^n • Dossier.Hom.id _ :=
  Dossier.Hom.ext (fun X => c.pointBar_liftP X n)

abbrev T (_ : Span c d n j) := mFile m n j
abbrev B (_ : Span c d n j) := mFile m n (j / 2)
abbrev TB := W.T.prod W.B

abbrev horizontal : W.Q.Hom W.T :=
  ⟨⟨fun X => c.dbar X n, fun _ _ => (c.dbar_mapBar ..).symm⟩, fun v _ => (W.side v).d_mem⟩

abbrev vertical : W.Q.Hom W.B :=
  ⟨⟨fun X => c.θbar X n, fun _ _ => (c.θbar_mapBar ..).symm⟩, fun v _ => (W.side v).θ_mem⟩

abbrev bot : W.B.Hom W.B :=
  ⟨⟨fun X => c.botBar X n, fun _ _ => (c.botBar_vmap ..).symm⟩,
    fun v _ h => (W.side v).bot_bij.1 h⟩

abbrev right : W.T.Hom W.B :=
  ⟨⟨fun X => c.nablaBar X n, fun _ _ => (c.nablaBar_vmap ..).symm⟩, fun v _ h => by
    obtain ⟨q,hq,rfl⟩ := (W.side v).d_surj h
    change c.nablaBar (localProbe p v) n _ ∈ _
    rw [c.nablaBar_dbar]
    exact (W.side v).bot_bij.1 ((W.side v).θ_mem hq)⟩

abbrev top : W.T.Hom W.T := W.horizontal.comp W.ins
abbrev left : W.T.Hom W.B := W.vertical.comp W.ins

lemma comm : W.right.comp W.top = W.bot.comp W.left :=
  Dossier.Hom.ext (fun X => (c.square X n).comm)

abbrev diff : W.TB.Hom W.B :=
  W.right.comp (.fst ..) - W.bot.comp (.snd ..)

lemma diff_app (X x) :
    W.diff.val.app X x = c.nablaBar X n x.1 - c.botBar X n x.2 := rfl

abbrev Z := W.diff.ker
abbrev into : W.Z.Hom W.TB := W.diff.into

abbrev pair : W.Q.Hom W.Z :=
  W.diff.toKer (W.horizontal.pair W.vertical) fun X q =>
    sub_eq_zero.mpr (c.nablaBar_dbar X n q)

lemma fst_into_pair :
    (Dossier.Hom.fst W.T W.B).comp (W.into.comp W.pair) = W.horizontal := rfl

lemma snd_into_pair :
    (Dossier.Hom.snd W.T W.B).comp (W.into.comp W.pair) = W.vertical := rfl

lemma pair_lift (X a) : W.pair.val.app X (W.lift.val.app X a) = 0 :=
  Subtype.ext (Prod.ext (c.dbar_liftP X n a) (c.θbar_liftP X n a))

lemma diff_surj (X) (h : Function.Surjective (c.botBar X n)) :
    Function.Surjective (W.diff.val.app X) := by
  intro b
  obtain ⟨a,ha⟩ := h (-b)
  exact ⟨(0,a),by rw [W.diff_app]; simp [ha]⟩

lemma diff_surj_deep (v) : Function.Surjective (W.diff.deep v) := by
  intro b
  obtain ⟨a,ha,e⟩ := (W.side v).bot_bij.surjOn ((-b).property)
  refine ⟨⟨(0,a),AddSubgroup.zero_mem _,ha⟩,Subtype.ext ?_⟩
  change c.nablaBar (localProbe p v) n 0 - c.botBar (localProbe p v) n a = _
  rw [e, map_zero]
  exact (zero_sub _).trans (neg_neg _)

lemma pair_exact_deep (v) : Function.Exact (W.lift.deep v) (W.pair.deep v) := by
  intro q
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := (W.side v).d_exact q.property (congrArg (fun x => x.val.val.1) h)
    exact ⟨⟨a,ha⟩,Subtype.ext e⟩
  · rintro ⟨a,rfl⟩
    exact Subtype.ext (W.pair_lift (localProbe p v) a.val)

lemma pair_surj_deep (v) : Function.Surjective (W.pair.deep v) := by
  intro z
  obtain ⟨q,hq,e⟩ := (W.side v).d_surj z.property.1
  refine ⟨⟨q,hq⟩,Subtype.ext (Subtype.ext (Prod.ext e ?_))⟩
  apply (W.side v).bot_bij.injOn ((W.side v).θ_mem hq) z.property.2
  rw [← c.nablaBar_dbar, e]
  exact sub_eq_zero.mp z.val.property

end Span
end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
