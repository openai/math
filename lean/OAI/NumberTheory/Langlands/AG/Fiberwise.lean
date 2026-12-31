module

public import OAI.NumberTheory.Langlands.AG.Cyclic

/-! Local degree in a product deforms across isolated sections. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [Field k]
variable {X Y Z I : Space k}

def insertParam (X : Space k) (i : pt k ⟶ I) : X ⟶ prod X I :=
  prod.lift (𝟙 X) (toPt X ≫ i)

lemma insertParam_pb (X : Space k) (i : pt k ⟶ I) :
    IsPullback (insertParam X i) (toPt _) prod.snd i :=
  IsPullback.of_right (.id_horiz _) rfl (prod.isPullback X I)

def totalMap (g : prod X I ⟶ Y) : prod X I ⟶ prod Y I :=
  prod.lift g (prod.snd ..)

lemma totalMap_pb (g : prod X I ⟶ Y) (i : pt k ⟶ I) :
    IsPullback (insertParam X i) (insertParam X i ≫ g) (totalMap g) (insertParam Y i) :=
  IsPullback.of_bot (insertParam_pb _ _) (by ext; rfl) (insertParam_pb _ _)


variable [ChowBM k] [Biv (Space k)]

def overParam (α : AbsOp X) (I : Space k) : Op (prod.snd : prod X I ⟶ I) :=
  α.base (prod.isPullback ..)

lemma overParam_fiber (α : AbsOp X) (i : pt k ⟶ I) :
    (overParam α I).base (insertParam_pb X i) = α := by
  rw [overParam,Op.base_base]
  exact α.base_id

def totalOp (x : AbsOp X) (y : AbsOp Y) (g : prod X I ⟶ Y) : Op (totalMap g) :=
  (overParam y I).divide rfl (overParam x I)

variable [Good X] [Good Y] [Good I] [Good (pt k)]
variable {y : AbsOp Y} {d : ℤ}

lemma param_good : Good (prod X I) :=
  BRep.of_good _ (prod.isPullback X I)

lemma totalOp_chain (x : AbsOp X) (hy : y.Strong d) (g : prod X I ⟶ Y) (i : pt k ⟶ I) :
    y.chain ((totalOp x y g).base (totalMap_pb g i)) = x := by
  have : Good (prod X I) := param_good
  have : Good (prod Y I) := param_good
  have eq : (overParam y I).thenAs (totalOp x y g) (show _ = prod.snd from rfl) = overParam x I :=
    (hy.base (prod.isPullback Y I)).then_divide (.of_good _) rfl _
  have := congrArg (fun α => Op.base α (insertParam_pb X i)) eq
  rw [Op.thenAs_base _ _ (.of_good _) (.of_good _) (insertParam_pb Y i) (totalMap_pb g i)
    (Subsingleton.elim ..), overParam_fiber, overParam_fiber] at this
  exact this

variable [Orientation k] [ChowPointAPI k] [FlatAPI k] [OpenSurjAPI k] [LocalDegreeAPI k]

/-- Fiberwise local degree is constant along an isolated open section of the fiber
over the graph. -/
lemma total_degree (x : AbsOp X) (hy : y.Strong d) (g : prod X I ⟶ Y)
    {a : AbsOp I} (ha : a.Cyclic) {j : I ⟶ prod Y I}
    [Good Z] {p : Z ⟶ prod X I} {q : Z ⟶ I}
    (s : IsPullback p q (totalMap g) j)
    {U : Space k} [Good U] {u : U ⟶ Z}
    (hu : OpenImm u) (hu' : OpenImm (u ≫ q)) :
    ∃ c : ℚ, ∀ (i : pt k ⟶ I) (z : pt k ⟶ X) (w : pt k ⟶ U),
      (w ≫ u) ≫ p = z ≫ insertParam X i →
      IsolatedAt (insertParam X i ≫ g) z ∧
      localDegree (insertParam X i ≫ g) z (x.eval (ptClass k)) (y.eval (ptClass k)) = c := by
  have : Good (prod X I) := param_good
  have : Good (prod Y I) := param_good
  obtain ⟨c,hc⟩ := ha.constant ((totalOp x y g).base s) u hu hu'
  refine ⟨c,fun i z w e => ?_⟩
  obtain ⟨hw,m⟩ := hc w
  have iso := (LocalDegreeAPI.isolated_base s _).mp hw
  rw [e] at iso
  have t := totalMap_pb g i
  have hz := (LocalDegreeAPI.isolated_base t z).mpr iso
  refine ⟨hz,?_⟩
  rw [LocalDegreeAPI.degree_base _ _ hw,e] at m
  rw [← totalOp_chain x hy g i, Op.chain, Op.thenAs_eval _ _ _ (.of_good _),
    localDegree_eval ((pt_duality k).strong hy),
    LocalDegreeAPI.degree_base _ _ hz,m]


/-- Rigidity of orientation in a family of automorphisms of a Cyclic space. -/
lemma total_rigid {x : AbsOp X} (hx : x.Cyclic) {g : prod X I ⟶ X}
    [IsIso (totalMap g)] (z : pt k ⟶ X)
    {a : AbsOp I} (ha : a.Cyclic)
    {i : pt k ⟶ I} (hi : insertParam X i ≫ g = 𝟙 X) (k' : pt k ⟶ I) :
    x.chain (flatOp (insertParam X k' ≫ g)) = x := by
  obtain ⟨d,hy⟩ := hx.strong
  -- section at z, s PB since iso
  let p : I ⟶ prod X I := prod.lift (toPt I ≫ z) (𝟙 _)
  have s : IsPullback p (𝟙 _) (totalMap g) (p ≫ totalMap g) := by
    refine .mk' (by simp) (fun _ _ _ _ h => by simpa using h) ?_
    intro W u v h
    exact ⟨v,(cancel_mono (totalMap g)).mp (by rw [Category.assoc, h]),by simp⟩
  obtain ⟨c,hc⟩ := total_degree x hy g ha s (OpenImm.of_isIso (𝟙 _))
    (OpenImm.of_isIso _)
  have e (k' : pt k ⟶ I) :
      (k' ≫ 𝟙 I) ≫ p = z ≫ insertParam X k' := by ext; rfl
  have h := (hc i z i (e i)).2
  rw [hi,localDegree_id _ ((pt_duality k).strong hy)] at h
  subst c
  have t := totalOp_chain x hy g k'
  have hf := (OpenImm.of_isIso (totalMap g)).base (totalMap_pb g k')
  obtain ⟨r,hr⟩ := hx.scalar hf ((totalOp x x g).base (totalMap_pb g k'))
  have m := (hc k' z k' (e k')).2
  conv_lhs at m => arg 3; rw [← t]
  rw [Op.chain, Op.thenAs_eval _ _ _ (.of_good _), localDegree_eval ((pt_duality k).strong hy),
    hr,Op.localDegree_scalar, LocalDegreeAPI.degree_open hf,mul_one] at m
  rwa [hr,m,one_smul] at t

end OAI.NumberTheory.Langlands.AG
