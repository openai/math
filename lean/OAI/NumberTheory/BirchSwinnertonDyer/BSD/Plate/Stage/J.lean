module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Above
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DeRham

/-!
# Smooth direct image

Explicit presentation over a continuous map `j`. Mirroring [DeRham](DeRham.lean).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Stage

open Filter Set Topology

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
  {x : X}
variable (M : Stage Y) (j : CMap Y X)

@[instance_reducible]
def jPre : Pre X M.Form where
  Good := M.Above j
  Null a x := M.Twins j x a 0
  part := M.pre.part
  d := M.pre.d
  good_eventually := Above.persist
  good_add := Above.add
  good_neg := Above.neg
  good_part := Above.part
  good_d := Above.d
  null_zero _ := .refl _
  null_eventually := Twins.persist
  null_add h g := by simpa using h.add g
  null_neg h := by simpa using h.neg
  null_part h i := by simpa [pre_part] using h.part i
  null_d h := by simpa [pre_d] using h.d
  good_of_null h := M.above_zero.congr h.symm
  part_part := M.pre.part_part
  d_part := M.pre.d_part
  d_d := Above.d_d
  sum_part {a _} _ := by
    obtain ⟨s,h⟩ := M.pre_small a
    refine ⟨s, ?_⟩
    rw [h, sub_self]
    exact .refl _
  bdd := ⟨0, fun _ hi _ {_} _ => by rw [pre_part,M.total.nonneg hi]; exact .refl _⟩

theorem jPre_good {a} : (M.jPre j).Good a x ↔ M.Above j a x := .rfl
theorem jPre_null {a} : (M.jPre j).Null a x ↔ M.Twins j x a 0 := .rfl
theorem jPre_rel {a b} : (M.jPre j).Rel x a b ↔ M.Twins j x a b := twins_sub_zero
theorem jPre_small (a) : (M.jPre j).Small a := M.pre_small a

theorem jPre_part (i a) : (M.jPre j).part i a = M.part i a := rfl
theorem jPre_d (a) : (M.jPre j).d a = M.d a := rfl
theorem jPre_deg {i a} : (M.jPre j).Deg i a ↔ M.Deg i a := .rfl

theorem jPre_reading :
    (M.jPre j).Reading j (M := fun y => Blade (M.Tx y)) id where
  surj := Function.surjective_id
  rel x a b := by
    rw [jPre_rel]
    constructor
    · intro h
      filter_upwards [h.persist] with _ h
      rintro y rfl
      exact h.here.eq
    · intro h
      exact ((j.tendsto_up x).eventually h).mono fun y hy => hy y rfl

theorem jPre_glues : (M.jPre j).Glues := (M.jPre_reading j).glues

instance : (M.jPre j).Linear ℂ where
  good_smul := Above.smul
  null_smul h z := by rw [jPre_null] at *; simpa using h.smul z
  part_smul z i a := map_smul (M.part i) z a
  d_smul _ z := by rw [jPre_d,jPre_d,map_smul]

/-- Direct image of the smooth de Rham complex along `j`. -/
abbrev jSh := (M.jPre j).sheaf

abbrev spark (x : X) (a : M.Form) : (M.jSh j).stalk x := (M.jPre j).germ x a

theorem jSh_ge : (M.jSh j).GE 0 :=
  fun _ _ hi => (M.jPre j).vanishes_stalk.mpr fun _ _ => by
    rw [jPre_part,M.total.nonneg hi]; exact Pre.null_zero ..

theorem jSh_le {i : ℤ} (h : ∀ y, (M.dim y : ℤ) ≤ i) : (M.jSh j).LE i :=
  fun _ _ hi => (M.jPre j).vanishes_stalk.mpr fun _ _ => by
    rw [jPre_part,M.part_eq_zero_of_lt (fun y => (h y).trans_lt hi)]
    exact Pre.null_zero ..

theorem jSh_bdd : ∃ i, (M.jSh j).LE i := by
  obtain ⟨n,h⟩ := M.dim_bound
  exact ⟨n, M.jSh_le j fun y => by exact_mod_cast h y⟩

variable {a b : M.Form} {i : ℤ}

theorem exists_spark (s : (M.jSh j).stalk x) :
    ∃ a, M.Above j a x ∧ M.spark j x a = s :=
  (M.jPre j).exists_germ s

theorem exists_spark_deg {s} (h : ((M.jSh j).stalk x).Deg i s) :
    ∃ a, M.Above j a x ∧ M.Deg i a ∧ M.spark j x a = s :=
  (M.jPre j).exists_germ_deg h

section
variable {M j}

theorem Above.spark (h : M.Above j a x) :
    (M.jSh j).Good x (fun z => M.spark j z a) := (M.jPre j).good_germ h

theorem Twins.spark (e : M.Twins j x a b) :
    M.spark j x a = M.spark j x b := ((M.jPre_rel j).mpr e).germ

theorem spark_eq (ha : M.Above j a x) (hb : M.Above j b x) :
    M.spark j x a = M.spark j x b ↔ M.Twins j x a b :=
  ((M.jPre j).germ_eq ha hb).trans (M.jPre_rel j)

theorem spark_zero (ha : M.Above j a x) : M.spark j x a = 0 ↔ M.Twins j x a 0 :=
  (M.jPre j).germ_eq_zero ha

theorem part_spark (ha : M.Above j a x) (i) :
    ((M.jSh j).stalk x).part i (M.spark j x a) = M.spark j x (M.part i a) :=
  (M.jPre j).part_germ ha i

theorem d_spark (ha : M.Above j a x) :
    ((M.jSh j).stalk x).d (M.spark j x a) = M.spark j x (M.d a) :=
  (M.jPre j).d_germ ha

theorem Deg.spark (h : M.Deg i a) (j : CMap Y X) (x) :
    ((M.jSh j).stalk x).Deg i (M.spark j x a) :=
  (M.jPre j).deg_germ h x

theorem cycle_spark (ha : M.Above j a x) :
    ((M.jSh j).stalk x).Cycle (M.spark j x a) ↔ M.Twins j x (M.d a) 0 :=
  (M.jPre j).cycle_germ ha

theorem boundary_spark (ha : M.Above j a x) :
    ((M.jSh j).stalk x).Boundary (M.spark j x a) ↔
    ∃ b, M.Above j b x ∧ M.Twins j x (M.d b) a := by
  rw [(M.jPre j).boundary_germ ha]
  simp only [jPre_rel, jPre_d, jPre_good]

theorem spark_smul (ha : M.Above j a x) (z : ℂ) :
    M.spark j x (z • a) = z • M.spark j x a :=
  (M.jPre j).germ_smul ha z

theorem spark_add (ha : M.Above j a x) (hb : M.Above j b x) :
    M.spark j x (a+b) = M.spark j x a + M.spark j x b :=
  (M.jPre j).germ_add ha hb

theorem spark_sub (ha : M.Above j a x) (hb : M.Above j b x) :
    M.spark j x (a-b) = M.spark j x a - M.spark j x b :=
  (M.jPre j).germ_sub ha hb

theorem spark_sum {I : Type*} {s : Finset I} {w : I → M.Form}
    (h : ∀ i ∈ s, M.Above j (w i) x) :
    M.spark j x (∑ i ∈ s, w i) = ∑ i ∈ s, M.spark j x (w i) :=
  (M.jPre j).germ_sum h
end

theorem jPre_mul : (M.jPre j).IsPair (M.jPre j) (M.jPre j) (· * ·) where
  good _ _ _ := Above.mul
  add_left _ _ _ _ _ _ _ := by rw [add_mul]
  add_right _ _ _ _ _ _ _ := by rw [mul_add]
  nul_left _ _ _ h _ := by rw [jPre_null] at *; simpa using h.mul (.refl _)
  nul_right _ _ _ _ h := by rw [jPre_null] at *; simpa using (Twins.refl _).mul h
  deg _ _ _ _ _ _ _ da db := by rw [jPre_part,M.total.mul_grade da db]
  d _ _ _ _ ha hb da := by
    rw [← M.odd_tw da]
    exact (M.jPre_rel j).mpr (Above.d_mul ha hb)

def jCup : (M.jSh j).Pair (M.jSh j) (M.jSh j) := (M.jPre_mul j).pair

theorem jCup_bilinear : (M.jCup j).Bilinear ℂ :=
  (M.jPre_mul j).pair_bilinear (by intros; rw [smul_mul_assoc]) (by intros; rw [mul_smul_comm])

variable {M j} in
theorem jCup_spark (ha : M.Above j a x) (hb : M.Above j b x) :
    M.jCup j x (M.spark j x a) (M.spark j x b) = M.spark j x (a*b) :=
  (M.jPre_mul j).pair_germ ha hb

theorem jCup_assoc (x a b c) :
    M.jCup j x (M.jCup j x a b) c = M.jCup j x a (M.jCup j x b c) := by
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  obtain ⟨b,hb,rfl⟩ := M.exists_spark j b
  obtain ⟨c,hc,rfl⟩ := M.exists_spark j c
  rw [jCup_spark ha hb, jCup_spark (ha.mul hb) hc, jCup_spark hb hc,
      jCup_spark ha (hb.mul hc), mul_assoc]

theorem jCup_one_left (x a) : M.jCup j x (M.spark j x 1) a = a := by
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  rw [jCup_spark M.above_one ha, one_mul]

theorem jPre_bar : (M.jPre j).IsMap (.id X) (M.jPre j) 0 M.bar :=
  .mk₀ (fun _ _ => Above.bar)
    (fun _ _ h => by rw [jPre_null] at *; simpa using h.bar)
    (map_add _) (fun _ _ => M.bar_part ..)
    (by intros; rw [jPre_d,M.d_bar,jPre_d])

def jBar : (M.jSh j).Hom (M.jSh j) := (M.jPre_bar j).map

theorem jBar_semilinear : (M.jBar j).Semilinear (starRingEnd ℂ) :=
  (M.jPre_bar j).map_semilinear (by intros; rw [M.bar_smul])

variable {M j} in
theorem jBar_spark (ha : M.Above j a x) :
    M.jBar j x (M.spark j x a) = M.spark j x (M.bar a) :=
  (M.jPre_bar j).map_germ x ha

theorem jBar_involutive (x a) : M.jBar j x (M.jBar j x a) = a := by
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  rw [jBar_spark ha, jBar_spark ha.bar, bar_bar]

theorem jBar_cup (x a b) :
    M.jBar j x (M.jCup j x a b) = M.jCup j x (M.jBar j x a) (M.jBar j x b) := by
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  obtain ⟨b,hb,rfl⟩ := M.exists_spark j b
  rw [jCup_spark ha hb, jBar_spark (ha.mul hb), jBar_spark ha, jBar_spark hb,
      jCup_spark ha.bar hb.bar, map_mul]

theorem jPre_open : (M.jPre j).IsMap j M.pre 0 id :=
  .mk₀ (fun _ _ => Above.here) (fun _ _ => Twins.here)
    (by intros; rfl) (by intros; rfl) (by intros; rw [jPre_d,id_eq,id_eq,pre_d])

/-- Restrict to the open space. -/
def jOpen : (M.jSh j).Map j M.deRham := (M.jPre_open j).map

theorem jOpen_linear : (M.jOpen j).Linear ℂ :=
  (M.jPre_open j).map_linear (by intros; rw [id_eq,id_eq])

variable {M j} in
theorem jOpen_spark {y} (ha : M.Above j a (j y)) :
    M.jOpen j y (M.spark j (j y) a) = M.germ y a :=
  (M.jPre_open j).map_germ y ha

theorem jOpen_bar (y a) :
    M.jOpen j y (M.jBar j (j y) a) = M.deRhamBar y (M.jOpen j y a) := by
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  rw [jBar_spark ha, jOpen_spark ha.bar, jOpen_spark ha, M.deRhamBar_germ ha.here]

theorem jOpen_cup (y a b) :
    M.jOpen j y (M.jCup j (j y) a b) = M.deRhamCup y (M.jOpen j y a) (M.jOpen j y b) := by
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  obtain ⟨b,hb,rfl⟩ := M.exists_spark j b
  rw [jCup_spark ha hb, jOpen_spark (ha.mul hb), jOpen_spark ha, jOpen_spark hb,
      M.deRhamCup_germ ha.here hb.here]

theorem jOpen_bijective (h : IsEmbedding j) : (M.jOpen j).Bijective := by
  intro y
  constructor
  · exact (M.jPre_open j).map_injective y fun _ _ he => (twins_here h y).mpr he
  · exact (M.jPre_open j).map_surjective y fun a ha =>
      ⟨a,(above_here h y).mpr ha,Pre.Rel.refl _⟩

theorem dR_above (a : M.dR) (x) : M.Above j a.val x :=
  .of_forall (M.dR_good a)

/-- Global smooth forms to sections. -/
def dRToJ : M.dR.Hom (M.jSh j).Γ :=
  Sheaf.Γ.lift (fun x => DG.Hom.mkZero
    (.mk' (fun a => M.spark j x a.val) fun _ _ => spark_add (M.dR_above ..) (M.dR_above ..))
    (.of_part fun _ _ => part_spark (M.dR_above ..) _)
    (fun a => d_spark (M.dR_above j a x)))
  (fun a x => (M.dR_above j a x).spark)

theorem dRToJ_apply (a x) : M.dRToJ j a x = M.spark j x a.val := rfl

theorem dRToJ_linear : (M.dRToJ j).Linear ℂ :=
  fun z a => Sheaf.Γ.ext fun x => spark_smul (M.dR_above j a x) z

theorem dRToJ_bijective : Function.Bijective (M.dRToJ j) := by
  constructor
  · intro a b e
    exact M.dR_ext (twins_all.mp fun x =>
      (spark_eq (M.dR_above j a x) (M.dR_above j b x)).mp (DFunLike.congr_fun e x))
  · intro s
    obtain ⟨a,_,h⟩ := (M.jPre_glues j).global s
    exact ⟨⟨a,above_all.mp fun x => (h x).1⟩, Sheaf.Γ.ext fun x => (h x).2⟩

theorem dRToJ_open (a) : (M.jOpen j).Γ (M.dRToJ j a) = M.dRToΓ a :=
  Sheaf.Γ.ext fun y => jOpen_spark (M.dR_above j a (j y))

theorem jOpen_Γ_bijective : Function.Bijective (M.jOpen j).Γ := by
  have h : (M.jOpen j).Γ ∘ M.dRToJ j = M.dRToΓ := funext (M.dRToJ_open j)
  exact (Function.Bijective.of_comp_iff _ (M.dRToJ_bijective j)).mp
    (h.symm ▸ M.dRToΓ_bijective)

theorem dRToJ_cup (a b) :
    M.dRToJ j (a*b) = (M.jCup j).Γ (M.dRToJ j a) (M.dRToJ j b) :=
  Sheaf.Γ.ext fun x => (jCup_spark (M.dR_above j a x) (M.dR_above j b x)).symm

theorem dRToJ_bar (a) : M.dRToJ j (M.dRBar a) = (M.jBar j).Γ (M.dRToJ j a) :=
  Sheaf.Γ.ext fun x => (jBar_spark (M.dR_above j a x)).symm

section
variable (P : Stage X) (s : M.Smooth P j)

include s in
theorem jPre_plain : P.pre.IsMap (.id X) (M.jPre j) 0 (M.pull P j) :=
  .mk₀ (fun _ _ h => Good.above h (.of_forall s))
    (fun _ _ h => by
      rw [pre_null] at h
      rw [jPre_null]
      simpa using h.twins (M := M) (j := j))
    (map_add _) (fun _ _ => M.pull_part ..)
    (fun _ _ h => (M.jPre_rel j).mpr (Good.d_above h (.of_forall s)))

/-- Ordinary smooth forms downstairs yield jSh. -/
def jPlain : P.deRham.Hom (M.jSh j) := (M.jPre_plain j P s).map

theorem jPlain_linear : (M.jPlain j P s).Linear ℂ :=
  (M.jPre_plain j P s).map_linear (by intros; rw [map_smul])

theorem jPlain_germ {a} (ha : P.Good a x) :
    M.jPlain j P s x (P.germ x a) = M.spark j x (M.pull P j a) :=
  (M.jPre_plain j P s).map_germ x ha

theorem jPlain_cup (x a b) :
    M.jPlain j P s x (P.deRhamCup x a b) =
    M.jCup j x (M.jPlain j P s x a) (M.jPlain j P s x b) := by
  obtain ⟨a,ha,rfl⟩ := P.exists_germ a
  obtain ⟨b,hb,rfl⟩ := P.exists_germ b
  rw [P.deRhamCup_germ ha hb, M.jPlain_germ j P s (ha.mul hb),
      M.jPlain_germ j P s ha, M.jPlain_germ j P s hb,
      jCup_spark (ha.above (.of_forall s)) (hb.above (.of_forall s)), map_mul]

theorem jPlain_one (x) : M.jPlain j P s x (P.germ x 1) = M.spark j x 1 := by
  rw [M.jPlain_germ j P s P.good_one, map_one]

theorem jPlain_open : (M.jOpen j).comp (M.jPlain j P s) = M.deRhamPull P s := by
  ext y a
  obtain ⟨a,ha,rfl⟩ := P.exists_germ a
  change P.Good a (j y) at ha
  change M.jOpen j y (M.jPlain j P s (j y) (P.germ (j y) a)) = _
  rw [M.jPlain_germ j P s ha, jOpen_spark (ha.above (.of_forall s)), M.deRhamPull_germ P s ha]

end

structure JSquare (N : Stage W) (k : CMap W Z) (f : CMap X Z) (q : Y → W) : Prop where
  smooth : M.Smooth N q
  comm : ∀ y, k (q y) = f (j y)

namespace JSquare

theorem identity : M.JSquare j M j (.id X) (fun y => y) :=
  ⟨M.smooth_id,fun _ => rfl⟩

variable {M j} {N : Stage W} {k : CMap W Z} {f : CMap X Z} {q : Y → W}
variable (h : M.JSquare j N k f q)

include h

theorem square : k.comp h.smooth.cmap = f.comp j :=
  CMap.ext h.comm

theorem tendsto (x) : Tendsto q (j.up x) (k.up (f x)) :=
  CMap.tendsto_square h.comm (f.continuous.continuousAt)

theorem above {a} (ha : N.Above k a (f x)) :
    M.Above j (M.pull N q a) x :=
  ha.pull (h.tendsto x) (.of_forall h.smooth)

theorem pre : (N.jPre k).IsMap f (M.jPre j) 0 (M.pull N q) :=
  .mk₀ (fun _ _ => h.above)
    (fun x _ ha => by rw [jPre_null] at *; simpa using ha.pull (N := M) (h.tendsto x))
    (map_add _) (fun _ _ => M.pull_part ..)
    (fun x _ ha => (M.jPre_rel j).mpr (Above.d_pull ha (h.tendsto x) (.of_forall h.smooth)))

def map : (N.jSh k).Map f (M.jSh j) := h.pre.map

theorem linear : h.map.Linear ℂ := h.pre.map_linear (by intros; rw [map_smul])

theorem on_spark {a} (ha : N.Above k a (f x)) :
    h.map x (N.spark k (f x) a) = M.spark j x (M.pull N q a) := h.pre.map_germ x ha

theorem cup (x a b) :
    h.map x (N.jCup k (f x) a b) = M.jCup j x (h.map x a) (h.map x b) := by
  obtain ⟨a,ha,rfl⟩ := N.exists_spark k a
  obtain ⟨b,hb,rfl⟩ := N.exists_spark k b
  rw [jCup_spark ha hb, h.on_spark (ha.mul hb), h.on_spark ha,
      h.on_spark hb, jCup_spark (h.above ha) (h.above hb), map_mul]

theorem bar (x a) : h.map x (N.jBar k (f x) a) = M.jBar j x (h.map x a) := by
  obtain ⟨a,ha,rfl⟩ := N.exists_spark k a
  rw [jBar_spark ha, h.on_spark ha.bar, h.on_spark ha, jBar_spark (h.above ha), pull_bar]

theorem natural :
    ((M.deRhamPull N h.smooth).comp (N.jOpen k)).rebase h.square =
    (M.jOpen j).comp h.map := by
  refine Pre.rebase_eq _ _ _ fun y a ha => ?_
  change N.Above k a (k (q y)) at ha
  have hb : N.Above k a (f (j y)) := by rwa [← h.comm]
  change M.deRhamPull N h.smooth y (N.jOpen k (q y) (N.spark k _ a)) =
    M.jOpen j y (h.map (j y) (N.spark k _ a))
  rw [jOpen_spark ha,M.deRhamPull_germ N h.smooth ha.here, h.on_spark hb,
      jOpen_spark (h.above hb)]

theorem global_map (a) :
    h.map.Γ (N.dRToJ k a) = M.dRToJ j (M.dRPull N h.smooth a) :=
  Sheaf.Γ.ext fun x => h.on_spark (N.dR_above k a (f x))

theorem congr {f' q'} (h' : M.JSquare j N k f' q') (e : f = f') (a : q = q') :
    h.map.rebase e = h'.map := by subst f'; subst q'; rfl

omit h in
theorem map_identity : (identity M j).map = (M.jSh j).id := by
  ext x a
  obtain ⟨a,ha,rfl⟩ := M.exists_spark j a
  rw [(identity M j).on_spark ha, pull_id]; rfl

variable {Z' W' : Type} [TopologicalSpace Z'] [TopologicalSpace W']
    {N' : Stage W'} {k' : CMap W' Z'} {f' : CMap Z Z'} {q' : W → W'}
    (h' : N.JSquare k N' k' f' q')

include h' in
theorem trans : M.JSquare j N' k' (f'.comp f) (fun y => q' (q y)) :=
  ⟨h.smooth.trans h'.smooth,fun y => by rw [h'.comm, h.comm]⟩

theorem map_trans : (h.trans h').map = h.map.comp h'.map := by
  ext x a
  obtain ⟨a,ha,rfl⟩ := N'.exists_spark k' a
  rw [(h.trans h').on_spark ha]
  change _ = h.map x (h'.map (f x) (N'.spark k' (f' (f x)) a))
  rw [h'.on_spark ha, h.on_spark (h'.above ha), h.smooth.pull_pull h'.smooth]

end JSquare

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
