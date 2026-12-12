module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.ExtendedPlane
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalSubgroups

/-!
# Jacobi group

Subgroup of the larger symplectic similitude group; precisely the elements
preserving the top coordinate. Explicit coordinates `pack v z g` for its
elements.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri

lemma separating {v w} (h : ∀ u, S.E v u = S.E w u) : v = w := by
  by_contra hn
  obtain ⟨u,hu⟩ := S.nondeg (sub_ne_zero.mpr hn)
  rw [map_sub,LinearMap.sub_apply,h,sub_self] at hu
  exact hu rfl

lemma of_sim (f : Module.End ℂ (n → ℂ)) (c : ℂˣ)
    (h : ∀ v w, S.E (f v) (f w) = (c:ℂ)*S.E v w) :
    ∃ g : S.G, run g.val = f ∧ S.m g = c := by
  have hf : Function.Injective f := by
    intro v w e
    exact S.separating (fun u => mul_left_cancel₀ c.ne_zero
      (by rw [← h, ← h, e]))
  have : S.Sim (ofInj f hf) c := by
    intro v w
    rw [run_ofInj,h]
  exact ⟨⟨_,S.mem_G.mpr ⟨_,this⟩⟩, run_ofInj hf, S.sim_m_iff.mp this⟩

/-- Jacobi group. -/
@[instance_reducible] def J : QGrp where
  n := Three n
  sub := {
    carrier := {a | a ∈ S.big.G.sub ∧ ∀ w, topC (run a w) = topC w}
    one_mem' := ⟨Subgroup.one_mem _, fun w => by rw [run_one]⟩
    mul_mem' := by
      rintro _ _ ⟨ha,h⟩ ⟨hb,k⟩
      exact ⟨Subgroup.mul_mem _ ha hb, fun w => by rw [run_mul,h,k]⟩
    inv_mem' := by
      rintro a ⟨ha,h⟩
      exact ⟨Subgroup.inv_mem _ ha, fun w => by rw [← h, run_mul_inv]⟩ }
  closed := by
    apply S.big.G.closed.inter (t := {a | ∀ w, topC (run a w) = topC w})
    rw [ofPred_forall]
    exact zClosed_iInter fun _ =>
      (top_regular.comp (run_regular regular_id regular_const)).zClosed_eq regular_const
  rational := by
    rintro σ hσ a ⟨ha,h⟩
    refine ⟨S.big.G.rational σ hσ ha, fun w => ?_⟩
    rw [← twist_twist_symm σ w, ← twist_run]
    exact congrArg σ (h _)

lemma mem_J (a) :
    a ∈ S.J.sub ↔ a ∈ S.big.G.sub ∧ ∀ w, topC (run a w) = topC w := Iff.rfl

lemma top_run (j : S.J) (w) : topC (run j.val w) = topC w := j.property.2 w

/-- Inclusion into big group. -/
def emb : S.J.Hom S.big.G where
  hom := Subgroup.inclusion (fun _ h => h.1)
  regular := regular_subtype_val.subtype_mk _
  gal _ _ := rfl

lemma emb_val (j) : (S.emb j).val = j.val := rfl

/-- Multiplier. -/
def mj : S.J →* ℂˣ := S.big.m.comp S.emb.hom

lemma mj_regular : Regular S.mj := S.big.m_regular.comp S.emb.regular

lemma mj_gal (σ j) : S.mj (S.J.gal σ j) = twist σ (S.mj j) :=
  S.big.m_gal σ (S.emb j)

lemma sim_mj (j : S.J) : S.big.Sim j.val (S.mj j) := S.big.sim_m (S.emb j)

def build (v : n → ℂ) (z : ℂ) (g : S.G) : Module.End ℂ (Three n → ℂ) where
  toFun w :=
    tri (topC w)
      (topC w • v + run g.val (midC w))
      (z * topC w + S.E v (run g.val (midC w)) + (S.m g:ℂ)*botC w)
  map_add' := by
    intros
    simp [add_smul,mul_add]
    constructor <;> abel
  map_smul' := by
    intros
    simp [smul_add,smul_smul]
    ring

lemma build_tri (v z g x w y) :
    S.build v z g (tri x w y) =
    tri x (x • v + run g.val w) (z*x + S.E v (run g.val w) + (S.m g:ℂ)*y) := rfl


lemma exists_pack (v z g) :
    ∃ j : S.J, run j.val = S.build v z g ∧ S.mj j = S.m g := by
  obtain ⟨a,ha,h⟩ := S.big.of_sim (S.build v z g) (S.m g) (by
    intro a b
    induction a using casesTri with | _ x w y =>
    induction b using casesTri
    rw [build_tri, build_tri, big_E, big_E]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,S.alt,S.skew (run g.val w) v]
    rw [S.sim_m g]
    ring)
  · have hj : a.val ∈ S.J.sub := ⟨a.property,fun w => by rw [ha]; rfl⟩
    exact ⟨⟨_,hj⟩,ha,h⟩

/-- Parametrization of J. -/
def pack (v : n → ℂ) (z : ℂ) (g : S.G) : S.J := (S.exists_pack v z g).choose

lemma run_pack (v z g x w y) :
    run (S.pack v z g).val (tri x w y) =
    tri x (x • v + run g.val w) (z*x + S.E v (run g.val w) + (S.m g:ℂ)*y) := by
  rw [pack,(S.exists_pack v z g).choose_spec.1]
  rfl

lemma mj_pack (v z g) : S.mj (S.pack v z g) = S.m g :=
  (S.exists_pack v z g).choose_spec.2

lemma pack_regular {X : Type} [Preaffine X] [Affine X]
    {v : X → n → ℂ} {z : X → ℂ} {g : X → S.G}
    (hv : Regular v) (hz : Regular z) (hg : Regular g) :
    Regular (fun x => S.pack (v x) (z x) (g x)) := by
  suffices Regular (fun x => (S.pack (v x) (z x) (g x)).val) from this.subtype_mk _
  refine regular_run fun w => ?_
  induction w using casesTri
  simp_rw [S.run_pack]
  exact tri_regular regular_const
    ((regular_const.smul hv).add (run_regular hg.subtype_val regular_const))
    (((hz.mul regular_const).add (S.E_regular hv (run_regular hg.subtype_val regular_const))).add
      ((S.m_regular.comp hg).units_val.mul regular_const))

lemma pack_one : S.pack 0 0 1 = 1 := by
  refine run_ext_sub fun w => ?_
  induction w using casesTri
  simp [S.run_pack, run_one]

lemma pack_mul (v z g v' z' g') :
    S.pack v z g * S.pack v' z' g' =
      S.pack (v + run g.val v') (z + S.E v (run g.val v') + (S.m g:ℂ)*z') (g*g') := by
  refine run_ext_sub fun w => ?_
  induction w using casesTri
  simp [run_mul, S.run_pack, smul_add, add_assoc]
  rw [S.sim_m g]
  congr 1
  ring

lemma pack_gal (σ v z g) :
    S.J.gal σ (S.pack v z g) = S.pack (twist σ v) (σ z) (S.G.gal σ g) := by
  suffices ∀ w, twist σ (run (S.pack v z g).val w) =
      run (S.pack (twist σ v) (σ z) (S.G.gal σ g)).val (twist σ w) by
    refine run_ext_sub fun w => ?_
    change run (twist σ _) w = _
    rw [← twist_twist_symm σ w, ← twist_run, this]
  intro w
  induction w using casesTri with | _ x w y =>
  have e : twist σ (x • v) = σ x • twist σ v := funext fun _ => map_mul σ _ _
  rw [S.run_pack,twist_tri,twist_tri,S.run_pack,S.m_gal,
      twist_add,e,map_add,map_add,map_mul,map_mul,← S.rat,twist_run]
  rfl

def V (j : S.J) := midC (run j.val (tri 1 0 0))

def Z (j : S.J) := botC (run j.val (tri 1 0 0))

lemma V_regular : Regular S.V :=
  mid_regular.comp (run_regular regular_subtype_val regular_const)

lemma Z_regular : Regular S.Z :=
  bot_regular.comp (run_regular regular_subtype_val regular_const)

lemma V_pack (v z g) : S.V (S.pack v z g) = v := by simp [V,S.run_pack]

lemma Z_pack (v z g) : S.Z (S.pack v z g) = z := by simp [Z,S.run_pack]


lemma pair_tri (j : S.J) (x v y z w t) :
    S.E (midC (run j.val (tri x v y))) (midC (run j.val (tri z w t))) +
      (botC (run j.val (tri x v y))*z - x*botC (run j.val (tri z w t))) =
    (S.mj j:ℂ) * (S.E v w + (y*z - x*t)) := by
  have h := S.sim_mj j (tri x v y) (tri z w t)
  have e (a b) : S.big.E a b = S.E (midC a) (midC b) +
      (botC a * topC b - topC a * botC b) := rfl
  rw [e, S.top_run, S.top_run] at h
  exact h

lemma exists_mid (j : S.J) :
    ∃ g : S.G, (∀ v, run g.val v = midC (run j.val (tri 0 v 0))) ∧ S.m g = S.mj j := by
  let i : (n → ℂ) →ₗ[ℂ] (Three n → ℂ) :=
    { toFun := fun v => tri 0 v 0
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let f : Module.End ℂ (n → ℂ) := midC.comp ((run j.val).comp i)
  obtain ⟨g,e,h⟩ := S.of_sim f (S.mj j) (fun v w => by simpa using! S.pair_tri j 0 v 0 0 w 0)
  exact ⟨g,fun _ => by rw [e]; rfl,h⟩

def middle (j : S.J) : S.G := (S.exists_mid j).choose

lemma run_middle (j v) : run (S.middle j).val v = midC (run j.val (tri 0 v 0)) :=
  (S.exists_mid j).choose_spec.1 v

lemma m_middle (j) : S.m (S.middle j) = S.mj j :=
  (S.exists_mid j).choose_spec.2

lemma middle_pack (v z g) : S.middle (S.pack v z g) = g :=
  run_ext_sub fun w => by simp [S.run_middle, S.run_pack]


lemma run_topFree (j : S.J) (v y) :
    run j.val (tri 0 v y) = tri 0 (run (S.middle j).val v)
      (S.E (S.V j) (run (S.middle j).val v) + (S.mj j:ℂ)*y) := by
  have mid : midC (run j.val (tri 0 v y)) = run (S.middle j).val v := by
    refine S.separating fun u => ?_
    obtain ⟨w,rfl⟩ := (run_bij (S.middle j).val).2 u
    rw [S.sim_m, S.m_middle, S.run_middle]
    simpa using S.pair_tri j 0 v y 0 w 0
  have bot := S.pair_tri j 1 0 0 0 v y
  rw [mid,map_zero,LinearMap.zero_apply,← V] at bot
  rw [← tri_eta (run j.val (tri 0 v y)), S.top_run, top_tri, mid, tri_eq]
  refine ⟨rfl,rfl,?_⟩
  linear_combination -bot

lemma pack_eta (j) : S.pack (S.V j) (S.Z j) (S.middle j) = j := by
  have e : run j.val (tri 1 0 0) = tri 1 (S.V j) (S.Z j) := by
    rw [← tri_eta (run j.val (tri 1 0 0)), S.top_run]
    rfl
  refine run_ext_sub fun w => ?_
  induction w using casesTri with | _ x v y =>
  rw [S.run_pack, S.m_middle,
      show tri x v y = x • tri 1 0 0 + tri 0 v y by simp,
      map_add, map_smul, S.run_topFree, e, tri_smul, tri_add, mul_one, add_zero]
  congr 1
  ring


@[elab_as_elim] lemma casesPack {S : Seed n} {motive : S.J → Prop} (j : S.J)
    (h : ∀ v z g, motive (S.pack v z g)) : motive j :=
  S.pack_eta j ▸ h _ _ _

open scoped QGrp

/-- Projection onto small GSp. -/
def P : S.J.Hom S.G where
  hom := {
    toFun := S.middle
    map_one' := by rw [← S.pack_one, S.middle_pack]
    map_mul' := by
      intro a b
      induction a using casesPack
      induction b using casesPack
      rw [S.pack_mul,S.middle_pack,S.middle_pack,S.middle_pack]
  }
  regular := by
    suffices Regular (fun j => (S.middle j).val) from this.subtype_mk _
    refine regular_run fun w => ?_
    simp_rw [S.run_middle]
    exact mid_regular.comp (run_regular regular_subtype_val regular_const)
  gal := by
    intro σ j
    change S.middle _ = S.G.gal σ (S.middle j)
    induction j using casesPack
    rw [S.pack_gal, S.middle_pack, S.middle_pack]

lemma P_pack (v z g) : S.P (S.pack v z g) = g := S.middle_pack ..

lemma m_P (j) : S.m (S.P j) = S.mj j := S.m_middle _

lemma repack (j) : S.pack (S.V j) (S.Z j) (S.P j) = j := S.pack_eta _

lemma pack_eq (v z g v' z' g') :
    S.pack v z g = S.pack v' z' g' ↔ v = v' ∧ z = z' ∧ g = g' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  simpa only [S.V_pack,S.Z_pack,S.P_pack] using
    And.intro (congrArg S.V h) (And.intro (congrArg S.Z h) (congrArg S.P.hom h))

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
