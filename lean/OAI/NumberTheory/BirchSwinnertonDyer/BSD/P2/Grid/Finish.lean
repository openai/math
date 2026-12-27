module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.FullSeries
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OpsAssembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Entropy.Trays.FeatureBit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Lamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Engine.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HomogeneousRate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric

/-!
# Entropy inequality, applied on the grid
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open _root_.CategoryTheory CategoryTheory Subobject Ops SharedCat Spectrum Entropy

namespace Lamp

variable {I K : Type} [Fintype I] [Fintype K] {P : Presentation (Coord I K)}
  {pens : K → Pencil} {T : Teich P pens} {Q : Probe.{0}} {s : Output P Q}
  (L : Lamp T s) (i : I) [DecidableEq (Coord I K)]
  [Length.Complete (LengthInf.Fin Q.RAb)] (D : Winter Q.RAb pens)

variable (k : K) (x : (pens k).Point)

def kit (q) := L.atlas.kit D (L.wide i q)

def jet : L.Plan i :=
  fun q J ↦ (L.kit i D q).jet (L.axisModel i q J) (L.p i q) k x

lemma val (q J t) :
    (L.jet i D k x).val q J t = D.level (L.engine i q J)
      (Atlas.height_low (L.p i q)) (L.wide i q) k x t :=
  L.atlas.cut ..

lemma product (q r J N t t') :
    s.ray.Product ((L.jet i D k x).val q J t) ((L.jet i D k x).val r N t')
      ((L.jet i D k x).val (q+r) (J+N) (t+t')) := by
  rw [val,val,val,Coupling.iff]
  simp only [a_add]
  exact D.product (L.pairing i q r J N) _ _ _ _ _
    (by simp [Atlas.heightPole,p,L.x_add,add_smul]) k x t t'

lemma size (q J t) (e : Term (Marker pens)) (z)
    (h : ∀ (X : Q.RAb) (M : Realization P (axis i) X),
      let g := (L.kit i D q).leaf M (L.p i q)
      (g (.jet k x)).level t = (e.eval g).level z) :
    rsize ((L.jet i D k x).val q J t) =
      (L.axisModel i q J).density * area (L.a i q) *
      reference default pens (L.a i q) (L.x i q) e z := by
  rw [Plan.val,jet,← JetKit.leaf_jet,h,← UnderRoof.size_eq,
    (L.kit i D q).law _ _ default,width_p]

variable [∀ k, (pens k).IsArith]

lemma scale (r q J t) :
    rsize ((L.jet i D k x).val (r*q) (r • J) (r.r*t)) =
      rsize ((L.jet i D k x).val q J t) := by
  let e : Term (Marker pens) := .atom (.jet k x)
  have h : reference default pens (L.a i (r*q)) (L.x i (r*q)) (e.scale r.r⁻¹) t =
      r.r * reference default pens (L.a i q) (L.x i q) e t := by
    rw [a_mul,x_mul]
    exact reference_scale _ _ (L.wide i q) _ e t _ r.prop
  rw [L.size i D k x q J t e t (by intros; rfl),
    L.size i D k x _ _ _ (e.scale r.r⁻¹) t (by
      intro _ _ _
      rw [Term.eval,Score.level_scale _ (inv_pos.mpr r.pos),div_inv_eq_mul,mul_comm t]; rfl),
    h,← mul_assoc,L.factor_scale]

omit [∀ k, (pens k).IsArith] in
lemma jet_move {q r J N f} (m : Trays.Move s.ray J N f) (le : q ≤ r) (t) :
    push f ((L.jet i D k x).val q J t) ≤ (L.jet i D k x).val r N t :=
  L.atlas.pushJet _ D (L.wide i q) (L.p_mono i le) (L.a_mono i le)
    (L.link i m le) k x t

lemma valid : Valid (L.jet i D k x) where
  nonneg q J := by rw [jet]; exact ((L.kit i D q).jet_bounds (L.axisModel i q J) (L.p i q) k x).1
  bounded q J := by rw [jet]; exact (L.kit i D q).bounded_jet (L.axisModel i q J) (L.p i q) k x
  move m le := L.jet_move i D k x m le
  product := L.product i D k x
  scale := L.scale i D k x

variable (J : Span)

def Tells (v : Score (UnderRoof (L.roof i 1 J))) :=
  Readable (L.trays.read 1 J) (recast (L.roof_eq i 1 J) v)

section
omit [∀ k, (pens k).IsArith]

lemma tells_leaf (z : L.trays.Leaf) (v)
    (h : z.flag 1 J = recast (L.roof_eq i 1 J) v) :
    L.Tells i J v := by
  rw [Tells,← h]
  exact Readable.atom (L.trays.read 1 J) z

lemma tells_plan (v : L.Plan i) (h : Valid v) :
    L.Tells i J (v 1 J) :=
  L.tells_leaf i J h.leaf _ (h.leaf_one _)

lemma tells_zero : L.Tells i J 0 := by
  have e {R S : Roof s.X} (h : R = S) : recast h 0 = 0 := by cases h; rfl
  rw [Tells,e]
  exact Readable.const _ 0

end

lemma carry (m : Query pens) :
    L.Tells i J ((L.kit i D 1).query (L.axisModel i 1 J) (L.p i 1) m) := by
  rcases m with ((_ | _) | d)
  · rename_i d
    rw [JetKit.query]
    by_cases hd : d.IsPin ∧ 0 < d
    · rw [JetKit.leaf_pin _ _ _ hd]
      exact L.tells_plan i J _ (L.valid_pole i hd.2)
    rw [JetKit.leaf_invalid _ _ _ hd]
    exact L.tells_zero i J
  · rename_i k x
    rw [JetKit.query,JetKit.leaf_jet]
    exact L.tells_plan i J _ (L.valid i D k x)
  · rw [JetKit.query]; exact L.tells_plan i J _ (L.valid_pole i d.prop)

lemma entropy_scaled :
    EntropyLaw ((L.atlas.almanac D).flags (s.realization J) (L.scaled 1)) :=
  (L.trays.entropy 1 J).inherit (fun z ↦ L.carry z.1 D J z.2)

lemma entropy :
    EntropyLaw ((L.atlas.almanac D).flags (s.realization J) L.page) :=
  L.entropy_scaled D J

end Lamp

public theorem finish {K : Type} [Fintype K] {pens : K → Pencil} {table : PairTable}
    [∀ k, (pens k).IsArith] (full : ∀ k, (pens k).IsFull)
    (has : Assembly.{0,1} pens table) :
    FullGrid pens table := by
  intro I _ _ _
  obtain ⟨P,T,g,Q,_,⟨s⟩⟩ := has I
  obtain ⟨J,h⟩ := Output.has_density (Fintype.card (Coord I K)) Fintype.card_pos
  classical
  let atlas (C : Type 1) [Category.{0} C] : Atlas C T := ⟨_,g⟩
  refine ⟨P,T.toArithmetic,g, fun C _ _ _ _ _ _ ↦
    (atlas C).almanac (Engine.winter C full),
    Q.RAb,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    s.X,s.realization J,h,fun π ↦ ?_⟩
  let L : Lamp T s := ⟨atlas Q.RAb,π⟩
  exact L.entropy _ J

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
