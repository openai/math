module

public import OAI.NumberTheory.Langlands.AG.ECy.CapGraph
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.AG.EulerAt

/-!
# Pairing cycle probes with line classes

A real functional on étale cycles can be paired also with a line
class by applying the Chern cut before the functional.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
namespace Cup

open Space GD

variable {k : Type} [Field k] [ChowBM k] [ChartChow k] [Biv (Space k)]
variable {X Y : Space k} {H : GD X} {I : GD Y} {m n : ℤ} {f : Y ⟶ X}

/-- Real functional on cycles in all dimensions. -/
abbrev Probe (X : Space k) := ∀ n : ℤ, ECy X n →ₗ[ℚ] ℝ

namespace Probe

def single (g : ECy X n →ₗ[ℚ] ℝ) : Probe X :=
  fun i => if e : n = i then e ▸ g else 0

omit [Biv (Space k)] in
@[simp] lemma single_eq (g : ECy X n →ₗ[ℚ] ℝ) : single g n = g := by
  simp [single]

def pull (f : Y ⟶ X) : Probe X →ₗ[ℝ] Probe Y where
  toFun φ n := (φ n).comp (ECy.push f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [ChartedAPI k] [ChartChowAPI k]

lemma pull_comp (hf : PQPProper f) {Z : Space k} {g : Z ⟶ Y}
    (hg : PQPProper g) (φ : Probe X) :
    pull (g ≫ f) φ = pull g (pull f φ) := by
  ext n z
  change φ _ (ECy.push _ z) = _
  rw [ECy.push_comp hg hf]
  rfl

variable [Orientation k] [ChernAPI k]

lemma c1_graph (L : QC.Line X) (z : ECy X n) (hm : n = m+1) :
    ECy.CapGraph (c1 L) z (ECy.cap (c1 L) m z) :=
  ECy.cap_id_graph ((show n - m = 1 by omega) ▸ c1_degree L) z

lemma cap_c1_push (hf : PQPProper f) (L : QC.Line X) (z : ECy Y n) (hm : n = m+1) :
    ECy.cap (c1 L) m (ECy.push f z) = ECy.push f (ECy.cap (c1 (L.pull f)) m z) := by
  apply (c1_graph _ _ hm).unique_id
  apply ECy.CapGraph.push (.of_isIso _) hf (.id_vert f)
  have h := c1_graph (L.pull f) z hm
  rw [← A.pull_apply, ← c1_pull]
  exact h

def hitLine (φ : Probe X) (L : QC.Line X) : Probe X :=
  fun n => (φ (n-1)).comp (ECy.cap (c1 L) (n-1))

lemma hitLine_mul (φ : Probe X) (L M : QC.Line X) :
    hitLine φ (L.mul M) = hitLine φ L + hitLine φ M := by
  ext n z
  have e : n = (n-1)+1 := by omega
  have q := (c1_graph (L.mul M) z e).unique_id
    (b' := ECy.cap (c1 L) (n-1) z + ECy.cap (c1 M) (n-1) z)
    (by rw [c1_mul]; exact (c1_graph _ _ e).add_op (c1_graph _ _ e))
  change φ _ (ECy.cap _ _ z) = _
  rw [q,map_add]
  rfl

def hitPic (φ : Probe X) : EPic H →+ Probe X :=
  AddMonoidHom.mk' (EPic.lift (fun L => hitLine φ L.val) (fun L M e => by
    have c : c1 L.val = c1 M.val := c1_iso ((EQC.forget H).mapIso e)
    unfold hitLine
    rw [c])) (by
      intro x y
      induction x with | cls L =>
      induction y with | cls M =>
      rw [← ELine.cls_mul, EPic.lift_cls, EPic.lift_cls, EPic.lift_cls]
      exact hitLine_mul φ L.val M.val)

/-- Precompose with action of a line class. -/
def hit (φ : Probe X) : H.lineR →ₗ[ℝ] Probe X :=
  RealCoeff.lift (hitPic φ)

lemma hit_cl (φ : Probe X) (L : ELine H) :
    hit φ (RealCoeff.of L.cls) = hitLine φ L.val := by
  rw [hit, RealCoeff.lift_of]
  rfl

lemma pull_hit (hf : PQPProper f) (F : Map I H f) (φ : Probe X) (x : H.lineR) :
    pull f (hit φ x) = hit (pull f φ) (linePull F x) := by
  induction x using RealCoeff.inductionOn with
  | of' x =>
    induction x with | cls L =>
    have e : linePull F (RealCoeff.of L.cls) = RealCoeff.of (L.pull F).cls :=
      linePull_tmul F 1 _
    rw [hit_cl, e, hit_cl]
    ext n z
    change φ _ (ECy.cap _ _ (ECy.push f z)) = _
    rw [cap_c1_push hf L.val z (by omega)]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | smul u x h => rw [map_smul,map_smul,h,map_smul,map_smul]

def hits (φ : Probe X) : List H.lineR → Probe X
  | [] => φ
  | a :: ls => hit (hits φ ls) a

lemma pull_hits (hf : PQPProper f) (F : Map I H f) (φ : Probe X) (ls : List H.lineR) :
    pull f (hits φ ls) = hits (pull f φ) (ls.map (linePull F)) := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [hits,pull_hit hf F,ih,List.map_cons,hits]

omit [Orientation k] [ChernAPI k] in
lemma cap_one (z : ECy X n) : ECy.cap (1 : A X) n z = z := by
  apply ECy.ext
  intro U u hu
  have := hu.good
  rw [ECy.cap_id_graph (by rw [sub_self]; exact Op.HasDegree.one _) z hu (.id_vert u),
    A.one_def, Op.unit_act]

omit [Orientation k] [ChernAPI k] in
lemma cap_mul (hx : Charted X) {a b : A X} {d : ℤ}
    (ha : a.HasDegree (n - m)) (hb : b.HasDegree (m - d)) (z : ECy X n) :
    ECy.cap (a * b) d z = ECy.cap b d (ECy.cap a m z) := by
  have e := ha.mul hb
  rw [show n - m + (m - d) = n - d by omega] at e
  apply (ECy.cap_id_graph e z).unique_id
  rw [mul_comm,A.mul_def]
  exact ECy.CapGraph.thenAs hx hx hx (.of_isIso _) (.of_isIso _)
    (ECy.cap_id_graph ha _) (ECy.cap_id_graph hb _) _

omit [ChartChow k] [ChartedAPI k] [ChartChowAPI k] in
lemma degree_prod (ls : List (ELine H)) :
    (ls.map (fun L => c1 L.val)).prod.HasDegree ls.length := by
  induction ls with
  | nil => simpa using Op.HasDegree.one X
  | cons L ls ih => simpa [add_comm] using (c1_degree L.val).mul ih

lemma hits_ELine (hx : Charted X) (φ : Probe X)
    (ls : List (ELine H)) (hm : n = m + ls.length) (z : ECy X n) :
    hits φ (ls.map (fun L => RealCoeff.of L.cls)) n z =
      φ m (ECy.cap (ls.map (fun L => c1 L.val)).prod m z) := by
  induction ls generalizing n with
  | nil =>
      have e : n = m := by simpa using hm
      clear hm; subst n
      rw [List.map_nil,hits,List.map_nil,List.prod_nil,cap_one]
  | cons L ls ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hm
      have e : n - 1 - m = ls.length := by omega
      rw [List.map_cons,List.map_cons,hits,hit_cl,List.prod_cons,
        cap_mul (m := n-1) hx (by rw [sub_sub_cancel]; exact c1_degree _) (by rw [e]; exact degree_prod _)]
      exact ih (by omega) _

variable [CycleAPI k] [FlatAPI k] [EulerAPI k] [CarrierAPI k]

lemma cap_cut (hx : Charted X) (hy : Charted Y) (hf : ClosedImm f)
    (D : Stroke H) (hs : D.zeros ⊆ Set.range (ptMap f)) (hm : n = m+1)
    {z : ECy X n} {w : ECy Y m} (hw : ECy.CapGraph (eulerAt D.s f) z w) :
    ECy.cap (c1 D.L.val) m z = ECy.push f w := by
  apply (c1_graph _ _ hm).unique_id
  have h := hw.post hx hx hy (.of_isIso (𝟙 X))
    (.of_closedImm hy hx hf) (Category.comp_id f)
  rw [eulerAt_top D.L.isLine D.s hf.carries hs] at h
  exact h

lemma hit_cut (hx : Charted X) (hy : Charted Y) (hf : ClosedImm f)
    (D : Stroke H) (hs : D.zeros ⊆ Set.range (ptMap f)) (hm : n = m+1)
    (φ : Probe X) {z : ECy X n} {w : ECy Y m}
    (hw : ECy.CapGraph (eulerAt D.s f) z w) :
    hit φ D.cl n z = pull f φ m w := by
  obtain rfl : m = n-1 := by omega
  rw [Stroke.cl,hit_cl]
  change φ _ (ECy.cap _ _ z) = _
  rw [cap_cut hx hy hf D hs hm hw]
  rfl

end Probe
end Cup
end OAI.NumberTheory.Langlands.AG
