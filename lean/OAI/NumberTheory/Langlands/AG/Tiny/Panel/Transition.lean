module

public import OAI.NumberTheory.Langlands.AG.Tiny.Divide
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions

/-! # Transition error quadratic -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal hiding pull pull_comp
namespace Panel

variable {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
variable (P : Panel z L s) (E : Edge I z L s) (i : ι) {S T : Space k}

def sc {M : QC X} (r : (unit X).Sec) (v : M.Sec) : M.Sec := v.map (r.scaleEnd _)

lemma sc_map {M N : QC X} (r : (unit X).Sec) (v : M.Sec) (f : M ⟶ N) :
    (sc r v).map f = sc r (v.map f) :=
  Sec.ext fun _ x => f.app_smul x _ _

lemma sc_tensor {M N : QC X} (r : (unit X).Sec) (v : M.Sec) (w : N.Sec) :
    (sc r v).tensor w = v.tensor (sc r w) :=
  Sec.ext fun _ _ => (TensorProduct.tmul_smul _ _ _).symm

section

variable {b : T ⟶ Z} {a : T ⟶ P.U}

def through (h : b ≫ z = a ≫ P.a) : unit T ≅ ((L i).pull b).sheaf :=
  (pull (pb.lift _ _ h)).mapIso (P.frame i)

def vec (h : b ≫ z = a ≫ P.a) : ((L i).pull b).sheaf.Sec :=
  .ofHom (P.through i h).hom

lemma map_vec (h : b ≫ z = a ≫ P.a) (r : (unit T).Sec) :
    r.map (P.through i h).hom = sc r (P.vec i h) :=
  Sec.ext fun _ _ => Sec.unit_app _ _ _

lemma sc_vec (h : b ≫ z = a ≫ P.a) :
    sc ((P.t i).pullUnit a) (P.vec i h) = (s i).pull b := by
  rw [← map_vec]
  exact congrArg (Sec.pull (pb.lift _ _ h)) (P.eq i)

lemma unvanish (h : b ≫ z = a ≫ P.a) (x : T.Pt) : x ∉ (P.vec i h).zeroSet := by
  have w : P.vec i h = (1 : (unit T).Sec).map (P.through i h).hom := rfl
  rw [w, Sec.zeroSet_iso]
  induction x using Pt.inductionField with
  | point K t =>
    rw [Sec.zeroSet_field]
    exact one_ne_zero (α := K)

lemma vec_congr {b' : T ⟶ Z} {a' : T ⟶ P.U} (h : b ≫ z = a ≫ P.a)
    (h' : b' ≫ z = a' ≫ P.a) (e : b = b') (ea : a = a') :
    (P.vec i h).map (pullEq e (L i).sheaf).hom = P.vec i h' := by cases e; cases ea; rfl

end

private lemma transition (b : T ⟶ E.V) (x y : T ⟶ P.U)
    (hx : (b ≫ E.F) ≫ z = x ≫ P.a) (hy : (b ≫ E.G) ≫ z = y ≫ P.a) :
    ∃ r : (unit T).Sec,
      (P.vec i hx).map ((pull b).map (E.e i).hom) = sc r (P.vec i hy) ∧
      r * (P.t i).pullUnit x = (P.t i).pullUnit y := by
  let v := (P.vec i hx).map ((pull b).map (E.e i).hom)
  let e := P.through i hy
  let r := v.map e.inv
  refine ⟨r, ?_, ?_⟩
  · rw [← map_vec]
    exact ((Sec.map_comp _ _ v).symm.trans (by erw [Iso.inv_hom_id]; rfl)).symm
  · rw [mul_comm]
    change sc _ (v.map e.inv) = _
    unfold v
    erw [← sc_map, ← sc_map, sc_vec]
    have d : ((s i).pull (b ≫ E.F)).map ((pull b).map (E.e i).hom) =
        (s i).pull (b ≫ E.G) :=
      congrArg (Sec.pull b) (E.eq i)
    erw [d, ← P.sc_vec i hy, ← map_vec, ← Sec.map_comp, Iso.hom_inv_id]
    rfl

lemma hitF {u : S ⟶ E.U} {d : T ⟶ S} {b : T ⟶ E.V} {x : S ⟶ P.U}
    (sq : b ≫ E.v = d ≫ u) (hx : u ≫ E.f = x ≫ P.a) :
    (b ≫ E.F) ≫ z = (d ≫ x) ≫ P.a := by
  rw [Category.assoc, E.sf, ← Category.assoc, sq, Category.assoc, hx, Category.assoc]

lemma hitG {u : S ⟶ E.U} {d : T ⟶ S} {b : T ⟶ E.V} {y : S ⟶ P.U}
    (sq : b ≫ E.v = d ≫ u) (hy : u ≫ E.g = y ≫ P.a) :
    (b ≫ E.G) ≫ z = (d ≫ y) ≫ P.a := by
  rw [Category.assoc, E.sg, ← Category.assoc, sq, Category.assoc, hy, Category.assoc]

/-- Transition multiplier on a total chart; two branch coefficients
agree up to quadratic error. -/
def Bound (j : QIdeal X) (u : S ⟶ E.U) (x y : S ⟶ P.U) : Prop :=
  ∃ r : (unit S).Sec,
    (spanOne (r * (P.t i).pullUnit x - (P.t i).pullUnit y) ≤
      j.pull (u ≫ E.f) * j.pull (u ≫ E.f)) ∧
    ∀ {T : Space k} (d : T ⟶ S) (b : T ⟶ E.V)
      (_ : b ≫ E.v = d ≫ u)
      (hx : (b ≫ E.F) ≫ z = (d ≫ x) ≫ P.a)
      (hy : (b ≫ E.G) ≫ z = (d ≫ y) ≫ P.a),
      (P.vec i hx).map ((pull b).map (E.e i).hom) = sc (r.pullUnit d) (P.vec i hy)

variable {P E i}
variable {j : QIdeal X} {u : S ⟶ E.U} {x y : S ⟶ P.U}

lemma Bound.pull (h : P.Bound E i j u x y) {S' : Space k} (a : S' ⟶ S) :
    P.Bound E i j (a ≫ u) (a ≫ x) (a ≫ y) := by
  obtain ⟨r, hr, g⟩ := h
  exact ⟨r.pullUnit a, pull_mono a hr, fun d b => g (d ≫ a) b⟩

variable (P E i) [ChartedAPI k]
variable [Fact (ringChar k).Prime] [PerfectRing k (ringChar k)]

lemma eventually_bound [ChartedExtra k] {A : CommAlgCat.{0} k}
    (c : Charted X) (ca : Charted (Spec A)) (u : Spec A ⟶ E.U) (x y : Spec A ⟶ P.U)
    (hx : u ≫ E.f = x ≫ P.a) (hy : u ≫ E.g = y ≫ P.a) :
    ∀ᶠ n in atTop, P.Bound E i (pad c I n) u x y := by
  let a := pb.fst E.v u
  let w := pb.snd E.v u
  obtain ⟨r, m, e⟩ := transition P E i a _ _
    (hitF P E (pb.condition E.v u) hx)
    (hitG P E (pb.condition E.v u) hy)
  have cw := E.hv.pb ca u
  obtain ⟨r, rfl⟩ := extend cw.closedImm r
  let t := r * (P.t i).pullUnit x - (P.t i).pullUnit y
  have f : (spanOne t).pull w = ⊥ := by
    erw [pull_spanOne, ← cut_one, cut_bot]
    exact sub_eq_zero.mpr e
  filter_upwards [cw.swallow_sq (fg_spanOne t) f] with n g
  refine ⟨r, by rw [pull_pad _ ca]; exact g, ?_⟩
  exact fun d b sq _ _ => congrArg (Sec.pull (pb.lift _ _ sq)) m

end Panel
end Tiny
end OAI.NumberTheory.Langlands.AG
