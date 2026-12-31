module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor.Stage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Realizing symbols in the envelope

Every form is represented by a segment. Degree agrees even on arbitrary cuts:
for the supremum in the definition, test by monomorphisms (all subobjects again
lie in the resolution); when finite, realize the maximum by a strict subobject.
We conclude every form is an interval of an original symbol, as required in
Prop. `amb:envelope`, Paper 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor.Stage

open scoped Ac

attribute [local instance] bundleTensor

private theorem via {R : Arith} (A B : R.Bundle)
    (e : IsoA A.obj B.obj) (a : IsoA A.gen B.gen) (h : A.map B e.hom = a.hom) :
    A.form.reframe a = B.form := by
  have k : a = A.mapIso B e := IsoA.ext h.symm
  rw [k, Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form]
  exact ⟨A.integral_map B _, B.integral_map A _⟩

private theorem form_d {R : Arith} (A : R.Bundle) (U : A.Cut) :
    A.form.d U = A.d U := by
  have h := A.integral_toRep.d_retract A.integral_ofRep (Mor.aid_seq _) U
  rw [Mor.aid_push] at h
  exact h

variable {g : Gen} {P : ProtoTensor g} (S : P.Stage)

@[instance_reducible]
def build (x : P.env.B) : S.over.toArith.Bundle where
  obj := S.i x
  gen := P.env.gen x
  iso := S.genIso x
  isBundle := ⟨S.detect_i x⟩

theorem build_map {x y : P.env.B} (f : Mor x y) :
    (S.build x).map (S.build y) (S.i.map f) = P.env.gen.map f :=
  (Bundle.map_eq_iff ..).mpr (S.natural f)

private theorem build_reframe (A : S.over.toArith.Bundle) (x : P.env.B)
    (e : IsoA (S.i x) A.obj) :
    (S.build x).form.reframe ((S.build x).mapIso A e) = A.form :=
  via _ _ _ _ rfl

variable {X Y : g.G}

def realize (s : P.env.Sym X) : Form (R := S.over.toArith) X :=
  (S.build (P.env.obj s)).form

theorem onto (M : Form (R := S.over.toArith) Y) : ∃ t, S.realize t = M := by
  obtain ⟨x, ⟨e⟩⟩ := (S.detect_iff _).mp M.rep.isBundle.detectInto
  let a := (S.build x).mapIso M.rep e.symm
  obtain ⟨t, ht⟩ := P.saturated_env (P.env.sym x) (Sq.epi a.hom a.hom_epic)
    (by simp [a.hom_monic.ker]) (by simpa using P.env.d_top_ne_bot _)
  let i : IsoA x (P.env.obj t) := P.env.iso ((P.env.sat_iso ..).mp ht)
  have he := via (S.build x) (S.build (P.env.obj t)) (S.i.iso i) a (S.build_map i.hom)
  exact ⟨t, he.symm.trans ((S.build_reframe M.rep x e.symm).trans M.form_rep)⟩

theorem build_fiber {x y : P.env.B} (f : Mor x y) :
    (S.build y).fiber (S.i.map f).range = (P.env.gen.map f).range := by
  rw [Bundle.fiber_range (S.build x) (S.build y), build_map]

private theorem weight_range {x y : P.env.B} (f : Mor x y) (h : (P.env.gen.map f).Monic) :
    S.over.toArith.deg (S.i.map f).range.obj = P.env.weight x :=
  (S.over.toArith.deg_range_of_monic (S.res.monic.mpr h)).trans (S.w_i x)

private theorem subobject (x : P.env.B) (V : Sb (S.i x)) :
    ∃ (y : P.env.B) (f : Mor y x), (P.env.gen.map f).Monic ∧ (S.i.map f).range = V := by
  obtain ⟨y, ⟨e⟩⟩ := S.res.resolves.sub V.incl V.incl_monic
  obtain ⟨f, hf⟩ := S.res.resolves.full (e.hom ≫ₐ V.incl)
  refine ⟨y, f, ?_, ?_⟩
  · rw [← S.res.monic, hf]
    exact e.hom_monic.seq V.incl_monic
  · rw [hf, Mor.range_seq, e.hom_epic.range, Mor.push_top, V.range_incl]

theorem build_d (x : P.env.B) (U : Sb (P.env.gen x)) :
    (S.build x).form.d U = P.env.d (P.env.sym x) U := by
  rw [form_d, Bundle.d]
  apply le_antisymm
  · refine iSup_le fun V => iSup_le fun h => ?_
    obtain ⟨y, f, hm, rfl⟩ := S.subobject x V
    rw [← h, build_fiber, S.weight_range _ hm, P.env.coe_weight]
    exact (P.env.intg f).total_le_range hm
  · by_cases h : P.env.d (P.env.sym x) U = ⊥
    · rw [h]
      exact bot_le
    obtain ⟨y, f, hm, rfl⟩ := ProtoAdd.Saturated.sub P.saturated_env x U h
    refine le_iSup_of_le _ (le_iSup_of_le (S.build_fiber f) ?_)
    rw [S.weight_range _ hm.monic, hm.range]

theorem realize_d (s : P.env.Sym X) (U : Sb X) :
    (S.realize s).d U = P.env.d s U :=
  S.build_d (P.env.obj s) U

theorem build_bip (x y : P.env.B) :
    (S.build (bip x y)).form = (S.build x).form.bip (S.build y).form := by
  rw [← Form.reframe_refl (S.build (bip x y)).form, Bundle.bip_form]
  refine via (S.build _) ((S.build x).bip (S.build y)) (S.i.bipIso x y) (.refl _) ?_
  change (S.build (bip x y)).map ((S.build x).bip (S.build y)) (bip.lift _ _) = aid _
  rw [Bundle.map_lift, build_map, build_map]
  exact bip.lift_fst_snd _ _

theorem build_zero : (S.build 0).form = (0 : S.over.toArith.Bundle).form := by
  rw [← Form.reframe_refl (S.build 0).form]
  refine via (S.build 0) 0 S.i.zeroIso (.refl _) ?_
  have h := IsZeroA.zero g.G
  exact (h.eq_to _).trans (h.eq_to _).symm

theorem build_unit : (S.build (tUnit _)).form = S.over.toArith.unit.form := by
  rw [eq_comm, ← Form.reframe_refl S.over.toArith.unit.form]
  refine via S.over.toArith.unit (S.build (tUnit _)) S.i.unit (.refl _) ?_
  rw [Bundle.map_eq_iff]
  change _ = S.η.unit.inv ≫ₐ aid _
  apply S.η.unit.hom_epic.cancel.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc S.η.unit.hom S.η.unit.inv, IsoA.hom_inv,
    Mor.aid_seq]
  exact S.comp.unit

theorem build_tensor (x y : P.env.B) :
    (S.build (x ⊗ₒ y)).form = (S.build x).form.tensor (S.build y).form := by
  rw [Bundle.tensor_form, eq_comm, ← Form.reframe_refl ((S.build x).tensor (S.build y)).form]
  refine via ((S.build x).tensor (S.build y)) (S.build (x ⊗ₒ y))
    (S.i.mul x y) (.refl _) ?_
  rw [Bundle.map_eq_iff]
  apply (S.over.toArith.ηT.mul _ _).hom_epic.cancel.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, Bundle.mul_iso_tensor]
  exact S.comp.mul x y

theorem realize_plus (s : P.env.Sym X) (t : P.env.Sym Y) :
    S.realize (P.env.plus s t) = (S.realize s).bip (S.realize t) :=
  S.build_bip (P.env.obj s) (P.env.obj t)

theorem realize_tens (s : P.env.Sym X) (t : P.env.Sym Y) :
    S.realize (P.tens s t) = (S.realize s).tensor (S.realize t) :=
  S.build_tensor (P.env.obj s) (P.env.obj t)

theorem interval (s : P.env.Sym X) :
    (S.realize (P.whole s.sym)).Interval (S.realize s) := by
  refine ⟨s.q, ?_, ?_, ?_⟩
  · rw [← realize_plus, realize_d]
    exact (P.sat_segment s).rat
  · rw [← realize_plus, realize_d, realize_d]
    exact (P.sat_segment s).left
  · rw [← realize_plus, realize_d, realize_d, realize_d]
    exact (P.sat_segment s).right

@[instance_reducible]
def envelope : Envelope P where
  over := S.over
  form x := S.realize (P.whole x)
  form_nil := S.build_zero
  form_unit := S.build_unit
  form_plus _ _ := by rw [← P.plus_whole, realize_plus]
  form_tensor _ _ := by rw [← tens_whole, realize_tens]
  d_eq _ _ := by rw [realize_d, P.d_whole]
  interval M := by
    obtain ⟨s, rfl⟩ := S.onto M
    exact ⟨_, s.sym, S.interval s⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor.Stage
