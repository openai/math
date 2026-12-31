module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RawForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible

/-!
# Inducing a map into an arithmetic limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

open scoped NNReal

theorem Raw.tilt (B : L.Bundle) {A : ∀ i, (R i).Bundle}
    (x : Raw l (fun i => (A i).gen) B.gen) (u : UI U A) (h : x.form u = B.form)
    {K : Type} (J : List K) {p : K → ∀ i, (A i).Cut} {q : K → B.Cut}
    (e : ∀ k, x.cut (p k) = q k) (d : K → ℝ≥0) (t : ℝ) :
    Tendsto (fun i => (A i).tiltSup (J.map fun k => (d k,p k i)) t)
      U.f (𝓝 (B.tiltSup (J.map fun k => (d k,q k)) t)) := by
  let M := s.bundle (l.bundle u)
  obtain ⟨i,hi⟩ := (L.reframe_genForm_eq_iff (A := M) (B := B) _).mp h
  have z (k) : q k = (M.mapIso B (L.obj.iso i)).hom.push (l.wideCut u (p k)) := by
    change _ = (L.gen.iso i).hom.push ((l.iso u).hom.pull _)
    rw [← e,hi,IsoA.trans_hom,Mor.seq_push,(l.iso u).hom_epic.push_pull]
    rfl
  have t' := M.tiltSup_iso B (L.obj.iso i)
    (J.map fun k => (d k,l.wideCut u (p k))) t
  simp only [List.map_map,Function.comp_def,← z] at t'
  rw [t']
  exact l.tendsto_tiltSup (c := fun k _ => d k) (d := d) (x := t) (t := fun _ => t)
    u J p (fun _ => tendsto_const_nhds) tendsto_const_nhds

/-- Regularization witnesses rational degrees on the source. -/
def Calibrated (S : Arith) : Prop := ∃ H : Arith, Coherent H ∧ ∃ m : Map S H, m.Strong

theorem Calibrated.self (S : Arith) [Coherent S] : Calibrated S :=
  ⟨_,‹_›,_,Map.id_strong S⟩

variable {S : Arith} {g : TFun S.G L.G}

abbrev Marks (l : ALim U R s) (g : TFun S.G L.G) :=
  ∀ (A : S.Bundle) (B : ∀ i, (R i).Bundle),
    Raw l (fun i => (B i).gen) (g A.gen) → Prop

def Marks.Fits (m : Marks l g) (A : S.Bundle) (B : ∀ i, (R i).Bundle)
    {Y} (x : Raw l (fun i => (B i).gen) Y) (e : IsoA Y (g A.gen)) : Prop :=
  ∃ C y, m A C y ∧ ∃ f : ∀ i, Mor (B i).obj (C i).obj,
    (∀ᶠ i in U.f, (f i).IsIso) ∧
    x.map y (fun i => (B i).map (C i) (f i)) = e.hom

theorem Marks.fits_of_via (m : Marks l g) (A : S.Bundle) (B : ∀ i, (R i).Bundle)
    {Y} (x : Raw l (fun i => (B i : (R i).Bundle).gen) Y)
    (e : IsoA Y (g A.gen)) (h : m A B (x.via e)) :
    m.Fits A B x e :=
  ⟨_,_,h,fun _ => aid _, Filter.Eventually.of_forall (fun _ => (IsoA.refl _).hom_isIso),
    by simp only [Bundle.map_aid,x.via_map_aid]⟩


/-- Marks for bundle images with compatible frames. Enough to induce a strong map. -/
structure Chart (l : ALim U R s) (g : TFun S.G L.G) where
  exact : g.toAF.Exact
  rank : ∀ X, L.rank (g X) = S.rank X
  calibrated : Calibrated S
  mark : Marks l g
  cover : ∀ A, ∃ B x, mark A B x
  ui : ∀ ⦃A B x⦄, mark A B x → UI U B
  test : ∀ ⦃A B x⦄, mark A B x →
    ∃ q : A.Cut → ∀ i, (B i).Cut, (∀ p, x.cut (q p) = g.sub p) ∧ ∀ (J : List (ℝ≥0 × A.Cut)) t,
      Tendsto (fun i => (B i).tiltSup (J.map fun p => (p.1,q p.2 i)) t)
        U.f (𝓝 (A.tiltSup J t))
  unit : mark.Fits S.unit (fun i => (R i).unit) (Raw.unit l) g.unit
  bip : ∀ ⦃A B x A' B' y⦄, mark A B x → mark A' B' y →
    mark.Fits (A.bip A') (fun i => (B i).bip (B' i)) (x.bip y) (g.bipIso _ _).symm
  tensor : ∀ ⦃A B x A' B' y⦄, mark A B x → mark A' B' y →
    mark.Fits (A.tensor A') (fun i => (B i).tensor (B' i)) (x.tensor y) (g.mul _ _)

namespace Chart

variable (c : Chart l g)
  {A : S.Bundle} {B : ∀ i, (R i).Bundle} {x : Raw l (fun i => (B i).gen) (g A.gen)}

theorem tilt (h : c.mark A B x)
    (J : List (ℝ≥0 × A.Cut)) (t : ℝ) :
    (x.form (c.ui h)).rep.tiltSup (J.map fun p => (p.1,g.sub p.2)) t =
      A.tiltSup J t := by
  obtain ⟨q,e,z⟩ := c.test h
  exact tendsto_nhds_unique (Raw.tilt (x.form (c.ui h)).rep x _ (Form.form_rep _).symm
    J (p := fun k => q k.2) (q := fun k => g.sub k.2) (fun _ => e _) Prod.fst t)
    (z J t)

theorem degree (h : c.mark A B x) (p : A.Cut) (hp : A.d p ≠ ⊥) :
    (x.form (c.ui h)).d (g.sub p) = A.d p := by
  have := l.coherent_wide
  let N := (x.form (c.ui h)).rep
  obtain ⟨H,_,m,hm⟩ := c.calibrated
  have e : (m.bundle A).d (m.g.sub p) = A.d p := by
    rw [← m.subCmp_refl, m.dilates.d_subCmp _ _ _ (Bundle.d_ne_bot.mp hp),
      EReal.coe_one,one_mul]
  have f : N.d (g.sub p) = (x.form (c.ui h)).d (g.sub p) := by
    rw [← Bundle.d_form]; exact congrArg (fun M : Form (g A.gen) => M.d (g.sub p)) (Form.form_rep _)

  rw [← f, ← e]
  have r : L.rank (g.sub p).obj = S.rank p.obj :=
    (L.rank_iso (c.exact.leftExact.objComp_isIso p).iso.symm).trans (c.rank _)
  refine tendsto_nhds_unique ((N.degree.tendsto_reg (g.sub p)).congr' ?_)
    ((m.bundle A).degree.tendsto_reg (m.g.sub p))
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Bundle.reg_eq_tiltSup _ _ ht, Bundle.reg_eq_tiltSup _ _ ht, r, m.rank_g_sub]
  let J : List (ℝ≥0 × A.Cut) := [(⟨2*t, by positivity⟩, p)]
  exact congrArg (· - _) ((c.tilt h J t).trans (hm A J t).symm)

inductive Pairs (c : Chart l g) : ∀ P : S.G, Form P → Form (g P) → Prop where
  | any {A : _} {B : _} {x : _} (h : c.mark A B x) : Pairs c _ A.form (x.form (c.ui h))

theorem fits {Y} {x : Raw l (fun i => (B i).gen) Y} {e : IsoA Y (g A.gen)}
    (h : c.mark.Fits A B x e) (u : UI U B) :
    c.Pairs _ A.form ((x.form u).reframe e) := by
  obtain ⟨C,y,h,f,hf,he⟩ := h
  rw [x.form_iso y u (c.ui h) f hf e he]
  exact .any h

theorem exists_wide [LiftAPI] :
    ∃ m : MapOver S L g, m.map.Strong ∧ m.map.Agrees c.Pairs := by
  suffices z : ∃ m : MapOver S L g, m.map.Agrees c.Pairs by
    obtain ⟨m,hm⟩ := z
    refine ⟨m,fun A J t => ?_,hm⟩
    obtain ⟨B,x,h⟩ := c.cover A
    obtain ⟨q,e,z⟩ := c.test h
    have he := hm (.any h)
    rw [m.map.form_bundle] at he
    exact tendsto_nhds_unique (Raw.tilt (m.map.bundle A) x _ he.symm
      J (p := fun k => q k.2) (q := fun k => g.sub k.2) (fun _ => e _) Prod.fst t)
      (z J t)

  refine LiftAPI.map g c.Pairs c.exact c.rank ?_ ?_ ?_ ?_
  · rintro _ _ _ _ _ _ ⟨h⟩ ⟨k⟩
    have z := c.fits (c.bip h k) (l.closed.bip (c.ui h) (c.ui k))
    rw [Raw.bip_form,← Bundle.bip_form] at z
    exact z
  · rintro _ _ _ ⟨h⟩ p
    rw [Bundle.d_form]
    exact c.degree h p
  · intro P M
    obtain ⟨_,_,h⟩ := c.cover M.rep
    refine ⟨_,M,?_,.refl M⟩
    rw [← M.form_rep]
    exact ⟨_,.any h⟩
  · constructor
    · have z := c.fits c.unit l.closed.unit
      rw [Raw.unit_form] at z; exact z
    · rintro _ _ _ _ _ _ ⟨h⟩ ⟨k⟩
      have z := c.fits (c.tensor h k) (l.closed.tensor (c.ui h) (c.ui k))
      rw [Raw.tensor_form,← Bundle.tensor_form] at z
      exact z

end Chart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
