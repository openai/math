module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent

/-!
# Maps realizing charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

/-- Permission to factor maps through the narrower target. -/
def Routes (S : Arith) (s : Map T L) : Prop :=
  ∀ n : Map S L, ∃ m : Map S T, Nonempty (MapIso (m.seq s) n)

theorem Routes.id (S L : Arith) : Routes S (Map.id L) := by
  intro n; refine ⟨n,?_⟩; rw [Map.seq_id]; exact ⟨.refl _⟩

theorem ALim.routes [TrimFactorAPI] (l : ALim U R s) (S : Arith)
    [IsDense S] [Trimmed S] : Routes S s := fun n =>
  haveI := l.coherent
  TrimFactorAPI.factor n s l.same

namespace Chart

variable {S E : Arith} {g : TFun S.G L.G}

structure Model (c : Chart l g) where
  m : Map S T
  strong : m.Strong
  iso : TI (m.gT.seq s.gT) g
  exists_bridge : ∀ ⦃A B x⦄, c.mark A B x →
    ∃ b : Bridge l.pass B (m.bundle A), b.raw.via (iso.app A.gen) = x

theorem exists_model [LiftAPI] (c : Chart l g) (h : Routes S s) :
    Nonempty (Model c) := by
  obtain ⟨n,hn,a⟩ := c.exists_wide
  obtain ⟨m,⟨e⟩⟩ := h n.map
  have hm := (m.strong_seq_iff s l.strong).mp ((MapIso.strong_iff e).mpr hn)
  refine ⟨⟨m,hm,e.g,?_⟩⟩
  intro A B x k
  let i := e.g.app A.gen
  have f : (x.via i.symm).form (c.ui k) = s.form (m.bundle A).form := by
    have j : (s.bundle (m.bundle A)).mapIso (n.map.bundle A) (e.c.app A.obj) = i :=
      IsoA.ext <| (congrArg (β := Mor (s.g (m.g A.gen)) (g A.gen))
        (fun z => ({ s.bundle (m.bundle A) with iso := z } : L.Bundle).map
          (n.map.bundle A) (e.c.app A.obj).hom)
        (m.seq_bundle_iso s.toAddMap A).symm).trans (MapIso.fiber_bundle e A)
    erw [Raw.via_form_iff,IsoA.symm_symm,← j,s.form_bundle,Bundle.reframe_mapIso,
      ← n.map.form_bundle]
    exact (a (.any k)).symm
  obtain ⟨b,hb⟩ := Raw.exists_bridge (B := m.bundle A) (x.via i.symm) (c.ui k) f
  exact ⟨b, by rw [hb, Raw.via_via]; exact
    (congrArg x.via (i.symm_trans_self)).trans x.via_refl⟩

/-- Interface forgetting factorization, also allowing a further target. -/
structure Signal (c : Chart l g) (p : Passage U R E) where
  m : Map S E
  strong : m.Strong
  sent (A : S.Bundle) {B : ∀ i, (R i).Bundle}
    (x : Raw l (fun i => (B i).gen) (g A.gen)) : Bridge p B (m.bundle A) → Prop
  exists_sent : ∀ ⦃A B x⦄, c.mark A B x → ∃ b, @sent A B x b
  cut : ∀ ⦃A B x b⦄, @sent A B x b → ∀ ⦃P Q⦄, x.cut Q = g.sub P → b.Cut Q (m.g.sub P)
  mor : ∀ ⦃A B x b C D y d⦄, @sent A B x b → @sent C D y d →
    ∀ (f : Mor A.obj C.obj) (v : ∀ i, Mor (B i).obj (D i).obj),
      x.map y (fun i => (B i).map (D i) (v i)) = g.map (A.map C f) →
      b.mor d v = m.c.map f
  tensorSent : ∀ ⦃A B x b C D y d⦄, @sent A B x b → @sent C D y d →
    @sent (A.tensor C) (fun i => (B i).tensor (D i)) ((x.tensor y).via (g.mul _ _))
      ((b.tensor d).via (m.tc.mul _ _))
  unitSent : @sent S.unit (fun i => (R i).unit) ((Raw.unit l).via g.unit)
    (p.unit.via m.tc.unit)

variable {c : Chart l g}

@[instance_reducible]
def Model.signal (d : Model c) : Signal c l.pass where
  m := d.m
  strong := d.strong
  sent A _ x b := b.raw.via (d.iso.app A.gen) = x
  exists_sent := d.exists_bridge
  cut := by
    rintro A B _ b rfl P Q h
    rw [Bridge.cut_iff_raw, ← d.m.exactG.seq_sub]
    rw [Raw.via_cut] at h
    exact (d.iso.app A.gen).sub.injective (h.trans (d.iso.push_sub P).symm)
  mor := by
    rintro A B _ a C D _ b rfl rfl f v h
    apply ((d.m.bundle A).map_inj (d.m.bundle C)).mp
    rw [d.m.bundle_map]
    erw [Raw.via_map,a.raw_mor] at h

    apply s.faithfulG
    exact (d.iso.app C.gen).hom_isIso.cancel_right.mp <|
      ((d.iso.app A.gen).symm.hom_seq_eq_iff.mp h).trans (d.iso.natural _).symm
  tensorSent := by
    rintro A B _ a C D _ b rfl rfl
    rw [Bridge.via_raw,Bridge.tensor_raw,← Raw.via_tensor,
      Raw.via_via,Raw.via_via,Raw.via_via]
    refine congrArg (a.raw.tensor b.raw).via (IsoA.ext ?_)
    rw [← IsoA.trans_assoc]
    change (_ ≫ₐ s.g.map (((d.m.bundle A).tensor (d.m.bundle C)).map _ _)) ≫ₐ _ = _
    rw [d.m.mul_hom]; exact d.iso.mul _ _
  unitSent := by
    rw [Bridge.via_raw,Bridge.unit_raw,Raw.via_via,Raw.via_via]
    refine congrArg (Raw.unit l).via (IsoA.ext ?_)
    rw [← IsoA.trans_assoc]
    change (_ ≫ₐ s.g.map (T.unit.map _ _)) ≫ₐ _ = _
    rw [d.m.unit_hom]; exact d.iso.unit

namespace Signal

section

variable (d : Signal c l.pass) (n : Map T E) (h : n.Strong) (r : E.Reg)

def send {A : S.Bundle} {B} (b : Bridge l.pass B (d.m.bundle A)) :
    Bridge (l.passAlong n h r) B ((d.m.seq n).bundle A) :=
  ⟨b.ui,(b.along n h r).iso⟩

private theorem copy {p : Passage U R E} {B} {A : E.Bundle} {b : Bridge p B A}
    {Q P} (k : b.Cut Q P) {i} (e : i = A.iso) :
    (⟨b.ui,b.iso⟩ : Bridge p B {A with iso := i}).Cut Q P := by
  subst i; exact k

private theorem iso_congr {p : Passage U R E} {B} {A : E.Bundle}
    {b b' : Bridge p B A} (e : b = b') : b.iso.hom = b'.iso.hom := by rw [e]

@[instance_reducible]
def post : Signal c (l.passAlong n h r) where
  m := d.m.seq n
  strong := d.strong.seq h
  sent A _ x b := ∃ a, d.sent A x a ∧ b = send d n h r a
  exists_sent _ _ _ k :=
    let ⟨_,g⟩ := d.exists_sent k
    ⟨_,_,g,rfl⟩
  cut := by
    rintro A B x _ ⟨a,k,rfl⟩ P Q z
    erw [d.m.exactG.seq_sub]
    exact copy ((d.cut k z).along n h r) (d.m.seq_bundle_iso _ _)

  mor := by
    rintro _ _ _ _ _ _ _ _ ⟨a,k,rfl⟩ ⟨b,k',rfl⟩ f v z
    exact (a.along_mor b n h r v).trans (congrArg n.c.map (d.mor k k' _ _ z))
  tensorSent := by
    rintro A B x _ C D y _ ⟨a,k,rfl⟩ ⟨b,k',rfl⟩
    refine ⟨_,d.tensorSent k k',Bridge.ext ?_⟩
    have z := (a.tensor b).along_via n h r (D := d.m.bundle (A.tensor C)) (d.m.tc.mul _ _)
    rw [Bridge.along_tensor,Bridge.via_via] at z
    have y := iso_congr z.symm
    exact y
  unitSent := by
    refine ⟨_,d.unitSent,Bridge.ext ?_⟩
    have z := l.pass.unit.along_via n h r (D := d.m.bundle S.unit) d.m.tc.unit
    rw [Bridge.along_unit,Bridge.via_via] at z
    have y := iso_congr z.symm
    exact y

end

variable {p : Passage U R E} (d : Signal c p)
  {A : S.Bundle} {B D : ∀ i, (R i).Bundle}
  {x : Raw l (fun i => (B i).gen) (g A.gen)}

/-- Aligning two sent bridges over the same image bundle. -/
theorem align {X} (y : Raw l (fun i => (D i).gen) X) (j : IsoA X (g A.gen))
    {B' : E.Bundle} {a : Bridge p D B'} (i : IsoA B'.obj (d.m.c A.obj))
    (k : d.sent A (y.via j) (a.via i)) {b : Bridge p B (d.m.bundle A)}
    (h : d.sent A x b)
    (v : ∀ i, Mor (D i).obj (B i).obj)
    (z : y.map x (fun i => (D i).map (B i) (v i)) = j.hom) :
    a.mor b v = i.hom := by
  have h1 : (y.via j).map x (fun i => (D i).map (B i) (v i)) = g.map (A.map A (aid _)) := by
    rw [← x.via_refl,Raw.via_map,z]; simp
  have h2 := d.mor k h _ v h1
  rw [d.m.c.map_aid, ← b.via_refl,Bridge.via_mor,IsoA.refl_hom,Mor.seq_aid] at h2
  exact (i.symm.hom_seq_eq_iff.mp h2).trans (Mor.seq_aid _)

theorem unique {a b : Bridge p B (d.m.bundle A)}
    (k : d.sent A x a) (h : d.sent A x b) : a = b := by
  have z := d.mor k h (aid _) (fun _ => aid _) (by simp)
  rw [← a.comp_hom,d.m.c.map_aid] at z
  exact Bridge.ext (((a.iso.symm.hom_seq_eq_iff.mp z).trans (Mor.seq_aid _)).symm)

def bridge (h : c.mark A B x) : Bridge p B (d.m.bundle A) :=
  (d.exists_sent h).choose

theorem sends (h : c.mark A B x) : d.sent A x (d.bridge h) :=
  (d.exists_sent h).choose_spec

end Signal

theorem exists_signal [LiftAPI] (p : Passage U R E)
    {g : TFun S.G p.L.G} (c : Chart p.core g) (h : Routes S p.s) :
    Nonempty (Signal c p) :=
  let ⟨d⟩ := c.exists_model h
  ⟨d.signal.post p.outMap p.strong p.reg⟩

end Chart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
