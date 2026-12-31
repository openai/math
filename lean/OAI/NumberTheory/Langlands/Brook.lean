module

public import OAI.NumberTheory.Langlands.Law.Reading
public import OAI.NumberTheory.Langlands.Law.InkAPI
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent
public import OAI.NumberTheory.Langlands.ActionA.Orbit
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import OAI.NumberTheory.Langlands.Serre.Data.RightFrac.FractionsBi
public import OAI.NumberTheory.Langlands.Serre.Desc

/-!
# Step of weighted actions

A step is the measured Serre quotient of bounded sequences. Here the
length function before the step need not be faithful. We let unquotiented
bounded coefficient sequences act on the step, not just base coefficients;
in particular amplification along any unit-mass sequence is again an
extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ActionA

variable {A C : Ac} [Tensor A] [Abel C]
variable {S : ActionA C A} {N : Serre C}

/-- Conditions to descend an action. -/
structure Preserves (S : ActionA C A) (N : Serre C) : Prop where
  exact : ∀ a, (S.right a).Exact
  closed : ∀ {X}, N.null X → ∀ a, N.null (S X a)

namespace Preserves

variable (h : Preserves S N) (Q : N.Quo)

include h in
theorem inverts (a : A) : ((S.right a).seq Q.F).Inverts N.Weak :=
  N.inverts ((h.exact _).seq Q.exact)
    (fun _ hx => (Q.null_iff _).mp (h.closed hx a))

@[instance_reducible] def funQ : BiAF Q.cat A Q.cat :=
  (Q.rightFrac.descSecond (S.flip.post Q.F) (h.inverts Q)).flip

theorem funQ_map {X Y : C} {a b : A} (f : Mor X Y) (g : Mor a b) :
    (h.funQ Q).map (Q.F.map f) g = Q.F.map (S.map f g) :=
  Q.rightFrac.descSecond_map (S.flip.post Q.F) (h.inverts Q) g f

open Serre.Data.RightFrac

theorem assoc_nat {X Y : C} {a a' b b' : A} (f : Mor (Q.F X) (Q.F Y)) (g : Mor a a') (k : Mor b b') :
    (h.funQ Q).map ((h.funQ Q).map f g) k ≫ₐ Q.F.map (S.assoc Y a' b').hom =
      Q.F.map (S.assoc X a b).hom ≫ₐ (h.funQ Q).map f (g ⊗ₐ k) := by
  obtain ⟨Z,s,f',hs,he⟩ := Q.rightFrac.roof f
  let T := h.funQ Q
  have step {D : C} {m n : A} (p : Mor Z D) (g : Mor a m) (k : Mor b n) :
      T.map (T.map (Q.F.map p) g) k ≫ₐ Q.F.map (S.assoc D m n).hom =
        Q.F.map (S.assoc Z a b).hom ≫ₐ T.map (Q.F.map p) (g ⊗ₐ k) := by
    rw [h.funQ_map,h.funQ_map,h.funQ_map,← AF.map_seq,S.assoc_nat, AF.map_seq]
  have hu : (Q.F.map s).IsIso := Q.rightFrac.inverts hs
  change Q.F.map s ≫ₐ f = Q.F.map f' at he
  refine natural_step (iso_map T (iso_map T hu (.aid a)) (.aid b))
    ?_ ?_ (step s _ _) (step f' g k)
  · rw [← T.map_seq,← T.map_seq,he,Mor.aid_seq,Mor.aid_seq]
  · erw [← T.map_seq,he]; simp

@[instance_reducible] def act : ActionA Q.cat A where
  toBiAF := h.funQ Q
  assoc X a b := Q.F.iso (S.assoc (Q.repr X) a b)
  assoc_nat := h.assoc_nat Q
  unit X := Q.F.iso (S.unit (Q.repr X))
  unit_nat := Q.rightFrac.natural ((h.funQ Q).right (tUnit _)) (.id _)
    (fun X => Q.F.map (S.unit (Q.repr X)).hom) (by
      intro X Y f
      change (h.funQ Q).map (Q.F.map f) _ ≫ₐ Q.F.map (S.unit Y).hom =
        Q.F.map (S.unit X).hom ≫ₐ Q.F.map f
      rw [h.funQ_map, ← Q.F.map_seq,S.unit_nat, Q.F.map_seq])

theorem coherent (hc : S.Coherent) : (h.act Q).Coherent where
  pentagon X a b c := by
    let Y := Q.repr X
    change (h.funQ Q).map (Q.F.map (S.assoc Y a b).hom) _ ≫ₐ Q.F.map _ ≫ₐ
      (h.funQ Q).map (Q.F.map (aid Y)) _ = Q.F.map _ ≫ₐ Q.F.map _
    rw [h.funQ_map, h.funQ_map]
    exact ((congrArg _ (Q.F.map_seq ..).symm).trans (Q.F.map_seq ..).symm).trans
      ((congrArg Q.F.map (hc.pentagon Y a b c)).trans (Q.F.map_seq ..))
  triangle X b := by
    let Y := Q.repr X
    change Q.F.map _ ≫ₐ (h.funQ Q).map (Q.F.map (aid Y)) _ =
      (h.funQ Q).map (Q.F.map (S.unit Y).hom) _
    rw [h.funQ_map,h.funQ_map]
    exact (Q.F.map_seq ..).symm.trans (congrArg Q.F.map (hc.triangle Y b))

theorem exact_right (a : A) : ((h.act Q).right a).Exact := by
  apply (Q.exact_iff _).mpr
  intro X Y Z f g e
  change ShortExactA ((h.funQ Q).map (Q.F.map f) _) ((h.funQ Q).map (Q.F.map g) _)
  rw [h.funQ_map,h.funQ_map]
  exact Q.exact (h.exact a e)

theorem exact_left [Abel A] (e : ∀ X, (S.left X).Exact) (X : Q.cat) :
    ((h.act Q).left X).Exact := by
  intro _ _ _ f g k
  change ShortExactA ((h.funQ Q).map (Q.F.map (aid (Q.repr X))) f)
    ((h.funQ Q).map (Q.F.map (aid (Q.repr X))) g)
  rw [h.funQ_map,h.funQ_map]
  exact Q.exact (e _ k)

end Preserves
end ActionA

variable {A C : Ac.{0}} [Abel A] [Tensor A] [Measured A] [Abel C]

structure WeightedAct (C A : Ac.{0}) [Abel C] [Abel A] [Tensor A] [Measured A] where
  act : ActionA C A
  coherent : act.Coherent
  exact_left : ∀ X, (act.left X).Exact
  exact_right : ∀ a, (act.right a).Exact
  l : Length C ℝ
  scales : ∀ X a, l (act X a) = l X * len A a

namespace WeightedAct

variable (w : WeightedAct C A) {I : Type} (U : UFrame I)

abbrev P := U.bounded (fun _ => w.l.en)
abbrev K (A : Ac.{0}) [Abel A] [Measured A] := U.ranked (fun _ => A)

open Filter Topology

theorem ok {x : I → C} (b : ℝ) (h : ∀ᶠ i in U.f, w.l (x i) ≤ b) :
    (w.P U).ok x :=
  ⟨ENNReal.ofReal b,ENNReal.ofReal_ne_top,h.mono fun _ => ENNReal.ofReal_le_ofReal⟩

theorem ok_limit {x : I → C} {b : ℝ} (h : Tendsto (fun i => w.l (x i)) U.f (𝓝 b)) :
    (w.P U).ok x :=
  w.ok U _ (h.eventually (ge_mem_nhds (lt_add_one _)))

variable [Serre.Available.{0}]

theorem limit (X : (w.P U).cat) :
    Tendsto (fun i => w.l (X.rep i)) U.f (𝓝 (len _ X)) := by
  simpa [P, ENNReal.toReal_ofReal,w.l.nonneg] using (w.P U).tendsto_real X

theorem transfers : (w.P U).Transfers (fun _ => w.l) (len _) := w.limit U

theorem limit_amp (X : (w.P U).cat) (a : (K U A).cat) :
    Tendsto (fun i => w.l (w.act (X.rep i) (a.rep i))) U.f
      (𝓝 (len _ X * len _ a)) := by
  simp only [w.scales]
  exact (w.limit U X).mul (U.ranked_transfers _ a)

variable [TensorMeasured A]

@[instance_reducible] def seq : ActionA (w.P U).Seq (K U A).Seq where
  obj X a := (w.P U).seqObj _
    (w.ok_limit U (w.limit_amp U ((w.P U).q X) ((K U A).q a)))
  map f g := (w.P U).seqMor _ _ fun i =>
    w.act.map (((w.P U).eval i).map f) (((K U A).eval i).map g)
  map_aid _ _ := (w.P U).seqMor_ext fun _ => w.act.map_aid ..
  map_seq _ _ _ _ := (w.P U).seqMor_ext fun _ => w.act.map_seq ..
  add_map _ _ _ := (w.P U).seqMor_ext fun _ => w.act.add_map ..
  map_add _ _ _ := (w.P U).seqMor_ext fun _ => w.act.map_add ..
  assoc X a b :=
    let e i := w.act.assoc ((w.P U).eval i X) ((K U A).eval i a) ((K U A).eval i b)
    ⟨(w.P U).seqMor _ _ (fun i => (e i).hom),
      (w.P U).seqMor _ _ (fun i => (e i).inv),
      (w.P U).seqMor_ext (fun i => (e i).hom_inv),
      (w.P U).seqMor_ext (fun i => (e i).inv_hom)⟩
  assoc_nat _ _ _ := (w.P U).seqMor_ext fun _ => w.act.assoc_nat ..
  unit X :=
    let e i := w.act.unit ((w.P U).eval i X)
    ⟨(w.P U).seqMor _ _ (fun i => (e i).hom),
      (w.P U).seqMor _ _ (fun i => (e i).inv),
      (w.P U).seqMor_ext (fun i => (e i).hom_inv),
      (w.P U).seqMor_ext (fun i => (e i).inv_hom)⟩
  unit_nat _ := (w.P U).seqMor_ext fun _ => w.act.unit_nat ..

theorem seq_coherent : (w.seq U).Coherent where
  pentagon _ _ _ _ := (w.P U).seqMor_ext fun _ => w.coherent.pentagon ..
  triangle _ _ := (w.P U).seqMor_ext fun _ => w.coherent.triangle ..

theorem seq_exact_left (X : (w.P U).Seq) : ((w.seq U).left X).Exact := by
  intro _ _ _ _ _ h
  exact ((w.P U).seq_short_iff ..).mpr fun i =>
    w.exact_left ((w.P U).eval i X) ((K U A).eval_exact i h)

theorem len_seq (X : (w.P U).Seq) (a : (K U A).Seq) :
    len _ ((w.P U).q (w.seq U X a)) =
      len _ ((w.P U).q X) * len _ ((K U A).q a) :=
  tendsto_nhds_unique (w.limit U _) (w.limit_amp U _ _)

omit [TensorMeasured A] in
private theorem null (X : (w.P U).Seq) :
    (w.P U).negligible.null X ↔ len _ ((w.P U).q X) = 0 :=
  ((w.P U).quo.null_iff X).trans (len_faithful (w.P U).cat).eq_zero.symm

theorem preserves : (w.seq U).Preserves (w.P U).negligible where
  exact a _ _ _ _ _ h := ((w.P U).seq_short_iff ..).mpr fun i =>
    w.exact_right ((K U A).eval i a) ((w.P U).eval_exact i h)
  closed h a := (null ..).mpr (by rw [len_seq,(null ..).mp h,zero_mul])

@[instance_reducible] def pool : ActionA (w.P U).cat (K U A).Seq :=
  (w.preserves U).act (w.P U).quo

theorem pool_coherent : (w.pool U).Coherent :=
  (w.preserves U).coherent _ (w.seq_coherent U)

theorem pool_exact_left (X : (w.P U).cat) : ((w.pool U).left X).Exact :=
  (w.preserves U).exact_left _ (w.seq_exact_left U) X

theorem pool_exact_right (a) : ((w.pool U).right a).Exact :=
  (w.preserves U).exact_right _ a

theorem len_pool (X : (w.P U).cat) (a : (K U A).Seq) :
    len _ (w.pool U X a) = len _ X * len _ ((K U A).q a) :=
  w.len_seq U ((w.P U).repr X) a

theorem pool_map {X Y : (w.P U).Seq} {a b : (K U A).Seq} (f : Mor X Y) (g : Mor a b) :
    (w.pool U).map ((w.P U).q.map f) g = (w.P U).q.map ((w.seq U).map f g) :=
  (w.preserves U).funQ_map _ f g

theorem pool_map_raw {X Y : (w.P U).cat} {a b : (K U A).Seq}
    (f : ∀ i, Mor (X.rep i) (Y.rep i)) (g : Mor a b) :
    (w.pool U).map ((w.P U).map X Y f) g =
      (w.P U).map (w.pool U X a) (w.pool U Y b)
        (fun i => w.act.map (f i) (((K U A).eval i).map g)) :=
  w.pool_map U ((w.P U).raw X Y f) g

section
variable (A)

/-- Diagonal before quotient. -/
@[instance_reducible] def dia : TFun A (K U A).Seq where
  obj X := (K U A).seqObj (fun _ => X) ⟨_,Eventually.of_forall fun _ => le_rfl⟩
  map f := (K U A).seqMor _ _ fun _ => f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := .refl _
  mul_nat f g := (K U A).seqMor_ext fun _ => (TFun.id A).mul_nat f g
  assoc X Y Z := (K U A).seqMor_ext fun _ => (TFun.id A).assoc X Y Z
  braid X Y := (K U A).seqMor_ext fun _ => (TFun.id A).braid X Y
  unit := .refl _
  lunit X := (K U A).seqMor_ext fun _ => (TFun.id A).lunit X
  runit X := (K U A).seqMor_ext fun _ => (TFun.id A).runit X
end

@[instance_reducible] def step : ActionA (w.P U).cat A :=
  (w.pool U).restrict (dia A U)

theorem step_coherent : (w.step U).Coherent :=
  (w.pool_coherent U).restrict _

theorem step_measured : (w.step U).IsMeasured where
  left_exact X _ _ _ _ _ h := w.pool_exact_left U X
    (((K U A).seq_short_iff ((dia A U).map _) ((dia A U).map _)).mpr fun _ => h)
  right_exact a := w.pool_exact_right U (dia A U a)
  len_mul X a := (w.len_pool U X (dia A U a)).trans (congrArg _
    (tendsto_nhds_unique (U.ranked_transfers _ ((K U A).q (dia A U a))) tendsto_const_nhds))

open Law

omit [Abel A] [Tensor A] [Measured A] [TensorMeasured A] [Serre.Available] in
private theorem natural_vals {D E : Ac.{0}} (r : Reading E)
    (S : BiAF D A D) (T : BiAF E A E) (F : AF D E)
    (e : BiAI (T.pre F (AF.id A)) (S.post F)) {ι : Type} [Fintype ι] (p : Fmt D ι) :
    r.vals T (p.map F) = (r.pre F).vals S p :=
  r.vals_map e p

abbrev pv {ι : Type} [Fintype ι] := (lengthReading w.l).vals (ι := ι) w.act.toBiAF

theorem step_vals {ι : Type} [Fintype ι] (p : Fmt (w.P U).Seq ι) :
    Tendsto (fun i => w.pv (p.map ((w.P U).eval i))) U.f
      (𝓝 ((p.map (w.P U).q).portVal (w.step U).toBiAF)) := by
  let S := ((w.seq U).restrict (dia A U)).toBiAF
  have hc : (p.map (w.P U).q).portVal (w.step U).toBiAF =
      ((reading _).pre (w.P U).q).vals S p :=
    natural_vals (reading _) S (w.step U).toBiAF (w.P U).q
      ⟨fun _ _ => IsoA.refl _,fun f g =>
        (Mor.seq_aid _).trans ((w.pool_map U f ((dia A U).map g)).trans (Mor.aid_seq _).symm)⟩ p
  rw [hc]
  have hi (i) : w.pv (p.map ((w.P U).eval i)) =
      ((lengthReading w.l).pre ((w.P U).eval i)).vals S p :=
    natural_vals (lengthReading w.l) S w.act.toBiAF ((w.P U).eval i)
      ⟨fun _ _ => IsoA.refl _,fun _ _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩ p
  simp only [hi]
  refine Reading.tendsto_vals S p (w.limit U _) (w.limit U _) fun a b f => ?_
  exact (w.transfers U).rk ((w.P U).q _) ((w.P U).q _) (fun i => ((w.P U).eval i).map f)

theorem step_constant {ι : Type} [Fintype ι] (p : Fmt C ι) :
    ∃ q : Fmt (w.P U).cat ι, q.portVal (w.step U).toBiAF = w.pv p := by
  let d (X : C) := (w.P U).seqObj (fun _ => X)
    (w.ok_limit U tendsto_const_nhds)
  let r : Fmt (w.P U).Seq ι :=
    ⟨d p.src,d p.tgt,fun j => (w.P U).seqMor _ _ fun _ => p.arr j⟩
  exact ⟨_,tendsto_nhds_unique (w.step_vals U r)
    (show Tendsto (fun _ => w.pv p) _ _ from tendsto_const_nhds)⟩

@[instance_reducible] def bench : Bench A where
  H := (w.P U).cat
  S := w.step U
  coherent := w.step_coherent U
  meas := w.step_measured U

def seqBattery (b : I → A) (hb : ∀ i, len A (b i) = 1) : (K U A).Seq :=
  (K U A).seqObj b ⟨1,Eventually.of_forall fun i => (hb i).le⟩

/-- Unit sequences yield bench self-extensions. -/
@[instance_reducible] def boost (b : I → A) (hb : ∀ i, len A (b i) = 1) :
    BExt (w.bench U) (w.bench U) where
  toModFun :=
    ((w.pool U).amp (w.pool_coherent U) (seqBattery U b hb)).restrict (dia A U)
  scales := by
    have h : len _ ((K U A).q (seqBattery U b hb)) = 1 :=
      tendsto_nhds_unique (U.ranked_transfers _ ((K U A).q (seqBattery U b hb)))
        (tendsto_const_nhds.congr (fun i => (hb i).symm))
    exact AF.scales_one_iff.mpr ⟨w.pool_exact_right U _,fun X =>
      (w.len_pool U X _).trans (by rw [h,mul_one]; rfl)⟩

end WeightedAct
end OAI.NumberTheory.Langlands
