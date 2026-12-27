module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bosun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Junction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Roc

/-!
# Connecting a landing and vertical marks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.P4.Landing _root_.CategoryTheory CategoryTheory Limits Category

namespace BSD.P4.Graph.Roc

open Rec Depth

variable {D : Type*} [Category* D] [Preadditive D] [RankCat D] [IntegralCat D]
  {T : TameSys D} {r : Regime}
  [T.Law] [T.RankComplete] [T.integral.RankComplete]
  {ι : Type} [Fintype ι] {W : SCat T r}
  {R : Stack (RCat T r)} {q : Reactor R} {L : Loft q}
  (x : Roc ι W L)

local notation "π" => SCat.forget T r

abbrev raisedReactor : Reactor x.stack := q.raiseStrong x.pot

abbrev floorX : Slots (SCat T r) :=
  (L.X L.start).raiseStrong ⟨(x.cost.X _).easy.sum.potent⟩
abbrev upper : Slots (SCat T r) :=
  L.B.raiseStrong ⟨x.cost.B.easy.sum.potent⟩

def sectionFrame (i : ℤ) : SumFrame (x.floorX.term i) (x.D.term i) (x.upper.term i) :=
  (L.seg.seat i).raiseStrong (x.cost.seg_term.potent i)

def castF (i : ℤ) : x.floorX.term i ⟶ x.low.term i :=
  (L.F L.start i).raiseStrong ((x.cost.F _).potent i)

def castQ (i : ℤ) : x.upper.term i ⟶ x.X.term i :=
  (L.vert.qB i).raiseStrong (x.cost.qB.potent i)

def castB (i : ℤ) : x.upper.term i ⟶ x.upper.term (i+1) :=
  (L.dB i).raiseStrong (x.cost.int_dB i).potent

lemma forget_section (i : ℤ) :
    (π).map (x.sectionFrame i).inl = L.inc L.start i :=
  L.seg_inc i

lemma forget_Q (i : ℤ) :
    (π).map (x.castQ i) = L.vert.qB i := rfl

lemma forget_seat_inl (i : ℤ) :
    (π).map (x.base.seat i).inl = (L.legs.seat i).inl :=
  congrArg SumFrame.inl (x.forget_seat i)

lemma forget_seat_inr (i : ℤ) :
    (π).map (x.base.seat i).inr = (L.legs.seat i).inr :=
  congrArg SumFrame.inr (x.forget_seat i)

lemma inl_cast (i : ℤ) :
    (x.sectionFrame i).inl ≫ x.castQ i = -(x.castF i ≫ (x.base.seat i).inr) := by
  apply viaForget
  rw [Functor.map_comp, forget_section, Functor.map_neg, Functor.map_comp, forget_seat_inr]
  exact L.vert.inc_qB i

lemma inr_cast (i : ℤ) :
    (x.sectionFrame i).inr ≫ x.castQ i = (x.base.seat i).inl := by
  apply viaForget
  rw [forget_seat_inl]
  exact L.vert.inr_qB i

lemma cast_comm (i : ℤ) :
    x.castQ i ≫ x.d i = x.castB i ≫ x.castQ (i+1) :=
  viaForget (L.vert.qB_d i)

lemma jump {a : ℝ} (h : R.base ≤ a) (g : a + R.gain ≤ L.start) (i : ℤ) :
    x.stack.slide a L.start i ≫ (x.base.seat i).inr ≫ x.d i =
    x.raisedReactor.jump a L.start i ≫ (x.base.seat (i+1)).inr := by
  have low : a ≤ L.vert.start := (le_add_of_nonneg_right R.gain_nonneg).trans g
  have j := L.vert.qR_d_at h (show _ ≤ L.vert.start from g) i
  rw [L.vert.qR_low low, assoc, L.vert.qR_start] at j
  apply viaForget
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, forget_seat_inr, forget_seat_inr]
  exact j

section
variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]
  {p : Nat.Primes} (K : Keel C (SCat T r) p)

/-- The realized muted vertical quotient. -/
@[instance_reducible]
def realized : CochainComplex C ℤ :=
  CochainComplex.of _ (fun i => K.rev.map (x.d i))
    (fun i => by rw [← K.rev.map_comp, x.sq, K.rev.map_zero])

lemma realized_d (i : ℤ) :
    (x.realized K).d i (i+1) = K.rev.map (x.d i) :=
  CochainComplex.of_d _ (fun j => K.rev.map (x.d j)) i

open Local Keel

variable {K} {G H B : CochainComplex C ℤ} {U : ∀ i, Slot p (H.X i)}
  [HasColimitsOfShape ℝ C] [HasExactColimitsOfShape ℝ C]
  [SharedCat.SubobjectComplete C]
  {a c t : ℝ} {dly : ℕ}
  {b : Wharf H U (x.raisedReactor.image K.rev) a L.start}

abbrev loop {X : SCat T r} {A : C} {v : A ⟶ K.rev.obj X} (h : K.Tie v) :
    Knot π K.rev := ⟨X, A, v, h.mono⟩

/-- Compatibility with the integral patching. -/
structure Bollard (h : Afloat b c t dly) (g : G ⟶ H) (j : G ⟶ B) where
  obeys : K.Obeys
  patch (i : ℤ) : Patch (U i) (g.f i)
  hook (i : ℤ) : (patch i).X L.start ⟶ K.rev.obj (x.floorX.term i)
  arch (i : ℤ) : B.X i ⟶ K.rev.obj (x.upper.term i)
  tied (i : ℤ) : K.Tie (hook i)
  arch_tied (i : ℤ) : K.Tie (arch i)
  inc (i : ℤ) :
    (loop (tied i)).Lash (loop (arch_tied i))
      (L.inc L.start i) ((patch i).emb L.start ≫ j.f i)
  d (i : ℤ) :
    (loop (arch_tied i)).Lash (loop (arch_tied (i+1)))
      (L.dB i) (B.d i (i+1))
  reading (i : ℤ) :
    (loop (tied i)).Lash (K.top (x.low.term i))
      (L.F L.start i) ((patch i).loc L.start ≫ b.read L.start L.start i)
  reach (i : ℤ) : ∃ v u, 𝟙 _ = v ≫ x.castF i + u ≫ x.stack.slide a L.start i

namespace Bollard

variable {x} {h : Afloat b c t dly} {g : G ⟶ H} {j : G ⟶ B}
  (e : x.Bollard h g j)

lemma arch_cast (i : ℤ) :
    e.arch i ≫ K.rev.map (x.castB i) = B.d i (i+1) ≫ e.arch (i+1) :=
  (e.d i).square rfl

@[instance_reducible]
def junction : Junction h g j (x.realized K) where
  patch := e.patch
  X := x.floorX.term
  P := x.D.term
  Z := x.upper.term
  hook := e.hook
  arch := e.arch
  tied := e.tied
  arch_tied := e.arch_tied
  seg := x.sectionFrame
  sober i := e.obeys.sober (x.cost.int_seg_term i)
  rep i := (x.base.seat i).image K.rev
  F := x.castF
  q i := K.rev.map (x.castQ i)
  seg_eq i := ((e.inc i).square (x.forget_section i)).trans (assoc ..)
  read_eq i := (e.reading i).top_agree
  inl i := by rw [← K.rev.map_comp, x.inl_cast, K.rev.map_neg, K.rev.map_comp]; rfl
  inr i := by rw [← K.rev.map_comp, x.inr_cast]; rfl
  comm i := by
    erw [realized_d, ← K.rev.map_comp, x.cast_comm, K.rev.map_comp,
      reassoc_of% e.arch_cast]
  jump i _ := by
    have d := congrArg K.rev.map (x.jump b.base b.gain i)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
      x.stack.map_slide, x.raisedReactor.map_jump] at d
    erw [realized_d]
    exact d
  rat i := K.local_obj _
  reach := e.reach

variable [HasExactColimitsOfShape ℕ C]

abbrev quay : Quay h.mooring g j (x.realized K) :=
  e.junction.quay

abbrev archLoop (i : ℤ) := loop (e.arch_tied i)

lemma q_lash (i : ℤ) :
    (e.archLoop i).Lash (K.top (x.X.term i)) (L.vert.qB i) (e.quay.qB.f i) :=
  ((Knot.Lash.to_full _).comp (K.top_map (x.castQ i))).congr (id_comp _) rfl

variable {A : C} {v : A ⟶ K.rev.obj W}
open SharedCat
local notation "Q" => Frac.functor (some (p : ℕ))

lemma mark (vm : K.Tie v) {z : W ⟶ x.X.term 1}
    {μ : (π).obj W ⟶ L.B.term 1} {n : (Q).obj A ⟶ (Q).obj (B.X 1)}
    (b : ((loop vm).post Q).Lash ((e.archLoop 1).post Q) μ n)
    (m : (π).map z = μ ≫ L.vert.qB 1) :
    n ≫ (Q).map (e.quay.qB.f 1) = (Q).map (v ≫ K.rev.map z) := by
  have lash : (loop vm).Lash (K.top (x.X.term 1)) ((π).map z)
      (v ≫ K.rev.map z) :=
    ((Knot.Lash.to_full _).comp (K.top_map _)).congr (id_comp _) rfl
  exact (b.comp ((e.q_lash 1).post Q)).settle (lash.post Q) m.symm

end Bollard

end

open Local SharedCat

namespace Bollard

variable {P : Probe.{0}} [P.Saturated] {p : Nat.Primes}
  (F : SCat T r ⥤ Strong P) [F.Additive]
  (K : Fleet P p .H)

lemma realized_eq : x.realized (K.toKeel.pull F) = (x.pre F).cx K := rfl

variable {x} {G H B : CochainComplex P.RAb ℤ} {U : ∀ i, Slot p (H.X i)}
  {a c t : ℝ} {dly : ℕ}
  {b : Wharf H U (x.raisedReactor.image (K.toKeel.pull F).rev) a L.start}
  {h : Afloat b c t dly} {g : G ⟶ H} {j : G ⟶ B}
  (e : x.Bollard h g j)

lemma lat (i : ℤ) :
    e.quay.lat i = (x.pre F).lat K (b.lat L.start) i := by
  rw [Pre.lat, x.frame]
  rfl

local notation "Q" => Frac.functor (some (p : ℕ))
local notation "V" => K.toKeel.pull F

lemma takes {A : P.RAb} {v : A ⟶ (V).rev.obj W} (hv : (V).Tie v)
    {I : Sort*} {J : I → Sort*}
    (μ : ∀ i, J i → ((π).obj W ⟶ L.B.term 1))
    (n : ∀ i, J i → ((Q).obj A ⟶ (Q).obj (B.X 1)))
    (w : ∀ i k, ((loop hv).post Q).Lash ((e.archLoop 1).post Q) (μ i k) (n i k)) :
    ∃ q : Quay h.mooring g j ((x.pre F).cx K),
      (∀ i, q.lat i = (x.pre F).lat K (b.lat L.start) i) ∧
      ∀ i k (z : W ⟶ x.X.term 1), (π).map z = μ i k ≫ L.vert.qB 1 →
        n i k ≫ (Q).map (q.qB.f 1) = (Q).map (v ≫ (V).rev.map z) :=
  ⟨e.quay, e.lat F K, fun i k _ => e.mark hv (w i k)⟩

end Bollard
end BSD.P4.Graph.Roc

end OAI.NumberTheory.BirchSwinnertonDyer
