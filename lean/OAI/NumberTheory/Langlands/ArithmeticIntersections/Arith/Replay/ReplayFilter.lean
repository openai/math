module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.StalksAction
import OAI.NumberTheory.Langlands.UFrame.Diagonal
import OAI.NumberTheory.Langlands.FunctorExt

/-!
# Sections and filters for diagonal return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay

open scoped Ac Topology Swing
open Filter Stalks

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {R : I → Arith}
  {T L W D : Arith} {s : Map T L} {s' : Map W D}


abbrev pool (U : UFrame I) (V : UFrame J) := V.bind fun _ => U

abbrev raws (R : I → Arith) (J : Type) : (Σ _ : J, I) → Arith :=
  fun x => R x.2

abbrev atSec (σ : I → J) (i : I) : Σ _ : J, I := ⟨σ i, i⟩

section

variable (U V)

def stream : Filter (I → J) :=
  countableGenerate {s | ∃ p : (Σ _ : J, I) → Prop, (∀ᶠ x in (pool U V).f, p x) ∧
    s = {σ | ∀ᶠ i in U.f, p (atSec σ i)}}
instance : CountableInterFilter (stream U V) := by unfold stream; infer_instance

instance [U.CI] : (stream U V).NeBot := by
  constructor
  intro hb
  have : ∅ ∈ stream U V := by rw [hb]; simp
  obtain ⟨S, h, c, k⟩ := mem_countableGenerate_iff.mp this
  have := c.to_subtype
  choose p hp eq using fun x : S => h x.property
  obtain ⟨σ,w⟩ := U.diagonal_countable V.f (fun x j i => p x ⟨j,i⟩) hp
  apply Set.notMem_empty σ
  apply k
  intro x hx
  change σ ∈ (⟨x,hx⟩ : S).val
  rw [eq]
  exact w _

end

theorem passes {p : (Σ _ : J, I) → Prop} (h : ∀ᶠ x in (pool U V).f, p x) :
    ∀ᶠ σ in stream U V, ∀ᶠ i in U.f, p (atSec σ i) := by
  let s := {σ | ∀ᶠ i in U.f, p (atSec σ i)}
  exact mem_countableGenerate_iff.mpr
    ⟨{s}, Set.singleton_subset_iff.mpr ⟨p,h,rfl⟩, Set.countable_singleton _, by simp [s]⟩

theorem passes_lim {α : Type} {f} {l : Filter α} [l.IsCountablyGenerated]
    (h : Tendsto f (pool U V).f l) :
    ∀ᶠ σ in stream U V, Tendsto (fun i => f (atSec σ i)) U.f l := by
  obtain ⟨s,b⟩ := l.exists_antitone_basis
  simp only [b.tendsto_right_iff, true_implies] at h ⊢
  exact eventually_countable_forall.mpr fun n => passes (h n)

theorem passes_ui {A : ∀ x, (raws R J x).Bundle} (h : UI (pool U V) A) :
    ∀ᶠ σ in stream U V, UI U (R := R) (fun i => A (atSec σ i)) := by
  obtain ⟨c,r⟩ := h.rank
  choose t ht using fun q : {q : ℚ // 0 < (q : ℝ)} => h.upper _ q.property
  choose s hs using fun q : {q : ℚ // 0 < (q : ℝ)} => h.lower _ q.property
  filter_upwards [passes r,
    eventually_countable_forall.mpr (fun q => passes (ht q)),
    eventually_countable_forall.mpr (fun q => passes (hs q))] with σ r ht hs
  refine ⟨⟨c,r⟩, fun ε h => ?_, fun ε h => ?_⟩
  · obtain ⟨q,a,b⟩ := exists_rat_btwn h
    exact ⟨_, (ht ⟨q,a⟩).mono fun _ h => h.trans (EReal.coe_le_coe b.le)⟩
  · obtain ⟨q,a,b⟩ := exists_rat_btwn h
    exact ⟨_, (hs ⟨q,a⟩).mono fun _ h => h.trans
      (EReal.coe_le_coe (add_le_add_right b.le _))⟩

variable (U V R)

abbrev πB (R : I → Arith) := Ac.pi fun i => (R i).B
abbrev πG (R : I → Arith) := Ac.pi fun i => (R i).G
abbrev πC (R : I → Arith) := Ac.pi fun i => (R i).C

abbrev genπ : TFun (πB R) (πG R) := TFun.piMap fun i => (R i).genT

abbrev gSub := U.seqSub fun i => (R i).G

@[instance_reducible]
def cutG (σ : I → J) : TFun (GSeq (pool U V) (raws R J)) (πG R) :=
  (gSub _ _).preT (TFun.pi fun i => Ac.evalT _ (atSec σ i))

variable {U V R}
  (c : UIClosed U R) (d : UIClosed (pool U V) (raws R J))

@[instance_reducible]
def cutB (σ : I → J) : TFun (UISeq d) (πB R) :=
  d.sub.preT (TFun.pi fun i => Ac.evalT _ (atSec σ i))

private theorem chase {A B : Ac} (F : AF A B) {X Y} (f : Mor Y (F X)) :
    aid _ ≫ₐ f = f ≫ₐ F.map (aid _) := by simp

theorem cut_square (σ : I → J) :
    d.genT ⋙ₜ cutG U V R σ = cutB d σ ⋙ₜ genπ R := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl)
    (fun X Y => heq_of_eq <| IsoA.ext <| Mor.pi_ext fun i =>
      chase (R i).gen ((R i).genT.mul (X.1 (atSec σ i)) (Y.1 (atSec σ i))).hom)
    (heq_of_eq <| IsoA.ext <| Mor.pi_ext fun i => chase (R i).gen (R i).genT.unit.hom)


theorem incl_square :
    c.genT ⋙ₜ (gSub U R).inclT = c.sub.inclT ⋙ₜ genπ R := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl)
    (fun X Y => heq_of_eq <| IsoA.ext <| Mor.pi_ext fun i =>
      chase (R i).gen ((R i).genT.mul (X.1 i) (Y.1 i)).hom)
    (heq_of_eq <| IsoA.ext <| Mor.pi_ext fun i => chase (R i).gen (R i).genT.unit.hom)

theorem ui_echo {A : ∀ i, (R i).Bundle} (h : UI U A) :
    UI (pool U V) (R := raws R J) (fun x => A x.2) where
  rank := ⟨_, V.eventually_bind.mpr (.of_forall fun _ => h.rank.choose_spec)⟩
  upper ε e := ⟨_, V.eventually_bind.mpr (.of_forall fun _ => (h.upper ε e).choose_spec)⟩
  lower ε e := ⟨_, V.eventually_bind.mpr (.of_forall fun _ => (h.lower ε e).choose_spec)⟩

@[instance_reducible]
def echo : TFun (UISeq c) (UISeq d) :=
  d.sub.liftT (c.sub.preT (TFun.pi fun x => Ac.evalT _ x.2))
    fun A => ui_echo (UISeq.ui A)

theorem cut_echo (σ : I → J) : echo c d ⋙ₜ cutB d σ = c.sub.inclT := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl)
    (fun _ _ => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_)) <;>
    exact Mor.pi_ext fun _ => Mor.aid_seq _

structure Pull where
  b : TFun (UISeq d) (Fixed (stream U V) (UISeq c))
  g : TFun (GSeq (pool U V) (raws R J)) (Fixed (stream U V) (GSeq U R))
  b_eq : b ⋙ₜ act _ c.sub.inclT ≋ₜ point (cutB d)
  g_eq : g ⋙ₜ act _ (gSub U R).inclT ≋ₜ point (cutG U V R)

theorem pull_exists : Nonempty (Pull c d) := by
  have hb (X : UISeq d) : ∀ᶠ σ in stream U V,
      ∃ Y, Nonempty (IsoA (c.sub.inclT Y) (cutB d σ X)) :=
    (passes_ui (UISeq.ui X)).mono fun σ h =>
      ⟨⟨cutB d σ X,h⟩, ⟨.refl _⟩⟩
  have hg (X : GSeq (pool U V) (raws R J)) : ∀ᶠ σ in stream U V,
      ∃ Y, Nonempty (IsoA ((gSub U R).inclT Y) (cutG U V R σ X)) := by
    obtain ⟨k,h⟩ := X.2
    exact (passes h).mono fun σ e =>
      ⟨⟨cutG U V R σ X,⟨k,e⟩⟩, ⟨.refl _⟩⟩
  obtain ⟨b,eb⟩ := lift_full (P := point (cutB d)) (K := c.sub.inclT)
    c.sub.incl_full c.sub.incl_faithful hb
  obtain ⟨g,eg⟩ := lift_full (P := point (cutG U V R)) (K := (gSub U R).inclT)
    (gSub U R).incl_full (gSub U R).incl_faithful hg
  exact ⟨⟨b,g,eb,eg⟩⟩

variable {c d}

theorem Pull.square (p : Pull c d) :
    d.genT ⋙ₜ p.g ≋ₜ p.b ⋙ₜ act _ c.genT := by
  apply Swing.of_act_full (K := (gSub U R).inclT) (gSub U R).incl_full
    (gSub U R).incl_faithful
  rw [TFun.seq_assoc, TFun.seq_assoc, act_seq, incl_square, ← act_seq,
    ← TFun.seq_assoc p.b]
  refine (p.g_eq.pre _).trans <| Swing.trans ?_ (p.b_eq.symm.post _)
  rw [pre_point]
  simp_rw [cut_square]
  exact Swing.refl _

theorem Pull.echoEq (p : Pull c d) :
    echo c d ⋙ₜ p.b ≋ₜ constant _ _ := by
  apply Swing.of_act_full (K := c.sub.inclT) c.sub.incl_full c.sub.incl_faithful
  rw [TFun.seq_assoc]
  refine (p.b_eq.pre _).trans ?_
  rw [pre_point, constant, act, point_map, TFun.id_seq]
  simp_rw [cut_echo]
  exact Swing.refl _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Replay
