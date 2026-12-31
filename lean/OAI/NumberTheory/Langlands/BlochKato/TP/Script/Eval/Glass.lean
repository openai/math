module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Still
public import OAI.NumberTheory.Langlands.ED.Pivoting.WordFrame
import OAI.NumberTheory.Langlands.ED.RowLaws
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Framing a constant-length elliptic slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open scoped Ac
variable {C : Ac.{0}}

section

variable [Abel C] {I S : Type} {X : I → C} (b : I → I)
  (p : ∀ i, S → Mor (X i) (X (b i)))
  (dis : ∀ i a c, a ≠ c → ∀ x, p i a x = 0 → p i c x = 0 → x = 0)
  (comm : ∀ i a c, p i a ≫ₐ p (b i) c = p i c ≫ₐ p (b i) a)

include comm in
private lemma axial (i a c) : (p i a).Sends (p i c).ker (p (b i) c).ker := by
  intro x hx
  rw [Mor.mem_ker] at *
  rw [← Mor.seq_apply,comm,Mor.seq_apply,hx,Mor.map_zero]

include dis comm

private lemma links (i a) (s : Finset S) (ha : a ∉ s) :
    (p i a).ker ⊓ (s.sup fun c => (p i c).ker) = ⊥ := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sup_insert]
    simp only [Finset.mem_insert, not_or] at ha
    refine bot_unique ?_
    intro x hx
    change x = 0
    apply dis i a c ha.1 x hx.1
    change p i c x ∈ (⊥ : Sb _)
    rw [← ih (b i) ha.2]
    refine ⟨axial b p comm i c a hx.1, ?_⟩
    suffices (p i c).ker ⊔ (s.sup fun r => (p i r).ker) ≤
        (p i c).pull (s.sup fun r => (p (b i) r).ker) from this hx.2
    refine sup_le ?_ (Finset.sup_le ?_)
    · rw [← Mor.push_le_iff,Mor.push_ker]; exact bot_le
    intro r hr y hy
    exact Finset.le_sup (f := fun r => (p (b i) r).ker) hr (axial b p comm _ _ _ hy)

private lemma axial_choice [Measured C] (i) :
    {a | ¬ (p i a).Monic}.Countable := by
  have hj (s : Finset S) : rk (s.sup fun a => (p i a).ker) = ∑ a ∈ s, rk (p i a).ker := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Sb.rk_bot]
    | @insert a s ha ih =>
      have h := rk_sup_add_rk_inf (p i a).ker (s.sup fun a => (p i a).ker)
      rw [links b p dis comm _ _ s ha,Sb.rk_bot,add_zero,ih] at h
      rwa [Finset.sup_insert, Finset.sum_insert ha]
  have sum : Summable (fun a => rk (p i a).ker) := by
    refine summable_of_sum_le (c := rk (⊤ : Sb (X i)))
      (fun a => Eq.ge (Sb.rk_bot _)|>.trans (rk_mono bot_le)) ?_
    intro s
    rw [← hj]
    exact rk_mono le_top
  refine sum.countable_support.mono ?_
  intro a ha he
  exact ha (Mor.monic_iff_ker.mpr
    (eq_of_le_of_rk_ge bot_le (he.trans (Sb.rk_bot _).symm).le).symm)

end

open ED ED.Division ArithmeticGeometry.Langlands.Script Sea
variable [Abel C] [Tensor C] [Scalar C] [Sea C] [Division]
  {d : Type} [Fintype d] {A : Diagram d C}

variable [Measured C]

structure Glass (A : Diagram d C) : Prop where
  add {W V} (f g : Arrow W V) : A.map (f+g) = A.map f + A.map g
  seq {W V U} (f : Arrow W V) (g : Arrow V U) : A.map (comp f g) = A.map f ≫ₐ A.map g
  id (W) : A.map (Division.id W) = aid _
  joint (W v x) : A.map (sqS W v) x = 0 → A.map (sqT W v) x = 0 → x = 0
  scalar (a : K0) : A.map (a • Division.id 0) = Scalar.op _ a
  length (W) : len C (A W) = len C (A 0)

namespace Glass
open Division.Laws

private def p (A : Diagram d C) (v : d → GaussRat) (W) (a : k C) :=
  A.map (sqS W v) + A.map (sqT W v) ≫ₐ act _ a

variable [Division.Laws]

private lemma comm (h : Glass A) (v W a b) :
    p A v W a ≫ₐ p A v _ b = p A v W b ≫ₐ p A v _ a := by
  have e : A.map (sqS W v) ≫ₐ A.map (sqT _ v) =
      A.map (sqT W v) ≫ₐ A.map (sqS _ v) := by
    rw [← h.seq, ← h.seq]
    exact congrArg A.map (symbol_injective (by
      simp only [symbol_comp,symbol_sqT,symbol_sqS]
      rw [mul_comm]))
  simp only [p, Mor.add_seq,Mor.seq_add,Mor.seq_assoc]
  rw [natural,natural]
  rw [natural]
  conv_rhs =>
    rw [← Mor.seq_assoc (act _ b) (A.map _) _, natural]
  simp only [← Mor.seq_assoc,e]
  exact add_add_add_comm ..

omit [Division.Laws] in
private lemma dis (h : Glass A) (v W a b) (hne : a ≠ b) (x)
    (ha : p A v W a x = 0) (hb : p A v W b x = 0) : x = 0 := by
  simp only [p,Mor.add_apply,Mor.seq_apply] at ha hb
  have ht : A.map (sqT W v) x = 0 := by
    refine ((Mor.isUnit_iff _).mp
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (act _))).monic.eq_zero.mp ?_
    rw [map_sub,Mor.sub_apply, sub_eq_zero]
    exact add_left_cancel (ha.trans hb.symm)
  rw [ht, Mor.map_zero,add_zero] at ha
  exact h.joint _ _ x ha ht

lemma pivoting (h : Glass A) : Nonempty (Pivoting A) := by
  have bad : (⋃ v, ⋃ W, {a | ¬ (p A v W a).Monic}).Countable :=
    Set.countable_iUnion (fun v => Set.countable_iUnion fun W =>
      axial_choice (· + twice v) (p A v) (h.dis v) (h.comm v) W)
  have miss {s : Set (k C)} (hs : s.Countable) : ∃ a, a ∉ s := by
    by_contra! h
    exact Set.not_countable_univ (hs.mono (fun _ _ => h _))
  obtain ⟨a,ha⟩ := miss bad
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq,not_exists,not_not] at ha
  have iso (W v) : (p A v W a).IsIso := by
    rw [(len_faithful C).isIso_iff,(len_faithful C).monic_iff.mp (ha v W),
      h.length W,h.length (W + _)]
    exact ⟨rfl,rfl⟩
  refine ⟨⟨fun W => act _ a, fun W v => (iso W v).iso,
    fun _ => natural _ _,fun W v => ?_, h.seq⟩⟩
  rw [natural]
  rfl

lemma still_zero (h : Glass A) :
    ∃ (x : Still d (A 0)) (e : ∀ W, IsoA (A W) (A 0)), e 0 = .refl _ ∧
      ∀ {W V} (f : Arrow W V),
        A.map f ≫ₐ (e V).hom = (e W).hom ≫ₐ x.op (x.point.eval f) := by
  obtain ⟨p⟩ := h.pivoting
  let t := Tide.basin {f : Mor (A 0) (A 0) | p.Word f} (fun _ hf _ hg => p.loop_comm hg hf)
  have hs (a : K0) :
      t.op (algebraMap (k C) t.R (algebraMap K0 (k C) a)) = A.map (a • Division.id 0) := by
    rw [AlgHom.commutes,h.scalar]
    exact Sea.compat _ _
  obtain ⟨x,hx,-⟩ := p.exists_framed h.id h.add t.op.toRingHom t.inj hs
    (fun f hf => ⟨⟨f,Tide.mem_closure hf⟩,rfl⟩)
  refine ⟨⟨t,x⟩,p.path,p.path_zero,fun {W V} f => ?_⟩
  change _ = _ ≫ₐ t.op.toRingHom (x.eval f)
  rw [hx, Pivoting.cal,IsoA.hom_inv_seq]

end Glass

variable {X Y : C}

def twist (g : IsoA X Y) : Mor X X →ₐ[k C] Mor Y Y where
  toFun f := g.inv ≫ₐ f ≫ₐ g.hom
  map_zero' := by simp
  map_one' := by simp [Mor.one_def]
  map_mul' := by simp [Mor.mul_def]
  map_add' := by simp [Mor.add_seq, Mor.seq_add]
  commutes' a := by
    change _ ≫ₐ act _ a ≫ₐ _ = _
    rw [natural, IsoA.inv_hom_seq]
    rfl

omit [Division] [Abel C] [Measured C] in
lemma untwist (g : IsoA X Y) (f) : twist g.symm (twist g f) = f := by
  change g.hom ≫ₐ (g.inv ≫ₐ f ≫ₐ g.hom) ≫ₐ g.inv = f
  simp

def Still.twistAlong (x : Still d X) (g : IsoA X Y) : Still d Y where
  R := x.R
  op := (twist g).comp x.op
  inj := (Function.LeftInverse.injective (untwist g)).comp x.inj
  loc := ⟨fun f h => isUnit_of_map_unit x.op _ (by
    have hu : IsUnit (twist g.symm (twist g (x.op f))) := h.map (twist g.symm)
    rwa [untwist] at hu)⟩
  point := x.point

lemma Glass.frame [Division.Laws] (h : Glass A) (g : IsoA (A 0) X) :
    ∃ (x : Still d X) (e : ∀ W, IsoA (A W) X), e 0 = g ∧
      ∀ {W V} (f : Arrow W V),
        A.map f ≫ₐ (e V).hom = (e W).hom ≫ₐ x.op (x.point.eval f) := by
  obtain ⟨x,e,h0,he⟩ := h.still_zero
  refine ⟨x.twistAlong g, fun W => (e W).trans g, ?_,fun {W V} f => ?_⟩
  · simp [h0]
  · change A.map f ≫ₐ (e V).hom ≫ₐ g.hom =
      (_ ≫ₐ g.hom) ≫ₐ g.inv ≫ₐ x.op (x.point.eval f) ≫ₐ g.hom
    rw [← Mor.seq_assoc, he]
    simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
