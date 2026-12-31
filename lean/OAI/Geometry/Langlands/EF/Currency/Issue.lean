module

public import OAI.Geometry.Langlands.EF.Currency.Tuning.Adapter
import OAI.Geometry.Langlands.EF.Currency.Soft
import OAI.Geometry.Langlands.EF.CheapRules
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
Issuing tokens (first settings) and jobs (second settings).

Token packs a base bin tag with a shift. Job packs an event tag
with counts (determined by event) and a shift. A unique event may be
accepted, checking job metadata and token tag on the first arc. With
matching token bins this suffices for both two-bar substitutions.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

def select {I : Type} (p : I → Prop) (f : I → ℤ) : ℤ :=
  ∑ᶠ i, iv (p i) * f i

lemma select_yes {I : Type} {p : I → Prop} (uniq : ∀ a b, p a → p b → a = b)
    {a : I} (ha : p a) (f : I → ℤ) : select p f = f a := by
  rw [select, finsum_eq_single _ a, iv, ite_eq_left ha, one_mul]
  intro b h
  rw [iv, ite_eq_right (fun hb => h (uniq b a hb ha)), zero_mul]

lemma select_no {I : Type} {p : I → Prop} (no : ¬ ∃ a, p a) (f : I → ℤ) :
    select p f = 0 := by
  push Not at no
  simp [select, iv, no]

namespace Window

open Param Template

variable {k Z : ℕ} {p : Plan k Z} {c : Catalog p} {t : Tuning c}
    {P K v : ℕ} (w : Window t P K v)

def shift (a : t.param.Tok K v) : Shift (K + v.log2) := (a.1,a.2.1)

def arc (a : t.param.Tok K v) (x : Bool → t.param.Port v) : ℤ :=
  select (fun b => a.2.2 = t.tag b)
    (fun b => (w.year.first.gates b (shift a)).value (t.pins x))

private lemma arc_yes {a : t.param.Tok K v} {b} (hb : a.2.2 = t.tag b) (x) :
    w.arc a x = (w.year.first.gates b (shift a)).value (t.pins x) :=
  select_yes (fun _ _ e e' => t.tag.injective (e.symm.trans e')) hb _

private lemma arc_no {a : t.param.Tok K v} (h : ¬ ∃ b, a.2.2 = t.tag b) (x) : w.arc a x = 0 :=
  select_no h _

section

variable {h : Span p}

def label (e : Event c h) :
    BitVec t.param.B × (Fin (h.val+1) → BitVec t.param.b) :=
  (t.code h e, fun i => BitVec.ofFin ⟨e.dues w.n v i, w.dues_lt e i⟩)

variable (h) (a : Fin h.val → t.param.Tok K v) (j : t.param.Job K v h.val)

def Accept (e : Event c h) : Prop :=
  (a ⟨0,h.pos⟩).2.2 = t.tag e.1 ∧ j.2.2 = w.label e

def knob : Knob (K + v.log2) h.val :=
  (fun i => shift (a i), j.1, j.2.1)

def term (x : Fin h.val → Bool → t.param.Port v) : ℤ :=
  select (w.Accept h a j)
    (fun e => (w.year.gates e (knob h a j)).value (t.stripe x))

lemma unique (e e') (ha : w.Accept h a j e) (hb : w.Accept h a j e') : e = e' :=
  (t.code h).injective (congrArg Prod.fst (ha.2.symm.trans hb.2))

variable {w h a j} {e : Event c h}

lemma dues (ha : w.Accept h a j e) (i) : count j i = e.dues w.n v i := by
  rw [count, ha.2]
  rfl

lemma term_yes (ha : w.Accept h a j e) (x) :
    w.term h a j x = (w.year.gates e (knob h a j)).value (t.stripe x) :=
  select_yes (w.unique h a j) ha _

lemma term_no (ha : ¬ ∃ e, w.Accept h a j e) (x) : w.term h a j x = 0 :=
  select_no ha _

end

open Spokes

private lemma bounded {V D S : Type} [Finite V] [Finite S]
    {p : D → Bool → V} {q : S → Bool → V} {x y}
    (g : Gates p q x y) {N : ℕ} (hy : total y ≤ N) (u) :
    |(g.value u : ℚ)| ≤ 2^N := by
  have e : |g.value u| ≤ (Nat.card (Strings y) : ℤ) := by
    refine (FS.abs_sum_le _).trans ((FS.sum_le (g := fun _ => 1) (fun b => ?_)).trans ?_)
    · rw [FS.abs_prod]
      exact (FS.prod_le (fun _ => abs_nonneg _) fun _ => g.bound ..).trans (by simp)
    · rw [FS.sum_const, nsmul_eq_mul, mul_one]
  rw [Bits.card, width_pi] at e
  simp only [width_fun, width_bool, Nat.card_fin, mul_one] at e
  exact le_trans (by exact_mod_cast e) (pow_le_pow_right₀ (by norm_num) hy)

private lemma two_of_soft {I : Type} [Bits I] {off : I → Obar.Pair} {x s}
    (hw : width I ≤ 5*v) (bound : ∀ i, |(s i : ℚ)| ≤ 2^(t.T*v))
    (hs : Soft off x s) :
    Obar.Two (t.param.M*v) off x s := by
  refine hs.two ((FS.sum_le bound).trans ?_)
  rw [FS.sum_const, nsmul_eq_mul, Bits.card, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  calc width I + t.T*v ≤ (5+t.T)*v := by rw [add_mul]; gcongr
       _ ≤ t.param.M*v := Nat.mul_le_mul_right _ t.height

lemma one (x) :
    Obar.Two (t.param.M*v) tokOffset (demand x) (fun a => w.arc a x) := by
  apply two_of_soft w.tok_small
  · intro a
    by_cases hb : ∃ b, a.2.2 = t.tag b
    · obtain ⟨b,hb⟩ := hb
      rw [w.arc_yes hb]
      exact bounded _ (w.base_width _) _
    · rw [w.arc_no hb]
      simp
  · rw [t.demand_eq]
    let f : c.Base × Shift (K + v.log2) ↪ t.param.Tok K v :=
      ⟨fun z => (z.2.1,z.2.2,t.tag z.1),
        fun _ _ e => Prod.ext (t.tag.injective (congrArg (fun a => a.2.2) e)) (congrArg shift e)⟩
    refine (w.year.first.identity _).embed f (fun _ => rfl)
      (fun z => w.arc_yes (b := z.1) rfl x) ?_
    intro a ha
    apply arc_no
    rintro ⟨b,hb⟩
    exact ha ⟨(b,shift a), Prod.ext rfl (Prod.ext rfl hb.symm)⟩

variable (h : Span p) (a : Fin h.val → t.param.Tok K v)

lemma two (bins : sameBin a) (x) :
    Obar.Two (t.param.M*v) jobOffset (∏ᶠ i, w.arc (a i) (x i))
      (fun j => w.term h a j x) := by
  apply two_of_soft (w.job_small h)
  · intro j
    by_cases he : ∃ e, w.Accept h a j e
    · obtain ⟨e,he⟩ := he
      rw [term_yes he]
      exact bounded _ (w.event_width _) _
    · simp [term_no he]
  by_cases hb : ∃ b, (a ⟨0,h.pos⟩).2.2 = t.tag b
  · obtain ⟨b,hb⟩ := hb
    rw [finprod_congr (fun i => w.arc_yes ((bins i _).trans hb) (x i))]
    let f (z : c.Next h b × Shift (K + v.log2)) : t.param.Job K v h.val :=
      (z.2.1,z.2.2,w.label (h := h) ⟨b,z.1⟩)
    have ok z : w.Accept h a (f z) ⟨b,z.1⟩ := ⟨hb,rfl⟩
    have inj : Function.Injective f := by
      intro z z' eq
      have e := w.unique h a _ _ _ (eq ▸ ok z) (ok z')
      exact Prod.ext (eq_of_heq (Sigma.mk.inj e).2)
        (congrArg (fun j => (j.1,j.2.1)) eq)
    refine (w.year.substitute (h := h) b (fun i => shift (a i)) (t.stripe x)).embed
      ⟨f,inj⟩ (fun _ => rfl) (fun z => term_yes (ok z) x) ?_
    intro j hj
    apply term_no
    rintro ⟨⟨b',d⟩,hd⟩
    have : b = b' := t.tag.injective (hb.symm.trans hd.1)
    subst b'
    exact hj ⟨(d,j.1,j.2.1), Prod.ext rfl (Prod.ext rfl hd.2.symm)⟩
  · refine (Soft.zero _).congr (fun _ => rfl) (Eq.symm ?_) (fun j => Eq.symm ?_)
    · by_contra ne
      exact FS.ne_of_prod_ne ne ⟨0,h.pos⟩ (w.arc_no hb _)
    · exact term_no (fun ⟨_,ha⟩ => hb ⟨_,ha.1⟩) _

lemma cheap (target : p.Target) (j) :
    CheapCtx (cost P a j) (bulk (w.term h a j)) := by
  by_cases hz : ∀ x, w.term h a j x = 0
  · have z : bulk (w.term h a j) = fun _ _ => 0 := by
      funext _ _
      simp [bulk,hz]
    rw [z]
    exact .zero
  obtain ⟨x,hx⟩ := not_forall.mp hz
  have he : ∃ e, w.Accept h a j e := by
    by_contra no
    exact hx (term_no no x)
  obtain ⟨e,he⟩ := he
  rw [term_yes he] at hx
  rw [funext (term_yes he)]
  apply (t.cheap e _ _).mono
  refine (w.year.settlement target w.lo t.cover _ _ hx).trans (le_of_eq ?_)
  rw [cost, Finset.sum_congr rfl (fun i _ => dues he i)]
  rw [Knob.level, level, ← add_assoc]
  rfl

end Window

end OAI.Geometry.Langlands.EF.Currency
