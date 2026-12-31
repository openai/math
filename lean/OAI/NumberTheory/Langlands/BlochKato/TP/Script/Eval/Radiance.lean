module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Pairs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Copies

/-!
# Radiance (exact pencils)

Extend the canonical pencil property to columns generating high-degree pencils.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion
open scoped Ac

variable {d S I : Type} [Fintype d] [Division] [TorsionData]

structure Pillar (u : Width d) (f : I → Fun d) : Prop where
  at_sq : ∃ v, u = twice v
  mem : ∀ i, f i ∈ gamma u
  span : ∃ v, ∀ b : Bool, ∃ i j : I, ∃ g ∈ gamma (twice v - u), ∃ h ∈ gamma (twice v - u),
    rowPair v b = f i * g + f j * h

variable {C : Ac} [Abel C] {w : S → Width d} {X : S → C} {a : Ray w X}

def Detects {x y : C} (op : I → Mor x y) (A : Sb x) (B : Sb y) : Prop :=
  ∀ x, (∀ i, op i x ∈ B) → x ∈ A

def Wedge {x y : C} (op : I → Mor x y) (p : I → El x) : Prop :=
  ∀ i j, op i (p j) = op j (p i)

def Ray.tube (a : Ray w X) (s t : S) (f : I → Fun d) : I → Mor (X s) (X t) :=
  fun i => a.go s t (f i)

structure Ray.Filtering (a : Ray w X) (A : ∀ s, Sb (X s)) : Prop where
  send (s t) (g) : g ∈ gamma (w t - w s) → (a.go s t g).Sends (A s) (A t)
  test {s t v} : w t - w s = twice v → Detects (a.tube s t (rowPair v)) (A s) (A t)

structure Ray.Radiant (a : Ray w X) : Prop where
  step (s v) : ∃ t, w t - w s = twice v
  zero : a.Filtering (fun _ => ⊥)
  lift {s t r v} : w t - w s = twice v → w r - w t = twice v →
    ∀ x, Wedge (a.tube t r (rowPair v)) x → ∃ y, ∀ b, a.tube s t (rowPair v) b y = x b

variable {u : Width d} {f : I → Fun d} {s t r : S}

lemma Pillar.step (hf : Pillar u f) (ha : a.Radiant) (s : S) :
    ∃ t, w t - w s = u := by
  obtain ⟨v,rfl⟩ := hf.at_sq
  exact ha.step ..

omit [Division] [TorsionData] in
lemma Detects.eq {x y : C} {op : I → Mor x y} (h : Detects op ⊥ ⊥) {p q}
    (he : ∀ i, op i p = op i q) : p = q :=
  sub_eq_zero.mp (h _ fun i => by simp [he])

lemma Pillar.detect (hf : Pillar u f) (ha : a.Radiant) {A} (hA : a.Filtering A)
    (ht : w t - w s = u) : Detects (a.tube s t f) (A s) (A t) := by
  intro x hx
  subst u
  obtain ⟨v, hv⟩ := hf.span
  obtain ⟨r, hr⟩ := ha.step s v
  apply hA.test hr
  intro b
  obtain ⟨i,j,g,hg,h,hh,e⟩ := hv b
  rw [← hr, sub_sub_sub_cancel_right] at hg hh
  rw [Ray.tube, e, map_add, ← a.seq (hf.mem i) hg, ← a.seq (hf.mem j) hh,
    Mor.add_apply, Mor.seq_apply, Mor.seq_apply]
  exact Sb.add_mem _ (hA.send _ _ _ hg (hx i)) (hA.send _ _ _ hh (hx j))

lemma Pillar.wedge (hf : Pillar u f) (a : Ray w X)
    (ht : w t - w s = u) (hr : w r - w t = u) (x) :
    Wedge (a.tube t r f) (fun i => a.tube s t f i x) := by
  subst u
  intro i j
  simpa only [Ray.tube, Mor.seq_apply] using Mor.congr (a.comm hr (hf.mem j) (hf.mem i)) x

lemma Ray.comm_apply {s t r q : S} (a : Ray w X)
    (e : w q - w r = w t - w s)
    {f g} (hf : f ∈ gamma (w t - w s)) (hg : g ∈ gamma (w r - w s)) (x) :
    a.go t q g (a.go s t f x) = a.go r q f (a.go s r g x) := by
  rw [← Mor.seq_apply, a.comm e hf hg, Mor.seq_apply]

variable [TorsionLaws]

lemma Pillar.lift (hf : Pillar u f) (ha : a.Radiant)
    (ht : w t - w s = u) (hr : w r - w t = u)
    {x} (hx : Wedge (a.tube t r f) x) :
    ∃ y, ∀ i, a.tube s t f i y = x i := by
  subst u
  unfold Wedge Ray.tube at hx
  obtain ⟨v, hv⟩ := hf.span
  obtain ⟨p, hp⟩ := ha.step s v
  obtain ⟨q, hq⟩ := ha.step t v
  have qp : w q - w p = w t - w s := sub_eq_sub_iff_sub_eq_sub.mpr (hq.trans hp.symm)
  have qr : w q - w r = w p - w t :=
    sub_eq_sub_iff_sub_eq_sub.mpr (qp.trans hr.symm)
  have fm (i) : f i ∈ gamma (w r - w t) := hr.symm ▸ hf.mem i
  have hy (b) : ∃ y, ∀ k,
      a.go p q (f k) y = a.go t q (rowPair v b) (x k) := by
    obtain ⟨i,j,g,hg,h,hh,e⟩ := hv b
    rw [← hp, sub_sub_sub_cancel_right] at hg hh
    refine ⟨a.go t p g (x i) + a.go t p h (x j), fun k => ?_⟩
    rw [Mor.map_add, a.comm_apply qr hg (fm k), a.comm_apply qr hh (fm k), hx k i, hx k j,
      ← Mor.seq_apply, ← Mor.seq_apply, a.seq (fm i), a.seq (fm j),
      ← Mor.add_apply, ← map_add, ← e]
    · rwa [qr]
    · rwa [qr]
  choose y hy using hy
  obtain ⟨P, hP⟩ := ha.step p v
  obtain ⟨Q, hQ⟩ := ha.step q v
  have QP : w Q - w P = w q - w p := sub_eq_sub_iff_sub_eq_sub.mpr (hQ.trans hP.symm)
  have hw : Wedge (a.tube p P (rowPair v)) y := by
    intro i j
    apply (hf.detect ha ha.zero (QP.trans qp)).eq
    intro k
    have slide b := a.comm_apply (hQ.trans hP.symm)
      (hP.symm ▸ rowPair_mem v b) (qp.symm ▸ hf.mem k)
    simp only [Ray.tube]
    rw [slide i, slide j, hy, hy]
    exact a.comm_apply (hQ.trans hq.symm) (hq.symm ▸ rowPair_mem v j)
      (hq.symm ▸ rowPair_mem v i) _
  obtain ⟨z,hz⟩ := ha.lift hp hP _ hw
  refine ⟨z, fun i => (ha.zero.test hq).eq (fun b => ?_)⟩
  simp only [Ray.tube] at hz ⊢
  rw [a.comm_apply qp (hf.mem i) (hp.symm ▸ rowPair_mem v b), hz, hy]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
