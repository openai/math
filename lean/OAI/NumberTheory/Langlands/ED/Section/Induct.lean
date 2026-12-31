module

public import OAI.NumberTheory.Langlands.ED.Section.Frag
public import OAI.NumberTheory.Langlands.ED.Section.Deck
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Propagation lemmas on positives

Exact functors and induction on positives. In particular,
isomorphism (resp., short exactness in a sequence forming a complex)
propagates by diagram chase.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Mor

section Chase

variable {R : Ac} [Abel R] {X Y Z X' Y' Z' X'' Y'' Z'' : R}
  {i : Mor X X'} {j : Mor Y Y'} {k : Mor Z Z'}
  {p : Mor X' X''} {q : Mor Y' Y''} {r : Mor Z' Z''}
  {a : Mor X Y} {b : Mor X' Y'} {c : Mor X'' Y''}
  {f : Mor Y Z} {g : Mor Y' Z'} {h : Mor Y'' Z''}

lemma extension_monic (sx : ShortExactA i p) (sy : ShortExactA j q)
    (hi : i ≫ₐ b = a ≫ₐ j) (hp : p ≫ₐ c = b ≫ₐ q)
    (ha : a.Monic) (hc : c.Monic) : b.Monic := by
  have aux (u) (hu : b u = 0) : u = 0 := by
    have : p u = 0 := by rw [← hc.eq_zero, ← seq_apply, hp, seq_apply, hu, Mor.map_zero]
    obtain ⟨x,rfl⟩ := sx.exact.exists_of_eq_zero this
    have : x = 0 := by rw [← ha.eq_zero, ← sy.monic.eq_zero, ← seq_apply, ← hi, seq_apply, hu]
    rw [this, Mor.map_zero]
  intro u v e
  exact sub_eq_zero.mp (aux _ (by rw [Mor.map_sub, e, sub_self]))

lemma extension_epic (sx : ShortExactA i p) (sy : ShortExactA j q)
    (hi : i ≫ₐ b = a ≫ₐ j) (hp : p ≫ₐ c = b ≫ₐ q)
    (ha : a.Epic) (hc : c.Epic) : b.Epic := by
  intro v
  obtain ⟨x',e⟩ := hc (q v)
  obtain ⟨u,rfl⟩ := sx.epic x'
  have : q (v - b u) = 0 := by rw [Mor.map_sub, ← seq_apply, ← hp, seq_apply, e, sub_self]
  obtain ⟨y,hy⟩ := sy.exact.exists_of_eq_zero this
  obtain ⟨x,rfl⟩ := ha y
  refine ⟨i x + u, ?_⟩
  rw [Mor.map_add, ← seq_apply, hi, seq_apply, hy, sub_add_cancel]

lemma extension_short
    (sx : ShortExactA i p) (sy : ShortExactA j q) (sz : ShortExactA k r)
    (hi : i ≫ₐ b = a ≫ₐ j) (hp : p ≫ₐ c = b ≫ₐ q)
    (hj : j ≫ₐ g = f ≫ₐ k) (hq : q ≫ₐ h = g ≫ₐ r)
    (ha : ShortExactA a f) (hc : ShortExactA c h)
    (hb : b ≫ₐ g = 0) : ShortExactA b g where
  monic := extension_monic sx sy hi hp ha.monic hc.monic
  epic := extension_epic sy sz hj hq ha.epic hc.epic
  exact v := by
    constructor
    · intro hv
      have : h (q v) = 0 := by rw [← seq_apply, hq, seq_apply, hv, Mor.map_zero]
      obtain ⟨x',e⟩ := hc.exact.exists_of_eq_zero this
      obtain ⟨u,rfl⟩ := sx.epic x'
      have : q (v - b u) = 0 := by rw [Mor.map_sub, ← seq_apply, ← hp, seq_apply, e, sub_self]
      obtain ⟨y,hy⟩ := sy.exact.exists_of_eq_zero this
      have : f y = 0 := by
        rw [← sz.monic.eq_zero, ← seq_apply, ← hj, seq_apply, hy, Mor.map_sub, hv,
          ← seq_apply, hb]; simp
      obtain ⟨x,rfl⟩ := ha.exact.exists_of_eq_zero this
      exact ⟨i x + u, by rw [Mor.map_add, ← seq_apply, hi, seq_apply, hy, sub_add_cancel]⟩
    · rintro ⟨_,rfl⟩; rw [← seq_apply, hb]; simp

lemma retract_short_mid {s : Mor X' X} {t : Mor Y' Y} {w : Mor Z' Z}
    (sx : i ≫ₐ s = aid X) (sy : j ≫ₐ t = aid Y) (sz : k ≫ₐ w = aid Z)
    (hi : i ≫ₐ b = a ≫ₐ j) (hs : s ≫ₐ a = b ≫ₐ t)
    (hj : j ≫ₐ g = f ≫ₐ k) (ht : t ≫ₐ f = g ≫ₐ w)
    (hb : ShortExactA b g) : ShortExactA a f where
  monic := by
    apply Monic.of_seq (g := j)
    rw [← hi]
    have : (i ≫ₐ s).Monic := by rw [sx]; intro; simp
    exact this.of_seq.seq hb.monic
  epic z := by
    obtain ⟨y,hy⟩ := hb.epic (k z)
    exact ⟨t y, by rw [← seq_apply, ht, seq_apply, hy, ← seq_apply, sz]; simp⟩
  exact y := by
    have : (k ≫ₐ w).Monic := by rw [sz]; intro; simp
    rw [← this.of_seq.eq_zero, ← seq_apply, ← hj, seq_apply, hb.exact]
    constructor
    · rintro ⟨u,h⟩
      exact ⟨s u, by rw [← seq_apply, hs, seq_apply, h, ← seq_apply, sy]; simp⟩
    · rintro ⟨x,rfl⟩
      exact ⟨i x, by rw [← seq_apply, hi, seq_apply]⟩

def ab (R : Ac) [Abel R] : Target R where
  scalar _ _ := 0
  short := ShortExactA

lemma closed_iso (R : Ac) [Abel R] : ClosedArrow (ab R) (fun f => f.IsIso) where
  retract := by
    rintro X Y X' Y' u v i j p q hx hy hi hp ⟨w,hg,hf⟩
    refine ⟨j ≫ₐ w ≫ₐ p, ?_, ?_⟩
    · rw [← seq_assoc, ← hi, seq_assoc, ← seq_assoc v, hg, aid_seq, hx]
    · rw [seq_assoc, seq_assoc, hp, ← seq_assoc w, hf, aid_seq, hy]
  extension := by
    intros _ _ _ _ _ _ _ _ _ _ _ _ _ sx sy hi hp ha hc
    exact (extension_monic sx sy hi hp ha.monic hc.monic).isIso
      (extension_epic sx sy hi hp ha.epic hc.epic)

end Chase

open Division Division.Laws

variable {d : Type} [Fintype d] [Division] [Laws] {C : Ac} [Abel C] {R : Ac}
  {J : Deck d C} {D : Set (Width d)}
  {X Y Z : C}

open Mor bip

structure Exact (T : Target R) (F : Frag (J.Pos D) R) : Prop where
  short {X Y Z : C} (hx : J.Pos D X) (hz : J.Pos D Z)
    {i : Mor X Y} {p : Mor Y Z} (s : ShortExactA i p) :
    T.short (F.map i) (F.map p)

variable {T : Target R} {F G H : Frag (J.Pos D) R}

lemma Exact.realize (h : Exact T F) (r : T.Realization) :
    Exact (ab _) (F.post r.j) where
  short hx hz _ _ s := (r.short_iff _ _).mp (h.short hx hz s)

lemma Exact.arrow (hF : Exact T F) (hG : Exact T G)
    {u} (hu : F.Natural G u) {P} (hP : ClosedArrow T P)
    (lines : ∀ W ∈ D, P (u (J.line W))) (hx : J.Pos D X) : P (u X) := by
  induction hx with
  | line hw => exact lines _ hw
  | retract hy i p e ih =>
    have hx := hy.retract i p e
    exact hP.retract _ _ _ _ (F.split hx hy e) (G.split hx hy e)
      (hu hx hy i) (hu hy hx p) ih
  | extension hx hz s ih jh =>
    have hy := hx.extension hz s
    exact hP.extension (hF.short hx hz s) (hG.short hx hz s)
      (hu hx hy _) (hu hy hz _) ih jh

lemma Exact.propagate_ab [Abel R]
    (hf : Exact (ab _) F) (hg : Exact (ab _) G) (hh : Exact (ab _) H)
    {u v} (hu : F.Natural G u) (hv : G.Natural H v)
    (zero : ∀ X, J.Pos D X → u X ≫ₐ v X = 0)
    (lines : ∀ W ∈ D, ShortExactA (u (J.line W)) (v (J.line W))) (hx : J.Pos D X) :
    ShortExactA (u X) (v X) := by
  induction hx with
  | line hw => exact lines _ hw
  | retract hy i p e ih =>
    have hx := hy.retract i p e
    exact retract_short_mid (F.split hx hy e) (G.split hx hy e) (H.split hx hy e)
      (hu hx hy i) (hu hy hx p) (hv hx hy i) (hv hy hx p) ih
  | extension hx hz s ih jh =>
    have hy := hx.extension hz s
    exact extension_short (hf.short hx hz s) (hg.short hx hz s) (hh.short hx hz s)
      (hu hx hy _) (hu hy hz _) (hv hx hy _) (hv hy hz _) ih jh (zero _ hy)

lemma Frag.Natural.post {u} (hu : F.Natural G u) {S : Ac} (j : AF R S) :
    (F.post j).Natural (G.post j) (fun X => j.map (u X)) := by
  intro X Y hx hy f
  show j.map (F.map f) ≫ₐ _ = _ ≫ₐ j.map (G.map f)
  rw [← j.map_seq, hu hx hy, j.map_seq]

end OAI.NumberTheory.Langlands.ED.Section
