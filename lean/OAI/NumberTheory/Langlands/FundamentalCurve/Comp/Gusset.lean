module

import OAI.NumberTheory.Langlands.Finset.Direct
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Fly
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Lucid

/-! Assembling two transverse pieces along an integral shutter. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric Shutter
open scoped Ac

section
variable {C : Ac} [Abel C] {X Y : C} (a : Shutter X) {A B U : Sb X}

def fuse (a : Shutter X) (A B : Sb X) :=
  a.castOn A ⊔ aᶜ.castOn B

lemma fuse_top (k : a.Keeps U) (l : A ⊔ U = ⊤) (r : B ⊔ U = ⊤) :
    fuse a A B ⊔ U = ⊤ := by
  apply top_unique
  refine (a.le_cast_sup _).trans (sup_le ?_ ?_)
  · rw [←l, cast_sup]
    exact sup_le_sup (show _ ≤ fuse a A B from le_sup_left) k
  · rw [←r, cast_sup]
    exact sup_le_sup (show _ ≤ fuse a A B from le_sup_right) k.compl

lemma fuse_dis (l : a.Keeps A) (r : a.Keeps B)
    (k : a.Keeps U) (d : Disjoint A U) (e : Disjoint B U) :
    Disjoint (fuse a A B) U := by
  rw [disjoint_iff, ←le_bot_iff]
  refine (a.le_cast_sup _).trans (sup_le (d ?_ ?_) (e ?_ ?_))
  · refine (a.cast_mono inf_le_left).trans ?_
    rw [fuse,cast_sup,cast_eq_bot.mpr (aᶜ.cast_lit _),
      cast_eq_of_le (a.cast_lit _), sup_bot_eq]
    exact l
  · exact (a.cast_mono inf_le_right).trans k
  · refine (aᶜ.cast_mono inf_le_left).trans ?_
    rw [fuse,cast_sup,cast_eq_bot.mpr (a.cast_lit _),
      cast_eq_of_le (aᶜ.cast_lit _), bot_sup_eq]
    exact r.compl
  · exact (aᶜ.cast_mono inf_le_right).trans k.compl

lemma neg_iris : aᶜ.iris = aid _ - a.iris := Mor.ext fun x => by simp [iris_compl]

lemma fuse_push (b : Shutter Y) {f : Mor X Y}
    (h : a.iris ≫ₐ f = f ≫ₐ b.iris) (A B) :
    f.push (fuse a A B) = fuse b (f.push A) (f.push B) := by
  unfold fuse castOn
  simp [←Mor.seq_push,Mor.push_sup,neg_iris,Mor.sub_seq,Mor.seq_sub,h]

lemma fuse_keeps {t : Shutter X} (h : a.iris ≫ₐ t.iris = t.iris ≫ₐ a.iris)
    (l : t.Keeps A) (r : t.Keeps B) : t.Keeps (fuse a A B) := by
  unfold Keeps castOn
  rw [fuse_push a a h]
  exact sup_le_sup (a.cast_mono l) (aᶜ.cast_mono r)

end

variable {B : Base} {L : ℝ} {G : Type} {Y : Yard B L}
abbrev Yard.Core (Y : Yard B L) := (w : ℝ) → (Y.bolt.T w).Cut

namespace Shirt
variable (s : Shirt Y G)

def pile (t : Finset (Box L)) (w) :=
  t.sup (fun I => s.output I w)

variable [Full B.R]
open Audit

omit [Full B.R] in
lemma tape_rk (Y : Yard B L) {w} (h : 0 ≤ w) :
    rk (⊤ : (Y.bolt.T w).Cut) = w := by
  rw [Sb.rk_top]
  change (Y.bolt.T w).rank = _
  rw [(Y.valid 1).toValid.rank h,Y.laws.mult,Shape.mult_one,one_mul]


abbrev Apart (t : Finset (Box L)) := (t : Set (Box L)).PairwiseDisjoint (fun I => I.band.region)

/-- A transverse core for the output quotient. -/
structure Insert (N : ℝ) (A : Y.Core) : Prop where
  lucid {w} : N ≤ w → Lucid _ (A w)
  rad {p} : p ∈ s.split → ∀ {u w}, N ≤ u → u ≤ w →
    (Y.bolt.radTG p u w).push (A w) = A u
  keeps (z : Zip) {w} : N ≤ w → (z.tooth Y w).Keeps (A w)
  joint {w t} : N ≤ w → Apart t → N + ∑ I ∈ t, s.mass I ≤ w →
    Disjoint (A w) (s.pile t w) ∧ rk (s.pile t w) = ∑ I ∈ t, s.mass I ∧
      (N + ∑ I ∈ t, s.mass I = w → A w ⊔ s.pile t w = ⊤)

variable {s} {N : ℝ} {A D : Y.Core} [Fintype G]

lemma Valid.pile_le (d : s.Valid) (t w) :
    rk (s.pile t w) ≤ ∑ I ∈ t, s.mass I := by
  have k := Finset.rk_sup_sub_le t (fun I => s.output I w)
  simp at k
  apply k.trans
  refine Finset.sum_le_sum fun I _ => ?_
  rw [←d.rank I w]
  exact (len _).sb_push_le ..

lemma Clean.insert (d : s.Valid) (n : 0 ≤ N)
    {v} (h : s.Clean v N A) : s.Insert N A where
  lucid r := ⟨(Y.valid 1).neutral (n.trans r),h.clear r⟩
  rad := h.rad
  keeps z w r := by
    obtain ⟨f,k⟩ := (z.arm Y).integral (n.trans r)
    rw [keeps_iff,←k]
    refine h.invariant r f (fun I U a => ?_)
    rw [k]
    exact keeps_iff _ |>.mp (z.keeps Y (n.trans r) I U a)
  joint {w t} r a m := by
    have e : rk (A w ⊔ s.pile t w) = _ := h.transverse t a m
    have v := rk_sup_add_rk_inf (A w) (s.pile t w)
    rw [e,h.rank r] at v
    have k := d.pile_le t w
    have l := rk_mono (show ⊥ ≤ A w ⊓ s.pile t w from bot_le)
    rw [Sb.rk_bot] at l
    refine ⟨?_, by linarith, fun i => eq_of_le_of_rk_ge le_top ?_⟩
    · rw [disjoint_iff]
      exact (eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; linarith)).symm
    · rw [e,i,tape_rk Y (n.trans r)]


omit [Full B.R] in
lemma integral_compl {C : B.R.Bundle} {a : Shutter C.gen}
    (h : C.Integral C a.iris) : C.Integral C aᶜ.iris := by
  obtain ⟨f,k⟩ := h
  exact ⟨aid _ - f, by rw [Bundle.map_sub,Bundle.map_aid,k,neg_iris]⟩

def zip (z : Zip) (A D : Y.Core) : Y.Core :=
  fun w => fuse (z.tooth Y w) (A w) (D w)

lemma Insert.zip [ETape.RankAPI] (d : s.Valid) (n : 0 ≤ N)
    (z : Zip) (a : s.Insert N A) (b : s.Insert N D) :
    s.Insert N (zip z A D) where
  lucid {w} r := by
    have h := (z.arm Y).integral (n.trans r)
    have e := (a.lucid r).neutral
    refine ((a.lucid r).push e h).sup ((b.lucid r).push e ?_)
    exact integral_compl h
  rad p _ _ r l := by
    unfold Shirt.zip
    rw [fuse_push _ _ ((z.arm Y).radial _ (n.trans r) l), a.rad p r l,b.rad p r l]
  keeps t _ r := fuse_keeps _ (t.comm Y (n.trans r) z) (a.keeps t r) (b.keeps t r)
  joint {w u} r j m := by
    obtain ⟨ax,k,l⟩ := a.joint r j m
    obtain ⟨bx,_,o⟩ := b.joint r j m
    have h : (z.tooth Y w).Keeps (s.pile u w) := by
      rw [pile,Finset.sup_eq_iSup]
      exact keeps_iSup (fun I => keeps_iSup (fun _ =>
        z.keeps Y (n.trans r) _ _ (fun _ => (d.external _ _ _).stable)))
    exact ⟨fuse_dis _ (a.keeps _ r) (b.keeps _ r) h ax bx,k,
      fun e => fuse_top _ h (l e) (o e)⟩


lemma Insert.rank [Nonempty G] (n : 0 ≤ N) (a : s.Insert N A)
    {w} (r : N ≤ w) : rk (A w) = N := by
  obtain ⟨u,j,m⟩ : ∃ u : Finset (Box L), Apart u ∧ N + ∑ I ∈ u, s.mass I = w := by
    rcases r.eq_or_lt with e|e
    · exact ⟨∅, by simp [Apart], by simp [e]⟩
    have g : 0 < s.g := Nat.cast_pos.mpr Nat.card_pos
    obtain ⟨I,k⟩ := boxMass (Y.valid 1).pos (mul_pos (sub_pos.mpr e) g)
    refine ⟨{I}, by simp [Apart], ?_⟩
    rw [Finset.sum_singleton,mass,k,mul_div_cancel_right₀ _ g.ne']
    ring
  obtain ⟨d,t,p⟩ := a.joint r j m.le
  have e := rk_sup_add_rk_inf (A w) (s.pile u w)
  rw [d.eq_bot,Sb.rk_bot,p m,t,tape_rk Y (n.trans r)] at e
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shirt
