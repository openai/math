module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Returning the low copy

A `ReturnFilter` yields eventual agreement with all old data. On a
countably complete return filter this turns eventual properties into the
required experiments compatible with countably many arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}

namespace Meeting

open Filter

variable {c : Corner R m} {j : Map R S} (D : Meeting c j) {w U V : N}

variable (r : Return j)

open Classical in
/-- Back in the opposite direction (correct eventually). -/
def forth (X : R.C) : Mor X (r.c (j.c X)) :=
  if h : (r.backC X).IsIso then h.iso.inv else 0

/-- A return of the low copy. -/
def render : Render c where
  low := D.low.seq r.strong.neutral
  toWire X := by
    have f := r.c.map (D.iso.app X).hom ≫ₐ r.backC (c.coh X)
    exact f
  ofWire X := by
    have f := forth r (c.coh X) ≫ₐ r.c.map (D.iso.app X).inv
    exact f

variable {θ : Cardinal} (L : ReturnFilter j θ)

omit [S.NeutralTensor] [R.NeutralTensor] in
theorem forth_ok (X : R.C) (h : (r.backC X).IsIso) :
    forth r X ≫ₐ r.backC X = aid _ ∧ r.backC X ≫ₐ forth r X = aid _ := by
  rw [forth, dite_eq_left h]
  exact ⟨h.iso.inv_hom, h.iso.hom_inv⟩


theorem render_arrow (g : Mor (m U) (m V)) :
    ∀ᶠ r in L.l, r.c.map (D.arrow g) ≫ₐ r.backC (c.coh V) =
      r.backC (c.coh U) ≫ₐ (D.render r).arrow g := by
  filter_upwards [L.isoC (c.coh U)] with r hr
  have e : (D.render r).arrow g = forth r (c.coh U) ≫ₐ
      r.c.map (D.arrow g) ≫ₐ r.backC (c.coh V) := by
    rw [arrow, AF.map_seq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc]
    rfl
  rw [e, ← Mor.seq_assoc, (forth_ok _ _ hr).2, Mor.aid_seq]


theorem render_agrees (f : Mor U V) :
    ∀ᶠ r in L.l, (D.render r).agrees f := by
  filter_upwards [L.isoC (c.coh U), L.naturalC (c.coh.map f)] with r hr hn
  let k := r.c.iso (D.iso.app U)
  refine ⟨?_, ?_, ?_⟩
  · have h : (forth r (c.coh U) ≫ₐ k.inv) ≫ₐ k.hom ≫ₐ r.backC (c.coh U) = aid _ := by
      rw [Mor.seq_assoc, IsoA.inv_hom_seq]
      exact (forth_ok _ _ hr).1
    exact h
  · have h : (k.hom ≫ₐ r.backC (c.coh U)) ≫ₐ forth r (c.coh U) ≫ₐ k.inv = aid _ := by
      rw [Mor.seq_assoc, ← Mor.seq_assoc (r.backC _), (forth_ok _ _ hr).2, Mor.aid_seq, IsoA.hom_inv]
    exact h
  · have h : r.c.map ((m.seq (D.low.seq S.nObjT)).map f) ≫ₐ
        r.c.map (D.iso.app V).hom ≫ₐ r.backC (c.coh V) =
        (r.c.map (D.iso.app U).hom ≫ₐ r.backC (c.coh U)) ≫ₐ c.coh.map f := by
      rw [← Mor.seq_assoc, ← AF.map_seq, D.iso.natural, AF.map_seq, Mor.seq_assoc,
        Mor.seq_assoc, ← hn]
      rfl
    exact h

omit [S.NeutralTensor] [R.NeutralTensor] in
private theorem lift_quot {X : R.C} (s : Sb (j.c X)) (t : Sb X)
    (hb : (r.backC X).IsIso) (h : (r.backC X).push (r.c.sub s) = t) :
    Nonempty (IsoA (r.c s.quot) t.quot) := by
  refine ⟨(r.exactC.rightExact.quotComp_isIso s).iso.symm.trans ?_⟩
  exact (r.c.sub s).proj_epic.iso (hb.epic.seq t.proj_epic)
    (by rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, ← h, hb.monic.pull_push])

theorem render_Z (a : Atom c) :
    ∀ᶠ r in L.l, Nonempty (IsoA (r.c (D.Z a)) (a.Z (D.render r))) := by
  filter_upwards [L.isoC a.aux, L.isoC (c.coh a.n), L.isoC (c.coh a.z),
    L.naturalC a.a, D.render_arrow L a.e] with r haux hn hz ha he
  apply lift_quot r _ _ hn
  rw [bip.range_desc, bip.range_desc, r.exactC.sub_sup, r.exactC.sub_range,
    r.exactC.sub_range, Mor.push_sup, ← Mor.range_seq, ← Mor.range_seq, ha, he,
    haux.epic.range_seq, hz.epic.range_seq]

theorem render_block {g : Mor (m U) (m V)} (b : c.Roof g) :
    ∀ᶠ r in L.l, Nonempty (IsoA (r.c (D.block b)) (b.block (D.render r))) := by
  filter_upwards [L.isoC b.P, L.isoC (c.coh V), L.naturalC b.den, L.naturalC b.num,
    D.render_arrow L g] with r hP hV hd hn hg
  apply lift_quot r _ _ hV
  rw [r.exactC.sub_range, ← Mor.range_seq, AF.map_sub, AF.map_seq, Mor.sub_seq,
    hn, Mor.seq_assoc, hg, ← Mor.seq_assoc _ (r.backC _), hd, Mor.seq_assoc,
    ← Mor.seq_sub, hP.epic.range_seq]

variable [Abel M] [Measured M]

theorem render_scales (h : D.low.Scales 1) : (D.render r).low.Scales 1 := by
  have k : r.strong.neutral.Scales 1 :=
    ⟨r.strong.exact_neutral, by simp, zero_le_one⟩
  exact h.seq_one k

theorem canRender [CountableInterFilter L.l] (h : D.low.Scales 1)
    {P : Render c → Prop} (hp : ∀ᶠ r in L.l, P (D.render r)) :
    CanRender c P := by
  intro A hA
  have ha : ∀ᶠ r in L.l, ∀ f ∈ A, (D.render r).agrees f.2.2 :=
    (eventually_countable_ball hA).mpr fun _ _ => D.render_agrees L _
  obtain ⟨r,hr,hp⟩ := (ha.and hp).exists
  exact ⟨D.render r,D.render_scales r h,hr,hp⟩


variable [CountableInterFilter L.l]
include L

theorem fresh_render (h : D.low.Scales 1) (a : c.Atom) (hf : j.IsFresh (D.Z a))
    (T : R.C) [IsTorsion T] (ε : ℝ) (hε : 0 < ε) :
    c.CanRender (fun r => R.deg (a.Z r ⊗ₒ T) < ε) := by
  apply D.canRender L h
  filter_upwards [D.render_Z L a, L.isoC T] with r ⟨e⟩ hr
  rw [← R.deg_iso (e.tensor hr.iso), R.deg_iso (r.tc.mul ..), r.deg_eq,
    S.deg_eq_zero_of (hf.zero_tensor T)]
  exact hε

variable [Abel N] [Measured N]

theorem growth_render (h : D.low.Scales 1) (a : c.Atom) {g : Mor (m U) (m V)} (b : c.Roof g)
    (δ : ℝ) (ht : IsTorsion (D.Z a)) (hp : 0 < S.deg (D.Z a))
    (hg : (len N V - δ) * S.deg (D.Z a) ≤ S.deg (D.Z a ⊗ₒ D.block b)) :
    c.CanRender (Growth a b δ) := by
  apply D.canRender L h
  filter_upwards [D.render_Z L a, D.render_block L b] with r ⟨e⟩ ⟨f⟩
  have : IsTorsion (r.c (D.Z a)) := ⟨(r.g.map_isZero ht.zero).of_iso (r.fiber.app _)⟩
  rw [Growth, ← R.deg_iso e, ← R.deg_iso (e.tensor f), R.deg_iso (r.tc.mul ..),
    r.deg_eq, r.deg_eq]
  exact ⟨IsTorsion.of_iso e.symm,hp,hg⟩

end Meeting

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
