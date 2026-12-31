module

public import OAI.NumberTheory.Langlands.AddEnv.World.Core
public import OAI.NumberTheory.Langlands.ProtoResolution
public import OAI.NumberTheory.Langlands.AF.AbelCarries
import OAI.NumberTheory.Langlands.AF.Resolves.Lift
import OAI.NumberTheory.Langlands.AF.Resolves.Extend
import OAI.NumberTheory.Langlands.AF.Resolves.Add
import OAI.NumberTheory.Langlands.AFExact

/-! # From resolution to additive world (following
`ArithmeticIntersections.Arith.ProtoTensor.Stage`) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

variable {G : Ac.{0}} [Abel G]

structure Atlas (P : ProtoAdd G) (W : World G) where
  i : AF P.B W.C
  res : P.Resolution i
  comp : AI (i.seq W.η) P.gen
  exact : W.η.Exact
  add : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
    ShortExactA f g → W.degree Y = W.degree X + W.degree Z
  degree_i : ∀ x, W.degree (i x) = P.weight x

namespace Atlas

variable {P : ProtoAdd G} {W : World G} (S : Atlas P W)

lemma build [ExRegAPI] (h : P.Saturated) : ∃ W, Nonempty (Atlas P W) := by
  obtain ⟨C, _, i, r, -⟩ := h.resolution
  obtain ⟨η, ex, ⟨comp⟩⟩ := r.resolves.lift_exact r.relExact
  obtain ⟨w, add, wt⟩ := r.resolves.lift_additive r.relAdditive
  exact ⟨⟨C, η, w⟩, ⟨⟨i,r,comp,ex,add,wt⟩⟩⟩

/-- Generic fiber identification. -/
@[implicit_reducible]
def genIso (x : P.B) : IsoA (W.η (S.i x)) (P.gen x) :=
  S.comp.app x

theorem natural {x y : P.B} (f : Mor x y) :
    W.η.map (S.i.map f) ≫ₐ (S.genIso y).hom =
      (S.genIso x).hom ≫ₐ P.gen.map f :=
  S.comp.natural f

theorem natural_inv {x y : P.B} (f : Mor x y) :
    P.gen.map f ≫ₐ (S.genIso y).inv =
      (S.genIso x).inv ≫ₐ W.η.map (S.i.map f) :=
  S.comp.symm.natural f

theorem detect_i (x : P.B) :
    ∀ ⦃Y⦄ ⦃f : Mor Y (S.i x)⦄, W.η.map f = 0 → f = 0 := by
  intro Y f hf
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover Y
  apply hp.cancel.mp
  obtain ⟨k, hk⟩ := S.res.resolves.full (p ≫ₐ f)
  have hz : k = 0 := by
    apply P.ext
    apply (S.genIso y).hom_epic.cancel.mp
    rw [← S.natural, hk, AF.map_seq, hf]
    simp
  simp [← hk, hz]

/-- Every object has a bundle quotient with torsion kernel. -/
theorem quotient (A : W.C) :
    ∃ (z : P.B) (q : Mor A (S.i z)), q.Epic ∧ (W.η.map q).Monic := by
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover A
  obtain ⟨x, f, hf⟩ := S.res.resolves.present hp
  obtain ⟨z, k, hk, he⟩ := ProtoAdd.Saturated.cokernel S.res.saturated f
  have hη : ExactA (W.η.map (S.i.map f)) (W.η.map (S.i.map k)) :=
    he.of_iso (S.genIso _).symm (S.genIso _).symm (S.genIso _).symm
      (S.natural_inv _) (S.natural_inv _)
  have hz : S.i.map f ≫ₐ S.i.map k = 0 :=
    S.detect_i z (by rw [AF.map_seq, hη.seq_eq_zero])
  let q := hf.exact.desc hp (S.i.map k) hz
  have hq : p ≫ₐ q = S.i.map k := by simp [q]
  have ek := (S.res.epic _).mpr hk
  rw [← hq] at ek hη
  have ef := S.exact hf
  refine ⟨z, q, ek.of_seq, ?_⟩
  rw [AF.map_seq] at hη
  rw [Mor.monic_iff_ker, ← ef.epic.pull_injective.eq_iff,
    ← Mor.ker_seq, Mor.pull_bot, ← hη.range, ef.exact.range]

include S

theorem tors_max (A : W.C) :
    ∃ U : Sb A, IsZeroA (W.η U.obj) ∧ ∀ V : Sb A, IsZeroA (W.η V.obj) → V ≤ U := by
  obtain ⟨z, q, _, hm⟩ := S.quotient A
  refine ⟨q.ker, ?_, fun V hv => ?_⟩
  · have h := (S.exact.map_exact q.exact_ker).monic_iff.mp hm
    exact (S.exact.map_monic q.ker.incl_monic).cancel.mp (by rw [h]; simp)
  · rw [← V.range_incl, Mor.range_le_ker_iff]
    exact S.detect_i _ (hv.eq_from _)

theorem w_pos (A : W.C) (g0 : IsZeroA (W.η A)) (h : ¬ IsZeroA A) : 0 < W.degree A := by
  obtain ⟨y, p, hp⟩ := S.res.resolves.cover A
  obtain ⟨x, f, hf⟩ := S.res.resolves.present hp
  have hη := S.exact hf
  have he : (P.gen.map f).IsIso :=
    (S.res.monic.mp hf.monic).isIso
      ((hη.exact.epic_iff.mpr (g0.eq_to _)).of_iso _ _ (S.natural f))
  by_contra! hc
  have u : f.IsIso := P.isIso_of_le _ he (by
    rw [← S.degree_i, ← S.degree_i, S.add hf]
    exact add_le_of_nonpos_right hc)
  have hz := hf.exact.epic_iff.mp (S.i.map_isIso u).epic
  exact h (hp.cancel.mp (by simp [hz]))

theorem basic : W.Basic := ⟨S.exact, fun h => S.add h, S.w_pos⟩

lemma bundle_i (x : P.B) : W.Bundle (S.i x) := World.bundle_of_detect (S.detect_i x)

lemma bundle_image {A} (h : W.Bundle A) : ∃ x, Nonempty (IsoA A (S.i x)) := by
  obtain ⟨x, q, ep, m⟩ := S.quotient A
  exact ⟨x, ⟨((S.basic.monic h m).isIso ep).iso⟩⟩

variable {X Y : W.C} {A B : G}

/-- Present a bundle by a symbol through the given generic frame. -/
def Charts (e : IsoA (W.η X) A) (x : P.Sym A) : Prop :=
  ∃ f : IsoA X (S.i (P.obj x)), W.η.Carries e (S.genIso _) f.hom (IsoA.refl _).hom

lemma charts_i (x : P.B) : S.Charts (S.genIso x) (P.sym x) :=
  ⟨.refl _, W.η.carries_aid _⟩

lemma charts (b : W.Bundle X) (e : IsoA (W.η X) A) :
    ∃ x, S.Charts e x := by
  obtain ⟨y, ⟨f⟩⟩ := S.bundle_image b
  let k := (S.genIso y).symm.trans ((W.η.iso f.symm).trans e)
  obtain ⟨x,h⟩ := S.res.saturated (P.sym y) (Sq.epi k.hom k.hom_epic)
    (by simp [k.hom_monic.ker]) (by simpa using P.d_top_ne_bot _)
  let g : IsoA y (P.obj x) := P.iso ((P.sat_iso ..).mp h)
  refine ⟨x, f.trans (S.i.iso g), ?_⟩
  change W.η.map (f.hom ≫ₐ S.i.map g.hom) ≫ₐ _ = _
  rw [W.η.map_seq, Mor.seq_assoc, S.natural]
  change _ ≫ₐ _ ≫ₐ k.hom = _
  simp [k]
  rw [← Mor.seq_assoc, ← W.η.map_seq, f.hom_inv]; simp

namespace Charts
variable {S} {e : IsoA (W.η X) A} {d : IsoA (W.η Y) B}
variable {x : P.Sym A} {y : P.Sym B}

lemma bundle (a : S.Charts e x) : W.Bundle X := by
  obtain ⟨f,-⟩ := a
  exact S.basic.bundle_of_monic f.hom_monic (S.bundle_i _)

lemma degree (a : S.Charts e x) : W.degree X = P.deg x := by
  obtain ⟨f,-⟩ := a
  exact (S.basic.degree_iso f).trans (S.degree_i _)

lemma intg (a : S.Charts e x) (b : S.Charts d y)
    {f : Mor X Y} {g : Mor A B} (h : W.η.Carries e d f g) :
    P.Intg x y g := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  obtain ⟨p,eq⟩ := S.res.resolves.full (u.inv ≫ₐ f ≫ₐ v.hom)
  have c : W.η.Carries _ _ (S.i.map p) (P.gen.map p) := S.natural _
  have e := c.of_eq (hu.inv.seq (h.seq hv)) eq
  change P.gen.map p = aid A ≫ₐ g ≫ₐ aid B at e
  rw [Mor.aid_seq, Mor.seq_aid] at e
  rw [← e]
  exact P.intg p

lemma lift (a : S.Charts e x) (b : S.Charts d y)
    {g : Mor A B} (h : P.Intg x y g) : ∃ f, W.η.Carries e d f g := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  let p : Mor (P.obj x) (P.obj y) := ⟨g,h⟩
  have c : W.η.Carries _ _ (S.i.map p) g := S.natural _
  have t := hu.seq (c.seq hv.inv)
  change W.η.Carries _ _ _ (aid A ≫ₐ g ≫ₐ aid B) at t
  rw [Mor.aid_seq, Mor.seq_aid] at t
  exact ⟨_, t⟩

lemma unique (b : S.Charts d y) {f g : Mor X Y} {u : Mor A B}
    (cf : W.η.Carries e d f u) (cg : W.η.Carries e d g u) : f = g :=
  S.basic.faithful_into b.bundle (d.hom_monic.cancel.mp (cf.comm.trans cg.comm.symm))

lemma of_iso (a : S.Charts e x) {Z : W.C} {k : IsoA (W.η Z) A}
    (f : IsoA Z X) (h : W.η.Carries k e f.hom (aid A)) :
    S.Charts k x := by
  obtain ⟨u,hu⟩ := a
  have t := h.seq hu
  change W.η.Carries _ _ _ (aid A ≫ₐ aid A) at t
  rw [Mor.aid_seq] at t
  exact ⟨f.trans u, t⟩

lemma change_sym (a : S.Charts e x) {z : P.Sym A}
    (h : P.Respects x z (.refl _)) : S.Charts e z := by
  obtain ⟨u,hu⟩ := a
  let g : IsoA (P.obj x) (P.obj z) := P.iso h
  have c : W.η.Carries _ _ (S.i.map g.hom) (aid _) := S.natural _
  refine ⟨u.trans (S.i.iso g), ?_⟩
  have t := hu.seq c
  change W.η.Carries _ _ _ (aid A ≫ₐ aid A) at t
  rw [Mor.seq_aid] at t
  exact t

end Charts
end Atlas
end OAI.NumberTheory.Langlands.AddEnv
