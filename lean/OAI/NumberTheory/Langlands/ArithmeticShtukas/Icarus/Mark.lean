module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.WireSys.JunctionOp
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Span
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.ChartBasic
import OAI.NumberTheory.Langlands.CutsFinite

/-!
# High / low markers follow specialization

For a record year, tray fixed. Positive kernels specialize by Tailor.Key;
signed high markers also. Signed low follows from positive kernels,
assembled columnwise (a block operation, not an intersection chase).

Use a *sticker* specialization even when the sticker doesn't underlie
the entire costume: just require endpoint marker laws. If an active
embedding through angle years follows sticker packets, it preserves
both markers. The passive-junction computation is as in
`LatticeModifications.Tailor.Cursor`; keeping tray fixed.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply Dust WireSys

section

variable {K N : Ac.{0}} [Tensor K] [Tensor N] (P : WireSys N)
  {G : TFun K N} {m : Mill K Badge} (g : Chart m G)

private theorem term (H) (A) :
    P.pre (g.termπ A H) ⊥ = (P.pull G).ten.cyl (X := m.b.v A) _ (P.pre (g.π A) ⊥) := by
  change P.pre ((G.mul _ (m.car H)).inv ≫ₐ g.π A ▷ₐ _) ⊥ =
    P.map (G.mul (m.b.v A) (m.car H)).hom (P.ten.cyl _ (P.pre (g.π A) ⊥))
  rw [P.ten.cyl_pre, P.ten.cyl_bot, P.toPP.map_hom, P.toPP.pre_seq]

private theorem terms {ι : Type} [Fintype ι] (H) (A : ι → Badges) :
    P.pre (g.termsπ H A) ⊥ =
      bundle (P.pull G).toPP (X := fun i => m.term (A i) H)
        (fun i => (P.pull G).ten.cyl (X := m.b.v (A i)) _ (P.pre (g.π (A i)) ⊥)) := by
  have e : bundle P.toPP (X := fun i => g.mill.term (A i) H) (fun _ => ⊥) = ⊥ :=
    le_bot_iff.mp (bundle_le fun _ => (P.toPP.map_bot _).le)
  rw [← e, bundle, P.toPP.pre_finset_inf]
  unfold bundle
  refine congrArg (Finset.univ.inf) (funext fun i => ?_)
  rw [← P.toPP.pre_seq, g.termsπ_proj, P.toPP.pre_seq, term]
  rfl

end

section

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  (x : Costume E S) (v : x.View)

abbrev tagPort := (x.a.port v).pull x.wire
abbrev tags := (tagPort x v).sys

variable (a : S.Record)

abbrev key₀ (A : Badges) : (tags x v).pred ((E.mill a.tray).b.v A) :=
  (tagPort x v).tag (((x.eye v).eval.map ((x.chart a).π A)).ker)

abbrev high (c : Cell Badge) : (tags x v).pred (((E.mill a.tray).cell c).col) :=
  (tagPort x v).tag (x.blot v a c)

abbrev low (c : Cell Badge) : (tags x v).pred (((E.mill a.tray).cell c).col) :=
  (tagPort x v).tag (((x.eye v).eval.map ((x.chart a).col c).down).ker)

private theorem ker_eq {X Y} (f : Mor X Y) :
    ((x.eye v).eval.map f).ker = ((x.eye v).eval.map f).pull ⊥ :=
  (Mor.pull_bot _).symm

private theorem key_eq (A) :
    key₀ x v a A = ((x.a.port v).sys.pre ((x.chart a).π A) ⊥ : _) :=
  ker_eq ..

theorem low_eq (c : Cell Badge) :
    low x v a c =
      bundle (tags x v).toPP (X := fun _ : Bits c.G => (E.mill a.tray).term c.A c.G)
        (fun _ => (tags x v).ten.cyl _ (key₀ x v a c.A)) := by
  rw [key_eq]
  exact (ker_eq ..).trans (terms (x.a.port v).sys (x.chart a) _ _)

end

section

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

variable {R : Script} {x : Costume g.costumer R}

/-- Sticker interface for one old record. `a.tray = r.tray`;
`a` is retagged with `r`'s tray in formulas here to avoid transporting.
Just endpoint laws; no Tailor required at source. -/
structure Imprint
    (v : x.View) (a : R.Record) (r : (B.script S W).Record)
    (p : W.op.Spec (tags x v)) : Prop where
  key (A) : A ⊆ r.tray.badges →
    key₀ x v { a with tray := r.tray } A = p.sp (g.raw W r A)
  mark (c : Cell Badge) : c.Fits r.tray.badges →
    high x v { a with tray := r.tray } c = p.sp (g.ink W r c)

theorem imprint_key {s : g.Shop} {z : Tailor W}
    (h : z.Key s) (v : z.a.View) {r : (B.script S W).Record} (hr : r.Sound) :
    Imprint (x := z.actor s) v r r (z.special v) where
  key A := h.ker v r A hr
  mark c := h.mark v r c hr

namespace Imprint

variable {v : x.View} {a : R.Record} {r : (B.script S W).Record}
  {p : W.op.Spec (tags x v)}

theorem root (h : Imprint v a r p)
    (c : Cell Badge) (hc : c.Fits r.tray.badges) :
    low x v { a with tray := r.tray } c =
      p.sp (g.nulls W r c.G (fun _ : Bits c.G => c.A)) := by
  rw [low_eq, h.key _ hc.sub, ← p.sp_cyl]
  exact (sp_bundle _ _ p.toSpMap _).symm

/-! ### Angle family of Imprints -/

variable {I : Type} {U : UFrame I} {Y : I → WireSys B.N}
  {b : (B.theme S Y).Records} {κ : W.Junction Y}

private abbrev dry (r : (B.script S W).Record) (b : (B.theme S Y).Records)
    (i : I) : (B.script S (Y i)).Record :=
  { b i with tray := r.tray }

section

variable (hk : κ.Valid U)
  (hr : (Tender.reel S κ).On r.tray.sigils r.plan b.plan)
include hk hr

-- Same computation as Tailor.Cursor
private theorem raw (A : Badges) (ha : A ⊆ r.tray.badges) :
    κ.op.rel (g.raw W r A) (fun i => g.raw (Y i) (dry r b i) A) := by
  unfold Foundry.raw
  exact hk.op.cyl _ (Junction.op_rel.mpr (hr _ (Badges.withZoom_mono ha)))

private theorem nulls {ι : Type} [Fintype ι] (H) {A : ι → Badges}
    (ha : ∀ j, A j ⊆ r.tray.badges) :
    κ.op.rel (g.nulls W r H A) (fun i => g.nulls (Y i) (dry r b i) H A) := by
  unfold Foundry.nulls
  apply hk.op.finset_inf
  exact fun j _ => hk.op.pre _ (hk.op.cyl _ (raw hk hr _ (ha j)))

private theorem ink (c : Cell Badge) (hc : c.Fits r.tray.badges) :
    κ.op.rel (g.ink W r c) (fun i => g.ink (Y i) (dry r b i) c) :=
  hk.op.pre _ (nulls hk hr _ fun j => Finset.union_subset hc.sub
    (Finset.mem_powerset.mp (hc.grains j.mates.mem)))

end

/-- Signed markers after specialization. All outputs retagged
to the passive tray of `r`, including `b` record tray.
The hypothesis on imprints is in that form too. -/
theorem match_markers
    {R' : I → Script} {y : ∀ i, Costume g.costumer (R' i)}
    (v' : ∀ i, (y i).View) (a' : ∀ i, (R' i).Record)
    (p' : ∀ i, (Y i).op.Spec (tags (y i) (v' i)))
    {T : I → WireSys B.N.op} (σ : ∀ i, (tags (y i) (v' i)).Spec (T i))
    {θ : (tags x v).Junction T}
    (h : Imprint v a r p)
    (h' : ∀ᶠ i in U.f, Imprint (v' i) (a' i) { b i with tray := r.tray } (p' i))
    (hk : κ.Valid U) (hr : (Tender.reel S κ).On r.tray.sigils r.plan b.plan)
    (hv : θ.Valid U)
    (milk : ∀ {X} {q : W.op.pred X} {q'}, κ.op.rel q q' →
      θ.rel (p.sp q) (fun i => (σ i).sp ((p' i).sp (q' i))))
    (c : Cell Badge) (hc : c.Fits r.tray.badges) :
    θ.rel (high x v { a with tray := r.tray } c)
      (fun i => (σ i).sp (high (y i) (v' i) { a' i with tray := r.tray } c)) ∧
    θ.rel (low x v { a with tray := r.tray } c)
      (fun i => (σ i).sp (low (y i) (v' i) { a' i with tray := r.tray } c)) := by
  rw [h.mark _ hc, h.root _ hc]
  exact ⟨hv.congr (milk (ink hk hr _ hc))
    (h'.mono fun i hi => congrArg _ (hi.mark _ hc).symm),
    hv.congr (milk (nulls hk hr _ fun _ => hc.sub))
    (h'.mono fun i hi => congrArg _ (hi.root _ hc).symm)⟩

end Imprint

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
