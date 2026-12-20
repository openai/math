module

public import OAI.NumberTheory.BSD.C07.Trial.Samples
public import OAI.NumberTheory.BSD.C07.Trial.Stain
public import OAI.NumberTheory.BSD.C07.Separator.Feeds
import OAI.NumberTheory.BSD.C03.LabelSpec

/-!
# Phase masks on restriction families

Here we assemble (simultaneously for all colorings) mask systems from
samples, including gluing the box laws. Synchronization yields
compatibility with restriction, radix and morphisms.

* `Samples.Exhibit`: readings and masks on a restriction family
* `OK.exists_exhibit` for positive multiplier
* `Exhibit.base`, `Exhibit.respects`, `Exhibit.tailCell`

Also we prove specialization and crossings using the round-trip input.

* `Exhibit.special`, `Exhibit.crossComm`, `Exhibit.feeds`
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open MeasureTheory ShaFiniteness Stage Obj OrderDual HeckeWeil.AR
open scoped HeckeWeil.AR.DualLen

/-! ## Turning a reading into a label -/

section primal

variable {L : Type*} [RankLat L]

private lemma len_no (c : Cell L) : len (toDual c.no) = len c.yes :=
  sub_eq_iff_eq_add.mpr c.len_add.symm

private def swap (c : Cell Lᵒᵈ) : Cell L where
  yes := ofDual c.no
  no := ofDual c.yes
  inf_eq_bot := congrArg ofDual cᶜ.sup_eq_top
  sup_eq_top := congrArg ofDual cᶜ.inf_eq_bot

private def primal {α : Type*} [MeasurableSpace α] (l : Label Lᵒᵈ α) : Label L α where
  mass := l.mass
  raw s hs := swap (l.raw s hs)
  len_raw hs := by rw [← len_no]; exact l.len_raw hs
  raw_mono h := ⟨(l.raw_mono h).2, (l.raw_mono h).1⟩
  raw_univ := congrArg swap l.raw_univ
  raw_compl hs := congrArg swap (l.raw_compl hs)

end primal

namespace Reading

variable {L : Type 1} [RankLat L] {B : Box} {C : Ctx B Lᵒᵈ} (O : Reading C)
  (p : Stain)

def Displays (l : Label L (Z ⊤)) : Prop :=
  ∀ ⦃F⦄, MeasurableSet F → O.pick p F = toDual (l.cell F).no

private lemma exists_displays [Probability] : ∃ l, O.Displays p l := by
  have h : O.D.Observable (p.paint ∘ O.phase) :=
    ⟨p.measurable_paint.comp O.measurable_phase,
      fun _ hs => (Probability.obs O).accessible (p.measurable_paint hs)⟩
  refine ⟨primal h.label, fun {F} hF => ?_⟩
  rw [← Label.raw_eq _ hF]
  rfl

variable {O p}

lemma Displays.compl {l} (hl : O.Displays p l) {F} (hF : MeasurableSet F) :
    O.pick p Fᶜ = toDual (l.ev F) := by rw [hl hF.compl, l.cell_compl hF]; rfl

end Reading

/-! ## Intertwining by synchronization -/

section

variable {C : ShaFiniteness.Stage} [C.Full] {X Y : C.Obj}

lemma clasp_dmap (f : X ⟶ₒ Y) : Clasp (fun u v => f.dmap u ≤ v) where
  closed := isClosed_le ((show Continuous f.dmap from f.continuous_comap).comp continuous_fst)
    continuous_snd
  bot := f.dmap_bot.le
  top := le_top
  inf h k := le_inf ((f.dmap_mono inf_le_left).trans h) ((f.dmap_mono inf_le_right).trans k)
  sup h k := (f.dmap_sup ..).le.trans (sup_le_sup h k)

variable {B B' : Box} {D : Ctx B X.DCut} {D' : Ctx B' Y.DCut} {p : Stain}
  {O : Reading D} {O' : Reading D'} {l : Label X.Cut (Z ⊤)} {l' : Label Y.Cut (Z ⊤)}
  (hl : O.Displays p l) (hl' : O'.Displays p l')
include hl hl'

private lemma sync_arrow [Probability] (hb : B' ≤ B) (f : X ⟶ₒ Y)
    (hs : ∀ b, b ≤ B' → f.dmap (D'.slot b) ≤ D.slot b)
    (hh : ∀ (i : Index) e, i.1.1.Good B e → i.1.1.Good B' e → ∀ k,
      f.dmap (D'.hit (D'.batch i) e k) ≤ D.hit (D.batch i) e k) :
    l.Intertwines f l' := by
  intro F hF
  have h := O'.sync_all O p (clasp_dmap f)
    (O'.freq_of_box_le O hb (fun _ => f.dmap_bot.le.trans bot_le)
      (fun b hb _ hv => (hs b hb).trans hv))
    (fun i e h' h => hh i e h h') hF.compl
  rw [hl.compl hF, hl'.compl hF] at h
  exact (f.gc _ _).mpr h

private lemma inter_len {f : X ⟶ₒ Y} (hi : l.Intertwines f l')
    (hlen : len f.drange = total Y.DCut)
    {F} (hF : MeasurableSet F) :
    len (O.pick p F ⊓ f.drange) = len (O'.pick p F) := by
  have hz : f.dker = ⊥ := by
    rw [Hom.drange, Hom.len_dmap, gap_eq, top_inf_eq] at hlen
    exact len_eq_zero.mp (sub_eq_self.mp hlen)
  have hd : f.dmap (O'.pick p F) = f.drange ⊓ O.pick p F := by
    rw [hl hF, hl' hF, l.no_cell hF, l'.no_cell hF]
    exact congrArg toDual (hi.comap_ev Fᶜ)
  rw [inf_comm, ← hd, Hom.len_dmap, hz, gap_eq, inf_bot_eq, len_bot, sub_zero]

end

/-! ## Samples -/

namespace Samples

variable {A : AC} {pr : Set Nat.Primes} {x y : RDiag A pr} {s : Samples x}

private lemma ctx_slot {B C : Box} (h : C ≤ B) (w : ℝ) :
    (s.ctx B w).slot C = (x.res h w).fiber.drange := x.slotCut_eq h w

private lemma square {X Y U V : A.Bundle}
    {a : X ⟶ᵦ Y} {b : Y ⟶ᵦ V} {c : X ⟶ᵦ U} {d : U ⟶ᵦ V}
    (h : b ∘ᵦ a = d ∘ᵦ c) :
    a.fiber.dmap b.fiber.drange ≤ c.fiber.drange := by
  rw [Hom.drange, ← Hom.comp_dmap, ← AC.Bundle.Hom.comp_fiber, h,
    AC.Bundle.Hom.comp_fiber, Hom.comp_dmap]
  exact c.fiber.dmap_le_drange _

variable [A.Tensor] {V : PlaceEnv A pr}

private lemma tot (hx : x.Pre V) (B : Box) (w : ℝ) :
    total (x.slot B w).DCut = x.rho * B.m :=
  (DCut.total_dcut _).trans (hx.slot_rank B w)

section

variable [Probability] (hx : x.Pre V) (hs : s.OK V)
  {O : ∀ B w, Reading (s.ctx B w)} {p : Stain}
  {l : ∀ B w, Label (x.slot B w).Cut (Z ⊤)}
  (hl : ∀ B w, (O B w).Displays p (l B w))

include hx hs hl

private lemma inter_res {B C : Box} (h : C ≤ B) (w : ℝ) :
    (l B w).Intertwines (x.res h w).fiber (l C w) := by
  refine sync_arrow (hl B w) (hl C w) h _ ?_ (hs.res h w)
  intro b hb
  rw [ctx_slot hb, ctx_slot (hb.trans h), Hom.drange, ← Hom.comp_dmap,
    ← AC.Bundle.Hom.comp_fiber, hx.res_comp]
  exact le_rfl

private lemma inter_srad (B : Box) (q : pr) {u w : ℝ} (h : u ≤ w) :
    (l B u).Intertwines (x.srad B q h).fiber (l B w) := by
  refine sync_arrow (hl B u) (hl B w) le_rfl _ ?_
    (fun i e hg _ => hs.srad B q h i e hg)
  intro b hb
  rw [ctx_slot hb, ctx_slot hb]
  exact square (hx.res_rad hb q h)

private lemma len_res {B C : Box} (h : C ≤ B) (w : ℝ) {F} (hF : MeasurableSet F) :
    len ((O B w).pick p F ⊓ (s.ctx B w).slot C) = len ((O C w).pick p F) := by
  have m := (hs.ctx B w).slot.law h
  rw [ctx_slot h] at m ⊢
  refine inter_len (hl B w) (hl C w) (inter_res hx hs hl h w) (m.trans ?_) hF
  rw [tot hx, tot hx, mul_assoc, mul_div_cancel₀ _ B.m_pos.ne']

private lemma len_change (B : Box) (u w : ℝ) {F} (hF : MeasurableSet F) :
    len ((O B u).pick p F) = len ((O B w).pick p F) := by
  wlog h : u ≤ w generalizing u w
  · exact (this w u (le_of_not_ge h)).symm
  obtain ⟨q⟩ := V.exists_prime
  have hf : (x.srad B q h).fiber.drange = ⊤ :=
    Hom.drange_eq_top.mpr (Hom.surjective_dapply.mpr (hx.sharp B q h).bijective.1)
  have hv : len (x.srad B q h).fiber.drange = total (x.slot B w).DCut := by
    rw [hf]; exact (tot hx B u).trans (tot hx B w).symm
  have e := inter_len (hl B u) (hl B w) (inter_srad hx hs hl B q h) hv hF
  rwa [hf, inf_top_eq] at e

private lemma glue (hρ : 0 < x.rho) :
    ∃ L : LayerLaw ⊤, ∀ B w, (O B w).pool p =
      ENNReal.ofReal x.rho • L.slice (B.profile ⊤) := by
  obtain ⟨L,hL⟩ := Reading.glue p (fun B => O B 0) hρ (fun B => tot hx B 0)
    (fun h _ hF => len_res hx hs hl h 0 hF)
  refine ⟨L, fun B w => ?_⟩
  rw [← hL B, ← (O B 0).pool_region p]
  refine (O B w).pool_eq p le_rfl (O B 0) ?_
  intro b h F hF
  rw [len_res hx hs hl h w hF, len_res hx hs hl h 0 hF]
  exact len_change hx hs hl b w 0 hF

end

/-- Readings realizing a collection of mask systems. -/
structure Exhibit (s : Samples x) (V : PlaceEnv A pr) (M : Stain → Masks x ⊤) where
  pre : x.Pre V
  ok : s.OK V
  read (B : Box) (w : ℝ) : Reading (s.ctx B w)
  shows (p : Stain) (B : Box) (w : ℝ) : (read B w).Displays p ((M p).label B w)
  pool (p : Stain) (B : Box) (w : ℝ) :
    (read B w).pool p = ENNReal.ofReal x.rho • (M p).law.slice (B.profile ⊤)

variable [Probability]

lemma OK.exists_exhibit (hs : s.OK V) (hx : x.Pre V) (hρ : 0 < x.rho) :
    ∃ M, Nonempty (s.Exhibit V M) := by
  let O B w := (Probability.exists_reading (hs.ctx B w)).some
  choose l hl using (fun p B w => (O B w).exists_displays p)
  choose L hL using (fun p => glue hx hs (hl p) hρ)
  exact ⟨fun p => ⟨L p, l p⟩, ⟨⟨hx,hs,O,hl,hL⟩⟩⟩

namespace Exhibit

variable {M : Stain → Masks x ⊤} (e : s.Exhibit V M)
include e

lemma base (p : Stain) : (M p).Base V where
  pre := e.pre
  res := inter_res e.pre e.ok (e.shows p)
  srad := inter_srad e.pre e.ok (e.shows p)
  len_part B w F hF := by
    have h := congrArg ENNReal.toReal ((e.read B w).marginal p hF).symm
    rw [e.pool, e.shows p B w hF, Measure.map_smul, Measure.smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, len_no, ENNReal.toReal_ofReal (len_nonneg _),
      ENNReal.toReal_ofReal x.rho_nonneg] at h
    exact h
    fun_prop

lemma respects {t : Samples y} {N : Stain → Masks y ⊤} (e' : t.Exhibit V N)
    {f : x ⟶ᴰ y} (h : s.Respects t f) (p : Stain) :
    (M p).Respects (N p) f := by
  intro B w
  refine sync_arrow (e.shows p B w) (e'.shows p B w) le_rfl _ ?_
    (fun _ _ hg _ => h B w hg)
  intro b hb
  rw [ctx_slot hb, ctx_slot hb]
  exact square (f.natural_res hb w).symm

lemma tail (p : Stain) (B : Box) (w : ℝ) {F} (hF : MeasurableSet F) :
    s.Tail B w ((e.read B w).pick p F) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [(e.read B w).dense]
    exact ((e.read B w).rep_pick p hF).mem
  · refine (e.read B w).ind p
      (· ∈ closure (hull (s.exceptGens B w j) : Set (x.slot B w).DCut))
      isClosed_closure (subset_closure Gen.bot) (subset_closure Gen.top)
      (fun _ _ hx hy => map_mem_closure₂ continuous_inf hx hy (fun _ a _ b => Gen.inf a b))
      (fun _ _ hx hy => map_mem_closure₂ continuous_sup hx hy (fun _ a _ b => Gen.sup a b))
      ?_ (Set.finite_singleton j) ?_ hF
    · exact fun b hb => subset_closure (Gen.base (.inl ⟨b,hb,rfl⟩))
    · exact fun i hi d hd k => subset_closure (Gen.base (.inr ⟨i,hi,d,hd,k,rfl⟩))

lemma tailCell (p : Stain) (B : Box) (w : ℝ) {F} (hF : MeasurableSet F) :
    s.TailCell B w (((M p).label B w).cell F) := by
  rw [TailCell, Label.yes_cell, ← (e.shows p B w).compl hF, ← e.shows p B w hF]
  exact ⟨e.tail p B w hF.compl, e.tail p B w hF⟩

lemma feeds (h : ∀ B : Box, (e.read B B.m).IsUnit) :
    (M .finish).Feeds := by
  obtain ⟨K,hK,b⟩ := e.ok.billed
  refine ⟨K,hK, fun B => ⟨_, e.read B B.m, h B, fun hb => x.slotCut_eq hb _, ?_, b B⟩⟩
  intro F hF
  rw [Masks.mask, ← e.shows _ _ _ hF]
  exact (e.read B B.m).rep_pick .finish hF

end Exhibit
end Samples

/-! ## Passing through a lattice map -/

namespace Reading

section

variable {L M : Type 1} [RankLat L] [RankLat M]
  {B : Box} {C : Ctx B L} (O : Reading C)

/-- A lattice map on the reading's Stone lattice. -/
private structure Sends (f : L → M) : Prop where
  cont : Continuous f
  bot : f ⊥ = ⊥
  top : f ⊤ = ⊤
  pair {x y} : x ∈ O.D → y ∈ O.D →
    f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y

private lemma sends {f : L → M} (hc : Continuous f)
    (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤) (h : FlatSpec f C.gens) : O.Sends f := by
  refine ⟨hc,hb,ht,?_⟩
  intro x y hx hy
  have hm : (x,y) ∈ closure ((hull C.gens : Set L) ×ˢ (hull C.gens : Set L)) := by
    rw [closure_prod_eq, O.dense]; exact ⟨hx,hy⟩
  exact closure_minimal (t := {z : L × L | f (z.1 ⊓ z.2) = f z.1 ⊓ f z.2 ∧
      f (z.1 ⊔ z.2) = f z.1 ⊔ f z.2})
    (fun z hz => ⟨h.map_inf hz.1 hz.2, h.map_sup hz.1 hz.2⟩)
    ((isClosed_eq (hc.comp continuous_inf)
        ((hc.comp continuous_fst).inf (hc.comp continuous_snd))).inter
      (isClosed_eq (hc.comp continuous_sup)
        ((hc.comp continuous_fst).sup (hc.comp continuous_snd)))) hm

variable {L' M' : Type 1} [RankLat L'] [RankLat M']
  {B' : Box} {C' : Ctx B' L'} {O} {O' : Reading C'}
  {f : L → M} {g : L' → M'} {R : M → M' → Prop}

private lemma lift_clasp (hf : O.Sends f) (hg : O'.Sends g) (hc : Clasp R) :
    Clasp (fun x y => x ∈ O.D ∧ y ∈ O'.D ∧ R (f x) (g y)) where
  closed := (O.closed.preimage continuous_fst).inter ((O'.closed.preimage continuous_snd).inter
    (hc.closed.preimage ((hf.cont.comp continuous_fst).prodMk (hg.cont.comp continuous_snd))))
  bot := by rw [hf.bot,hg.bot]; exact ⟨O.D.bot_mem,O'.D.bot_mem,hc.bot⟩
  top := by rw [hf.top,hg.top]; exact ⟨O.D.top_mem,O'.D.top_mem,hc.top⟩
  inf h k := by
    rw [(hf.pair h.1 k.1).1, (hg.pair h.2.1 k.2.1).1]
    exact ⟨O.D.inf_mem h.1 k.1, O'.D.inf_mem h.2.1 k.2.1, hc.inf h.2.2 k.2.2⟩
  sup h k := by
    rw [(hf.pair h.1 k.1).2, (hg.pair h.2.1 k.2.1).2]
    exact ⟨O.D.sup_mem h.1 k.1, O'.D.sup_mem h.2.1 k.2.1, hc.sup h.2.2 k.2.2⟩

private lemma sync_lift [Probability] (p : Stain)
    (hf : O.Sends f) (hg : O'.Sends g) (hc : Clasp R)
    (he : B.band = B'.band)
    (hb : ∀ I : Band, I ≤ B.band → I ≤ B'.band →
      R (f (C.slot {B with band := I})) (g (C'.slot {B' with band := I})))
    (shift : ℝ → ℝ) (aux : Box)
    (hh : ∀ (i : Index) e e', e' = e + shift i.1.1.ell →
      i.1.1.Good B e → i.1.1.Good B' e' → i.1.1.Good aux e → ∀ k,
        R (f (C.hit (C.batch i) e k)) (g (C'.hit (C'.batch i) e' k)))
    {F} (hF : MeasurableSet F) :
    R (f (O.pick p F)) (g (O'.pick p F)) := by
  have h := lift_clasp hf hg hc
  have hs : O.Sync O' (fun x y => x ∈ O.D ∧ y ∈ O'.D ∧ R (f x) (g y)) ∅ shift aux := by
    refine ⟨h.closed,h.bot,h.top,h.inf,h.sup,O.freq_of_band_eq O' he h.bot ?_,Set.finite_empty,?_⟩
    · exact fun I a b => ⟨O.slot_mem ⟨a,le_rfl⟩, O'.slot_mem ⟨b,le_rfl⟩, hb I a b⟩
    · exact fun i _ e e' t a b c k => ⟨O.hit_mem (by rwa [O.ok.dial_batch]) k,
        O'.hit_mem (by rwa [O'.ok.dial_batch]) k, hh i e e' t a b c k⟩
  exact (Probability.sync hs (p.measurable_paint hF)).2.2

end
end Reading

/-! ## Specialization and crossings -/

namespace Samples.Exhibit

variable {A : AC} [A.Tensor] [A.TorsionComplete] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {x : RDiag A pr} {s : Samples x}
  {M : Stain → Masks x ⊤} (e : s.Exhibit V M)
include e

private lemma sends (q : pr) (d : ℝ) (B : Box) (w : ℝ) :
    (e.read B w).Sends ((V.place q).dspec d _) := by
  let v := V.place q
  rcases lt_or_ge 0 d with hd | hd
  · exact (e.read B w).sends (v.continuous_dspec ..) (v.dspec_bot ..)
      (v.dspec_top ..) (e.ok.flat q hd B w)
  · have z (u) : v.dspec d (x.slot B w) u = ⊥ := by
      apply len_eq_zero.mp
      rw [v.len_dspec, max_eq_right hd, zero_mul]
    refine ⟨v.continuous_dspec .., v.dspec_bot .., v.dspec_top .., fun _ _ => ?_⟩
    rw [z,z,z,z,inf_idem,sup_idem]
    exact ⟨rfl,rfl⟩

variable [Probability]

private lemma specializes (p : Stain) (q : pr) (B : Box) (w : ℝ) :
    ((M p).label B w).Specializes (V.place q) (x.slot B w) := by
  intro d F hF
  let v := V.place q
  let c := ((M p).label B w).cell F
  let O := e.read B w
  have h := e.tailCell p B w hF
  have hy : toDual c.yes ∈ O.D := O.dense.le h.1.1
  have hn : toDual c.no ∈ O.D := O.dense.le h.2.1
  apply (v.wrapR d _).injective
  rw [map_inf,map_bot]
  have hd : v.dspec d _ (toDual c.yes) ⊔ v.dspec d _ (toDual c.no) = ⊤ := by
    rw [← ((e.sends q d B w).pair hy hn).2,
      show toDual c.yes ⊔ toDual c.no = ⊤ from congrArg toDual c.inf_eq_bot, v.dspec_top]
  exact congrArg ofDual hd

lemma special (p : Stain) : (M p).Special V :=
  ⟨e.base p, fun q B w => e.specializes p q B w⟩

lemma crossComm (p : Stain) : (M p).CrossComm V := by
  intro q i d hd B C D hbc hcd w F T hF hT v g
  have hs (b : Box) : ((M p).label b w).Specializes v (x.slot b w) :=
    e.specializes p q b w
  have he : D.band = B.band := by simp [hcd.band,hbc.band]
  have ht := e.ok.trip q hd hbc hcd w _ (e.tailCell p C w hT) _
    (((hs C).regular T).sync d)
  let r := v.wrapRHom d (x.slot B w) d (x.slot D w)
  have hi : (((M p).label B w).spec v d (x.slot B w)).Intertwines (r g)
      (((M p).label D w).spec v d (x.slot D w)) := by
    intro E hE
    have h := Reading.sync_lift p (e.sends q d D w) (e.sends q d B w)
      (clasp_dmap (r g)) he (fun I a b => ht.band I b a) (· * B.h) C
      (fun i e e' h a b => ht.hit i e e' h b a) hE.compl
    rw [(e.shows p D w).compl hE, (e.shows p B w).compl hE] at h
    rw [(hs B).ev, (hs D).ev]
    exact ((r g).gc _ _).mpr h
  apply r.injective
  have h := hi.square F
  rw [(hs B).proj, (hs D).proj] at h
  exact h

end Samples.Exhibit
end OAI.NumberTheory.BSD.C07.Trial
