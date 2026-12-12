import OAI.Geometry.Skein.Collar.FiberLabels

/-!
A family of compatible embeddings transports fields on its input regions and fills the intervening
collar intervals.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

variable {ι : Type} {S : ι → CollaredRegion} {W : CollaredRegion}
  {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W} {y : W.surface.X}

namespace CompatibleEmbeddings
variable (p : CompatibleEmbeddings a b)

abbrev Fiber (y) := Preimage p.embeddings y

lemma unique (l k : p.Fiber y) {t u}
    (e : l.bandEmbedding.mapBand t = k.bandEmbedding.mapBand u) : l = k := by
  have h := l.eq.trans k.eq.symm
  have hi : l.i = k.i := by_contradiction fun hne =>
    Embedding.leaf_disjoint (p.disjoint_ranges hne) h _ _ e
  cases l; cases k; cases hi
  congr
  exact (p.embeddings _).leaf_unique h e

lemma inj : Injective (p.fiberLabels y).height := fun _ _ => p.unique _ _

lemma earlier {l k : p.Fiber y} (h : (p.fiberLabels y).height l < (p.fiberLabels y).height k)
    (t u) :
    l.bandEmbedding.mapBand t < k.bandEmbedding.mapBand u :=
  BandEmbedding.earlier (fun _ _ e => h.ne (congrArg _ (p.unique _ _ e))) h _ _

lemma finite_embeddingFiber [Finite ι] (y) : Finite (p.Fiber y) := by
  have : (range (p.fiberLabels y).height).Finite := by
    refine (finite_iUnion (fun i => (p.embeddings i).fin.image (fun d => d.mapBand 0))).subset ?_
    rintro _ ⟨l, rfl⟩
    exact mem_iUnion.mpr ⟨l.i, _, ⟨l.x, rfl⟩, rfl⟩
  have : Finite (range (p.fiberLabels y).height) := this
  exact Finite.of_injective (rangeFactorization (p.fiberLabels y).height)
    (fun _ _ e => p.inj (congrArg Subtype.val e))

lemma ext {p q : CompatibleEmbeddings a b} (e : ∀ i, p.embeddings i = q.embeddings i) : p = q := by
  cases p; cases q; congr; exact funext e

lemma Equivalent.refl : p.Equivalent p := ⟨fun _ => .refl _, fun _ _ => .refl _ _⟩

variable {p}

lemma Equivalent.symm {q : CompatibleEmbeddings a b} (h : p.Equivalent q) : q.Equivalent p :=
  ⟨fun _ => (h.g _).symm, fun _ _ => (h.align _ _).symm (h.g _) (h.g _)⟩

lemma Equivalent.trans {q r : CompatibleEmbeddings a b} (h : p.Equivalent q) (k : q.Equivalent r) :
    p.Equivalent r :=
  ⟨fun _ => (h.g _).trans (k.g _),
   fun _ _ => (h.align _ _).trans (k.align _ _) (h.g _) (h.g _)⟩

def unit [Subsingleton ι] (a : ∀ i, BoundaryData h (S i)) (i : ι) :
    CompatibleEmbeddings a (a i) := by
  let g (j) : Embedding (S j) (S i) := by
    cases Subsingleton.elim j i
    exact .refl _
  refine ⟨g, fun _ _ ne => (ne (Subsingleton.elim ..)).elim, ?_⟩
  refine fun y => FiberLabels.consistent_single ⟨i, y, rfl⟩ ?_ ?_
  · rintro ⟨j, x, e⟩
    cases Subsingleton.elim i j
    change x = y at e
    cases e
    rfl
  · exact Embedding.endpointMark_refl _ _

variable (p)

def minus : CompatibleEmbeddings (fun i => (a i).minus) b.minus where
  embeddings i := (p.embeddings i).minus
  disjoint_ranges := p.disjoint_ranges
  flow y := (p.flow y).map (fun l => ⟨l.i, l.x, l.eq⟩)
    (fun l => ⟨⟨l.i, l.x, l.eq⟩, rfl⟩) id (fun _ _ => .rfl)
    (fun _ _ => rfl) (fun _ => rfl)

def forget : CompatibleEmbeddings (fun i => (a i).forget) b.forget where
  embeddings := p.embeddings
  disjoint_ranges := p.disjoint_ranges
  flow y := (p.flow y).map id surjective_id forgetMarkPhase
    (fun _ _ => .rfl) (fun _ _ => (Embedding.endpointMark_forget ..).symm) (fun _ => rfl)

variable {p}

lemma Equivalent.minus {q : CompatibleEmbeddings a b} (h : p.Equivalent q) :
    p.minus.Equivalent q.minus :=
  ⟨fun _ => (h.g _).minus, fun _ _ => (h.align _ _).minus⟩

lemma Equivalent.forget {q : CompatibleEmbeddings a b} (h : p.Equivalent q) :
    p.forget.Equivalent q.forget :=
  ⟨h.g, h.align⟩

section subst
variable {κ : Type} {J : ι → Type} {T : κ → CollaredRegion}
  (p) (c : ∀ k, BoundaryData h (T k))
  {e : ∀ i, J i → κ} (he : InputPartition e)
  (q : ∀ i, CompatibleEmbeddings (fun j => c (e i j)) (a i))

def nest (he : InputPartition e) (q : ∀ i, CompatibleEmbeddings (fun j => c (e i j)) (a i)) :=
  he.assembleFamily (fun k => Embedding (T k) W) (fun i j => ((q i).embeddings j).seq
      (p.embeddings i))

lemma nest_g (i j) : p.nest c he q (e i j) = ((q i).embeddings j).seq (p.embeddings i) :=
  he.pack_apply ..

abbrev subPreimageTy (l : p.Fiber y) := (q l.i).Fiber l.x

def subPreimage (l : p.Fiber y) (k : subPreimageTy p c q l) :
    Preimage (p.nest c he q) y where
  i := e l.i k.i
  x := k.x
  eq := by rw [nest_g]; exact (congrArg _ k.eq).trans l.eq

lemma subPreimage_surj (k : Preimage (p.nest c he q) y) :
    ∃ l m, p.subPreimage c he q l m = k := by
  obtain ⟨i, x, eq⟩ := k
  obtain ⟨i, j, rfl⟩ := he.cover i
  rw [nest_g] at eq
  exact ⟨⟨i, _, eq⟩, ⟨j, x, rfl⟩, rfl⟩

lemma bandEmbedding_subPreimage (l : p.Fiber y) (k : subPreimageTy p c q l) :
    (p.subPreimage c he q l k).bandEmbedding = k.bandEmbedding.seq l.bandEmbedding := by
  change (p.nest ..).profile k.x = _
  rw [nest_g]
  exact congrArg (fun v => k.bandEmbedding.seq ((p.embeddings l.i).profile v)) k.eq

abbrev innerFiber (l : p.Fiber y) :=
  ((q l.i).fiberLabels l.x).bandEmbedding l.bandEmbedding
    (send ((p.embeddings l.i).localDiffeo l.x))

def graft (y) : FiberLabels.Graft (p.fiberLabels y) (p.innerFiber c q)
    (Collar.fiberLabels c b (p.nest c he q) y) where
  flow := p.flow y
  inj := p.inj
  inner_flow l := ((q l.i).flow l.x).bandEmbedding _ _
  outer _ := rfl
  outerLabel _ _ := rfl
  graft := p.subPreimage c he q
  surj := p.subPreimage_surj c he q
  inputLabel l k s := by
    change (p.nest ..).endpointMark _ k.x s = _
    rw [nest_g, Embedding.endpointMark_seq]
    exact congrArg (fun v => send ((p.embeddings l.i).localDiffeo v)
      (((q l.i).fiberLabels l.x).inputLabel k (((p.embeddings l.i).profile v).activePlacement s))) k.eq
  c l k := by
    change (p.subPreimage ..).bandEmbedding.mapBand 0 = _
    rw [bandEmbedding_subPreimage]; rfl
  ord h k k' := by
    change (p.subPreimage ..).bandEmbedding.mapBand 0 < (p.subPreimage ..).bandEmbedding.mapBand 0
    rw [bandEmbedding_subPreimage, bandEmbedding_subPreimage]
    exact p.earlier h _ _

variable [Finite ι]

def subst (he : InputPartition e) (q : ∀ i, CompatibleEmbeddings (fun j => c (e i j)) (a i)) :
    CompatibleEmbeddings c b where
  embeddings := p.nest c he q
  disjoint_ranges := by
    intro k k' ne
    obtain ⟨i, j, rfl⟩ := he.cover k
    obtain ⟨i', j', rfl⟩ := he.cover k'
    rw [nest_g, nest_g]
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨x', eq⟩
    by_cases h : i = i'
    · subst i'
      exact disjoint_left.mp ((q i).disjoint_ranges (show j ≠ j' from fun h => ne (congrArg _ h)))
        ⟨x, rfl⟩ ⟨x', (p.embeddings i).ambient.inj eq⟩
    exact disjoint_left.mp (p.disjoint_ranges h) ⟨_, rfl⟩ ⟨_, eq⟩
  flow y := by
    have : Finite (Preimage p.embeddings y) := p.finite_embeddingFiber y
    exact (p.graft c he q y).consistent

lemma subst_g (i j) :
    (p.subst c he q).embeddings (e i j) = ((q i).embeddings j).seq (p.embeddings i) :=
  p.nest_g c he q i j

variable {p c q}

lemma Equivalent.subst {p' : CompatibleEmbeddings a b} {q' : ∀ i, CompatibleEmbeddings
      (fun j => c (e i j)) (a i)}
    (h : p.Equivalent p') (k : ∀ i, (q i).Equivalent (q' i)) :
    (p.subst c he q).Equivalent (p'.subst c he q') where
  g l := by
    obtain ⟨i, j, rfl⟩ := he.cover l
    rw [subst_g, subst_g]
    exact ((k i).g j).seq (h.g i)

  align l l' := by
    obtain ⟨i, j, rfl⟩ := he.cover l
    obtain ⟨i', j', rfl⟩ := he.cover l'
    rw [subst_g, subst_g, subst_g, subst_g]
    by_cases eq : i = i'
    · subst i'
      exact (h.align i i).seq_equivalent (h.g i) ((k i).g j) ((k i).g j')
        ((k i).align j j') ((k i).align j' j)
    · exact (h.align i i').seq_disjoint (h.g i) (h.g i') (p.disjoint_ranges eq)
        (p'.disjoint_ranges eq)
        ((k i).g j) ((k i').g j')

end subst
variable {κ : Type}

lemma trivial_split {e : κ → ι} (he : Bijective e) :
    InputPartition (fun _ : Unit => e) := by
  constructor
  · rintro ⟨⟨⟩, k⟩ ⟨⟨⟩, k'⟩ h
    cases he.1 (show e k = e k' from h)
    rfl
  · intro i
    obtain ⟨k, rfl⟩ := he.2 i
    exact ⟨⟨(), k⟩, rfl⟩

def pack (a : ∀ i, BoundaryData h (S i)) {e : κ → ι} (he : Bijective e)
    (q : CompatibleEmbeddings (fun k => a (e k)) b) : CompatibleEmbeddings a b :=
  (unit (fun _ => b) ()).subst a (trivial_split he) (fun _ => q)

lemma pack_g (a : ∀ i, BoundaryData h (S i)) {e : κ → ι} (he : Bijective e)
    (q : CompatibleEmbeddings (fun k => a (e k)) b) (k) :
    (pack a he q).embeddings (e k) = q.embeddings k :=
  ((unit (fun _ => b) ()).subst_g a (trivial_split he) (fun _ => q) () k).trans
    (Embedding.seq_refl _)

def pre (p : CompatibleEmbeddings a b) (e : κ → ι) (he : Bijective e) :
    CompatibleEmbeddings (fun k => a (e k)) b where
  embeddings k := p.embeddings (e k)
  disjoint_ranges := fun _ _ ne => p.disjoint_ranges (fun eq => ne (he.1 eq))
  flow y := by

    let f : Preimage (fun k => p.embeddings (e k)) y → p.Fiber y :=
      fun l => ⟨e l.i, l.x, l.eq⟩

    let r := Collar.fiberLabels (fun k => a (e k)) b (fun k => p.embeddings (e k)) y
    have sur : Surjective f := by
      rintro ⟨i, x, hx⟩
      obtain ⟨k, rfl⟩ := he.2 i
      exact ⟨⟨k, x, hx⟩, rfl⟩
    have cut i s : r.cut i s = f ⁻¹' (p.fiberLabels y).cut (i.map f) s :=
      FiberLabels.cut_map (e := f) (r := r) (z := p.fiberLabels y) (fun _ _ => .rfl) i s
    have pn i s : r.labelAt i s = (p.fiberLabels y).labelAt (i.map f) s := by cases i <;> rfl
    show r.Consistent
    intro i s j t e
    rw [pn, pn]
    rw [cut, cut] at e
    exact p.flow _ _ _ _ _ (sur.preimage_injective e)

end CompatibleEmbeddings

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
variable {U W : CollaredRegion} {ι : Type} {S : ι → CollaredRegion}
variable {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W} {y : W.surface.X}

def BandEmbedding.crossed (d : BandEmbedding) (t : Band) :=
  d.mapBand 0 < t ∨ (d.mapBand 0 = t ∧ d.rev = false)

lemma BandEmbedding.lo (d : BandEmbedding) {t} (h : d.crossed t) : d.mapBand 0 ≤ t :=
  h.elim le_of_lt (fun e => e.1.le)

lemma BandEmbedding.crossed_move (d e : BandEmbedding) (t : Band) :
    (d.seq e).crossed (e.mapBand t) ↔ if e.rev then ¬ d.crossed t else d.crossed t := by
  simp only [crossed, BandEmbedding.seq, comp_apply, e.lt_iff, e.inj.eq_iff]
  cases e.rev <;> cases d.rev <;> simp [← le_iff_lt_or_eq]

  rw [le_iff_lt_or_eq, eq_comm]

lemma BandEmbedding.crossed_fiberLabels (d : BandEmbedding) (t : Band) :
    d.crossed (d.mapBand t) ↔ d.activePlacement (side t) = true := by
  simp only [crossed, d.lt_iff, d.inj.eq_iff, BandEmbedding.activePlacement, side]
  cases d.rev <;> simp [← le_iff_lt_or_eq]

namespace CompatibleEmbeddings
variable (p : CompatibleEmbeddings a b)

def below (y : W.surface.X) (t : Band) : Set (p.Fiber y) :=
  {l | l.bandEmbedding.crossed t}

lemma below_low (y t) : (p.fiberLabels y).LowerSet (p.below y t) := by
  intro k l h hl
  rcases lt_or_eq_of_le h with h | h
  · exact .inl (h.trans_le (l.bandEmbedding.lo hl))
  · simpa [p.inj h]

lemma below_in (l : p.Fiber y) (t) :
    p.below y (l.bandEmbedding.mapBand t) = (p.fiberLabels y).cut (some l)
      (l.bandEmbedding.activePlacement (side t)) := by
  ext k
  rcases lt_trichotomy ((p.fiberLabels y).height k) ((p.fiberLabels y).height l) with h|h|h
  · apply iff_of_true (.inl (p.earlier h _ _))
    cases l.bandEmbedding.activePlacement (side t)
    · exact h
    · exact h.le
  · obtain rfl := p.inj h
    change k.bandEmbedding.crossed _ ↔ _
    rw [BandEmbedding.crossed_fiberLabels]
    cases k.bandEmbedding.activePlacement (side t) <;> simp [FiberLabels.cut]
  · apply iff_of_false (fun hk => (p.earlier h t 0).not_ge (k.bandEmbedding.lo hk))
    cases l.bandEmbedding.activePlacement (side t)
    · exact not_lt_of_gt h
    · exact not_le_of_gt h

variable [Finite ι]

lemma below_reads (y t) : ∃ i, (p.fiberLabels y).HasLabel (p.below y t) i :=
  haveI : Finite (Preimage p.embeddings y) := p.finite_embeddingFiber y
  (p.below_low y t).read

def gapLabel (y : W.surface.X) (t : Band) : PhasedTangle.Fiber W.surface :=
  (p.below_reads y t).choose

lemma reads_gapLabel (y t) :
    (p.fiberLabels y).HasLabel (p.below y t) (p.gapLabel y t) :=
  (p.below_reads y t).choose_spec

lemma gapLabel_eq {t i} (r : (p.fiberLabels y).HasLabel (p.below y t) i) :
    p.gapLabel y t = i :=
  (p.flow y).uniq (p.reads_gapLabel y t) r

lemma gapLabel_in (i x t) :
    p.gapLabel ((p.embeddings i).base x) (((p.embeddings i).profile x).mapBand t) =
      send ((p.embeddings i).localDiffeo x) (labelField ((a i).sideLabels (side t)) x) := by
  apply p.gapLabel_eq
  let l : p.Fiber ((p.embeddings i).base x) := ⟨i, x, rfl⟩
  exact ⟨some l, l.bandEmbedding.activePlacement (side t), p.below_in l t,
    (congrArg (fun s => send ((p.embeddings i).localDiffeo x) (labelField ((a i).sideLabels s) x))
      (l.bandEmbedding.activePlacement_activePlacement _)).symm⟩

def gapField : Field (Inner W.chamber) :=
  W.extendByZero (uncurry p.gapLabel)

lemma gapField_core {y} (hy : y ∈ W.core) :
    p.gapField y = 0 :=
  CollaredRegion.extendByZero_core _ hy

lemma gapField_slot (y t) :
    p.gapField (W.slot (y, t)) =
      send (W.localDiffeo (y, t)) (extendConstant W.surface (y, t) (p.gapLabel y t)) :=
  W.extendByZero_slot _ _

end CompatibleEmbeddings

abbrev Embedding.pair (g : Embedding U W) (z : U.surface.X × Band) :=
  (g.base z.1, (g.profile z.1).mapBand z.2)

lemma Embedding.square (g : Embedding U W) :
    W.slot ∘ g.pair = g.ambient.f ∘ U.slot := funext fun _ => (g.slot ..).symm

lemma Embedding.pair_localDiffeo (g : Embedding U W) (z) :
    LocalDiffeoAt (U.surface.prod openBand) (W.surface.prod openBand) g.pair z := by
  have h : LocalDiffeoAt _ _ (W.slot ∘ g.pair) z := by
    rw [g.square]
    exact (g.e_localDiffeo _).comp (U.localDiffeo _)
  exact ((W.localDiffeo (g.pair z)).localDiffeoAt_inv.comp (f := W.slot ∘ g.pair) (x := z) h).congr
    ((h.continuous.eventually (W.localDiffeo _).right).mono fun _ e => W.inj e)

lemma extendConstant_eq_pullFiber {A : OpenManifold m} (z) (i) :
    extendConstant A z i = pullFiber (A.prod openBand) Prod.fst z i := rfl

lemma Embedding.pair_extendConstant (g : Embedding U W) (z) (i) :
    send (g.pair_localDiffeo z) (extendConstant U.surface z i) =
      extendConstant W.surface (g.pair z) (send (g.localDiffeo z.1) i) := by
  rw [extendConstant_eq_pullFiber, extendConstant_eq_pullFiber]
  rw [send_eq, pullFiber_comp (g.pair_localDiffeo z).smoothAt smoothAt_fst]
  change pullFiber (U.surface.prod openBand) (g.base ∘ Prod.fst) _ _ = _
  rw [← pullFiber_comp smoothAt_fst (g.localDiffeo _).smoothAt, pullFiber_send]

lemma Embedding.send_extendConstant (g : Embedding U W) (z) (i) :
    send (g.e_localDiffeo (U.slot z)) (send (U.localDiffeo z) (extendConstant U.surface z i)) =
      send (W.localDiffeo (g.pair z))
        (extendConstant W.surface (g.pair z) (send (g.localDiffeo z.1) i)) := by
  rw [← g.pair_extendConstant, send_comp (U.localDiffeo z), send_comp (g.pair_localDiffeo z)]
  exact send_germ _ _ (g.square ▸ .rfl) _

namespace CompatibleEmbeddings
variable (p : CompatibleEmbeddings a b)

abbrev covered : Set W.chamber.inside.X :=
  ⋃ i, range (p.embeddings i).ambient.f

lemma miss {x} (hx : x ∉ p.covered) (i z) : (p.embeddings i).ambient.f z ≠ x :=
  fun e => hx (mem_iUnion.mpr ⟨i, _, e⟩)

lemma miss_preimage {t} (hx : W.slot (y, t) ∉ p.covered)
    (l : p.Fiber y) (u) : l.bandEmbedding.mapBand u ≠ t := by
  rintro rfl
  exact p.miss hx l.i ((S _).slot (l.x, u)) (by rw [Embedding.slot, l.eq])

lemma below_gap {t} (hx : W.slot (y, t) ∉ p.covered) :
    p.below y t = {l | (p.fiberLabels y).height l < t} :=
  Set.ext fun l =>
    ⟨fun hl => (l.bandEmbedding.lo hl).lt_of_ne (p.miss_preimage hx l _),
     fun h => .inl h⟩

variable [Finite ι]

lemma gapField_in (i x) :
    p.gapField ((p.embeddings i).ambient.f x) =
      send ((p.embeddings i).e_localDiffeo x) ((S i).baseline (a i).sideLabels x) := by
  unfold CollaredRegion.baseline
  by_cases hx : x ∈ range (S i).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hx
    rw [Embedding.slot, p.gapField_slot, p.gapLabel_in, CollaredRegion.extendByZero_slot,
        Embedding.send_extendConstant]
  · rw [p.gapField_core ((p.embeddings i).core hx), CollaredRegion.extendByZero_core _ hx,
        send_zero]

def actOnField (input : ∀ i, Field (Inner (S i).chamber)) : Field (Inner W.chamber) := by
  classical
  exact fun y =>
    if e : ∃ i x, (p.embeddings i).ambient.f x = y then
      send ((p.embeddings e.choose).e_localDiffeo e.choose_spec.choose) (input _ e.choose_spec.choose)
    else p.gapField y

lemma actOnField_apply_embedding (u) (i x) :
    p.actOnField u ((p.embeddings i).ambient.f x) = send ((p.embeddings i).e_localDiffeo x)
      (u i x) := by
  have e : ∃ j z, (p.embeddings j).ambient.f z = (p.embeddings i).ambient.f x := ⟨i, x, rfl⟩
  rw [actOnField, dite_eq_left e]
  suffices ∀ j z, (p.embeddings j).ambient.f z = (p.embeddings i).ambient.f x →
      send ((p.embeddings j).e_localDiffeo z) (u j z) = send ((p.embeddings i).e_localDiffeo x) (u i x)
      from this _ _ e.choose_spec.choose_spec
  intro j z h
  have : i = j := by_contradiction fun ne =>
    disjoint_left.mp (p.disjoint_ranges ne) ⟨x, rfl⟩ ⟨z, h⟩
  subst j
  rw [(p.embeddings i).ambient.inj h]

lemma gaugePull_actOnField (u) (i) :
    gaugePull (Inner (S i).chamber) (p.embeddings i).ambient.f 1 (p.actOnField u) = u i :=
  funext fun _ => by rw [look_apply,p.actOnField_apply_embedding,pullFiber_send]

lemma actOnField_of_not_covered (u) {x} (hx : x ∉ p.covered) :
    p.actOnField u x = p.gapField x :=
  dite_eq_right (fun ⟨_, _, e⟩ => p.miss hx _ _ e)

lemma actOnField_eq_iff (u) (v) : p.actOnField u = v ↔
    (∀ i, gaugePull (Inner (S i).chamber) (p.embeddings i).ambient.f 1 v = u i) ∧
    EqOn v p.gapField p.coveredᶜ := by
  constructor
  · rintro rfl
    exact ⟨p.gaugePull_actOnField u, fun _ hx => p.actOnField_of_not_covered _ hx⟩
  · rintro ⟨hi, ho⟩
    funext x
    by_cases hx : x ∈ p.covered
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hx
      rw [actOnField_apply_embedding, send_eq]
      exact congrFun (hi i) x
    · rw [actOnField_of_not_covered _ _ hx, ho hx]

lemma actOnField_baseline :
    p.actOnField (fun i => (S i).baseline (a i).sideLabels) = p.gapField := by
  rw [actOnField_eq_iff]
  exact ⟨fun i => funext fun x => by rw [look_apply, gapField_in, pullFiber_send], eqOn_refl _ _⟩

lemma gaugePull_actOnField_gap (u) {t} (hx : W.slot (y, t) ∉ p.covered)
    {i} (r : (p.fiberLabels y).HasLabel {l | (p.fiberLabels y).height l < t} i) :
    gaugePull (W.surface.prod openBand) W.slot 1 (p.actOnField u) (y, t) = extendConstant W.surface
      (y, t) i := by
  rw [← p.below_gap hx] at r
  rw [look_apply, p.actOnField_of_not_covered _ hx, p.gapField_slot, pullFiber_send, p.gapLabel_eq r]

end CompatibleEmbeddings

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}
variable {U W : CollaredRegion} {ι : Type} {S : ι → CollaredRegion}
variable {a : ∀ i, BoundaryData h (S i)} {b : BoundaryData h W} {y : W.surface.X}

lemma BandEmbedding.crossed_gap (d : BandEmbedding) {t} (ht : ∀ x, d.mapBand x ≠ t) (u) :
    d.mapBand u < t ↔ d.crossed t := by
  have : PreconnectedSpace Band :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have aux {x y} (a : d.mapBand x ≤ t) : d.mapBand y < t := by
    by_contra! b
    obtain ⟨z, _, e⟩ := isPreconnected_univ.intermediate_value
      (mem_univ x) (mem_univ y) d.ct.continuousOn ⟨a, b⟩
    exact ht z e
  exact ⟨fun h => .inl (aux h.le), fun h => aux (d.lo h)⟩

lemma BandEmbedding.crossed_seq (d e : BandEmbedding) {t} (ht : ∀ x, e.mapBand x ≠ t) :
    (d.seq e).crossed t ↔ e.crossed t := by
  rw [← e.crossed_gap ht (d.mapBand 0)]
  exact ⟨fun h => ((d.seq e).lo h).lt_of_ne (ht _), fun h => .inl h⟩

namespace CompatibleEmbeddings

lemma unit_actOnField [Subsingleton ι] [Finite ι] (a : ∀ i, BoundaryData h (S i)) (i : ι) (u) :
    (unit a i).actOnField u = u i :=
  ((gaugePull_id _).symm.trans ((unit a i).gaugePull_actOnField u i))

section
variable [Finite ι] (p : CompatibleEmbeddings a b)
variable {κ : Type} [Finite κ] {J : ι → Type} {T : κ → CollaredRegion}
  (c : ∀ k, BoundaryData h (T k))
  {e : ∀ i, J i → κ} (he : InputPartition e)
  (q : ∀ i, CompatibleEmbeddings (fun j => c (e i j)) (a i))

lemma gapLabel_subst_out {t} (hx : W.slot (y, t) ∉ p.covered) :
    (p.subst c he q).gapLabel y t = p.gapLabel y t := by
  have : Finite (Preimage p.embeddings y) := p.finite_embeddingFiber y
  apply (p.graft c he q y).use ((p.subst c he q).reads_gapLabel y t)
  refine .inl ⟨_, p.reads_gapLabel y t, fun l k => ?_⟩
  change (p.subPreimage _ _ _ l k).bandEmbedding.crossed _ ↔ _
  rw [bandEmbedding_subPreimage]
  exact BandEmbedding.crossed_seq _ _ (p.miss_preimage hx l)

lemma gapField_subst_out {x} (hx : x ∉ p.covered) :
    (p.subst c he q).gapField x = p.gapField x := by
  by_cases hc : x ∈ range W.slot
  · obtain ⟨⟨_, _⟩, rfl⟩ := hc
    rw [gapField_slot, gapField_slot, gapLabel_subst_out _ _ _ _ hx]
  · rw [gapField_core _ hc, gapField_core _ hc]

variable [∀ i, Finite (J i)]

lemma gapLabel_subst_in (l : p.Fiber y) (t) :
    (p.subst c he q).gapLabel y (l.bandEmbedding.mapBand t) =
      send ((p.embeddings l.i).localDiffeo l.x) ((q l.i).gapLabel l.x t) := by
  have : Finite (Preimage p.embeddings y) := p.finite_embeddingFiber y
  apply (p.graft c he q y).use ((p.subst c he q).reads_gapLabel y _)
  refine .inr ⟨l, ?_, ?_, ?_⟩
  · intro l' h k
    change (p.subPreimage _ _ _ l' k).bandEmbedding.crossed _
    rw [bandEmbedding_subPreimage]
    exact .inl (p.earlier h _ _)
  · intro l' h k
    change ¬ (p.subPreimage _ _ _ l' k).bandEmbedding.crossed _
    rw [bandEmbedding_subPreimage]
    exact fun hc => (p.earlier h t (k.bandEmbedding.mapBand 0)).not_ge
      (BandEmbedding.lo (k.bandEmbedding.seq _) hc)
  · have e : (p.graft c he q y).graft l ⁻¹' (p.subst c he q).below y (l.bandEmbedding.mapBand t) =
        FiberLabels.flip l.bandEmbedding ((q l.i).below l.x t) := by
      ext k
      change (p.subPreimage _ _ _ l k).bandEmbedding.crossed _ ↔ _
      rw [bandEmbedding_subPreimage, BandEmbedding.crossed_move]
      unfold FiberLabels.flip
      split <;> rfl
    rw [e]
    exact ((q l.i).reads_gapLabel l.x t).bandEmbedding _ _

lemma gapField_subst_in (i x) :
    (p.subst c he q).gapField ((p.embeddings i).ambient.f x) =
      send ((p.embeddings i).e_localDiffeo x) ((q i).gapField x) := by
  by_cases hc : x ∈ range (S i).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := hc
    rw [Embedding.slot, gapField_slot, gapField_slot, Embedding.send_extendConstant]
    exact congrArg (fun j => send (W.localDiffeo _) (extendConstant W.surface _ j))
      (p.gapLabel_subst_in c he q ⟨i, x, rfl⟩ t)
  · rw [gapField_core _ ((p.embeddings i).core hc), gapField_core _ hc, send_zero]

lemma subst_actOnField (u) :
    (p.subst c he q).actOnField u =
      p.actOnField (fun i => (q i).actOnField (fun j => u (e i j))) := by
  rw [actOnField_eq_iff]
  constructor
  · intro k
    obtain ⟨i, j, rfl⟩ := he.cover k
    funext x
    rw [look_apply, subst_g]
    change pullFiber _ ((p.embeddings i).ambient.f ∘ _) _ (p.actOnField _
        ((p.embeddings i).ambient.f _)) = _
    rw [actOnField_apply_embedding, actOnField_apply_embedding, send_comp (((q i).embeddings j).e_localDiffeo x), pullFiber_send]
  · intro x hx
    by_cases hc : x ∈ p.covered
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hc
      have ho : x ∉ (q i).covered := by
        intro h
        obtain ⟨j, z, rfl⟩ := mem_iUnion.mp h
        exact (p.subst c he q).miss hx (e i j) z (by rw [subst_g]; rfl)
      rw [gapField_subst_in, actOnField_apply_embedding, actOnField_of_not_covered _ _ ho]
    · rw [gapField_subst_out _ _ _ _ hc, actOnField_of_not_covered _ _ hc]

end

lemma pack_actOnField [Finite ι] {κ : Type} [Finite κ]
    (a : ∀ i, BoundaryData h (S i)) {e : κ → ι} (he : Bijective e)
    (q : CompatibleEmbeddings (fun k => a (e k)) b) (u) :
    (pack a he q).actOnField u = q.actOnField (fun k => u (e k)) := by
  rw [pack, subst_actOnField, unit_actOnField]

lemma pack_pre {κ : Type} (p : CompatibleEmbeddings a b) (e : κ → ι) (he : Bijective e) :
    pack a he (p.pre e he) = p := by
  apply ext
  rintro i
  obtain ⟨k, rfl⟩ := he.2 i
  exact pack_g ..

lemma pre_actOnField [Finite ι] {κ : Type} [Finite κ]
    (p : CompatibleEmbeddings a b) (e : κ → ι) (he : Bijective e) (u) :
    (p.pre e he).actOnField (fun k => u (e k)) = p.actOnField u :=
  (pack_actOnField a he (p.pre e he) u).symm.trans
    (congrArg (fun r => actOnField r u) (pack_pre p e he))

variable [Finite ι] (p : CompatibleEmbeddings a b)

lemma gapLabel_minus (y t) : p.minus.gapLabel y t = p.gapLabel y t := by
  apply gapLabel_eq
  obtain ⟨i, s, c, e⟩ := p.reads_gapLabel y t
  let f (l : p.Fiber y) : p.minus.Fiber y := ⟨l.i, l.x, l.eq⟩
  have sur : Surjective f := fun l => ⟨⟨l.i, l.x, l.eq⟩, rfl⟩
  refine ⟨i.map f, s, sur.preimage_injective ?_, e.trans ?_⟩
  · exact c.trans (by cases i <;> cases s <;> rfl)
  · cases i <;> rfl

lemma gapField_minus : p.minus.gapField = p.gapField := by
  unfold gapField
  have : p.minus.gapLabel = p.gapLabel := funext₂ p.gapLabel_minus
  rw [this]
  rfl

lemma minus_actOnField (u) : p.minus.actOnField u = p.actOnField u :=
  (actOnField_eq_iff ..).mpr ⟨p.gaugePull_actOnField _, fun _ hx =>
    (p.actOnField_of_not_covered _ hx).trans (congrFun p.gapField_minus.symm _)⟩

lemma gapLabel_forget (y t) : p.forget.gapLabel y t = forgetMarkPhase (p.gapLabel y t) := by
  apply gapLabel_eq
  obtain ⟨i, s, c, e⟩ := p.reads_gapLabel y t
  rw [e]
  refine ⟨i, s, c.trans (by cases i <;> cases s <;> rfl), ?_⟩
  cases i
  · rfl
  · exact (Embedding.endpointMark_forget ..).symm

lemma gapField_forget : p.forget.gapField = forgetMarkPhase ∘ p.gapField := by
  unfold gapField
  have : uncurry p.forget.gapLabel = forgetMarkPhase ∘ uncurry p.gapLabel :=
    funext fun _ => p.gapLabel_forget _ _
  rw [this, W.extendByZero_forgetMarkPhase]

lemma forget_actOnField (u) :
    p.forget.actOnField (fun i => forgetMarkPhase ∘ u i) = forgetMarkPhase ∘ p.actOnField u := by
  rw [actOnField_eq_iff]
  constructor
  · intro i
    funext x
    rw [look_apply, comp_apply, pullFiber_forgetMarkPhase]
    exact congrArg forgetMarkPhase (congrFun (p.gaugePull_actOnField u i) x)
  · rw [gapField_forget]
    exact fun _ hx => congrArg forgetMarkPhase (p.actOnField_of_not_covered _ hx)

end CompatibleEmbeddings

end

end OAI.Geometry.Skein.Collar
