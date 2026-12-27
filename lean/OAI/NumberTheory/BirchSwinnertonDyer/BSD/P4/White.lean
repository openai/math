module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.LiftAndTrace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Chamber.Moorage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WardBeta

/-!
# Lifting white coordinates

To operate by matrices, we use a direct sum decomposition (`Deck`).
We lift its inclusions and projections from probes to F. Here:

* general tools to actually operate by matrices via an algebra action;
* lift of white coordinates and Brume action from probes.
-/

@[expose] public section
noncomputable section

/-!
## Calculus of coordinates

Evaluate rectangular matrices on an object carrying an algebra action.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Leg.Card

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive BSD.SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {A X Y Z : C}
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable {I J L : Type*}

/-- Coordinates on copies of a fixed object. -/
abbrev Deck (A X : C) (I : Type*) := Parts (fun _ : I => A) X

def solo (A : C) : Deck A A Unit where
  ι _ := 𝟙 _
  π _ := 𝟙 _
  ι_π _ := id_comp _
  ι_π_ne h := False.elim (h (Subsingleton.elim _ _))
  sum_id := ⟨Finset.univ, by simp⟩

lemma ext (p : Deck A X I) (q : Deck A Y J) {f g : X ⟶ Y}
    (h : ∀ i j, p.ι i ≫ f ≫ q.π j = p.ι i ≫ g ≫ q.π j) : f = g :=
  p.ι_ext fun i => q.π_ext fun j => by simpa only [assoc] using h i j

lemma total [Fintype I] (p : Deck A X I) : ∑ i, p.π i ≫ p.ι i = 𝟙 X :=
  p.total fun _ h => (h (Finset.mem_univ _)).elim

lemma factor [Fintype I] (p : Deck A X I) (f : Y ⟶ X) (g : X ⟶ Z) :
    f ≫ g = ∑ i, (f ≫ p.π i) ≫ (p.ι i ≫ g) := by
  calc _ = f ≫ (∑ i, p.π i ≫ p.ι i) ≫ g := by rw [total, id_comp]
       _ = _ := by rw [sum_comp, comp_sum]; simp only [assoc]

variable [Linear K C]
variable (σ : R →ₐ[K] End A)
variable (p : Deck A X I) (q : Deck A Y J)

/-- Matrix formula for f. The entries are in a coefficient algebra
acting on A. -/
structure Reads (f : X ⟶ Y) (M : Matrix J I R) : Prop where
  atEntry (i j) : p.ι i ≫ f ≫ q.π j = σ (M j i)

def draw (M : Matrix J I R) : X ⟶ Y :=
  p.desc fun i => q.lift fun j => σ (M j i)

namespace Reads
variable {σ p q} {f g : X ⟶ Y} {M N : Matrix J I R}

lemma eq (hf : Reads σ p q f M) (hg : Reads σ p q g N) (e : M = N) : f = g :=
  ext p q (by subst N; intro i j; rw [hf.atEntry, hg.atEntry])

lemma change (hf : Reads σ p q f M) (e : M = N) : Reads σ p q f N := e ▸ hf

lemma draw (σ : R →ₐ[K] End A) (p : Deck A X I) (q : Deck A Y J)
    (M : Matrix J I R) : Reads σ p q (Card.draw σ p q M) M := by
  constructor
  intro i j
  rw [Card.draw, ← assoc, p.ι_desc, q.lift_π]

lemma eq_draw (hf : Reads σ p q f M) : f = Card.draw σ p q M :=
  hf.eq (.draw ..) rfl

lemma comp [Fintype J] {r : Deck A Z L} {g : Y ⟶ Z} {N : Matrix L J R}
    (hf : Reads σ p q f M) (hg : Reads σ q r g N) :
    Reads σ p r (f ≫ g) (N * M) := by
  constructor
  intro i j
  rw [assoc, ← assoc, factor q, Matrix.mul_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [assoc (p.ι i) f, hf.atEntry, hg.atEntry, map_mul]
  rfl

lemma id [DecidableEq I] (σ : R →ₐ[K] End A) (p : Deck A X I) :
    Reads σ p p (𝟙 X) 1 := by
  constructor
  intro i j
  rw [id_comp, Matrix.one_apply]
  split
  · subst j; rw [p.ι_π, map_one]; rfl
  · rw [p.ι_π_ne (Ne.symm (by assumption)), map_zero]

lemma zero : Reads σ p q 0 0 := by
  constructor
  intro i j
  rw [zero_comp, comp_zero, Matrix.zero_apply, map_zero]

lemma sum {U : Type*} {f : U → (X ⟶ Y)} {M : U → Matrix J I R}
    (s : Finset U) (h : ∀ u, Reads σ p q (f u) (M u)) :
    Reads σ p q (∑ u ∈ s, f u) (∑ u ∈ s, M u) := by
  constructor
  intro i j
  rw [sum_comp, comp_sum, Matrix.sum_apply, map_sum]
  exact Finset.sum_congr rfl (fun u _ => (h u).atEntry i j)

lemma smul (h : Reads σ p q f M) (c : K) :
    Reads σ p q (c • f) (c • M) := by
  constructor
  intro i j
  rw [Linear.smul_comp, Linear.comp_smul, h.atEntry, Matrix.smul_apply, map_smul]

lemma act (σ : R →ₐ[K] End A) (z : R) :
    Reads σ (solo A) (solo A) (σ z) (z • (1 : Matrix Unit Unit R)) := by
  constructor
  intro _ _
  simp [solo]

lemma asCol {f : A ⟶ Y} {M : Matrix J Unit R}
    (h : ∀ j, f ≫ q.π j = σ (M j ())) :
    Reads σ (solo A) q f M :=
  ⟨fun _ j => (id_comp _).trans (h j)⟩

lemma asRow {f : X ⟶ A} {M : Matrix Unit I R}
    (h : ∀ i, p.ι i ≫ f = σ (M () i)) :
    Reads σ p (solo A) f M :=
  ⟨fun i _ => by simpa [solo] using h i⟩

lemma col_π {f : A ⟶ Y} {M : Matrix J Unit R} (h : Reads σ (solo A) q f M) (j) :
    f ≫ q.π j = σ (M j ()) :=
  (id_comp _).symm.trans (h.atEntry () j)

lemma ι_row {f : X ⟶ A} {M : Matrix Unit I R} (h : Reads σ p (solo A) f M) (i) :
    p.ι i ≫ f = σ (M () i) := by
  simpa [solo] using h.atEntry i ()

end Reads

namespace Reads

variable {σ p q}

lemma col [Fintype J] {f : A ⟶ Y} {M : Matrix J Unit R}
    (h : Reads σ (solo A) q f M) :
    f = ∑ j, (σ (M j ()) : A ⟶ A) ≫ q.ι j := by
  calc f = f ≫ 𝟙 Y := (comp_id _).symm
       _ = _ := by rw [factor q]; simp only [h.col_π, comp_id]

lemma row [Fintype I] {f : X ⟶ A} {M : Matrix Unit I R}
    (h : Reads σ p (solo A) f M) :
    f = ∑ i, p.π i ≫ (σ (M () i) : A ⟶ A) := by
  calc f = 𝟙 X ≫ f := (id_comp _).symm
       _ = _ := by rw [factor p]; simp only [h.ι_row, id_comp]

lemma of_col [Fintype J] {f : A ⟶ Y} {M : Matrix J Unit R}
    (h : f = ∑ j, (σ (M j ()) : A ⟶ A) ≫ q.ι j) :
    Reads σ (solo A) q f M := by
  have k := draw σ (solo A) q M
  rw [h, ← k.col]
  exact k

lemma of_row [Fintype I] {f : X ⟶ A} {M : Matrix Unit I R}
    (h : f = ∑ i, p.π i ≫ (σ (M () i) : A ⟶ A)) :
    Reads σ p (solo A) f M := by
  have k := draw σ p (solo A) M
  rw [h, ← k.row]
  exact k

variable {A' X' Y' : C}
variable {S : Type*} [CommRing S] [Algebra K S]
variable {τ : S →ₐ[K] End A'} {p' : Deck A' X' I} {q' : Deck A' Y' J}

lemma square {f : X ⟶ Y} {g : X' ⟶ Y'}
    {M : Matrix J I R} {N : Matrix J I S}
    (hf : Reads σ p q f M) (hg : Reads τ p' q' g N)
    (u : A ⟶ A') {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : ∀ i, p.ι i ≫ a = u ≫ p'.ι i)
    (hb : ∀ j, b ≫ q'.π j = q.π j ≫ u)
    (he : ∀ i j, (σ (M j i) : A ⟶ A) ≫ u = u ≫ (τ (N j i) : A' ⟶ A')) :
    f ≫ b = a ≫ g := by
  refine p.ι_ext fun i => q'.π_ext fun j => ?_
  rw [assoc, assoc, hb, ← assoc (p.ι i) a g, ha]
  rw [← assoc f, ← assoc, hf.atEntry, he, assoc, assoc, hg.atEntry]

end Reads

open Module

/-- Change-of-coordinates matrices over R. -/
structure Ribbon (K : Type*) (V : Type*) (R : Type*) (I : Type*)
    [Field K] [AddCommGroup V] [Module K V]
    [CommRing R] [Algebra K R] [Fintype I] [DecidableEq I] where
  col : V → Matrix I Unit R
  row : Dual K V → Matrix Unit I R
  row_col (l v) : row l * col v = l v • (1 : Matrix Unit Unit R)
  sum : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K V),
    ∑ i, col (b i) * row (b.coord i) = 1

namespace Ribbon

variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]

def columns (r : Ribbon K V R I) : Log.Columns K V A X where
  col v := draw σ (solo A) p (r.col v)
  row l := draw σ p (solo A) (r.row l)
  col_row v l :=
    ((Reads.draw ..).comp (.draw ..)).eq ((Reads.id ..).smul _) (r.row_col l v)
  span := by
    obtain ⟨ι, i, b, e⟩ := r.sum
    exact ⟨ι, i, b, (Reads.sum _ (fun _ => (Reads.draw ..).comp (.draw ..))).eq (.id ..) e⟩

lemma reads_col (r : Ribbon K V R I) (v : V) :
    Reads σ (solo A) p ((r.columns σ p).col v) (r.col v) := .draw ..

lemma reads_row (r : Ribbon K V R I) (l) :
    Reads σ p (solo A) ((r.columns σ p).row l) (r.row l) := .draw ..

variable [IsReflexive K V]
open _root_.Matrix Matrix

def dual (r : Ribbon K V R I) : Ribbon K (Dual K V) R I where
  col l := (r.row l)ᵀ
  row u := (r.col ((evalEquiv K V).symm u))ᵀ
  row_col u l := by
    obtain ⟨v, rfl⟩ := (evalEquiv K V).surjective u
    rw [LinearEquiv.symm_apply_apply, ← transpose_mul, r.row_col, transpose_smul, transpose_one]
    rfl
  sum := by
    classical
    obtain ⟨ι, i, b, e⟩ := r.sum
    refine ⟨ι, i, b.dualBasis, ?_⟩
    have h j : b.dualBasis.coord j = evalEquiv K V (b j) :=
      LinearMap.ext fun _ => b.dualBasis_repr ..
    rw [← transpose_one, ← e, transpose_sum]
    apply Finset.sum_congr rfl
    intro j _
    have k : b.dualBasis j = b.coord j := LinearMap.ext fun _ => b.dualBasis_apply ..
    rw [k, h, LinearEquiv.symm_apply_apply, transpose_mul]

lemma dual_row (r : Ribbon K V R I) (v : V) :
    r.dual.row (Dual.eval K V v) = (r.col v)ᵀ := by
  change (r.col ((evalEquiv K V).symm (evalEquiv K V v)))ᵀ = _
  rw [LinearEquiv.symm_apply_apply]

end Ribbon

end BSD.P4.Leg.Card

/-!
## Splitting in white coordinates at a moored axis

We lift the coordinate projections and inclusions first. Coherence
follows from their matrix tags (`Tints`).
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Tray Leg.Card

variable {C : Context} (W : WX C)

/-- Moored at x at every probe. -/
structure Berth (ps : List (Cut W.T)) (x : W.I) : Prop extends W.Holster ps where
  moor (s : W.Probe) : s.sense.Moored (s.cuts W.dial ps) x

variable {W} {ps qs : List (Cut W.T)} {x : W.I}

lemma Chamber.berth {a b : ℝ} {τ} (h : W.Chamber ps x a b τ) : W.Berth ps x :=
  ⟨h.toHolster, h.moored⟩

abbrev resF (p) (k : W.Orderly qs) (t : W.station.Restr ps qs) {w} (hw : W.Valid w) :
    W.stageF p ps w ⟶ W.stageF p qs w :=
  QSlot.res _ _ _ (k.restrG t hw _)

abbrev Rear.actor (r : W.Rear) (x : Wrd W.I) :=
  r.after (fun _ => x)

lemma Rear.actor_ok (r : W.Rear) (w : Wrd W.I) (l : W.b.Light) :
    W.Valid (r.actor w) :=
  r.valid_after (C.model.valid l W.allows (.const ..))

namespace Berth

variable (h : W.Berth ps x)
variable {p : Nat.Primes}

/-- Given probe operations with matching Tints, we get
compatibility via reduction and hence a lift. -/
lemma lift_tint {w y : W.α → Wrd W.I} (hw : W.Valid w) (hy : W.Valid y)
    (g : Tip (W.shelf ps w) (W.shelf ps y) p)
    (M : ∀ i, Matrix (y i).ι (w i).ι (Brume p))
    (m : ∀ i n, (probe% W p i n).sense.Tints x (g i n) (M i)) :
    ∃ f, (h.toHolster.solid hw).TraceF (h.toHolster.solid hy) f g := by
  apply Solid.Consistent.exists
  intro i l n hn
  let s := probe% W p i n
  let a := h.toHolster.solid hw
  let b := h.toHolster.solid hy
  exact s.sense.tints_red hn (a.regSense s) (a.red_descends s hn) (b.red_descends s hn)
    (a.regSense (s.power l)) (b.regSense s) (b.regSense (s.power l))
    (h.moor s) (h.moor (s.power l)) (m i n) (m i l)

section
variable {x y : W.Tray} {a : x.Solid} {b : y.Solid} {I : Type} [Fintype I]
variable (U : ∀ i n, Deck (x.probeSlot (probe% W p i n)) (y.probeSlot (probe% W p i n)) I)

def TraceDeck (a : x.Solid) (b : y.Solid) (D : Deck (x.slotF p) (y.slotF p) I) :=
  (∀ k, a.TraceF b (D.ι k) (fun i n => (U i n).ι k)) ∧
  (∀ k, b.TraceF a (D.π k) (fun i n => (U i n).π k))

lemma existsDeck
    (inl : ∀ k, ∃ f, a.TraceF b f (fun i n => (U i n).ι k))
    (pr : ∀ k, ∃ f, b.TraceF a f (fun i n => (U i n).π k)) :
    ∃ D, TraceDeck U a b D := by
  choose ι s using inl
  choose π t using pr
  refine ⟨⟨ι, π, ?_, ?_, Finset.univ, ?_⟩, s, t⟩
  · intro k
    exact ((s k).comp (t k)).eq (.id _) (fun i n => (U i n).ι_π k)
  · intro k l h
    exact ((s k).comp (t l)).eq (.zero ..) (fun i n => (U i n).ι_π_ne h)
  · exact (Solid.TraceF.sum _ (fun k => (t k).comp (s k))).eq (.id _)
      (fun i n => total (U i n))
end

variable (p) (r : W.Rear) (w : Wrd W.I) (u : w.axes ⊆ {x})

abbrev core (r : W.Rear) : (W.shelf ps r.word).Solid :=
  h.toHolster.solid r.valid

abbrev body (r : W.Rear) (w : Wrd W.I) : (W.shelf ps (r.actor w)).Solid :=
  h.toHolster.solid (r.actor_ok w h.toHolster.light)

abbrev panes (u : w.axes ⊆ {x}) (i n) :=
  (probe% W p i n).sense.white w (r.bg i) u (h.moor _)

lemma exists_white : ∃ D, TraceDeck (h.panes p r w u) (h.core r) (h.body r w) D := by
  apply existsDeck
  · intro k
    exact h.lift_tint r.valid (r.actor_ok w h.toHolster.light) _
      (fun i => w.put (r.bg i) _ k) (fun _ _ => .ι)
  · intro k
    exact h.lift_tint (r.actor_ok w h.toHolster.light) r.valid _
      (fun i => w.take (r.bg i) _ k) (fun _ _ => .π)

/-- White coordinates for unary w with background r. -/
@[no_expose] def deck (u : w.axes ⊆ {x}) :
    Deck (W.stageF p ps r.word) (W.stageF p ps (r.actor w)) w.ι :=
  (h.exists_white p r w u).choose

lemma trace_ι (a) : (h.core r).TraceF (h.body r w) ((h.deck p r w u).ι a)
    (fun i n => (h.panes p r w u i n).ι a) :=
  (h.exists_white p r w u).choose_spec.1 a

lemma trace_π (a) : (h.body r w).TraceF (h.core r) ((h.deck p r w u).π a)
    (fun i n => (h.panes p r w u i n).π a) :=
  (h.exists_white p r w u).choose_spec.2 a

variable (k : W.Berth qs x) (t : W.station.Restr ps qs)

abbrev reCore (k : W.Berth qs x) (t : W.station.Restr ps qs) :=
  resF p k.orderly t r.valid

abbrev reBody (k : W.Berth qs x) (t : W.station.Restr ps qs) :=
  resF p k.orderly t (r.actor_ok w k.toHolster.light)

lemma res_ι (a) :
    (h.deck p r w u).ι a ≫ k.reBody p r w t =
      k.reCore p r t ≫ (k.deck p r w u).ι a :=
  ((h.trace_ι p r w u a).comp (tr_res _ (k.body r w) t)).eq
    ((tr_res (h.core r) (k.core r) t).comp (k.trace_ι p r w u a))
    (fun i n => ((probe% W p i n).sense.res_white_ι ..).symm)

lemma res_π (a) :
    k.reBody p r w t ≫ (k.deck p r w u).π a =
      (h.deck p r w u).π a ≫ k.reCore p r t :=
  ((tr_res (h.body r w) (k.body r w) t).comp (k.trace_π p r w u a)).eq
    ((h.trace_π p r w u a).comp (tr_res _ (k.core r) t))
    (fun i n => (probe% W p i n).sense.res_white_π ..)

private lemma solo_eq {A : Type*} [Category* A] [Preadditive A] {X : A}
    (d : Deck X X Unit) (i : d.ι () = 𝟙 _) (j : d.π () = 𝟙 _) :
    d = solo X := by
  cases d
  unfold solo
  congr
  · exact funext (fun _ => i)
  · exact funext (fun _ => j)

lemma deck_one :
    h.deck p .solo 1 (by simp) = solo (W.stageF p ps 1) := by
  refine solo_eq _ ?_ ?_
  · exact (h.trace_ι p .solo 1 (by simp) ()).eq
      (.id (h.toHolster.solid W.one_ok)) (fun _ _ => Sense.white_unit_ι ..)
  · exact (h.trace_π p .solo 1 (by simp) ()).eq
      (.id (h.toHolster.solid W.one_ok)) (fun _ _ => Sense.white_unit_π ..)

abbrev aerosol (i n) : Brume p →+* End ((W.shelf ps r.word).probeSlot (probe% W p i n)) :=
  (probe% W p i n).sense.brume _ (h.moor _)

abbrev spray (z : Brume p) :
    Tip (W.shelf ps r.word) (W.shelf ps r.word) p :=
  fun i n => h.aerosol p r i n z

lemma exists_brume (z : Brume p) : ∃ f, (h.core r).TraceF (h.core r) f (h.spray p r z) :=
  h.lift_tint r.valid r.valid _ (fun _ => z • 1) (fun _ _ => .brume)

private def emit (z : Brume p) : End (W.stageF p ps r.word) :=
  (h.exists_brume p r z).choose

private lemma trace_emit (z : Brume p) :
    (h.core r).TraceF (h.core r) (h.emit p r z) (h.spray p r z) :=
  (h.exists_brume p r z).choose_spec

/-- Brume action on background slot. -/
@[no_expose] def brume : Brume p →+* End (W.stageF p ps r.word) where
  toFun := h.emit p r
  map_zero' := (h.trace_emit p r 0).eq (.zero ..) (fun _ _ => map_zero _)
  map_one' := (h.trace_emit p r 1).eq (.id _) (fun i n => map_one (h.aerosol p r i n))
  map_add' a b := (h.trace_emit p r _).eq ((h.trace_emit p r a).add (h.trace_emit p r b))
    (fun _ _ => map_add ..)
  map_mul' a b := (h.trace_emit p r _).eq ((h.trace_emit p r b).comp (h.trace_emit p r a))
    (fun i n => map_mul (h.aerosol p r i n) a b)

lemma trace_brume (z : Brume p) :
    (h.core r).TraceF (h.core r) (h.brume p r z) (h.spray p r z) :=
  h.trace_emit p r z

lemma res_brume (z : Brume p) :
    k.reCore p r t ≫ k.brume p r z = h.brume p r z ≫ k.reCore p r t :=
  ((tr_res (h.core r) (k.core r) t).comp (k.trace_brume p r z)).eq
    ((h.trace_brume p r z).comp (tr_res _ (k.core r) t))
    (fun i n => (probe% W p i n).sense.res_brume ..)

end Berth
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
