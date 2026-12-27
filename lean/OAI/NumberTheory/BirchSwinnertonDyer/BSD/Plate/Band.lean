module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Beam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.DisplayTrunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Seeds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pure

/-!
# Bands and prisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace Sheaf

open Function Topology

variable {X : Type} [TopologicalSpace X] {A B : Sheaf X} {x : X} {r : ℤ}

/-- A target for residues with two filtrations and symmetry. -/
structure Band (A : Sheaf X) where
  F : ℤ → A.Sub
  G : ℤ → A.Sub
  bar : A.Hom A
  invol (x : X) : Involutive (bar x)
  fg (p : ℤ) : bar.Maps (F p) (G p)
  gf (p : ℤ) : bar.Maps (G p) (F p)

namespace Band

variable (T : Band A)

abbrev shade (r : ℤ) : A.Hom A := tw r T.bar

theorem shade_apply (r x a) : T.shade r x a = tw r (T.bar x a) := by
  rw [shade, Map.tw_apply, DG.Hom.tw_apply]

theorem shade_invol (r x) : Involutive (T.shade r x) := by
  intro a
  rw [T.shade_apply, T.shade_apply, map_tw, tw_tw, T.invol]

theorem shade_fg (r p) : (T.shade r).Maps (T.F p) (T.G p) := by
  intro x a h
  rw [T.shade_apply]
  exact DG.Sub.tw_mem _ (T.fg p x a h) _

theorem shade_gf (r p) : (T.shade r).Maps (T.G p) (T.F p) := by
  intro x a h
  rw [T.shade_apply]
  exact DG.Sub.tw_mem _ (T.gf p x a h) _

theorem shade_semilinear {R : Type} [CommRing R] [∀ x, Module R (A.stalk x)]
    {σ : R →+* R} (h : T.bar.Semilinear σ) (r) : (T.shade r).Semilinear σ := by
  unfold shade tw; split; exact h; exact h.neg

theorem shade_H (r x a) :
    (T.shade r x).H a = tw r ((T.bar x).H a) := by
  rw [shade,Map.tw_apply,DG.Hom.H_tw,DG.Hom.tw_apply]

end Band

namespace Beam

variable (b : Beam A B)

/-- The beam layer as a band. -/
abbrev band (r) : Band (b.gr r) :=
  ⟨b.grF r,b.grG r,b.mirror r,b.mirror_invol r,b.mirror_fg r,b.mirror_gf r⟩

variable {I : Type} {Y : I → Type} [∀ i, TopologicalSpace (Y i)]
  {f : ∀ i, CMap (Y i) X}
  {C C₀ : ∀ i, Sheaf (Y i)}

variable (T : ∀ i, Band (C i))

structure Spectrum (u : ∀ i, (b.grA r).Map (f i) (C i) (-r)) : Prop where
  closed (i : I) : IsClosedEmbedding (f i)
  spot (i : I) : (C i).Spotlight 0
  display : DisplayQI u
  maps (i : I) (p : ℤ) : (u i).Maps ((b.grA r).tail p) ((T i).F (p + -r))
  steps (p : ℤ) : DisplayQI (fun i => (u i).subMap _ _ (maps i p))

def Agrees (x : X) {Z : Type} [TopologicalSpace Z] {D : Sheaf Z} (S : Band D)
    (y : Z) (w : ((b.grA r).stalk x).Hom (D.stalk y) (-r)) : Prop :=
  ∀ a a', (b.mirror r x).H ((b.ray r x).H a) = (b.ray r x).H a' →
    (S.shade r y).H (w.H a) = w.H a'

structure Prism (u : ∀ i, (b.grA r).Map (f i) (C i) (-r)) : Prop extends b.Spectrum T u where
  agrees (i : I) (y : Y i) : b.Agrees (f i y) (T i) y (u i y)

/-- Form a spectrum via a strict weight residue display and a
termwise filtered comparison to the target. -/
theorem spectrum
    (closed : ∀ i, IsClosedEmbedding (f i))
    (spot : ∀ i, (C i).Spotlight 0)
    (v : ∀ i, (b.grA r).Map (f i) (C₀ i) (-r)) (d : Display v)
    (p : ∀ i, (C₀ i).Hom (C i))
    (q : ∀ i y, (p i y).QI)
    (m : ∀ i n, (p i).Maps ((C₀ i).tail n) ((T i).F n))
    (s : ∀ i n y, ((p i).subMap _ _ (m i n) y).QI) :
    b.Spectrum T (f := f) (fun i => (p i).composeLeft (v i)) where
  closed := closed
  spot := spot
  display := d.qi.post p q (fun _ _ _ => rfl)
  maps i _ y _ h := m i _ y _ ((v i y).mem_tail rfl.le h)
  steps _ := (d.tail rfl).qi.post _ (fun i => s i _) (fun _ _ _ => Subtype.ext rfl)

end Beam

end Sheaf

end BSD.Plate

/-!
# Lighting the beam by local seeds
-/

namespace BSD.Plate

namespace Sheaf.Beam

open MHS

variable {X : Type} [TopologicalSpace X] {A B : Sheaf X}
  [∀ x, Module ℂ (A.stalk x)] [A.Linear ℂ]
  [∀ x, Module ℂ (B.stalk x)] [B.Linear ℂ]
  {x : X}
  (b : Beam A B) [b.Chromatic] (reg : b.Regular)
  {J : Type} {h : J → ℤ} (z : (A.stalk x).Seeds h)

structure Lit : Prop where
  frames : Frames ℂ (z.map (b.emit x)).rep
  sign (j : J) :
    (b.bar x).H ((z.map (b.emit x)).rep j) =
      tw (h j) ((z.map (b.emit x)).rep j)

abbrev flame (r : ℤ) (j : {j // h j = r}) : ((b.grA r).stalk x).H :=
  z.layerRep (b.scale r x) (b.scale (r-1) x) j (reg.tau_le r x (z.mem j j.2.le))

def Tuned : Prop := ∀ r, Spans ℂ (b.flame reg z r)

section

variable {b reg z} (lit : b.Lit z) (t : b.Tuned reg z)
include t

omit [B.Linear ℂ] in
theorem Tuned.presents : z.Presents ℂ (fun r => b.scale r x) where
  tau_le i := reg.tau_le i x
  mono _ _ le := reg.mono le x
  bot := ⟨-1,by rw [reg.neg (by decide)]; rfl⟩
  layers := t

omit [B.Linear ℂ] in
theorem Tuned.canon (r) : (b.scale r x).Canon r := t.presents.canon r

include lit

theorem Lit.qi : (b.emit x).QI :=
  z.qi_of_spans (b.emit_linear x) t.presents.spans lit.frames

end

variable {b reg z}

omit [∀ x, Module ℂ (A.stalk x)] [A.Linear ℂ] [b.Chromatic] in
theorem Lit.flame_sign (lit : b.Lit z) (c : b.Clear) (r j) :
    (b.mirror r x).H ((b.ray r x).H (b.flame reg z r j)) =
      tw r ((b.ray r x).H (b.flame reg z r j)) := by
  obtain ⟨j,rfl⟩ := j
  erw [ray, mirror, Map.layer_apply, Map.layer_apply, flame, DG.Seeds.layer_map]
  apply (z.map (b.emit x)).layerRep_sign j (lit.sign j) (c.w_canon x _)

theorem Lit.agrees (lit : b.Lit z) (c : b.Clear) (t : b.Tuned reg z)
    {Z : Type} [TopologicalSpace Z] {D : Sheaf Z}
    [∀ y, Module ℂ (D.stalk y)] [D.Linear ℂ]
    {y : Z} {S : Band D} (semi : S.bar.Semilinear (starRingEnd ℂ))
    {r : ℤ} {w : ((b.grA r).stalk x).Hom (D.stalk y) (-r)}
    (lin : w.Linear ℂ)
    (real : ∀ j, (S.bar y).H (w.H (b.flame reg z r j)) = w.H (b.flame reg z r j)) :
    b.Agrees x S y w :=
  DG.conjugate_through (t r) (c.qi_ray r x).injective
    (b.ray_linear r x).H lin.H
    (b.mirror_semilinear r x).H (S.shade_semilinear semi r y).H
    r (lit.flame_sign c r)
    (fun j => by rw [Band.shade_H,real])

variable {I : Type} {Y : I → Type} [∀ i, TopologicalSpace (Y i)]
  {f : ∀ i, CMap (Y i) X}
  {C : ∀ i, Sheaf (Y i)}
variable [Finite I] [∀ i y, Module ℂ ((C i).stalk y)] [∀ i, (C i).Linear ℂ]

omit [B.Linear ℂ] in
theorem flame_spans {r : ℤ}
    (inj : ∀ i, Function.Injective (f i))
    (u : ∀ i, (b.grA r).Map (f i) (C i) (-r))
    (d : DisplayQI u) (lin : ∀ i, (u i).Linear ℂ)
    (hit : ∀ w : InReach f x, ∀ a, ∃ j c,
      (c : ℂ) • (see u w).H (b.flame reg z r j) = a ∧
      ∀ w' : InReach f x, w'.i ≠ w.i → (see u w').H (b.flame reg z r j) = 0) :
    Spans ℂ (b.flame reg z r) := by
  have : Finite (InReach f x) := InReach.finite inj
  refine (d x).spans_single (fun w => (see_semilinear lin w).H) (fun w a => ?_)
  obtain ⟨j,c,e,off⟩ := hit w a
  exact ⟨j,c,e,fun w' h => off w' (InReach.ne inj h)⟩

end Sheaf.Beam

end BSD.Plate

/-!
# Transport of purity through a comparison zigzag

In our proof of the mixed Hodge complex criterion for the logarithmic
complex, we need to compare two involutions on different sides of
a zigzag (weight-residue decomposition). The arrows of that zigzag
compute isomorphisms on filtered cohomology for the Hodge filtration F;
we use the involutions at the ends to identify the conjugate filtration
and its adaptedness.

This file packages the linear-algebra part of that argument.
The geometric application uses a check on stalk cohomology to verify
intertwining of the involutions on hypercohomology.
-/

namespace BSD.Plate


namespace DG
open Function

variable {I : Type} {A B : DG} {C D : I → DG} {k : ℤ}

namespace Sub

/-- Transport of a single filtration step along a family of maps. -/
structure Through (a : A.Sub) (c : ∀ i, (C i).Sub)
    (u : ∀ i, A.H.Hom (C i).H k) : Prop where
  display : Display u
  mem (x) : x ∈ a.hIm ↔ ∀ i, u i x ∈ (c i).hIm
  adapted : a.Adapted ↔ ∀ i, (c i).Adapted

namespace Through

variable {a : A.Sub} {b : B.Sub} {c : ∀ i, (C i).Sub} {d : ∀ i, (D i).Sub}
  {u : ∀ i, A.H.Hom (C i).H k}

theorem pre (h : a.Through c u) {f : B.H.Hom A.H} (e : b.Along a f) :
    b.Through c (fun i => (u i).composeRight f) where
  display := (h.display.pre_iff f (fun _ _ => rfl)).mpr e.bijective
  mem x := (e.mem x).symm.trans (h.mem _)
  adapted := e.adapted.trans h.adapted

theorem change (h : a.Through c u) (f : A.H → B.H)
    (g : ∀ i, (C i).H → (D i).H)
    (p : a.Along b f) (q : ∀ i, (c i).Along (d i) (g i))
    {v : ∀ i, B.H.Hom (D i).H k}
    (e : ∀ i x, g i (u i x) = v i (f x)) :
    b.Through d v where
  display := h.display.change f g p.bijective (fun i => (q i).bijective) e
  mem y := by
    obtain ⟨x, rfl⟩ := p.bijective.2 y
    rw [p.mem, h.mem]
    exact forall_congr' fun i => by rw [← e, (q i).mem]
  adapted :=
    (p.adapted.symm.trans h.adapted).trans (forall_congr' fun i => (q i).adapted)

theorem of_square (d : Display u)
    {v : ∀ i, a.dg.H.Hom (c i).dg.H k} (d' : Display v)
    (e : ∀ i x, u i (a.ι.H x) = (c i).ι.H (v i x)) :
    a.Through c u where
  display := d
  mem x := by
    constructor
    · rintro ⟨y, rfl⟩ i; exact ⟨v i y, (e i y).symm⟩
    · intro hx
      choose y hy using fun i => mem_hIm_range.mp (hx i)
      obtain ⟨b, hb⟩ := d'.lift y
      exact ⟨b, d.ext fun i => by rw [e, hb, hy]⟩
  adapted := by
    constructor
    · intro ha i
      rw [Adapted, injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨x, hx, off⟩ := d'.lift_single i y
      have h : x = 0 := by
        apply ha
        rw [map_zero]
        refine d.eq_zero fun j => ?_
        rw [e]
        by_cases ji : j = i
        · subst j; rw [hx, hy]
        · rw [off j ji, map_zero]
      rw [← hx, h, map_zero]
    · exact fun hh _ _ h => d'.ext fun i => hh i (by rw [← e, ← e, h])

theorem restrict {f : ∀ i, A.Hom (C i) k} (d : Display (fun i => (f i).H))
    (m : ∀ i x, x ∈ a → f i x ∈ c i)
    (d' : Display (fun i => ((f i).restrict a (c i) (m i)).H)) :
    a.Through c (fun i => (f i).H) :=
  of_square d d' (fun i => (f i).H_restrict _ _ _)

end Through

end Sub


variable {r : ℤ} {Fa : ℤ → A.Sub} {Fb Gb : ℤ → B.Sub}
  {Fc Gc : ∀ i, ℤ → (C i).Sub}

/-- Purity at B may be checked via a comparison

`B ← A → (Cᵢ)ᵢ`,

provided:

* The terms on the right are pure of weight zero;
* F compares along both arrows (with shift);
* endomorphisms exchanging F and G on both ends match along this
  comparison (in applications, take a signed conjugation).

No linearity or chain data required on this cohomology-level statement.
-/
theorem Pure.of_prism (pur : ∀ i, (C i).Pure 0 (Fc i) (Gc i))
    (l : A.H.Hom B.H)
    (u : ∀ i, A.H.Hom (C i).H (-r))
    (cb : B.H → B.H)
    (cc : ∀ i, (C i).H → (C i).H)
    (hl : ∀ p, (Fa p).Along (Fb p) l)
    (hu : ∀ p, (Fa p).Through (fun i => Fc i (p + -r)) u)
    (hb : ∀ p, (Fb p).Along (Gb p) cb)
    (hc : ∀ i p, (Fc i p).Along (Gc i p) (cc i))
    (eq : ∀ i x y, cb (l x) = l y → cc i (u i x) = u i y) :
    B.Pure r Fb Gb := by
  let v := fun i => (u i).composeRight (l.inverse₀ (hl 0).bijective)
  have f p : (Fb p).Through (fun i => Fc i (p + -r)) v :=
    (hu p).pre (hl p).inverse
  have g p : (Gb p).Through (fun i => Gc i (p + -r)) v := by
    refine (f p).change cb cc (hb p) (fun i => hc i _) ?_
    intro i x
    simp only [v, Hom.composeRight_apply]
    exact eq i _ _ (by simp)
  exact of_family (k := fun _ => -r) v (f 0).display pur
    (fun _ => -r) (fun _ => -r) (fun _ => by omega)
    (fun p => (f p).mem) (fun p => (g p).mem)
    (fun p => (f p).adapted.mpr (fun i => (pur i).adapted_f _))
    (fun p => (g p).adapted.mpr (fun i => (pur i).adapted_g _))

end DG

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
