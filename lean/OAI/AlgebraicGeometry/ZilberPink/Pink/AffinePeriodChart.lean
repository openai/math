module

public import OAI.AlgebraicGeometry.ZilberPink.AG.QPt
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SpecialSingleton
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DefectTransfer
public import OAI.AlgebraicGeometry.ZilberPink.AG.OpenImm
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties

/-!
# Open pieces as tile charts
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG QuotientComponent

attribute [local instance 100] LieRing.ofAssociativeRing

structure AffinePeriodChart (s : System) (i : FI) where
  Y : Type
  [varY : Var Y]
  p : QuotientComponent s Y
  M : Type
  [varM : Var M]
  nonempty : Nonempty M
  e : M → Y
  emb : OpenImm e
  j : M → (i → ℂ)
  closed : ClosedImm j
  cm (x) : p.Special {e x} → QPt (j x)

attribute [instance] AffinePeriodChart.varY AffinePeriodChart.varM

namespace AffinePeriodChart
variable {s : System} {i j k : FI}

variable (l : AffinePeriodChart s i)

abbrev base := range l.j

lemma zc : ZC l.base := l.closed.zc_range

/-- Special in affine coordinates (always nonempty). -/
def Special (A : Set (i → ℂ)) :=
  A.Nonempty ∧ ∃ W, l.p.Special W ∧ l.j '' (l.e ⁻¹' W) = A

lemma special_base : l.Special l.base := by
  have := l.nonempty
  exact ⟨range_nonempty _, _, l.p.special_full, by rw [preimage_univ,image_univ]⟩

lemma countable_special : {A | l.Special A}.Countable := by
  refine (l.p.countable_special.image (fun W => l.j '' (l.e ⁻¹' W))).mono ?_
  rintro _ ⟨-,_,h,rfl⟩
  exact ⟨_,h,rfl⟩

abbrev amp := amplitude l.Special

variable {l} {A : Set (i → ℂ)}

lemma Special.sub (h : l.Special A) : A ⊆ l.base := by
  obtain ⟨-,W,-,rfl⟩ := h
  exact image_subset_range ..

lemma Special.zc (h : l.Special A) : ZC A := by
  obtain ⟨-,W,w,rfl⟩ := h
  exact (w.zc.preimage l.emb.morph).image l.closed

lemma Special.zi (h : l.Special A) : ZI A := by
  obtain ⟨n,W,w,rfl⟩ := h
  exact (l.emb.zi_preimage w.zi n.of_image).image l.closed.morph

lemma singleton (l : AffinePeriodChart s i) (x) : l.Special {l.j x} ↔ l.p.Special {l.e x} := by
  constructor
  · rintro ⟨-,W,w,h⟩
    rw [← image_singleton, (image_injective.mpr l.closed.imm.injective).eq_iff] at h
    have n : (W ∩ range l.e).Nonempty := ⟨_,show l.e x ∈ W from h.ge rfl, x,rfl⟩
    have a := w.zi.zcl_inter l.emb.zo_range n
    rw [← image_preimage_eq_inter_range,h,image_singleton,zcl_singleton,w.zc.zcl_eq] at a
    rwa [a]
  · intro h
    exact ⟨singleton_nonempty _, _, h,
      by rw [← image_singleton, l.emb.imm.injective.preimage_image,image_singleton]⟩

lemma Special.dense (h : l.Special A) : zcl {x ∈ A | l.Special {x}} = A := by
  refine subset_antisymm (zcl_minimal (fun _ t => t.1) h.zc) ?_
  obtain ⟨-,W,w,rfl⟩ := h
  apply (image_mono (preimage_mono w.cm_dense.ge)).trans
  rw [l.emb.preimage_zcl,l.closed.image_zcl]
  apply zcl_mono
  rintro _ ⟨x,⟨xw,c⟩,rfl⟩
  exact ⟨⟨x,xw,rfl⟩,(l.singleton _).mpr c⟩

lemma Special.defined (h : l.Special A) : Defined A := by
  rw [← h.dense]
  apply Defined.zcl
  apply defined_of_qpt
  rintro y ⟨ya,c⟩
  obtain ⟨x,rfl⟩ := h.sub ya
  exact l.cm _ ((l.singleton _).mp c)

variable (l)

lemma closure {U} (h : ZI U) :
    specialClosure l.Special (l.j '' U) = l.j '' (l.e ⁻¹' l.p.hull (l.e '' U)) ∧
    l.Special (specialClosure l.Special (l.j '' U)) ∧
    l.amp (l.j '' U) = l.p.amp (l.e '' U) := by
  let W := l.p.hull (l.e '' U)
  have w : l.p.Special W := l.p.special_hull (h.image l.emb.morph)
  let B := l.j '' (l.e ⁻¹' W)
  have k : U ⊆ l.e ⁻¹' W := image_subset_iff.mp (subset_specialClosure _)
  have n := h.nonempty.mono k
  have b : l.Special B := ⟨n.image _,W,w,rfl⟩
  have a : specialClosure l.Special (l.j '' U) = B := by
    refine subset_antisymm (specialClosure_min_zcl _ b (zcl_minimal (image_mono k) b.zc))
      (subset_iInter fun _ => subset_iInter ?_)
    rintro ⟨-,V,v,rfl⟩
    refine subset_iInter fun t => image_mono <| preimage_mono <| v.min <| image_subset_iff.mpr ?_
    exact (image_subset_image_iff l.closed.imm.injective).mp (subset_zcl.trans t)
  refine ⟨a,a.symm ▸ b,?_⟩
  rw [amp,amplitude,a]
  unfold B
  rw [l.closed.imm.dimZ_image,l.emb.dimZ_preimage w.zi n]
  rfl

lemma least (h : ZI A) (k : A ⊆ l.base) :
    IsLeast {W | l.Special W ∧ zcl A ⊆ W} (specialClosure l.Special A) := by
  refine ⟨⟨?_,zcl_subset_specialClosure _⟩, fun _ b => specialClosure_min_zcl _ b.1 b.2⟩
  rw [← image_preimage_eq_of_subset k] at h ⊢
  exact (l.closure (l.closed.imm.zi_image_iff.mp h)).2.1

variable {l}

/-- Map between affine charts respecting a chunk arrow. -/
def Pipe (l : AffinePeriodChart s i) (r : AffinePeriodChart s j) (f : (i → ℂ) → j → ℂ) :=
  ∃ (g : l.Y → r.Y) (_ : Arrow l.p r.p g), ∃ u : l.M → r.M,
    f ∘ l.j = r.j ∘ u ∧ g ∘ l.e = r.e ∘ u

lemma Pipe.ident (l : AffinePeriodChart s i) : Pipe l l id :=
  ⟨id, ⟨PointedDomain.Hom.id _, Morph.id, fun _ => rfl⟩, id, rfl, rfl⟩

variable {r : AffinePeriodChart s j} {f : (i → ℂ) → j → ℂ}

lemma Pipe.comp {t : AffinePeriodChart s k} {d} (h : Pipe r t d) (b : Pipe l r f) :
    Pipe l t (d ∘ f) := by
  obtain ⟨g,c,u,p,q⟩ := b
  obtain ⟨g',c',u',p',q'⟩ := h
  refine ⟨g' ∘ g, ⟨c'.hom.comp c.hom,c'.morph.comp c.morph,fun x =>
    (c'.sq _).trans (congrArg g' (c.sq x))⟩, u' ∘ u, ?_, ?_⟩
  · rw [Function.comp_assoc,p,← Function.comp_assoc,p',Function.comp_assoc]
  · rw [Function.comp_assoc,q,← Function.comp_assoc,q',Function.comp_assoc]

lemma Pipe.gain (h : Pipe l r f) {A B} (a : ZI A) (b : ZI B) (w : A ⊆ B) (m : B ⊆ l.base) :
    (r.amp (f '' B) : ℤ) - r.amp (f '' A) ≤ (l.amp B : ℤ) - l.amp A := by
  obtain ⟨g,c,u,p,q⟩ := h
  have k : Morph u := r.emb.imm.morph_of_comp (show Morph (r.e ∘ u) from q ▸ c.morph.comp l.emb.morph)
  rw [← image_preimage_eq_of_subset (w.trans m)] at a ⊢
  rw [← image_preimage_eq_of_subset m] at b ⊢
  rw [l.closed.imm.zi_image_iff] at a b
  have d (V) (v : ZI V) :
      r.amp (f '' (l.j '' V)) = r.p.amp (g '' (l.e '' V)) := by
    rw [← image_comp, ← image_comp, p,q,image_comp,image_comp]
    exact (r.closure (v.image k)).2.2
  rw [d _ a, d _ b, (l.closure a).2.2, (l.closure b).2.2]
  exact c.gain (a.image l.emb.morph) (b.image l.emb.morph) (image_mono (preimage_mono w))
