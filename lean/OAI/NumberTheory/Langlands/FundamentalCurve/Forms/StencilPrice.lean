module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Stencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Probe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ViewStencil

/-!
# Fingerprint of a stencil

To preserve through movement and return:

* bound on oscillation;
* price condition (a condition on the sum of squared prices of
  the entries of all symbols, as a sequence).

We deliberately formulate the latter as a condition on sequences;
this avoids needing any convergence results on intermediate rings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global

variable {k : Type} [Field k] {R S T U : CommAlgCat.{0} k}

/-- Restrict toward the physical ring. -/
abbrev side (a : R ⟶ T) {x : R} (h : IsUnit (a x)) : away R x ⟶ T :=
  (principal_toAway R x).lift a h

lemma side_comm (a : R ⟶ T) {x : R} (h : IsUnit (a x)) :
    toAway R x ≫ side a h = a := (principal_toAway R x).comp_lift a h

namespace Stencil

variable {a : R ⟶ T} {b : S ⟶ U} {f : R ⟶ S} {g : T ⟶ U}

/-- Coefficient within ε of some constant. -/
def Flat {M : Type} [CommRing M] (c : Complexes M) (ε : ℝ) : Prop :=
  ∃ z : ℂ, ‖c - algebraMap ℂ _ z‖ ≤ ε

lemma Flat.glide {c : Complexes R} {ε} (h : Flat c ε) (f : R ⟶ S) :
    Flat (glaze f c) ε := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [← AlgHomClass.commutes (glaze f),← map_sub]; exact (norm_glaze ..).trans hz⟩

lemma Flat.reflect {c : Complexes R} {ε} (h : Flat (glaze f c) ε)
    (hf : Function.Injective f) : Flat c ε := by
  obtain ⟨z,hz⟩ := h
  rw [← AlgHomClass.commutes (glaze f),← map_sub] at hz
  exact ⟨z,(Oculus.norm_eq ⟨R,f,hf⟩ _).symm.trans_le hz⟩

variable [Points k] {d : Deco R} {d' : Deco S} {ι : Type} {n m : ℕ}
variable {p : Stencil d ι n m}

/-- Fullness of all pieces. -/
def Covers (p : Stencil d ι n m) (a : R ⟶ T) := ∀ t, IsUnit (a (p.x t))

lemma Covers.push (h : p.Covers a) (hf : d.Hom d' f)
    (sq : a ≫ g = f ≫ b) : (p.map hf).Covers b := by
  intro t
  change IsUnit ((f ≫ b) (p.x t))
  rw [← sq]
  exact (h t).map g.hom

abbrev Slot (ι : Type) (n m : ℕ) := Fin m × ι × Option (Fin n)

/-- Points of each slot, toward physical ring. -/
def Covers.seq (h : p.Covers a) (e : Slot ι n m) (l : ℕ) : Phi T :=
  Phi.map (side a (h e.1)) ((p.page e.1).sym e.2.1 e.2.2 l)

lemma Covers.push_seq (h : p.Covers a) (hf : d.Hom d' f)
    (sq : a ≫ g = f ≫ b) (e l) :
    (h.push hf sq).seq e l = Phi.map g (h.seq e l) := by
  have h' : IsUnit (b (f (p.x e.1))) := h.push hf sq e.1
  have eq : awayMap f (p.x e.1) ≫ side b h' = side a (h e.1) ≫ g := by
    rw [← cancel_epi (toAway _ _), toAway_awayMap_assoc,side_comm,
      ← Category.assoc,side_comm,sq]
  simp only [Covers.seq, Stencil.map,Ink.map,Symbol.map_apply,← Phi.map_comp]
  rw [← eq,Phi.map_comp]
  rfl

variable [Fintype ι]

def Covers.charge (h : p.Covers a) (q : RatPSD (Phi T)) (l : ℕ) : ℝ :=
  ∑ e, q (h.seq e l)

structure Profile (p : Stencil d ι n m) (B : Probe R) (ε : ℝ) (P : (ℕ → ℝ) → Prop) :
    Prop where
  covers : p.Covers B.inc
  paid : P (covers.charge B.q)
  flat (t i j) : Flat ((p.page t).ink i j) ε

variable {B : Probe R} {C : Probe S}
variable {ε : ℝ} {P : (ℕ → ℝ) → Prop}

lemma Profile.default (h : p.Covers B.inc) : p.Profile B 1 (fun _ => True) where
  covers := h
  paid := trivial
  flat _ _ _ := ⟨0,by rw [map_zero,sub_zero]; exact Ink.bound ..⟩

structure Roll (B : Probe R) (C : Probe S) (f : R ⟶ S) : Prop where
  extn : B.Extends C f
  iso (x) : C.q (Phi.map extn.map x) = B.q x

lemma Roll.charge (h : Roll B C f) (hf : d.Hom d' f) (hp : p.Covers B.inc) :
    (hp.push hf h.extn.comm).charge C.q = hp.charge B.q := by
  funext l
  simp only [Covers.charge,hp.push_seq hf h.extn.comm,h.iso]

lemma Profile.push (hp : p.Profile B ε P) (hf : d.Hom d' f) (h : Roll B C f) :
    (p.map hf).Profile C ε P where
  covers := hp.covers.push hf h.extn.comm
  paid := by rw [h.charge]; exact hp.paid
  flat t i j := (hp.flat t i j).glide _

lemma Profile.reflect (hf : d.Hom d' f) (hp : (p.map hf).Profile C ε P)
    (h : Roll B C f) (full : ∀ x, C.Full (f x) → B.Full x) (inj : Function.Injective f) :
    p.Profile B ε P where
  covers := fun t => (B.unit_inc _).mpr (full _ ((C.unit_inc _).mp (hp.covers t)))
  paid := by
    erw [← h.charge hf]
    exact hp.paid
  flat t i j := Flat.reflect (f := awayMap f (p.x t)) (hp.flat t i j)
    ((Oculus.localView ⟨_,f,inj⟩ (p.x t) rfl).inj)

variable [Points.HeightAPI k]
  [B.meter.Regular] [B.meter.Carries B.meter.height]
  [C.meter.Regular] [C.meter.Carries C.meter.height]

lemma roll_of_through (hB : B.Rational) (hC : C.Rational)
    {t : B.L → C.L} (ht : B.meter.Through C.meter 1 t)
    (hf : ∀ x, C.act (f x) = t (B.act x)) :
    Roll B C f where
  extn := Probe.extends_of_through hB ht hf
  iso _ := (Probe.Extends.q _ hB hC ht hf _).trans (one_mul _)

end Stencil
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
