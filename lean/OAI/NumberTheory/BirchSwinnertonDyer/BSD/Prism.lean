module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dawn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-!
# Masks in white coordinates

Suppose on the bare slice a word slot is expressed as copies of the
pond, compatibly with restriction, once all word axes are moored.
Then lift the phase masks on the pond along this presentation, giving
masks on the word. Here the extension outside the slice is arbitrary
and will not be used.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Preadditive

namespace BSD.MCut

open SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
variable {Ω ι : Type*} [MeasurableSpace Ω] {X Y : C}

def diagonal (p : Parts (fun _ : ι => X) Y) (m : MCut Ω X) : MCut Ω Y where
  cut s := p.diag p fun _ => m.cut s
  empty := p.ι_ext fun _ => by simp
  univ := p.ι_ext fun _ => by simp
  inter h k := p.ι_ext fun _ => by rw [m.inter h k]; simp
  compl h := p.ι_ext fun _ => by rw [m.compl h]; simp

@[reassoc] lemma cut_diagonal_π (p : Parts (fun _ : ι => X) Y) (m : MCut Ω X) (s i) :
    (m.diagonal p).cut s ≫ p.π i = p.π i ≫ m.cut s :=
  p.diag_π ..

lemma nonempty [Nonempty Ω] (X : C) : Nonempty (MCut Ω X) := by
  classical
  let ω : Ω := Classical.ofNonempty
  exact ⟨{
    cut := fun s => if ω ∈ s then 𝟙 X else 0
    empty := by simp
    univ := by simp
    compl := fun {s} _ => by by_cases h : ω ∈ s <;> simp [h]
    inter := fun {s t} _ _ => by by_cases h : ω ∈ s <;> simp [h]
  }⟩

private lemma extend {α β : Type*} (γ : β → Sort*) (hγ : ∀ b, Nonempty (γ b))
    {f : α → β} (hf : Function.Injective f) (g : ∀ a, γ (f a)) :
    ∃ h : ∀ b, γ b, ∀ a, h (f a) = g a := by
  classical
  refine ⟨fun b => if h : ∃ a, f a = b then h.choose_spec ▸ g h.choose
                      else (hγ b).some, fun a => ?_⟩
  have e : ∃ x, f x = f a := ⟨a,rfl⟩
  dsimp only
  rw [dite_eq_left e]
  exact (show ∀ x (h : f x = f a), (h ▸ g x : γ (f a)) = g a from fun x h => by obtain rfl := hf h; rfl)
    _ e.choose_spec

end BSD.MCut

namespace BSD.P4
open SharedCat LegTwist P2 P3
open scoped SharedCat.Cut

variable {p : Nat.Primes} {I J K ι : Type}

lemma STw.exists_plain {t : STw p I} (h : t.leg = 0) :
    ∃ u : SBase p I, plain u = t :=
  ⟨_, LegTwist.ext (twist_plain _) ((leg_plain _).trans h.symm)⟩

lemma STw.Bare.exists_shallow {ps : List (Cut (STw p I))} (h : Bare ps) :
    ∃ qs, shallow qs = ps := by
  induction ps with
  | nil => exact ⟨[], rfl⟩
  | cons q ps ih =>
    obtain ⟨a,b⟩ := bare_cons.mp h
    obtain ⟨qs,rfl⟩ := ih b
    let r : Cut (SBase p I) := ⟨q.val.twist, q.2.1⟩
    have : STw.plainCut r = q := Subtype.ext (LegTwist.ext rfl a.symm)
    exact ⟨r :: qs, congrArg (· :: shallow qs) this⟩

lemma shallow_injective :
    Function.Injective (shallow (p := p) (I := I)) :=
  List.map_injective_iff.mpr fun _ _ e =>
    le_antisymm (STw.plainCut_le.mp e.le) (STw.plainCut_le.mp e.ge)

namespace Sense

variable {R : Realization} [R.World] [Finite I] [LinearOrder I]
variable (S : Sense R p I) {w : Wrd I}
variable {ps qs : List (Cut (SBase p I))}
variable {a : J ↪ I}

abbrev Fastened (w : Wrd I) (ps) :=
  ∀ i ∈ w.axes, S.Moored (shallow ps) i

variable {S}

lemma Fastened.res (h : S.Fastened w ps) (r : S.Restr (shallow ps) (shallow qs)) :
    S.Fastened w qs :=
  fun _ hi => (h _ hi).res r

lemma Lit.dawn (h : S.Lit w (shallow ps) a) : S.Dawn ps a :=
  fun _ => (h.active _).pondNil

lemma Lit.fastened (h : S.Lit w (shallow ps) a) : S.Fastened w ps := h.moored

variable (S)

/-- White frame on the bare slice. -/
structure Fresco (w : Wrd I) (ι : Type) where
  parts {ps : _} (h : S.Fastened w ps) (t) :
    Parts (fun _ : ι => (S.pond ps).obj t) ((S.slot w (shallow ps)).obj (plain t))
  map_π {ps : _} (h : S.Fastened w ps) {t u : SBase p I} (f : plain t ⟶ (plain u : STw p I)) (i) :
    (S.slot w (shallow ps)).map f ≫ (parts h u).π i =
      (parts h t).π i ≫ (S.pond ps).map (homOfLE (show t ≤ u from (leOfHom f).1))
  res_π {ps qs : _} (h : S.Fastened w ps) (r : S.Restr (shallow ps) (shallow qs)) (t i) :
    (S.res w r).app (plain t) ≫ (parts (h.res r) t).π i =
      (parts h t).π i ≫ (QSlot.res _ _ _ r.pond).app t

attribute [reassoc] Fresco.map_π Fresco.res_π

variable {S}

namespace Fresco

variable (P : S.Fresco w ι)

private lemma exists_paint (P : S.Fresco w ι) (a : J ↪ I) :
    ∃ M : ∀ ps t, MCut (J → Phase p) ((S.slot w ps).obj t),
      ∀ {ps} (h : S.Lit w (shallow ps) a) t,
        M (shallow ps) (plain t) = (h.dawn.mask t).diagonal (P.parts h.fastened t) := by
  let f : {ps // S.Lit w (shallow ps) a} × SBase p I → _ :=
    fun z => (shallow z.1.val, (plain z.2 : STw p I))
  have hf : Function.Injective f := fun _ _ e => Prod.ext
    (Subtype.ext (shallow_injective (congrArg Prod.fst e)))
    (congrArg (fun z => z.2.twist) e)
  obtain ⟨m,e⟩ := MCut.extend
    (fun z => MCut (J → Phase p) ((S.slot w z.1).obj z.2)) (fun _ => MCut.nonempty _) hf
    (fun z => (z.1.property.dawn.mask z.2).diagonal (P.parts z.1.property.fastened z.2))
  exact ⟨fun ps t => m (ps,t), fun h t => e (⟨_,h⟩,t)⟩

private def paint (P : S.Fresco w ι) (ps) (a : J ↪ I) (t) :=
  (P.exists_paint a).choose ps t

@[reassoc] private lemma paint_π (h : S.Lit w (shallow ps) a) (t s i) :
    (P.paint (shallow ps) a (plain t)).cut s ≫ (P.parts h.fastened t).π i =
      (P.parts h.fastened t).π i ≫ (h.dawn.mask t).cut s := by
  rw [paint, (P.exists_paint a).choose_spec h, MCut.cut_diagonal_π]

open Limits

private lemma paint_redundant (h : S.Lit w (shallow ps) a) {x y} (ne : x ≠ y)
    {E : Cut Seam} (hc : E.val.Compact) {c d : NNReal}
    (hx : S.Killed (shallow ps) (STw.width p (a x) c))
    (hy : S.Killed (shallow ps) (STw.width p (a y) d))
    {s} (ms : MeasurableSet s) (heavy : ∀ z ∈ s, E.val.Heavy c d (z x,z y)) (t) :
    QSlot.inc (S.slot w (shallow ps)) (edgeCut (a x) (a y) E) (plain t) ≫
      (P.paint (shallow ps) a (plain t)).cut s = 0 := by
  let k : Cut (SBase p I) := seamCut (a x) (a y) E
  suffices ∀ u (e : plain (t-k.val) = u) (f : u ⟶ (plain t : STw p I)),
      (S.slot w (shallow ps)).map f ≫ (P.paint (shallow ps) a (plain t)).cut s = 0 from
    this _ (map_sub ..) _
  rintro _ rfl f
  refine (P.parts h.fastened t).π_ext fun i => ?_
  rw [Category.assoc, P.paint_π h, map_π_assoc, zero_comp]
  have step :
      (S.pond ps).map (homOfLE (sub_le_self t k.2)) ≫ (h.dawn.mask t).cut s = 0 :=
    h.dawn.redundant ne hc (Killed.pond hx) (Killed.pond hy) ms heavy t
  rw [step, comp_zero]

def masking (P : S.Fresco w ι) : S.Masking w where
  mask := P.paint
  raise h _ _ ht hu f := by
    obtain ⟨_,rfl⟩ := h.bare.exists_shallow
    obtain ⟨_,rfl⟩ := STw.exists_plain ht
    obtain ⟨u,rfl⟩ := STw.exists_plain hu
    intro s m
    refine (P.parts h.fastened u).π_ext fun i => ?_
    rw [Category.assoc,Category.assoc,map_π,P.paint_π_assoc h,P.paint_π h,map_π_assoc,
      h.dawn.raise _ m]
  restrict h b _ ht r := by
    obtain ⟨_,rfl⟩ := h.bare.exists_shallow
    obtain ⟨_,rfl⟩ := b.exists_shallow
    obtain ⟨t,rfl⟩ := STw.exists_plain ht
    intro s m
    refine (P.parts (h.fastened.res r) t).π_ext fun i => ?_
    rw [Category.assoc,Category.assoc,P.res_π h.fastened,P.paint_π_assoc h,
      P.paint_π (h.res r b),P.res_π_assoc h.fastened,h.dawn.restrict _ _ m]
  sub h _ ht b _ m := by
    obtain ⟨_,rfl⟩ := h.bare.exists_shallow
    obtain ⟨t,rfl⟩ := STw.exists_plain ht
    refine (P.parts h.fastened t).π_ext fun i => ?_
    rw [P.paint_π h,P.paint_π (h.sub b),h.dawn.cut_sub b m]
  matches_support h _ ht _ _ ne _ hc kill := by
    obtain ⟨_,rfl⟩ := h.bare.exists_shallow
    obtain ⟨t,rfl⟩ := STw.exists_plain ht
    intro s m d
    refine (P.parts h.fastened t).π_ext fun i => ?_
    rw [P.paint_π h,h.dawn.support ne hc (Killed.pond kill) t m d, comp_zero, zero_comp]
  redundant h _ ht _ _ ne _ hc _ _ hx hy _ m hv := by
    obtain ⟨_,rfl⟩ := h.bare.exists_shallow
    obtain ⟨t,rfl⟩ := STw.exists_plain ht
    exact P.paint_redundant h ne hc hx hy m hv t

@[reassoc]
lemma mask_π (h : S.Lit w (shallow ps) a) (t s i) :
    (P.masking.mask (shallow ps) a (plain t)).cut s ≫ (P.parts h.fastened t).π i =
      (P.parts h.fastened t).π i ≫ (h.dawn.mask t).cut s :=
  P.paint_π h t s i

end Fresco

@[reassoc] lemma res_lagoon_inv (r : S.Restr (shallow ps) (shallow qs)) (t) :
    (S.res 1 r).app (plain t) ≫ (S.lagoonAt qs t).inv =
      (S.lagoonAt ps t).inv ≫ (QSlot.res _ _ _ r.pond).app t := by
  rw [← cancel_epi (S.lagoonAt ps t).hom, ← Category.assoc, ← res_lagoon r, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

variable (S)

@[reassoc] lemma map_lagoon_inv (ps) {t u : SBase p I} (f : plain t ⟶ (plain u : STw p I)) :
    (S.slot 1 (shallow ps)).map f ≫ (S.lagoonAt ps u).inv =
      (S.lagoonAt ps t).inv ≫ (S.pond ps).map (homOfLE (show t ≤ u from (leOfHom f).1)) := by
  rw [← cancel_epi (S.lagoonAt ps t).hom]
  let g : t ⟶ u := homOfLE (leOfHom f).1
  have e := S.map_lagoon ps g
  erw [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- Bare white frame of the scalar slot itself. -/
def still : S.Fresco 1 Unit where
  parts {ps} _ t := {
    ι := fun _ => (S.lagoonAt ps t).hom
    π := fun _ => (S.lagoonAt ps t).inv
    ι_π := fun _ => Iso.hom_inv_id _
    ι_π_ne := fun ne => (ne (Subsingleton.elim ..)).elim
    sum_id := ⟨{()}, by rw [Finset.sum_singleton]; exact Iso.inv_hom_id _⟩
  }
  map_π _ _ _ f _ := S.map_lagoon_inv _ f
  res_π _ r t _ := res_lagoon_inv r t

variable {S}

@[reassoc] lemma still_mask (h : S.Lit 1 (shallow ps) a) (t s) :
    (S.still.masking.mask (shallow ps) a (plain t)).cut s ≫ (S.lagoonAt ps t).inv =
      (S.lagoonAt ps t).inv ≫ (h.dawn.mask t).cut s :=
  S.still.mask_π h t s ()

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
