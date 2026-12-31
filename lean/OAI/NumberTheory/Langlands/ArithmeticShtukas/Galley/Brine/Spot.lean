module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Stir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Brine.Loops

/-!
# Spot tests

A little logical-relations API for reading a detector from annual wire
value. The predicate Seen includes the literal endpoint confirmations;
clearness/shortness/invertibility maintained separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

namespace Brine

abbrev C (x : Brine K S U) := Db x.E
abbrev wearing (V : x.Spool) : x.C.Obj := x.Ws.wearing V

/-- Dye a wire arrow. -/
def dye {V W : x.Spool} (f : x.Ws.arr V W) : wearing V ⟶ wearing W :=
  (Press.soak x.Ws).dye f

theorem dye_aid (V : x.Spool) : dye (aid (x.Ws.F V)) = 𝟙 _ :=
  (Press.soak x.Ws).paint.dye_aid _

theorem dye_seq {V W T : x.Spool} (f : x.Ws.arr V W) (g : x.Ws.arr W T) :
    dye (f ≫ₐ g) = dye f ≫ dye g :=
  (Press.soak x.Ws).paint.dye_seq _ _

theorem dye_add {V W : x.Spool} (f g : x.Ws.arr V W) :
    dye (f + g) = dye f + dye g :=
  (Press.soak x.Ws).paint.dye_add _ _

theorem dye_isIso {V W : x.Spool} {f : x.Ws.arr V W} (h : f.IsIso) : IsIso (dye f) := by
  rcases h with ⟨g, e, e'⟩
  exact ⟨dye g, by rw [← dye_seq, e, dye_aid], by rw [← dye_seq, e', dye_aid]⟩

variable {a b c d : x.Bundle}
variable {V W : x.Spool}

theorem shows_aid (e : V.1 = a) : Shows (aid (x.Ws.F V)) (fun i => aid ((x.B i).F (a i))) := by
  subst a
  exact (shows_iff ..).mpr (x.deck.map_aid ..)

theorem Shows.iso {f : x.Ws.arr V W} {g : Thick a b} (h : Shows f g)
    (e : ∀ᶠ i in U.f, (g i).IsIso) : f.IsIso := by
  classical
  let r : Thick b a := fun i =>
    if hi : (g i).IsIso then hi.choose else 0
  have k := shows_loop h.2.1 h.1 r
  refine ⟨_, (h.seq k).eq (shows_aid h.1) (e.mono fun i hi => ?_),
    (k.seq h).eq (shows_aid h.2.1) (e.mono fun i hi => ?_)⟩ <;>
    simp only [r, hi, ↓reduceDIte]
  · exact hi.choose_spec.1
  · exact hi.choose_spec.2

theorem Shows.add {f f' : x.Ws.arr V W} {g g' : Thick a b} (h : Shows f g) (h' : Shows f' g') :
    Shows (f + f') (fun i => g i + g' i) := by
  obtain rfl := h.1
  obtain rfl := h.2.1
  rw [shows_iff] at h h' ⊢
  rw [←h, ←h']
  exact x.deck.map_add ..

/-- A spot on A. The label a needn't be the wire's bundle when outside
the domain where the badge is meant to work. -/
structure Spot (a : x.Bundle) (A : x.C.Obj) where
  wire : x.Spool
  mark : wearing wire ⟶ A

namespace Spot

variable {A B C : x.C.Obj}

structure Clear (t : Spot a A) : Prop where
  ok : t.wire.1 = a
  iso : IsIso t.mark

theorem Clear.short {t : Spot a A} (h : t.Clear) : x.Short a := h.ok ▸ t.wire.2

def Seen (t : Spot a A) (s : Spot b B) (f : A ⟶ B) (g : Thick a b) : Prop :=
  ∃ p : x.Ws.arr t.wire s.wire, Shows p g ∧ dye p ≫ s.mark = t.mark ≫ f

variable {t : Spot a A} {s : Spot b B} {r : Spot c C}
variable {f : A ⟶ B} {g : Thick a b}

theorem Clear.seen_id (ht : t.Clear) :
    t.Seen t (𝟙 _) (fun _ => aid _) :=
  ⟨_, shows_aid ht.ok, by rw [dye_aid, Category.id_comp, Category.comp_id]⟩

namespace Seen

theorem square (h : t.Seen s f g) {p : x.Ws.arr t.wire s.wire} (e : Shows p g) :
    dye p ≫ s.mark = t.mark ≫ f :=
  let ⟨_, k, eq⟩ := h
  k.eq e (.of_forall fun _ => rfl) ▸ eq

theorem congr (h : t.Seen s f g) {g' : Thick a b} (e : ∀ᶠ i in U.f, g i = g' i) :
    t.Seen s f g' :=
  let ⟨_, k, eq⟩ := h
  ⟨_, k.congr e, eq⟩

theorem eq (h : t.Seen s f g) {f' g'} (h' : t.Seen s f' g')
    (e : ∀ᶠ i in U.f, g i = g' i) (ht : t.Clear) : f = f' := by
  have := ht.iso
  obtain ⟨_, k, p⟩ := h
  rw [← cancel_epi t.mark, ← p]
  exact h'.square (k.congr e)

theorem seq (h : t.Seen s f g) {f' g'} (h' : s.Seen r f' g') :
    t.Seen r (f ≫ f') (fun i => g i ≫ₐ g' i) := by
  obtain ⟨_, k, e⟩ := h
  obtain ⟨_, k', e'⟩ := h'
  exact ⟨_, k.seq k', by rw [dye_seq, Category.assoc, e', ← Category.assoc, e, Category.assoc]⟩

theorem add (h : t.Seen s f g) {f' g'} (h' : t.Seen s f' g') :
    t.Seen s (f + f') (fun i => g i + g' i) := by
  obtain ⟨_, k, e⟩ := h
  obtain ⟨_, k', e'⟩ := h'
  exact ⟨_, k.add k', by rw [dye_add, Preadditive.add_comp, Preadditive.comp_add, e, e']⟩

theorem iso (h : t.Seen s f g) (ht : t.Clear) (hs : s.Clear)
    (e : ∀ᶠ i in U.f, (g i).IsIso) : IsIso f := by
  have := ht.iso
  have := hs.iso
  obtain ⟨p, k, q⟩ := h
  have := dye_isIso (k.iso e)
  have m : f = inv t.mark ≫ dye p ≫ s.mark := by rw [q, IsIso.inv_hom_id_assoc]
  rw [m]
  infer_instance

end Seen

theorem lift (ht : t.Clear) (hs : s.Clear) (g : Thick a b) :
    ∃ f, t.Seen s f g := by
  have := ht.iso
  exact ⟨inv t.mark ≫ dye (loop _ _ g) ≫ s.mark,
    _, shows_loop ht.ok hs.ok _, by rw [IsIso.hom_inv_id_assoc]⟩

@[instance_reducible] def pin (a : x.Bundle) (V : x.Spool) :
    Spot a (wearing V) := ⟨V, 𝟙 _⟩

theorem clear_pin (e : V.1 = a) : (pin a V).Clear :=
  ⟨e, inferInstanceAs (IsIso (𝟙 (wearing V)))⟩

theorem pin_dye {p : x.Ws.arr V W} (e : Shows p g) :
    (pin a V).Seen (pin b W) (dye p) g :=
  ⟨p, e, (Category.comp_id ..).trans (Category.id_comp _).symm⟩

@[instance_reducible] def across (t : Spot a A) (f : A ⟶ B) : Spot a B :=
  ⟨t.wire, t.mark ≫ f⟩

theorem Clear.across (ht : t.Clear) (f : A ⟶ B) [IsIso f] : (t.across f).Clear :=
  have := ht.iso
  ⟨ht.ok, inferInstanceAs (IsIso (t.mark ≫ f))⟩

theorem seen_across (ht : t.Clear) (f : A ⟶ B) :
    t.Seen (t.across f) f (fun _ => aid _) :=
  ⟨_, shows_aid ht.ok, by rw [dye_aid, Category.id_comp]; rfl⟩

@[instance_reducible] def under (s : Spot b B) (g : Thick a b)
    (W : x.Spool := x.wind a) : Spot a B :=
  ⟨W, dye (loop W s.wire g) ≫ s.mark⟩

theorem Clear.under (hs : s.Clear) (e : ∀ᶠ i in U.f, (g i).IsIso)
    (hw : W.1 = a) : (s.under g W).Clear := by
  have := hs.iso
  have := dye_isIso ((shows_loop hw hs.ok g).iso e)
  exact ⟨hw, inferInstanceAs (IsIso (dye (loop W s.wire g) ≫ s.mark))⟩

theorem seen_under (hs : s.Clear) (g : Thick a b) (hw : W.1 = a) :
    (s.under g W).Seen s (𝟙 _) g :=
  ⟨_, shows_loop hw hs.ok _, (Category.comp_id _).symm⟩

theorem Seen.back (h : t.Seen s f g) (ht : t.Clear) (hs : s.Clear)
    (f' : B ⟶ A) (k : f ≫ f' = 𝟙 _) [Epi f]
    (g' : Thick b a) (e : ∀ᶠ i in U.f, g i ≫ₐ g' i = aid _) :
    s.Seen t f' g' := by
  obtain ⟨f₀, h₀⟩ := lift hs ht g'
  have p : f₀ = f' := (cancel_epi f).mp <| ((h.seq h₀).eq ht.seen_id e ht).trans k.symm
  exact p ▸ h₀

end Spot
end Brine
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
