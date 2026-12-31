module

public import OAI.NumberTheory.Langlands.Fock.PairTransfer
public import OAI.NumberTheory.Langlands.Fock.Lobby
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.BiAF.BiPre

/-!
# Returning from the lobby
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory

variable {E : Ac.{0}} {C S : TriCat.{0}}

namespace Reel

@[instance_reducible]
def form (m : BiAF E S.ac S.ac) : Reel E S where
  obj x X := S.unpack (m x (S.pack X))
  map f g := (m.map f (S.packMor g)).untri
  map_id x X := m.map_aid x (S.pack X)
  map_comp f f' g g' := m.map_seq f f' (S.packMor g) (S.packMor g')
  add_map f f' g := m.add_map f f' (S.packMor g)
  map_add f g g' := m.map_add f (S.packMor g) (S.packMor g')

@[instance_reducible]
def strip (A : Reel E S) : BiAF E S.ac S.ac where
  obj x X := S.pack (A x (S.unpack X))
  map f g := S.packMor (A.map f g.untri)
  map_aid x X := A.map_id x (S.unpack X)
  map_seq f f' g g' := A.map_comp f f' g.untri g'.untri
  add_map f f' g := A.add_map f f' g.untri
  map_add f g g' := A.map_add f g.untri g'.untri

lemma strip_form (m : BiAF E S.ac S.ac) : strip (form m) = m := rfl

lemma form_strip (A : Reel E S) : form (strip A) = A := rfl

def ofBiAI {A B : Reel E S} (e : BiAI A.strip B.strip) :
    A.Bridge B (𝟭 S) where
  via x X := (e.app x (S.pack X)).untri
  natural f g := e.natural f (S.packMor g)

@[instance_reducible]
def pull (i : AF E C.ac) (m : BiAF C.ac S.ac S.ac) : Reel E S :=
  form (m.pre i (.id _))

lemma pull_left (i : AF E C.ac) (m : BiAF C.ac S.ac S.ac) (x : E) :
    (pull i m).left x = (m.left (i x)).trio :=
  congrArg AF.trio (m.pre_left i (.id _) x)

end Reel

variable [Abel E]

structure Desk (r : Length E ℝ) (P : Price C) (i : AF E C.ac) : Prop where
  center (x) : P.Center (C.unpack (i x))
  charge (x) : P.Z (C.unpack (i x)) = (r x : ℂ)
  full : i.Full
  faithful : i.Faithful
  onto (X : ch P) : ∃ x, Nonempty (C.unpack (i x) ≅ X.1)
  ext : ∀ {f g : C → ℝ}, IsCharge f → IsCharge g →
    (∀ x, f (C.unpack (i x)) = g (C.unpack (i x))) → ∀ X, f X = g X

namespace Desk

variable {r : Length E ℝ} {P : Price C} {i : AF E C.ac}
    (h : Desk r P i)

@[instance_reducible]
def base : AF E (ch P) where
  obj x := ⟨_,h.center x⟩
  map f := .heart (i.map f).untri
  map_aid := i.map_aid
  map_seq := i.map_seq
  map_add := i.map_add

lemma equiv : h.base.IsEquiv where
  full := fun _ _ f => h.full (C.packMor f.unheart)
  faithful := fun _ _ _ _ e => h.faithful e
  essSurj := fun X => by
    obtain ⟨x,⟨e⟩⟩ := h.onto X
    exact ⟨x,⟨.heart e⟩⟩

lemma value (x) : rank P (h.base x) = r x := by
  rw [rank_re]
  rw [show (h.base x).1 = C.unpack (i x) from rfl, h.charge, Complex.ofReal_re]

variable {Q : Price S}

include h in
lemma projects {m : BiAF C.ac S.ac S.ac} (t : Roll P Q Q m) :
    (Reel.pull i m).Projects Q r := by
  have l (x : E) : Lens Q Q ((Reel.pull i m).left x) (r x) := by
    rw [Reel.pull_left, ← h.value x]
    exact t.left (h.base x)
  exact ⟨⟨fun x => (l x).high,fun x => (l x).low⟩,
    fun x => (l x).exact, fun x => (l x).charge, fun x => (l x).mass⟩

variable {Λ : Type} {a : Λ → BiAF C.ac S.ac S.ac}
    (t : ∀ j, Roll P Q Q (a j)) {l : Λ}

include h in
lemma return_good {W k}
    (g : GoodReading r (fun j => Reel.pull i (a j)) Q W k) :
    (lobby a l (t l)).Good W k := by
  refine ⟨⟨g.add,g.nonneg,g.bound⟩, ?_⟩
  intro j X Y
  exact h.ext
    (f := fun X => W (((a j).trio.obj X).obj Y)) (g := fun X => (P.Z X).re * W Y)
    (fun _ _ _ d => g.add (d.map ((t j).tri.exact_flip Y)))
    (fun _ _ _ d => by dsimp only; rw [P.add d, Complex.add_re, add_mul])
    (fun x => by rw [h.charge, Complex.ofReal_re]; exact g.scale j x Y)
    X

lemma return_lobby (p : (lobby a l (t l)).Pairable) :
    (reelDuo r (fun j => Reel.pull i (a j)) l Q (h.projects (t l)).toPreserves middle).Pairable :=
  p.transfer h.base (.id _) (.refl _)
    h.equiv.exact (fun _ _ _ _ _ d => d) h.value (fun _ => rfl)
    ⟨fun _ => (one_mul _).symm, fun _ => (one_mul _).symm.le, fun e => e, fun e => e⟩
    LinearMap.id (fun _ _ g => h.return_good t g) (fun _ _ _ _ => rfl)

include h in
lemma back (p : (lobby a l (t l)).Pairable)
    {A : Λ → Reel E S}
    (e : ∀ j, Nonempty (BiAI (A j).strip (Reel.pull i (a j)).strip))
    {Q' : Price S} {d : (A l).Preserves Q'} {x}
    (rot : Q = Q'.scale 1 (middle-x)) :
    (reelDuo r A l Q' d x).Pairable :=
  (h.return_lobby t p).rotate_bridge rot (fun j => Reel.ofBiAI (e j).some)

end Desk
end OAI.NumberTheory.Langlands.Fock
