module

public import OAI.NumberTheory.BSD.C11.E.Init.Rotor
import OAI.NumberTheory.BSD.Cat.Grid.Complete
import OAI.NumberTheory.BSD.C08.Slot.Action

/-!
# Amplification on an idle word slot

We pad the raw letter by an additional, idle, tensor factor. Its grid
provides internal columns. We show this is compatible with through-cut
estimates on all intervals for cylinder cuts, which reduce directly
to the original display.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj D HeckeWeil.AR

variable {C : Stage} {X : C.Obj} {T : Type}

namespace D.Row

variable [C.Full]

lemma strike_le {R S : Row T X} (f : R.W ⟶ₒ S.W)
    (hf : ∀ t, S.eval t ∘ₒ f = R.eval t)
    {A B : X.Cut} (hab : A ≤ B) (J : Finset T) :
    R.strike A B J ≤ S.strike A B J := by
  have h (U) : R.sec U = f.comap (S.sec U) := by
    simp only [sec, ← hf, Hom.comp_comap, Hom.comap_iInf]
  rw [strike_eq _ hab, strike_eq _ hab]
  unfold thru test
  rw [h, h, h, ← Hom.comap_inf, ← Hom.gap_map]
  exact gap_mono_left (f.gc.l_u_le _) _

variable [C.Tensor] [C.TensorFlat] [C.TensorVol]
  (R : Row T X) (Y : C.Obj)

@[implicit_reducible]
def pad : Row T (X ⊗ₒ Y) :=
  ⟨R.W ⊗ₒ Y, fun t => R.eval t ⊗ₕ Y.id⟩

lemma pad_sec (U : T → X.Cut) :
    (R.pad Y).sec (fun t => U t ⊗ₛ ⊤) = R.sec U ⊗ₛ ⊤ := by
  simp only [sec, pad, Hom.comap_tens_top_of_flat _ _ (TensorFlat.flat _)]
  rw [← Cut.tens_iInf_iInf]
  simp

lemma pad_strike (A B) (J) :
    (R.pad Y).strike (A ⊗ₛ ⊤) (B ⊗ₛ ⊤) J = R.strike A B J * Y.vol := by
  have he : (R.pad Y).test J (A ⊗ₛ ⊤) = R.test J A ⊗ₛ ⊤ := by
    rw [test, test, ← pad_sec]
    congr 1
    funext t
    split <;> simp
  rw [strike, he, thru, thru, pad_sec, pad_sec, ← Cut.tens_inf_inf,
    inf_idem, Cut.len_tens, Cut.len_tens, ← sub_mul]
  rfl

end D.Row

variable [C.Tensor]

lemma Grid.pad {I : Type} {Y : C.Obj} (g : Grid Kalg I X) (g' : Grid Kalg I (X ⊗ₒ Y))
    (h : ∀ a, g'.act a = g.act a ⊗ₕ Y.id) (L : Code Kalg I T) :
    ∃ f : g'.obj L ⟶ₒ (g.obj L ⊗ₒ Y), ∀ t, (g.eval L t ⊗ₕ Y.id) ∘ₒ f = g'.eval L t := by
  obtain ⟨J, ⟨r⟩⟩ := L.interp
  refine ⟨∑ j : J, (g.col L (r.col j) ⊗ₕ Y.id) ∘ₒ g'.eval L j, fun t => Hom.ext (fun v => ?_)⟩
  rw [Hom.comp_apply, Hom.sum_apply, map_sum]
  convert congrArg (g'.eval L t) (g'.interp_sum L r v) using 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [g'.eval_col, h, Hom.comp_apply, ← Hom.comp_apply, ← Hom.tens_comp]
  rfl

namespace Gardening

variable {P S P' S' : Type}

public structure Twins (g : Display X P S) (d : Display (X ⊗ₒ X) P' S') where
  j : P ↪ P'
  e : S' → S
  k : P ↪ P'
  f : S' → S
  left : g.Amplifies d (Slot.left X X).end j e
  right : g.Amplifies d (Slot.right X X).end k f

namespace Twins

variable {g : Display X P S} {d : Display (X ⊗ₒ X) P' S'}
variable (s : Twins g d)

def active : Display (X ⊗ₒ X) P S :=
  g.push d.scal (Slot.left X X).end (fun c => by
    rw [← g.constant, s.left.rho]; exact d.constant c)

variable [C.TensorVol] [C.Full]

lemma active_strike [C.TensorFlat] (L : Lines P S) (x H)
    {A B : X.Cut} (hab : A ≤ B) (Q) :
    (s.active.row L x H).strike (A ⊗ₛ ⊤) (B ⊗ₛ ⊤) Q ≤
      (g.row L x H).strike A B Q * X.vol := by
  obtain ⟨f, hf⟩ := g.grid.pad s.active.grid (fun _ => Slot.left_end ..) (L.code x H)
  rw [← Row.pad_strike]
  refine Row.strike_le f (fun t => ?_) (Cut.tens_mono hab le_rfl) _
  let b := -stepBy x t
  change ((g.shift b ∘ₒ _) ⊗ₕ _) ∘ₒ f = (Slot.left X X).end (g.shift b) ∘ₒ _
  rw [Slot.left_end, ← hf, ← Hom.assoc, ← Hom.tens_comp]
  rfl

variable {J : Type} (t : Tower P J)

def sample (q : Site P' S') : Site P S × J :=
  ((s.e q.1, q.2 ∘ s.j), t.color (q.2 ∘ s.k))

lemma comm (a b : X.End) :
    Commute ((Slot.right X X).end a) ((Slot.left X X).end b) := by
  rw [Slot.right_end, Slot.left_end]
  exact (Hom.tens_comp ..).symm.trans (Hom.tens_comp b X.id X.id a)

variable [Fintype J]

def rail : Rail s.active (d.grid.subgrid (s.sample t)) where
  toPanel := (t.panel g).map (Slot.right X X).end
  comm _ _ := ⟨fun _ => comm _ _, fun _ => comm _ _⟩
  restrict a := (s.left.rho a).symm
  col i := by
    change d.ρ (fun q => {x | x.2 = i}.indicator 1 (s.sample t q)) =
      (Slot.right X X).end (t.cell g i i)
    rw [t.diag, s.right.rho]
    rfl

lemma keeps (A : X.Cut) : (s.rail t).Keeps (A ⊗ₛ ⊤) := by
  intro i j x hx
  suffices ((s.rail t).e i j).map (A ⊗ₛ ⊤) ≤ A ⊗ₛ ⊤ from this ⟨x, hx, rfl⟩
  change ((Slot.right X X).end _).map _ ≤ _
  rw [Slot.right_end, Hom.map_tens, Hom.id_map]
  exact Cut.tens_mono le_rfl le_top

lemma lands (R : Subring (X ⊗ₒ X).End) (hd : d.Lands (· ∈ R)) :
    s.active.Lands (· ∈ R) ∧ ∀ i j, (s.rail t).e i j ∈ R :=
  ⟨Display.push_lands _ _ (s.left.lands s.j.injective hd),
    t.entry_mem g (R.comap (Slot.right X X).end) (s.right.lands s.k.injective hd)⟩

end Twins

variable [C.TensorVol] [C.Full]

/-- A family with strikes controlled from the unpadded grid. -/
public structure Bounded (g : Display X P S) (L : Lines P S) (x : (Fin 2 → ℤ) → P → ℤ)
    (n : ℕ) (G : Gauge (X ⊗ₒ X) (Fin 2)) : Prop where
  strike (t) {w} (hw : Prim w) {H d} (hH : AuxGeom.Deg H d) (hd : 0 < d)
    {A B : X.Cut} (hab : A ≤ B) (D : Finset Tors) :
    ∃ Q : Finset Tors, Q.card = n ^ 2 * D.card ∧ ∃ ν : Tors,
      (n : ℝ) ^ 2 * (G.strikeRow t w H).strike (A ⊗ₛ ⊤) (B ⊗ₛ ⊤) D ≤
        (g.row L (x w) ((n : ℤ) ^ 2 * d, ν)).strike A B Q * X.vol

public theorem Twins.bounded [C.TensorFlat] [SiteEval.Construction] [Nonempty P]
    {g : Display X P S} {f : PowGrid (X ⊗ₒ X) (Fin 2) P' S'} (s : Twins g f.one)
    {D : Script (X ⊗ₒ X) (Fin 2)}
    (hc : f.Coherent) (hi : f.Integral D)
    {L : Lines P S} {x : (Fin 2 → ℤ) → P → ℤ}
    {n : ℕ} [NeZero n] {r : Rotor P S n} (hr : r.Connects L x) :
    ∃ G : Gauge (X ⊗ₒ X) (Fin 2), G.Extendible f.one.scal D ∧ Bounded g L x n G := by
  let t := Tower.ofLevel P n
  obtain ⟨G, hG, he⟩ :=
    (r.supported (s.rail t) f.one (s.sample t) (fun _ => rfl) (s.lands t)).extendible hc hi
  refine ⟨G, he, ⟨?_⟩⟩
  intro a w hw H d hH hd A B hab J
  obtain ⟨Q, hQ, ν, h⟩ := hr.strike (t := a) hG hw hH hd (s.keeps t A) (s.keeps t B)
    (Cut.tens_mono hab le_rfl) J
  exact ⟨Q, hQ, ν, h.trans (s.active_strike L _ _ hab Q)⟩

end Gardening
end OAI.NumberTheory.BSD.C11
