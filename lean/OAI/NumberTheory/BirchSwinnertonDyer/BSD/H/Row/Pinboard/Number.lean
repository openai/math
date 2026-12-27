module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Supply
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Spectator

/-!
# Remember both numberings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

/-- Given numberings a,b, take the matching joining equal numbers.
Its colors are read in numbered order. -/
def numbered (a b : Equiv.Perm P) (c : P → I) : Stitch I P :=
  ⟨a.trans b.symm,c ∘ a⟩

theorem numbered_via (a b e f : Equiv.Perm P) (c : P → I) :
    (numbered a b c).via e f = numbered (e.trans a) (f.trans b) c := rfl

abbrev marker (P : Slot) : Shape J := gray (Equiv.Perm P)

abbrev bindTag (P : Slot) (F : Col m A) := F.prod (m.here (marker P))

/-- Spectator tuple indexed by colorings, and local numbering tags. -/
def unpin (x : Sheet r I P) (c : P → I) : Mat (x.a * marker P) (x.b * marker P) K :=
  fun j => Matrix.of fun a b => x (numbered a.2 b.2 c) j a.1 b.1

/-- Effect of permuting positions on tags. -/
def retag (e : Equiv.Perm P) : Reindex (I:=J) (marker P) (marker P) :=
  fun _ => ⟨fun a => e.symm.trans a, fun a => e.trans a,
    by intro; ext; simp, by intro; ext; simp⟩

def Press.action (l : Press P P F G) : Mat (A * marker P) (B * marker P) K :=
  ∑ i, l.mat i ⍟ (retag (l.π i)).mat K

theorem Press.free_action (l : Press P P F G) :
    (bindTag P F).Free (bindTag P G) l.action :=
  .sum (fun i => (l.free i).kron (m.ok_mat _).free) _

private theorem sum_pair (j : J) (f : (A*B : Shape J) j → K) :
    ∑ a, f a = ∑ a, ∑ b, f (a,b) := Fintype.sum_prod_type _

private theorem act (y : Sheet r I P) (l : Mat A y.a K) (t : Mat B y.b K)
    (e f : Equiv.Perm P) (c : P → I)
    (j : J) (i : A j) (k : B j) (a b : Equiv.Perm P) :
    (l ⍟ (retag e).mat K ◆ unpin y c ◆ (t ⍟ (retag f).mat K).tr) j (i,a) (k,b) =
      (l ◆ y ((numbered a b c).via e f) ◆ t.tr) j i k := by
  simp [mm_apply,Matrix.mul_apply,sum_pair,unpin, Reindex.mat_apply,
    ← Equiv.eq_symm_apply, numbered_via, -tr_kron]
  rfl

open Flat
open scoped ENNReal

variable {Z : Type} [Fintype (P → I)] (g : Stereo m Z) (S : Format Z (P → I))

def soundings (x : Sheet r I P) :=
  g.hear r S (bindTag P x.F) (bindTag P x.G) (unpin x)

theorem soundings_mono {x y : Sheet r I P} (h : x.cl ≤ y.cl) :
    soundings g S x ≤ soundings g S y := by
  obtain ⟨l,t,k⟩ := cut.mp h
  apply le_trans _ (g.mono r S (unpin y) l.free_action t.free_action.tr)
  have e : (fun c => l.action ◆ unpin y c ◆ t.action.tr) = unpin x := by
    funext c
    ext j ⟨i,a⟩ ⟨u,b⟩
    change _ = x _ j i u
    rw [Press.action,sum_mm]
    simp only [Press.action,tr_sum,mm_sum,Mat.sum_apply,Matrix.sum_apply,k]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => act ..))
  rw [e]
  exact le_rfl

theorem soundings_old {c} (h : r.FiniteBid F G c) (x : Sheet r I P)
    (hx : soundings g S x ≠ ∞) :
    soundings g S (Sheet.withOld h x) = r.bid F G c * soundings g S x :=
  Eq.trans (g.perm r S (Col.free_assoc ..) (Col.free_assoc ..) _ _ (fun _ _ _ _ => rfl))
    (g.cross r S h hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
