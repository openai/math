module

public import OAI.NumberTheory.Langlands.WireSys.Sub
public import OAI.NumberTheory.Langlands.RawPP.Over
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Restriction to generated cuts

A PP system with cylinder operations whose right whiskerings are PP homomorphisms
inherits cylinder naturality on the subsystem of PP-generated cuts. This allows
promoting weak tensor evaluation data to a wire system there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery

open CategoryTheory.Langlands

open scoped Ac
open RawPP

section Over

variable {C D : Ac} {S : RawPP C} {F G : AF C D} {X : C}

theorem map_gen {T : RawPP D} (a : S.Over F T)
    {p : S.pred X} (h : (⊥ : S.Closed).mem p) : (⊥ : T.Closed).mem (a p) := by
  let L : T.Closed := ⊥
  let U : S.Closed := {
    mem := fun q => L.mem (a q)
    top := fun {_} => by rw [a.app_top]; exact L.top
    bot := fun {_} => by rw [a.app_bot]; exact L.bot
    inf := fun hp hq => by rw [a.app_inf]; exact L.inf hp hq
    sup := fun hp hq => by rw [a.app_sup]; exact L.sup hp hq
    map := fun _ _ hp => by rw [a.app_map]; exact L.map _ hp
    pre := fun _ _ hp => by rw [a.app_pre]; exact L.pre _ hp
  }
  exact (bot_le : ⊥ ≤ U) h

/-- Naturality extends to PP-generated predicates. -/
theorem map_gen_le {T : PP D} (a : S.Over F T) (b : S.Over G T)
    (t : ∀ X, Mor (F X) (G X))
    (ht : ∀ {X Y} (f : Mor X Y), F.map f ≫ₐ t Y = t X ≫ₐ G.map f)
    {p : S.pred X} (h : (⊥ : S.Closed).mem p) :
    T.map (t X) (a p) ≤ b p := by
  let U : S.Closed := {
    mem := fun {X} q => T.map (t X) (a q) ≤ b q
    top := fun {_} => by rw [b.app_top]; exact le_top
    bot := fun {_} => by rw [a.app_bot, T.map_bot]; exact bot_le
    sup := fun hp hq => by rw [a.app_sup, b.app_sup, T.map_sup]; exact sup_le_sup hp hq
    inf := fun hp hq => by
      rw [a.app_inf, b.app_inf, T.map_le_iff, T.pre_inf]
      exact inf_le_inf (T.map_le_iff.mp hp) (T.map_le_iff.mp hq)
    map := fun _ _ hp => by
      rw [a.app_map, b.app_map, ← T.map_seq, ht, T.map_seq]
      exact T.map_mono _ hp
    pre := fun _ _ hp => by
      rw [a.app_pre, b.app_pre, T.map_le_iff, ← T.pre_seq, ← ht, T.pre_seq]
      exact T.pre_mono _ (T.map_le_iff.mp hp)
  }
  exact (bot_le : ⊥ ≤ U) h

theorem map_gen_iso {T : PP D} (a : S.Over F T) (b : S.Over G T)
    (e : ∀ X, IsoA (F X) (G X))
    (he : ∀ {X Y} (f : Mor X Y), F.map f ≫ₐ (e Y).hom = (e X).hom ≫ₐ G.map f)
    {p : S.pred X} (h : (⊥ : S.Closed).mem p) :
    T.map (e X).hom (a p) = b p := by
  refine le_antisymm (map_gen_le a b (fun X => (e X).hom) he h) ?_
  rw [← T.map_inv_le_iff (e X), T.map_inv_hom]
  refine map_gen_le b a (fun X => (e X).inv) ?_ h
  intro _ _ f
  exact IsoA.inv_natural (he f)

end Over

variable {C : Ac} [Tensor C]

theorem cyl_nat_gen {P : PP C} (c : ∀ Y, P.Over (tRight Y) P)
    {X Y Y'} (g : Mor Y Y') {p : P.pred X} (h : (⊥ : P.Closed).mem p) :
    P.map (X ◁ₐ g) (c Y p) ≤ c Y' p :=
  map_gen_le (c Y) (c Y') (fun _ => _ ◁ₐ g)
    (fun f => (wr_seq_wl f g).trans (wl_seq_wr f g).symm) h

theorem cyl_assoc_gen {P : PP C} (c : ∀ Y, P.Over (tRight Y) P)
    {X} {p : P.pred X} (h : (⊥ : P.Closed).mem p) (Y Z) :
    P.map (tAssoc X Y Z).hom (c Z (c Y p)) = c (Y ⊗ₒ Z) p :=
  map_gen_iso ((c Y).seq (c Z)) (c (Y ⊗ₒ Z)) (fun X => tAssoc X Y Z)
    (fun f => tAssoc_nat₁ f Y Z) h

theorem cyl_unit_gen {P : PP C} (c : ∀ Y, P.Over (tRight Y) P)
    {X} {p : P.pred X} (h : (⊥ : P.Closed).mem p) :
    P.map (tRUnit X).hom (c (tUnit C) p) = p :=
  map_gen_iso (c (tUnit C)) (Over.id _) tRUnit tRUnit_nat h

def tensorGen {P : PP C} (c : ∀ Y, P.Over (tRight Y) P) :
    TensorPP (⊥ : P.Closed).raw where
  cyl Y _ p := ⟨_, map_gen (c Y) p.property⟩
  cyl_top Y := Closed.Cut.ext (c Y).app_top
  cyl_bot Y := Closed.Cut.ext (c Y).app_bot
  cyl_sup Y _ p q := Closed.Cut.ext ((c Y).app_sup p.val q.val)
  cyl_inf Y _ p q := Closed.Cut.ext ((c Y).app_inf p.val q.val)
  cyl_map Y _ _ f p := Closed.Cut.ext ((c Y).app_map f p.val)
  cyl_pre Y _ _ f p := Closed.Cut.ext ((c Y).app_pre f p.val)
  cyl_nat g p := cyl_nat_gen c g p.property
  cyl_assoc p Y Z := Closed.Cut.ext (cyl_assoc_gen c p.property Y Z)
  cyl_unit p := Closed.Cut.ext (cyl_unit_gen c p.property)

/-- Restriction to PP-generated cuts as a tensor subsystem. -/
def genSub (S : WireSys C) : S.Sub where
  toClosed := ⊥
  cyl Y _ _ h := map_gen (S.ten.cylHom Y).asOver h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Battery
