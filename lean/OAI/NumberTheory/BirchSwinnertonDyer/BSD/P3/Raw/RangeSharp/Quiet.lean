module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Spill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp.Flood
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc

/-!
# Constant calculation for the Shapiro kernel

Taking short-star tests at a trivial-action summand.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp

open Common _root_.CategoryTheory CategoryTheory Limits SharedCat
open scoped ENNReal

variable {T C : Type*} [Category* T] [Abelian T] [LengthInf T]
    [Category* C] [Abelian C] {G : T ⥤ C} {live : Set ℝ}
    {J : Finset ℝ} {m : Canvas J} {n : Node} {w : Fits m n live}

lemma rich_pair {I : Type} [Fintype I]
    {X Y : n.Site live ⥤ C} {W : I → n.Site live ⥤ C}
    {f : ∀ i, X ⟶ W i} {g : ∀ i, W i ⟶ Y} (ses : RowSES f g)
    (nt : Nontrivial I)
    (h : ∀ R : ℝ, ∃ (Q : T) (_ : elen Q ≠ ∞) (_ : R < (elen Q).toReal)
      (q : Y.obj w.sun ⟶ G.obj Q), Test w Y q ∧ Epi q ∧
      Seeded (fun i => (g i).app w.sun) q) :
    Rich G w X ∧ Rich G w Y := by
  constructor <;> intro R <;> obtain ⟨Q,fin,len,q,t,e,s⟩ := h R
  · have fl := s.flood (ses.map ((evaluation _ _).obj w.sun))
    obtain ⟨i⟩ := ‹Nontrivial I›.to_nonempty
    exact ⟨Q,fin,len,_, (t.comp (g i)).comp (f i), fl.balance.epi i⟩
  · exact ⟨Q,fin,len,_,t,e⟩

variable {S : Finset Nat.Primes}
    {H : Type} [Group H] [TopologicalSpace H] (M : FRep H)

abbrev quiet (S : Finset Nat.Primes) := M.res (1 : GalS ℚ S →ₜ* H)

lemma quiet_glob : Plain ((rational S).M (quiet M S)) m := by
  intro s x _
  exact ⟨fun _ _ => Seat.hit_full rfl, fun i j _ =>
    (rational.glob_turn _ i j x).trans M.spin_one⟩

lemma rich_quiet_glob {z : Fits m (.glob S) live} (P : Venue live C (.glob S))
    (h : Rich G z (((rational S).M (quiet M S)).transport.system P)) :
    Rich G z (P.plain M.ab) := by
  intro R
  obtain ⟨Q,fin,len,q,t,e⟩ := h R
  refine ⟨Q,fin,len,q, fun s => ?_, e⟩
  have a := (quiet_glob M).arr (w:=z) P s
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ (P.plain M.ab).map _ at a
  rw [Category.id_comp, Category.comp_id] at a
  rw [← a]
  exact t s

variable {v : Place ℚ}

lemma quiet_laur : Plain ((rational S).L (quiet M S) v) m := by
  intro s x _
  exact ⟨fun _ _ => Seat.hit_full rfl, fun i j _ =>
    (rational.laur_turn _ v i j x).trans M.spin_one⟩

lemma rich_quiet_laur {z : Fits m (.laur v) live} (P : Venue live C (.laur v))
    (h : Rich G z (((rational S).L (quiet M S) v).transport.system P)) :
    Rich G z (P.plain M.ab) := by
  intro R
  obtain ⟨Q,fin,len,q,t,e⟩ := h R
  refine ⟨Q,fin,len,q, fun s => ?_, e⟩
  have a := (quiet_laur (S:=S) M).arr (w:=z) P s
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ (P.plain M.ab).map _ at a
  rw [Category.id_comp, Category.comp_id] at a
  rw [← a]
  exact t s

lemma narrow_rich (Q : Venue live C (.laur v)) {z : Fits m (.glob S) live}
    (h : Rich G (z.mono (Node.toLaur S v)) (Q.plain M.ab)) :
    Rich G z ((Q.narrowTo (Node.toLaur S v)).plain M.ab) :=
  h

lemma scheme_dock {D : P4.Context} (d : Sheet D) (X : Station (.glob S))
    (axes : (J : Set ℝ) ⊆ D.model.axes) (ne : J.Nonempty) (r : Place ℚ) :
    ∃ (U : Finset Nat.Primes) (m : Canvas J) (z : Fits m (.glob U) D.model.axes)
      (v : SPlace ℚ U), Windfall d z v ∧ r ∈ Splaces ℚ U ∧
      Fits m (.glob S) D.model.axes ∧ Plain X m := by
  obtain ⟨p, e⟩ : ∃ p, ∀ R, p ∈ R → r ∈ Splaces ℚ R := by
    cases r with
    | finite z => exact ⟨z.p, fun _ h => h⟩
    | infinite _ => exact ⟨⟨2,Nat.prime_two⟩, fun _ _ => by simp⟩
  let U := insert p S
  have hp : p ∈ U := Finset.mem_insert_self ..
  obtain ⟨F, hf, cx⟩ := controls X
  obtain ⟨m,z,gap,w,plain⟩ := scheme d X axes ne (SPlace.rat p hp)
    (by intro bad; cases bad) F cx hf
    ((Node.ker_antitone (Node.enlarge (Finset.subset_insert ..))).trans hf)
  exact ⟨U,m,z,_,gap,e _ hp,w,plain⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeSharp
