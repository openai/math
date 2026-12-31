module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Pattern
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RowInk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Issuing rows through joint rotors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft

open LatticeModifications Supply PIT Kite Kite.Draw
open scoped Ac

open Insert
variable {B : Bench} {X Y P D E : B.N}

private theorem cash_map (f : Mor D (X ⊗ₒ E))
    (t : Coin B D) (r : B.Arr E (tUnit B.N)) (g : Mor X Y) :
    cash f t r ≫ₐ B.F.map g = cash (f ≫ₐ g ▷ₐ E) t r := by
  unfold cash
  simp only [Mor.seq_assoc,AF.map_seq]
  rw [← AF.map_seq (f := (tRUnit _).hom), ← tRUnit_nat, AF.map_seq]
  rw [raₐ% B.A.wl_natural g r]

private theorem cash_unitor (f : Mor D (P ⊗ₒ D))
    (t : Coin B D) (r : B.Arr D (tUnit B.N)) (z : Mor P Y) :
    cash f t r ≫ₐ B.F.map z =
      cash (through (z ≫ₐ (tRUnit _).inv) f) t (B.F.map (tLUnit _).hom ≫ₐ r) := by
  rw [cash_map]
  unfold cash through
  rw [Active.wl_seq,Active.wl_passive]
  simp only [Mor.seq_assoc,AF.map_seq, wr_seq]
  have q : B.F.map ((tRUnit Y).inv ▷ₐ D) ≫ₐ B.F.map (tAssoc Y (tUnit _) D).hom ≫ₐ
      B.F.map (Y ◁ₐ (tLUnit D).hom) = aid _ := by
    simp only [← AF.map_seq, tTriangle, ← wr_seq]
    simp
  rw [raₐ% q]

theorem Endowed.turned {c : Coin B Y} (h : Endowed c) : Turned c := by
  obtain ⟨P,z,Q,v,_,a,hz,hv,⟨t,r,rfl,ht,hr⟩,hc⟩ := h
  let d : (j : Unit) × Fin 1 := ⟨(),0⟩
  obtain ⟨q,hq⟩ := hz ()
  exact ⟨_,_,(a.proj d ≫ₐ z ()) ≫ₐ (tRUnit Y).inv,
    (tRUnit Y).hom ≫ₐ q ≫ₐ a.incl d,
    by simp [raₐ% a.diag d,raₐ% hq],
    B.rank_unit,v,hv,t,_,(hc d).trans (cash_unitor ..),ht,
    (B.F.iso (tLUnit _)).hom_isIso.seq hr⟩

variable {J : Type} [Fintype J] {Y : J → B.N} {k : J → ℕ}

theorem Financed.issue {c : ∀ jl : (j : J) × Fin (k j), Coin B (Y jl.1)}
    (h : Financed (k := k) Y c) :
    ∃ (P : J → B.N) (p : ∀ j, Mor (P j) (Y j ⊗ₒ tUnit _))
      (v : Spigot (bipro fun jl : (j : J) × Fin (k j) => P jl.1))
      (t : Coin B v.carrier) (r : B.Arr (tUnit _ ⊗ₒ v.carrier) (tUnit _)),
      (∀ j, ∃ q, q ≫ₐ p j = aid _) ∧ v.Rotor B.rank ∧ t.IsIso ∧ r.IsIso ∧
      c = fun jl => cash (through (p jl.1) (leg v jl)) t r := by
  obtain ⟨P,z,Q,v,_,a,hz,hv,⟨t,r,rfl,ht,hr⟩,hc⟩ := h
  let g := a.iso (.bp _)
  refine ⟨P, fun j => z j ≫ₐ (tRUnit _).inv, v.post g.hom, t, B.F.map (tLUnit _).hom ≫ₐ r, ?_,
    hv.post g.hom_isIso,ht,(B.F.iso (tLUnit _)).hom_isIso.seq hr,?_⟩
  · intro j
    obtain ⟨q,hq⟩ := hz j
    exact ⟨(tRUnit _).hom ≫ₐ q, by simp [raₐ% hq]⟩
  · funext jl
    rw [hc,AF.map_seq, ← Mor.seq_assoc, cash_map, cash_unitor]
    dsimp only [leg,Spigot.post]
    rw [Mor.seq_assoc, ← wr_seq]
    rw [show g.hom ≫ₐ bipro.proj _ jl = a.proj jl from a.compare_proj (.bp _) jl]

namespace Pattern

open CategoryTheory.Langlands

variable {R : Graded B.N Grade} {X : B.N}

private def pos (X : B.N) (g : Grade) : Posture ⟨g,X⟩ g X := ⟨rfl,.refl _⟩

private theorem writes {g h t} (c : Coin B (R.v h)) (e : g + h = t) :
    (pos X g).Writes (pos X t) (h := h) (Payload.carry B.A c X) (pen X c e) := by
  refine ⟨e, ?_⟩
  rw [Posture.write,pen]
  congr 1
  rw [Posture.writeCar, pay]
  congr 1
  simp [pos,Payload.carry]
  have u : (tLUnit X).inv ≫ₐ (tBraid (tUnit _) X).hom = (tRUnit X).inv := by
    calc _ = (tLUnit X).inv ≫ₐ (tLUnit X).hom ≫ₐ (tRUnit X).inv := by rw [← tBraid_tRUnit]; simp
         _ = _ := by simp
  rw [B.A.wr_braid, ← Mor.seq_assoc, ← AF.map_seq,u]

private def single (x : Tokens) (X : B.N) :
    Dial (annual B R) () (.single ⟨deg x,X⟩) (fun _ : Unit => x) (fun _ => X) where
  idx := .refl _
  pos _ := pos _ _

variable {b : Bank} {m : Marker} {k : Fin b.n → ℕ}
  {Z : Fin b.n → B.N} {r : B.S.Region} {s : Pattern B R b m k X Z}

theorem Sound.glide (h : s.Sound r) : Glide (annual B R) () s.rim :=
  .inl ⟨_,_,fun _ => tip b m,_,single _ X,single _ X,fun _ => s.tipCoin,
    fun _ => .inl h.endowed.turned,fun _ => writes _ (tip_degree _ _), fun ne => (ne rfl).elim⟩

private def slips :
    Dial (annual B R) () (shadow B b k X) (fun j : Bill k => b.word j.1) (fun _ => X) where
  idx := (slip k).symm
  pos j := ⟨by simp [shadow],.refl _⟩

private theorem ink (h : ¬ Blank b m) :
    (slips (R := R) (b := b) (k := k) (X := X)).RowInk (D := fun j : Bill k => tab b m j.1)
      (single (face b m) X) s.row s.coins := by
  intro j
  have aux (l : Bill k) (e : l = j) :
      (Posture.mk (by simp [e]) (.refl _) :
        Posture ⟨deg (b.word l.1),X⟩ (deg (b.word j.1)) X).Writes (pos _ _)
          (h := deg (tab b m j.1)) (Payload.carry B.A (s.coins j) X) (s.rowEntry l) := by
    subst l
    rw [rowEntry,dite_eq_right h]
    exact writes _ _
  exact aux _ ((slip k).apply_symm_apply j)

theorem Sound.clean (h : s.Sound r) (hh : ¬ Blank b m) :
    Splice.Clean (annual B R) () b.word (tab b m) k (face b m) X s.row := by
  obtain ⟨P,z,v,t,r,hz,hv,ht,hr,hc⟩ := h.financed.issue
  have w := ink (s := s) hh
  rw [hc] at w
  intro p hp c a hpkt
  erw [w.loss hp.toGood ht hr a (fun j => (hpkt j).1) (fun j => (hpkt j).2.1)]
  rw [heft, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc (p.unit * c), ← Bench.rank_tensor]
  apply mul_le_mul_of_nonneg_right _ (Bench.rank_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ hp.unit_pos.le
  exact (hpkt j).2.2 z B.rank_unit (fun _ => .inl (hz _)) v hv

private theorem hands_rg {X Y} {g h} {f : Car R B.A g X Y} (e : g = h)
    (hf : B.s.Supports r f.arr) : B.s.Supports r (f.regrade e).arr := by subst h; exact hf

private theorem hands_pen {g h t} {c : Coin B (R.v h)} (e : g + h = t)
    (hc : B.s.Supports r c) : B.s.Supports r (pen X c e).arr :=
  hands_rg _ ((B.s.supports_passive ..).seq (hc.wl X))

private theorem hands_eq {x y : Atom B.N Grade} {e : x.g = y.g} {f : B.Arr x.aux y.aux}
    (hf : B.s.Supports r f) : B.s.Supports r (Ent.ofEq R B.A (x := x) (y := y) e f).arr :=
  hands_rg _ (hf.seq (B.s.supports_passive ..))

theorem Sound.hands (h : s.Sound r) :
    Hands (annual B R) () r s.rim ∧ Hands (annual B R) () r s.row ∧ Hands (annual B R) () r s.post := by
  refine ⟨fun _ _ => hands_pen (tip_degree _ _) h.tipCoin, fun j _ => ?_, fun j l => ?_⟩
  · dsimp only [Mat.at,row]
    rw [rowEntry]; split
    · exact hands_eq (B.s.supports_aid ..)
    · exact hands_pen _ (h.coins _)
  · unfold post
    by_cases e : (slip k l).1 = j
    · subst j
      rw [Mat.cols_same]
      exact hands_eq (h.payout _)
    · rw [Mat.cols_ne _ _ e]
      exact B.s.supports_zero ..

theorem Sound.half (h : s.Sound r) : HalfIso (annual B R) () s.post := by
  choose a diag off using h.scattered
  let fill : Mat R B.A (shadow B b k X) (core B b Z) :=
    .rows (fun j => (slip k j).1) fun j => Ent.ofEq R _ rfl (a _ (slip k j).2)
  refine ⟨fill,.inr <| Mat.eq_id _ (fun j => ?_) (fun j l ne => ?_)⟩
  · unfold fill post
    rw [Mat.rows_seq_at,Mat.cols_same]
    erw [Ent.ofEq_seq, diag]
    rfl
  · unfold fill post
    rw [Mat.rows_seq_at]
    let x (j : Bill k) : Atom B.N Grade := ⟨deg (b.word j.1),X⟩
    let y j : Atom B.N Grade := ⟨deg (b.word j), Z j⟩
    suffices ∀ j l : Bill k, j ≠ l →
          (Ent.ofEq R B.A (x := x j) (y := y j.1) rfl (a _ j.2)).seq
            (onlyAt (β := fun i => Ent R B.A (y i) (x l))
              l.1 (Ent.ofEq R _ rfl (s.payout l)) j.1) = 0 from this _ _ ((slip k).injective.ne ne)
    rintro ⟨i,j⟩ ⟨i',l⟩ n
    dsimp only
    by_cases e : i' = i
    · subst i'
      rw [onlyAt_same,Ent.ofEq_seq,off, Ent.ofEq, Car.pure_zero, Car.regrade_zero]
      exact fun z => n (congrArg _ z)
    · rw [onlyAt_ne _ _ e,Ent.seq_zero]

private theorem row_half (e : Blank b m) : HalfIso (annual B R) () s.row := by
  cases isEmpty_or_nonempty (Splice.chunks k)
  · refine ⟨0,.inl <| Mat.ext fun j => isEmptyElim j⟩
  · let j : Splice.chunks k := Classical.ofNonempty
    let fill : Mat R B.A (wing B b m X) (shadow B b k X) :=
      .rows (fun _ => j) fun _ => Ent.ofEq R _
        (congrArg deg (eq_face _ _ e (slip k j).1)).symm (aid _)
    suffices fill.seq s.row = Mat.id _ _ _ from ⟨fill,.inr this⟩
    refine Mat.eq_id _ (fun i => ?_) (fun j l ne => (ne rfl).elim)
    unfold fill
    rw [Mat.rows_seq_at]
    dsimp only [Mat.at,row]
    rw [rowEntry,dite_eq_left e]
    erw [Ent.ofEq_seq,Mor.aid_seq]; rfl

variable {v : Scale}

theorem Sound.valid {s : Pattern B R b m (b.copies v m) X Z}
    (h : s.Sound r) (e : b.template.slots = m.slots) :
    s.arm.Valid (annual B R) () r := by
  refine ⟨⟨h.hands.1,h.glide⟩,⟨h.hands.2.2,h.half⟩,h.hands.2.1,?_⟩
  by_cases z : m.slots = ∅
  · exact .inl (row_half ⟨z,e.trans z⟩)
  · exact .inr ⟨z,h.clean (fun l => z l.1)⟩

variable {n : Marker} {Y : B.N}

theorem Sound.good {s : Pattern B R b m (b.copies v m) X Z}
    {t : Pattern B R b n (b.copies v n) Y Z}
    (h : s.Sound r) (g : t.Sound r)
    (m0 : b.template.slots = m.slots) (n0 : b.template.slots = n.slots)
    (rank : ∀ j, B.rank (Z j) = goal B b m n v X Y j) :
    (s.layer t).Good (annual B R) () r := ⟨rank,h.valid m0,g.valid n0⟩

theorem Sound.genuine {l : Fin b.n → ℕ} {t : Pattern B R b n l Y Z}
    (h : s.Sound r) (g : t.Sound r)
    (m0 : b.template.slots = m.slots) (n0 : b.template.slots = n.slots)
    (rank : ∀ j, B.rank (Z j) = goal B b m n v X Y j)
    (k0 : k = b.copies v m) (l0 : l = b.copies v n) :
    Genuine b m n v (s.model t) r := by subst k; subst l; exact ⟨_,h.good g m0 n0 rank,rfl⟩

end Pattern
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft
