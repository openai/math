module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.IncidenceChecks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! Correctness of bar incidence, from the finite checks. -/

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
noncomputable section

/-- Two finite indexing types of the same size, mapping into some common
space. If the first list is duplicate-free and covers only entries on the
second list, then the second also covers only entries on the first list. -/
private lemma reverse_cover {A B X : Type} [Fintype A] [Fintype B]
    (f : A → X) (g : B → X)
    (hc : Fintype.card A = Fintype.card B) (hi : Function.Injective f)
    (h : ∀ a, ∃ b, f a = g b) :
    ∀ b, ∃ a, f a = g b := by
  let w (a : A) := (h a).choose
  have hw (a) : f a = g (w a) := (h a).choose_spec
  have hinj : Function.Injective w := by
    intro a b hab
    apply hi
    rw [hw, hw, hab]
  have bij := (Fintype.bijective_iff_injective_and_card w).mpr ⟨hinj,hc⟩
  intro b
  obtain ⟨a,rfl⟩ := bij.2 b
  exact ⟨a,hw a⟩

private lemma inject_adjacent {w : Nat} (n : Nat) (f : Nat → BitVec w)
    (h : ∀ i < n - 1, f i < f (i+1)) {a b : Nat}
    (ha : a < n) (hb : b < n) (e : f a = f b) :
    a = b := by
  have strict (i j : Nat) (lt : i < j) (hj : j < n) : (f i).toNat < (f j).toNat := by
    induction j with
    | zero => omega
    | succ j ih =>
      have next := BitVec.lt_def.mp (h j (by omega))
      by_cases eq : i = j
      · subst i; exact next
      · exact lt_trans (ih (by omega) (by omega)) next
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ((strict a b hab hb).ne (congrArg _ e)).elim
  · exact hab
  · exact ((strict b a hab ha).ne (congrArg _ e.symm)).elim

private structure Request where
  sq : SqId
  i : Ix
  j : Bool
  o : Orient

private lemma key_congr (a b : Bar)
    (h : Request.mk a.sq a.i a.j a.o = Request.mk b.sq b.i b.j b.o) :
    barKey a = barKey b := by
  obtain ⟨e1,e2,e3,e4⟩ := Request.mk.inj h
  rw [barKey, barKey, e1, e2, e3, e4]

private def request (t : BarId) : Request :=
  let b := base.bar t
  ⟨b.sq,b.i,b.j,b.o⟩

private def barReq (t : Fin base.nb.toNat) : Request := request (BitVec.ofNat 20 t.val)

private def coord (i : Fin 4) : Ix := BitVec.ofFin i

private abbrev Slots :=
  Σ sq : Fin base.ns.toNat, Σ i : Fin 4, Σ j : Bool,
    Fin (sizeAt (base.square (BitVec.ofNat 18 sq.val)) (coord i) j)

private def slot (s : Slots) : Request :=
  let sq := BitVec.ofNat 18 s.1.val
  let i := coord s.2.1
  let j := s.2.2.1
  let k := s.2.2.2.val
  ⟨sq, i, j, offer (((base.square sq).corner i).pipe j) k⟩

private lemma has_slot (sq : SqId) (i : Ix) (j : Bool) (o : Orient)
    (hs : sq.ult base.ns)
    (hr : ((base.square sq).corner i).reached)
    (k : Nat)
    (hk : k < count (((base.square sq).corner i).pipe j))
    (ho : offer (((base.square sq).corner i).pipe j) k = o) :
    ∃ s, slot s = ⟨sq,i,j,o⟩ := by
  have si := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp hs)
  have recSq : BitVec.ofNat 18 sq.toNat = sq := by simp
  have ks : k < sizeAt (base.square (BitVec.ofNat 18 sq.toNat)) i j := by
    rw [recSq, sizeAt, ite_eq_left hr]
    exact hk
  refine ⟨⟨⟨_,si⟩, i.toFin, j, ⟨k,ks⟩⟩, ?_⟩
  change Request.mk (BitVec.ofNat 18 sq.toNat) i j
    (offer (((base.square (BitVec.ofNat 18 sq.toNat)).corner i).pipe j) k) = _
  rw [recSq, ho]

private lemma sum_cumulative (n m : Nat) (hn : 0 < n) (f g : Nat → Nat)
    (h : ∀ i < n, g i + f i = g (i+1) ∧
      (i = 0 → g i = 0) ∧ (i+1 = n → g (i+1) = m)) :
    ∑ i : Fin n, f i.val = m := by
  have aux (i : Nat) (hi : i ≤ n) : ∑ j ∈ Finset.range i, f j = g i := by
    induction i with
    | zero => simp [(h 0 hn).2.1 rfl]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih (by omega), (h i (by omega)).1]
  rw [Fin.sum_univ_eq_sum_range, aux n (le_refl _)]
  simpa [show n - 1 + 1 = n by omega] using (h (n-1) (by omega)).2.2 (by omega)

private lemma tally_sum (sq : Square) :
    ∑ i : Fin 4, ∑ j : Bool, sizeAt sq (coord i) j = tally sq := by
  have atCorner (i : Ix) : ∑ j : Bool, sizeAt sq i j = tallyCorner sq i := by
    rw [Fintype.sum_bool, add_comm]; rfl
  simp only [atCorner, Fin.sum_univ_four]
  rw [add_assoc]
  rfl

variable (checks : IncidenceChecks)
include checks

private lemma cardSlots :
    Fintype.card Slots = base.nb.toNat := by
  simp only [Slots, Fintype.card_sigma, Fintype.card_fin, tally_sum]
  exact sum_cumulative base.ns.toNat _ (by decide)
    (fun i => tally (base.square (BitVec.ofNat 18 i))) cumulative checks.costs

private lemma barReq_inj : Function.Injective barReq := by
  intro a b e
  apply Fin.ext
  refine inject_adjacent base.nb.toNat (fun i => barKey (base.bar (BitVec.ofNat 20 i)))
    ?_ a.isLt b.isLt (key_congr _ _ e)
  intro i hi
  exact (checks.bars i (by omega)).1 (by omega)

private lemma orientation (hc : SymCheck) (p : Q) (o : Orient) (h : Fits p o) :
    ∃ k, k < count p ∧ offer p k = o := by
  rcases o with ⟨r,g⟩
  have he := (hc p.ty g h.2.1).1
  have h' := checks.orientations p (symId p.ty g)
  dsimp only at h'
  rw [he] at h'
  cases r
  · exact ⟨_,h'.1 h⟩
  · exact ⟨_,h'.2 h⟩

private lemma bar_sound {i : Nat} (hi : i < base.nb.toNat) :
    base.BarSpec (base.bar (BitVec.ofNat 20 i)) ∧
      ∃ s, request (BitVec.ofNat 20 i) = slot s := by
  let t := BitVec.ofNat 20 i
  let b := base.bar t
  let sq := base.square b.sq
  obtain ⟨_,hs,hy,hid,hr,hp,hg,hh,hnear,hfar,ray⟩ := checks.bars i hi
  change (fares.row (fareId t)).p = (sq.corner b.i).pipe b.j at hp
  change (fares.row (fareId t)).near = b.o at hnear
  change (fares.row (fareId t)).nearG = _ at hg
  change (fares.row (fareId t)).farG = _ at hh
  have link := checks.links (fareId t) hid
  dsimp only at link
  rw [hp,hnear,hg,hh] at link
  obtain ⟨fit,sp,far,k,ho⟩ := link
  change (fares.row (fareId t)).sp = sq.barSp b.i b.j at sp
  rw [sp] at far
  have farEq : b.far = sq.barFar b.i b.j b.o := hfar.symm.trans far
  change _ = rayOf sq b.i b.j b.o (fares.row (fareId t)).sp b.far at ray
  rw [sp,farEq] at ray
  obtain ⟨s,h⟩ := has_slot b.sq b.i b.j b.o hs hr _ k ho
  exact ⟨⟨hs,hr,fit,farEq,hy,ray⟩,s,h.symm⟩

/-- Bar incidence table is correct. -/
public theorem correct (hc : SymCheck) : base.Correct where
  ray_inj := by
    intro y z hy hz e
    rw [BitVec.ult_iff_lt, BitVec.lt_def] at hy hz
    apply BitVec.eq_of_toNat_eq
    refine inject_adjacent base.nr.toNat (fun i => rayKey (base.ray (BitVec.ofNat 18 i)))
      checks.rays hy hz ?_
    simp [e]
  bar_spec := by
    intro t ht
    rw [BitVec.ult_iff_lt, BitVec.lt_def] at ht
    simpa using (bar_sound checks ht).1
  has_bar := by
    intro sq i j o hs hr fit
    obtain ⟨k,hk,ho⟩ := orientation checks hc _ _ fit
    obtain ⟨s,h⟩ := has_slot sq i j o hs hr k hk ho
    obtain ⟨t,ht⟩ := reverse_cover barReq slot
      ((Fintype.card_fin _).trans (cardSlots checks).symm)
      (barReq_inj checks) (fun u => (bar_sound checks u.isLt).2) s
    have hm := Request.mk.inj (ht.trans h)
    refine ⟨BitVec.ofNat 20 t.val, ?_, hm⟩
    rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans t.isLt base.nb.isLt)]
    exact t.isLt

end
end OAI.Geometry.PlaneColoring.Book.AtlasProof
