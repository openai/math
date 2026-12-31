module

public import OAI.NumberTheory.Langlands.PorcelainRim

/-!
# Many vouchers on one ratio

Work with an interval ratio (square) prior to posting, and use a voucher
presenting each posted object *over* that ratio, i.e. presenting it on
the same (posted) ambient, with the same rims. The various posts need not
belong to the image of the functor from the ratio category.

For operators we speak of clearance in the ambient, again prior to
posting. This entails the desired laws even for motions mixing posts from
multiple sources.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] {X Y : C}

/-- Posted object presented over a ratio. -/
structure Voucher (F : AF C D) (q : Sq X Y) (U : D) where
  sq : Sq (F X) U
  rim (b) : sq.rim b = F.sub (q.rim b)

namespace Voucher

variable {F : AF C D} {X' X'' Y' Y'' : C}
  {p : Sq X Y} {q : Sq X' Y'} {r : Sq X'' Y''}
  {U V W : D}

def native (e : F.Exact) (p : Sq X Y) : Voucher F p (F Y) :=
  ⟨e.sq p, e.rim p⟩

theorem hi (u : Voucher F p U) : u.sq.hi = F.sub p.hi := u.rim false

theorem lo (u : Voucher F p U) : u.sq.lo = F.sub p.lo := u.rim true

def Shows (u : Voucher F p U) (v : Voucher F q V)
    (a : Mor X X') (f : Mor U V) : Prop :=
  u.sq.Square v.sq (F.map a) f

theorem shows_native (e : F.Exact) {a : Mor X X'} {g : Mor Y Y'}
    (k : p.Square q a g) :
    (native e p).Shows (native e q) a (F.map g) :=
  e.square k

section

variable (u : Voucher F p U) (v : Voucher F p V)

theorem match_iso : u.sq.MatchesOver v.sq (.refl _) := by
  intro b
  rw [u.rim, v.rim]
  exact Mor.aid_push _

def iso : IsoA U V := (u.match_iso v).iso

theorem show_hom : u.Shows v (aid _) (u.iso v).hom := by
  unfold Shows
  rw [F.map_aid]
  exact (u.match_iso v).square

theorem show_inv : v.Shows u (aid _) (u.iso v).inv := by
  unfold Shows
  rw [F.map_aid]
  exact (u.match_iso v).square_inv

end

namespace Shows

variable {u : Voucher F p U} {v : Voucher F q V}
  {a b : Mor X X'} {f g : Mor U V}

theorem square (h : u.Shows v a f) : u.sq.Square v.sq (F.map a) f := h

theorem seq {w : Voucher F r W} {c : Mor X' X''} {l : Mor V W}
    (h : u.Shows v a f) (k : v.Shows w c l) :
    u.Shows w (a ≫ₐ c) (f ≫ₐ l) := by
  unfold Shows
  rw [F.map_seq]
  exact h.square.seq k.square

theorem unique (h : u.Shows v a f) (k : u.Shows v a g) : f = g :=
  h.square.unique k.square

theorem clear (h : u.Shows v a f) (k : u.Shows v b g)
    (c : (a-b).push p.hi ≤ q.lo) :
    f = g := by
  apply (h.square.diff_clear_low k.square).mpr
  rw [← F.map_sub, u.hi, v.lo]
  exact (F.push_sub_le _ _).trans (F.sub_mono c)

variable {U' V' : D} {u' : Voucher F p U'} {v' : Voucher F q V'}

theorem natural {g : Mor U' V'} (h : u.Shows v a f) (k : u'.Shows v' b g)
    (c : (a-b).push p.hi ≤ q.lo) :
    f ≫ₐ (v.iso v').hom = (u.iso u').hom ≫ₐ g := by
  apply (h.seq (v.show_hom v')).clear ((u.show_hom u').seq k)
  rwa [Mor.seq_aid, Mor.aid_seq]

theorem mixed {X''' Y''' : C} {s : Sq X''' Y'''} {W' Z Z' : D}
    {w : Voucher F r W} {w' : Voucher F r W'}
    {z : Voucher F s Z} {z' : Voucher F s Z'}
    {g : Mor V' Z'} {h : Mor U' W'} {k : Mor W Z}
    {b : Mor X' X'''} {c : Mor X X''} {d : Mor X'' X'''}
    (α : u.Shows v a f) (β : v'.Shows z' b g)
    (γ : u'.Shows w' c h) (δ : w.Shows z d k)
    (clearance : ((a ≫ₐ b) - (c ≫ₐ d)).push p.hi ≤ s.lo) :
    f ≫ₐ (v.iso v').hom ≫ₐ g =
      (u.iso u').hom ≫ₐ h ≫ₐ (w.iso w').inv ≫ₐ k ≫ₐ (z.iso z').hom := by
  apply (α.seq ((v.show_hom v').seq β)).clear
    ((u.show_hom u').seq (γ.seq ((w.show_inv w').seq (δ.seq (z.show_hom z')))))
  simpa only [Mor.seq_aid, Mor.aid_seq]

end Shows

variable {a : Mor X X'}

/-- Any carrying motion gives a comparison arrow even between different sources. -/
theorem exists_show (u : Voucher F p U) (v : Voucher F q V)
    (h : p.Carries q a) : ∃ f, u.Shows v a f := by
  have k : u.sq.Carries v.sq (F.map a) := by
    constructor
    · rw [u.lo, v.lo]
      exact (F.push_sub_le _ _).trans (F.sub_mono h.lo)
    · rw [u.hi, v.hi]
      exact (F.push_sub_le _ _).trans (F.sub_mono h.hi)
  exact ⟨k.map, k.square⟩

theorem Shows.carries {u : Voucher F p U} {v : Voucher F q V}
    {f : Mor U V} (h : u.Shows v a f) (e : F.Exact) (hf : F.Faithful) :
    p.Carries q a := by
  constructor
  · rw [← hf.sub_le_sub, e.sub_push, ← u.lo, ← v.lo]
    exact h.square.carries.lo
  · rw [← hf.sub_le_sub, e.sub_push, ← u.hi, ← v.hi]
    exact h.square.carries.hi

end Voucher
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Porch
