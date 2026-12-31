module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Parcel

/-!
# Transport with supports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

omit [Wires.ExtensionKit] in
private lemma pin
    {b : Bench} {R : Graded b.N PIT.Grade} {c : Coat R}
    {g : PIT.Grade} {X Y : b.N} {f : Car R b.A g X Y} {u : Car c.B b.A g X Y}
    (e : c.Rep f u) (m : b.S.Move) (fix : b.s.move m f.arr = f.arr) :
    c.Rep f (.mk (b.s.move m u.arr)) := by
  apply Car.ext
  have h := congrArg (b.s.move m) (congrArg Car.arr e)
  simp only [Car.arr_push, b.s.move_seq, b.s.move_passive, fix] at h
  exact h

namespace Boat

variable (q : Boat) (w : Height) {X Y : q.N} {f : q.D.B.Arr X Y}

lemma sp_move (of : (q.medium w).ok f) (m : q.d.S.Move) :
    q.sp w (q.D.B.s.move m f) = (q.E.eye w).store.move m (q.sp w f) := by
  apply spot_eq
  erw [q.d.R.coeff_move]
  exact (q.rel w of).move (q.move m)

lemma sp_supports (of : (q.medium w).ok f)
    {r} (sf : q.D.B.s.Supports r f) :
    (q.E.eye w).store.Supports r (q.sp w f) :=
  fun _ _ h => (q.sp_move w of _).symm.trans
    ((congrArg (q.sp w) (sf h)).trans (q.sp_move w of _))

end Boat

namespace Fleet

variable (q : Fleet) (w : Height)
variable {g : PIT.Grade} {X Y : q.N} {f : q.DCar g X Y}
variable {r : q.d.S.Region}

lemma legal_bank (bank : q.d.S.Bank r)
    (hf : (q.ink w).Legal f) (sf : q.D.B.s.Supports r f.arr) :
    ∃ u, q.CD.Rep f u ∧ (q.ink w).ok u.arr ∧ q.D.B.s.Supports r u.arr := by
  obtain ⟨u,h,ou⟩ := hf
  obtain ⟨t,tiny,sub,st⟩ := sf.shrink
  obtain ⟨m,fix,all,-⟩ := bank.fresh tiny
  exact ⟨_, pin h m (st.fix fix), Dye.ok.move ou m,
    (q.D.B.s.supports_move m u.arr).mono (all.trans (sup_le sub le_rfl))⟩

lemma hasD_bank (bank : q.d.S.Bank r)
    (hf : (q.ink w).Legal f) (sf : q.D.B.s.Supports r f.arr) :
    ∃ c, q.LiftD w f c ∧ (q.E.eye w).store.Supports r c.arr := by
  obtain ⟨u,h,ou,su⟩ := q.legal_bank w bank hf sf
  exact ⟨.mk (q.sp w u.arr), ⟨_,h,q.seesD w ou⟩, q.sp_supports w ou su⟩

end Fleet

namespace Passage

variable (q : Passage)

lemma img_rank (X : q.N) : q.D'.B.rank (q.img X) = q.D.B.rank X :=
  q.emb.rank_on X

lemma send_support {r s} (h : q.emb.Carries r s)
    {X Y} {f : q.D.B.Arr X Y} (hf : q.D.B.s.Supports r f) :
    q.D'.B.s.Supports s (q.send f) :=
  h.supports_mat hf

end Passage

lemma Courier.car_support (q : Courier) {r s} (h : q.emb.Carries r s)
    {g X Y} {f : q.C g X Y} (hf : q.D.B.s.Supports r f.arr) :
    q.D'.B.s.Supports s (q.car f).arr :=
  (q.send_support h hf).seq (q.D'.B.s.supports_passive ..)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
