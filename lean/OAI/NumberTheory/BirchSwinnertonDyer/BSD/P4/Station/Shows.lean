module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Integral matrix test

To check equality of expressions of operations on regular slots,
we can always pass to sensors. This file gives the direct matrix
form of this test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}


namespace Station

variable {S : Station R B D} {k : Gate b I} {ps qs : List (Cut T)} {d d' e : T}
variable {x y z u v : α → Wrd I}
variable {f f' : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)} {j : ∀ i, WOp (u i) (v i)}


variable (s : Sonde R b B)

/-- Certificate for an integral operation on a regular slot,
at one sensor. -/
structure Shows (S : Station R B D) (s : Sonde R b B)
    (K : WKey I → Prop) (a : Sat (S.slot x ps) (S.slot y ps) d)
    (M : s.sense.TestMat (x s.i) (y s.i)) : Prop where
  src : S.Slot ps x
  tgt : S.Slot ps y
  matches' : ∃ c, ∃ i : Sat (s.sense.slot (x s.i) (s.cuts D ps))
      (s.sense.slot (y s.i) (s.cuts D ps)) c,
    (src.test s).Rel (tgt.test s) a i ∧ s.sense.Shows K i M

variable {K : WKey I → Prop}

lemma Has.shows (hf : S.Has ps d f) (hk : ∀ l ∈ (f s.i).keys, K l) :
    S.Shows s K (S.eval ps d f) ((f s.i).testMat s.p s.n) :=
  ⟨hf.src,hf.tgt,_,_,hf.rel s,(hf.admits s).shows hk⟩

namespace Shows

variable {s} {a a' : Sat (S.slot x ps) (S.slot y ps) d}
variable {M M' : s.sense.TestMat (x s.i) (y s.i)}


lemma repr (ha : S.Shows s K a M) :
    ∃ i : Sat (s.sense.slot (x s.i) (s.cuts D ps)) (s.sense.slot (y s.i) (s.cuts D ps))
        ((s.tw D).lin d),
      (ha.src.test s).Rel (ha.tgt.test s) a i ∧ s.sense.Shows K i M :=
  let ⟨_,_,hr,hs⟩ := ha.matches'
  ⟨_, hr.relax le_rfl (Txn.fee_iff.mp hr.fee) (.eq ..), hs.relax _⟩

lemma mono (ha : S.Shows s K a M) {K'} (h : ∀ l, K l → K' l) :
    S.Shows s K' a M :=
  let ⟨_,_,hr,hs⟩ := ha.matches'
  ⟨ha.src,ha.tgt,_,_,hr,hs.mono h⟩

lemma zero (hx : S.Slot ps x) (hy : S.Slot ps y) :
    S.Shows s K (0 : Sat (S.slot x ps) (S.slot y ps) d) 0 :=
  ⟨hx,hy,_,_,.zero _ _ (.eq ..),.zero⟩

lemma add (ha : S.Shows s K a M) (ha' : S.Shows s K a' M') :
    S.Shows s K (a + a') (M + M') :=
  let ⟨_,hr,hs⟩ := ha.repr
  let ⟨_,hr',hs'⟩ := ha'.repr
  ⟨ha.src,ha.tgt,_,_,hr.add hr',hs.add hs'⟩

lemma zsmul (ha : S.Shows s K a M) (n : ℤ) :
    S.Shows s K (n • a) (n • M) :=
  let ⟨_,_,hr,hs⟩ := ha.matches'
  ⟨ha.src,ha.tgt,_,_,hr.zsmul _,hs.zsmul _⟩


lemma neg (ha : S.Shows s K a M) : S.Shows s K (-a) (-M) := by simpa using ha.zsmul (-1)

lemma sub (ha : S.Shows s K a M) (ha' : S.Shows s K a' M') :
    S.Shows s K (a - a') (M - M') := by simpa [sub_eq_add_neg] using ha.add ha'.neg

lemma sum (hx : S.Slot ps x) (hy : S.Slot ps y) {ι : Type*}
    {a : ι → Sat (S.slot x ps) (S.slot y ps) d}
    {M : ι → s.sense.TestMat (x s.i) (y s.i)}
    (t : Finset ι) (h : ∀ i ∈ t, S.Shows s K (a i) (M i)) :
    S.Shows s K (∑ i ∈ t, a i) (∑ i ∈ t, M i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero hx hy
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma relax (ha : S.Shows s K a M) (h : d ≤ e) : S.Shows s K (a.relax h) M :=
  let ⟨_,_,hr,hs⟩ := ha.matches'
  ⟨ha.src,ha.tgt,_,_,hr.relax_left h,hs⟩

lemma id (hx : S.Slot ps x) : S.Shows s K (Sat.id (S.slot x ps)) 1 :=
  ⟨hx,hx,_,_,.id _,.id⟩


lemma comp {c : Sat (S.slot y ps) (S.slot z ps) e}
    {N : s.sense.TestMat (y s.i) (z s.i)}
    (ha : S.Shows s K a M) (hc : S.Shows s K c N) :
    S.Shows s K (a.comp c) (fun l => N l * M l) :=
  let ⟨_,_,hr,hs⟩ := ha.matches'
  let ⟨_,_,hr',hs'⟩ := hc.matches'
  ⟨ha.src,hc.tgt,_,_,hr.comp hr',hs.comp hs'⟩

lemma descend (ha : S.Shows s K a M)
    (hx : S.Slot qs x) (hy : S.Slot qs y) (h : S.Restr ps qs) :
    S.Shows s K (a.descend (hx.restr h) (hy.restr h)) M :=
  let ⟨_,_,hr,hs⟩ := ha.matches'
  ⟨hx,hy,_,_,ha.src.rel_descend ha.tgt hx hy h s hr, hs.descend (h s)⟩

variable {L : (I → GQ) → Prop}

lemma rel (ha : S.Shows s K a M) (acc : s.sense.Accurate K (s.cuts D ps) L)
    {c} {i : Sat (s.sense.slot (x s.i) (s.cuts D ps))
      (s.sense.slot (y s.i) (s.cuts D ps)) c}
    (hi : s.sense.Shows K i M') (h : c ≤ (s.tw D).lin d)
    (he : ∀ l, L l → M l = M' l) :
    (ha.src.test s).Rel (ha.tgt.test s) a i := by
  obtain ⟨j, hr, hs⟩ := ha.repr
  obtain rfl : j = i.relax h := acc.eq hs (hi.relax h) he
  exact ⟨Txn.fee_iff.mpr h, fun _ _ h => hr.comm _ _ h⟩


lemma rel_eval (ha : S.Shows s K a M) (acc : s.sense.Accurate K (s.cuts D ps) L)
    {j : WOp (x s.i) (y s.i)} (hc : j.cost ≤ D.eval s.i d)
    (hh : j.Heard s.sense (s.cuts D ps)) (hk : ∀ k ∈ j.keys, K k)
    (he : ∀ l, L l → M l = j.testMat s.p s.n l) :
    (ha.src.test s).Rel (ha.tgt.test s) a (j.eval s.sense (s.cuts D ps)) :=
  ha.rel acc (hh.shows hk) ((STw.ofTT s.p).monotone' hc) he

end Shows

variable {a a' : Sat (S.slot x ps) (S.slot y ps) d}

def Compared (S : Station R B D) (s : Sonde R b B)
    (a a' : Sat (S.slot x ps) (S.slot y ps) d) : Prop :=
  ∃ K L M M', s.sense.Accurate K (s.cuts D ps) L ∧ S.Shows s K a M ∧
    S.Shows s K a' M' ∧ ∀ l, L l → M l = M' l

lemma ext_shows_hits (hx : S.Slot ps x) (hy : S.Slot ps y)
    {P : Sonde R b B → Prop} (hp : Sonde.Hits P)
    (h : ∀ s, P s → S.Compared s a a') :
    a = a' := by
  apply hx.scan.ext_rel_hits hy.scan hp
  intro s hs
  obtain ⟨_,_,_,_,acc,ha,ha',he⟩ := h s hs
  obtain ⟨_,hr,hs⟩ := ha'.repr
  exact ⟨_,_,ha.rel acc hs le_rfl he,hr⟩


lemma ext_shows (hx : S.Slot ps x) (hy : S.Slot ps y) (h : ∀ s, S.Compared s a a') :
    a = a' :=
  ext_shows_hits hx hy .all (fun s _ => h s)

variable {s} {L : (I → GQ) → Prop}
variable {M M' : s.sense.TestMat (x s.i) (y s.i)}

lemma Shows.compared (ha : S.Shows s K a M) (ha' : S.Shows s K a' M')
    (acc : s.sense.Accurate K (s.cuts D ps) L)
    (he : ∀ l, L l → M l = M' l) :
    S.Compared s a a' :=
  ⟨_,_,_,_,acc,ha,ha',he⟩

lemma Shows.compared_zero (ha : S.Shows s K a M)
    (acc : s.sense.Accurate K (s.cuts D ps) L) (he : ∀ l, L l → M l = 0) :
    S.Compared s a 0 :=
  ha.compared (.zero ha.src ha.tgt) acc he

end Station
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
