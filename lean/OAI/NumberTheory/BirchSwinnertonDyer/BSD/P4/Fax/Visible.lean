module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateAway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-!
# Visible matrix computations away from p
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {I : Type} [Finite I] [LinearOrder I] {R : Realization} [R.World]
  {ℓ : Nat.Primes} {S : Sense R ℓ I} {ps : List (Cut (STw ℓ I))}
variable {K : WKey I → Prop} {x y z : Wrd I}

def Visible (K : WKey I → Prop)
    (f : S.slot x ps ⟶ S.slot y ps) (M : S.TestMat x y) :=
  S.Shows K (Sat.ofNat f) M

namespace Visible

variable {f : S.slot x ps ⟶ S.slot y ps} {M : S.TestMat x y}

lemma id : Visible K (𝟙 (S.slot x ps)) 1 := by
  rw [Visible,Sat.ofNat_id]
  exact .id

lemma comp {g : S.slot y ps ⟶ S.slot z ps} {N : S.TestMat y z}
    (h : Visible K f M) (k : Visible K g N) :
    Visible K (f ≫ g) (fun a => N a * M a) := by
  rw [Visible,Sat.ofNat_comp]
  exact (Sense.Shows.comp h k).relax _


lemma eq {g : S.slot x ps ⟶ S.slot y ps} {N} {T}
    (a : S.Accurate K ps T) (h : Visible K f M) (k : Visible K g N)
    (e : ∀ u, T u → M u = N u) :
    f = g :=
  Function.LeftInverse.injective Sat.nat_ofNat (a.eq h k e)

lemma eval {w : WOp x y} (h : w.Heard S ps) (k : ∀ b ∈ w.keys, K b) (z) :
    Visible K (((w.eval S ps).relax z).nat) (w.testMat ℓ S.n) := by
  rw [Visible,Sat.ofNat_nat]
  exact (Sense.Shows.eval h k).relax z


end Visible

lemma heard_atom {a : WAtom x y} (h : a.op.Ready S) (l : S.Listens ps a.key) :
    a.op.Heard S ps :=
  ⟨h,by simpa⟩

abbrev coeffOp (x y : Wrd I) (M : Matrix y.ι x.ι ℤ) :=
  (WAtom.coeff x y M).op

abbrev readCoeff (S : Sense R ℓ I) (ps) (x y : Wrd I) (M : Matrix y.ι x.ι ℤ) :=
  (((coeffOp x y M).eval S ps).relax (by simp [coeffOp])).nat

lemma Visible.coeff {M : Matrix y.ι x.ι ℤ} (h : (coeffOp x y M).Avail)
    (k : K .glob) :
    Visible K (readCoeff S ps x y M) (fun _ => M.castInt _) := by
  have e : (coeffOp x y M).testMat ℓ S.n = (fun _ => M.castInt _) := by
    ext g i j
    exact map_intCast (PadicInt.toZModPow S.n) _
  rw [← e]
  exact .eval (heard_atom (h.ready S) Sense.listens_glob) (by simpa [coeffOp]) _

namespace Msg

abbrev pinScene (m : Msg) (i : I) := WKey.InAway (.finite m.p) {i}

variable {m : Msg} {i j : I} {d : ℕ}

lemma accurate (e : ℓ ≠ m.p) (l : S.Listens ps (m.key i 0)) :
    S.Accurate (m.pinScene i) ps (fun _ => True) :=
  S.accurate_away (by simpa using e.symm) (by simpa [Sense.ListensAway] using l)

omit [Finite I] [LinearOrder I] in
lemma scene_pin (m : Msg) (i : I) (s) : m.pinScene i (m.key i s) := .inr ⟨i,rfl,s,rfl⟩


lemma visible_send (h : m.Paid d) (e : ℓ ≠ m.p) (l : S.Listens ps (m.key i 0))
    (c : ℝ) (k : K (m.key i 0)) :
    Visible K (m.send S ps i c d)
      (fun g => (m.column ℓ d (g i)).map (PadicInt.toZModPow S.n)) := by
  rw [send_away e]
  exact .eval (op_heard h e l 0 c) (by rw [op_keys]; simpa) _

lemma send_op (h : m.Paid d) (e : ℓ ≠ m.p) (l : S.Listens ps (m.key i 0))
    (s) (c : ℝ) :
    m.send S ps i c d =
      (((m.op i s c d).eval S ps).relax (by rw [op_cost]; simp)).nat :=
  Visible.eq (accurate e l) (visible_send h e l c (scene_pin ..))
    (.eval (op_heard h e l s c) (by rw [op_keys]; simp) _)
    (fun _ _ => rfl)

abbrev sector (m : Msg) (i j : I) (E : Cut Seam) :=
  WKey.InAwayEdge (.finite m.p) {i,j} i j E


variable {E : Cut Seam}

omit [Finite I] [LinearOrder I] in
lemma sector_l (s) : m.sector i j E (m.key i s) := .inl (.inr ⟨_,by simp,s,rfl⟩)

omit [Finite I] [LinearOrder I] in
lemma sector_r (s) : m.sector i j E (m.key j s) := .inl (.inr ⟨_,by simp,s,rfl⟩)

lemma sector_test (e : ℓ ≠ m.p) (l : S.Listens ps (m.key i 0)) (r : S.Listens ps (m.key j 0))
    (k : S.Killed ps (LegTwist.edgeCut i j E))
    (ne : i ≠ j) (c : E.val.Compact) :
    S.Accurate (m.sector i j E) ps (WKey.edge i j E).Labels :=
  S.accurate_away_edge (by simpa using e.symm)
    (by simpa [Sense.ListensAway] using And.intro l r) (Sense.listens_edge.mpr k)
    (by simp) (by simp) ⟨ne,c⟩


end Msg

lemma Visible.prepend {f : S.slot x ps ⟶ S.slot y ps}
    {a} {g : Sat (S.slot y ps) (S.slot z ps) a} {M N}
    (h : Visible K f M) (k : S.Shows K g N) :
    S.Shows K (g.prepend f) (fun u => N u * M u) := by
  have e : g.prepend f = ((Sat.ofNat f).comp g).relax (zero_add _).le := by
    ext t t' ht : 1
    rw [Sat.relax_app,Sat.comp_app _ _ (by simp : t + 0 ≤ t) ht]
    simp
  rw [e]
  exact (Sense.Shows.comp h k).relax _

lemma Visible.append {a} {f : Sat (S.slot x ps) (S.slot y ps) a}
    {g : S.slot y ps ⟶ S.slot z ps} {M N}
    (h : S.Shows K f M) (k : Visible K g N) :
    S.Shows K (f.append g) (fun u => N u * M u) := by
  have e : f.append g = (f.comp (Sat.ofNat g)).relax (add_zero _).le := by
    ext t t' ht : 1
    rw [Sat.relax_app,Sat.comp_app _ _ ht (by simp)]
    simp
  rw [e]
  exact (h.comp k).relax _

lemma Visible.shows {f : S.slot x ps ⟶ S.slot y ps} {M} (h : Visible K f M) :
    S.Shows K (Sat.ofNat f) M := h


lemma Visible.add {f g : S.slot x ps ⟶ S.slot y ps} {M N}
    (h : Visible K f M) (k : Visible K g N) :
    Visible K (f + g) (M + N) := by
  rw [Visible,show Sat.ofNat (f+g) = Sat.ofNat f + Sat.ofNat g by
    ext; simp [Preadditive.add_comp]]
  exact h.shows.add k.shows

abbrev bareScene {I : Type} := WKey.InAway (.infinite default) (∅ : Set I)

lemma bare_accurate (S : Sense R ℓ I) : S.Accurate bareScene ps (fun _ => True) :=
  S.accurate_away (by simp) (by simp [Sense.ListensAway])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
