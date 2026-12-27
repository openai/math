module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Char
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend

/-!
# Matrix certificates

`S.Display f M` records an ordinary-coordinate reading on an arbitrary
slot. The readings descend to further quotients and detect equations as
soon as all the clearing poles and legs are regular on the slot.

`f.Steady` gives a reading on a zone; this already gives an equation test
on a wide range of slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y z : Wrd I}
variable {ps qs : List (Cut (STw p I))}

namespace Sense

section
variable (S) (x : Wrd I)

lemma descend_raysOut (h : S.Restr ps qs) (i : x.ι) :
    (S.raysOut x ps i).descend (h x) (h 1) = S.raysOut x qs i :=
  Sat.descend_qslot ..

lemma raysOut_nil (i : x.ι) : S.raysOut x [] i = (S.lamp x).out i :=
  Sat.qslot_nil _

lemma nsmul_raysOut (i : x.ι) : (p.val ^ S.n : ℕ) • S.raysOut x ps i = 0 :=
  S.sat_nsmul _

end

lemma Bright.reg (hb : S.Bright ps) (x : Wrd I) :
    ∀ c ∈ STw.fog p I, QSlot.Reg (S.slot x ps) c :=
  hb x

lemma Bright.separates (hb : S.Bright ps) (x : Wrd I) :
    Sat.Separates (S.raysOut x ps) := by
  have hd := (S.lamp x).d.2
  have hf := (S.lamp x).fog
  refine Sat.separates_of_back _ (fun i => ((S.lamp x).back i).qslot ps)
    (add_nonneg hd hd) (hb _ _ (hf.add hf)) ?_
  unfold raysOut
  simpa only [Sat.sum_qslot, Sat.comp_qslot, Sat.relax_qslot, Sat.id_qslot]
    using congrArg (Sat.qslot · ps) (S.lamp x).out_back

variable {d e : STw p I}
variable {f f' : Sat (S.slot x ps) (S.slot y ps) d}
variable {g : Sat (S.slot y ps) (S.slot z ps) e}
variable {M M' : Matrix y.ι x.ι (ZMod (p.val ^ S.n))}
variable {N : Matrix z.ι y.ι (ZMod (p.val ^ S.n))}

namespace Display

lemma lit (hf : S.Display f M) : STw.Lit d := by
  obtain ⟨_,_,c,hc,h,_⟩ := hf
  refine ⟨_,(S.lamp y).fog.add hc, ?_⟩
  simpa [add_assoc] using (S.lamp x).d.2.trans h

lemma unique (hf : S.Display f M) (hf' : S.Display f' M)
    (hb : S.Bright ps) : f = f' :=
  Sat.ReadsMod.unique hf hf' (S.nsmul_raysOut _) (hb.reg _) (hb.separates _)

lemma eq_zero (hf : S.Display f 0) (hb : S.Bright ps) : f = 0 :=
  Sat.ReadsMod.eq_zero hf (S.nsmul_raysOut _) (hb.reg _) (hb.separates _)

lemma descend (hf : S.Display f M) (h : S.Restr ps qs) :
    S.Display (f.descend (h x) (h y)) M := by
  simpa only [S.descend_raysOut _ h] using! Sat.ReadsMod.descend hf (h x) (h y) (h 1)

lemma relax (hf : S.Display f M) (h : d ≤ e) : S.Display (f.relax h) M :=
  Sat.ReadsMod.relax hf h

lemma id : S.Display (Sat.id (S.slot x ps)) 1 := Sat.ReadsMod.id

lemma comp (hf : S.Display f M) (hg : S.Display g N) : S.Display (f.comp g) (N*M) :=
  Sat.ReadsMod.comp hf hg

lemma zero (hd : STw.Lit d) :
    S.Display (0 : Sat (S.slot x ps) (S.slot y ps) d) 0 := by
  obtain ⟨c,hc,h⟩ := hd
  refine Sat.ReadsMod.zero (p := c + (S.lamp x).d) (hc.add (S.lamp x).fog) ?_
  change _ ≤ _ + (c.val + _)
  rw [← add_assoc, add_right_comm d]
  exact le_add_of_nonneg_left (add_nonneg h (S.lamp y).d.2)

lemma add (hf : S.Display f M) (hf' : S.Display f' M') :
    S.Display (f+f') (M+M') := Sat.ReadsMod.add hf hf'

lemma zsmul (hf : S.Display f M) (z : ℤ) : S.Display (z • f) (z • M) :=
  Sat.ReadsMod.zsmul hf z

lemma nsmul (hf : S.Display f M) (n : ℕ) : S.Display (n • f) (n • M) := by
  simpa using hf.zsmul n

lemma neg (hf : S.Display f M) : S.Display (-f) (-M) := by simpa using hf.zsmul (-1)

lemma sub (hf : S.Display f M) (hf' : S.Display f' M') :
    S.Display (f-f') (M-M') := by simpa [sub_eq_add_neg] using hf.add hf'.neg

lemma sum {α : Type*} (t : Finset α) {f : α → Sat (S.slot x ps) (S.slot y ps) d}
    {M : α → Matrix y.ι x.ι (ZMod (p.val ^ S.n))}
    (h : ∀ i ∈ t, S.Display (f i) (M i)) (hd : STw.Lit d) :
    S.Display (∑ i ∈ t, f i) (∑ i ∈ t, M i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero hd
  | @insert a t ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Display

variable {f₀ : Sat (S.X x) (S.X y) d}

def DisplayX (S : Sense R p I) (f₀ : Sat (S.X x) (S.X y) d)
    (M : Matrix y.ι x.ι (ZMod (p.val ^ S.n))) : Prop :=
  f₀.ReadsMod (STw.fog p I) (S.lamp x).out (S.lamp y).out M

lemma displayX_iff :
    S.DisplayX f₀ M ↔ S.Display (x := x) (y := y) (ps := []) f₀ M := by
  unfold Display DisplayX
  rw [funext (S.raysOut_nil x), funext (S.raysOut_nil y)]

lemma DisplayX.qslot (hf : S.DisplayX f₀ M) : S.Display (f₀.qslot ps) M := by
  have h := (displayX_iff.mp hf).descend (S.restr_nil ps)
  rw [Sat.descend_nil] at h
  exact h

end Sense

/-! ## Tuning at labels

An atom is tuned on a slot to a tuple of Galois labels if the slot
imposes a test-zone appropriate for displaying the atom, in which
the matrix of that atom is constant (mod p^n) agreeing with its
matrix at the given label. The label itself need not be present
in the test-zone.

If this holds for all atoms of a ready operation, we have a display
on that slot at the given label.
-/

namespace WAtom

def Tuned (a : WAtom x y) (S : Sense R p I) (ps : List (Cut (STw p I)))
    (g : I → GQ) : Prop :=
  ∃ r : WZone I, S.Restr (r.scuts p) ps ∧ a.Steady p S.n r g

variable {a : WAtom x y} {g : I → GQ}

lemma Steady.tuned {r : WZone I} (h : a.Steady p S.n r g) (hr : S.Restr (r.scuts p) ps) :
    a.Tuned S ps g :=
  ⟨r,hr,h⟩

lemma Tuned.res (h : a.Tuned S ps g) (he : S.Restr ps qs) : a.Tuned S qs g :=
  h.imp fun _ ⟨hr,h⟩ => ⟨hr.trans he,h⟩

lemma Tuned.listens (h : a.Tuned S ps g) : S.Listens ps a.key :=
  let ⟨_,hr,h⟩ := h
  (S.listens_zone h.fits).res hr

lemma Tuned.display (h : a.Tuned S ps g) (ha : a.Ready S) :
    S.Display (a.eval S ps) (a.testMat p S.n (a.key.label g)) := by
  obtain ⟨_,hr,h⟩ := h
  rw [← ha.isEval.descend hr (S.listens_zone h.fits)]
  exact (ha.isEval.display h).descend hr

end WAtom

namespace WOp

omit [LinearOrder I] in
lemma WF.lit {f : WOp x y} (hf : f.WF) (p : Nat.Primes) :
    STw.Lit (STw.ofTT p f.cost) :=
  .of_twist (map_nonneg _ hf.twist_nonneg)

def Tuned (f : WOp x y) (S : Sense R p I) (ps : List (Cut (STw p I)))
    (g : I → GQ) : Prop :=
  f.All fun a => a.Tuned S ps g

variable {f : WOp x y} {k : WOp y z} {g : I → GQ}

@[simp] lemma tuned_atom (a : WAtom x y) :
    (atom a).Tuned S ps g ↔ a.Tuned S ps g := Iff.rfl

@[simp] lemma tuned_id : (id x).Tuned S ps g := trivial

@[simp] lemma tuned_comp :
    (f.comp k).Tuned S ps g ↔ f.Tuned S ps g ∧ k.Tuned S ps g := Iff.rfl

lemma Steady.tuned {r : WZone I} (h : f.Steady p S.n r g) (hr : S.Restr (r.scuts p) ps) :
    f.Tuned S ps g :=
  All.imp h fun _ ha => ha.tuned hr

lemma Single.tuned_glob (h : f.Single .glob) : f.Tuned S ps g :=
  h.steady_glob.tuned (r := .glob) (S.restr_nil _)

lemma Tuned.res (h : f.Tuned S ps g) (he : S.Restr ps qs) : f.Tuned S qs g :=
  All.imp h fun _ ha => ha.res he

lemma Tuned.listens (h : f.Tuned S ps g) : ∀ k ∈ f.keys, S.Listens ps k := by
  rw [← all_keys]
  exact All.imp h fun _ ha => ha.listens

lemma Tuned.heard (h : f.Tuned S ps g) (hf : f.Ready S) : f.Heard S ps :=
  ⟨hf,h.listens⟩

lemma Tuned.display (h : f.Tuned S ps g) (hf : f.Ready S) :
    S.Display (f.eval S ps) (f.testMat p S.n g) := by
  induction f with
  | atom a =>
    rw [eval_atom, testMat_atom]
    exact ((tuned_atom a).mp h).display ((ready_atom ..).mp hf)
  | id =>
    rw [eval_id, testMat_id]
    exact Sense.Display.id.relax _
  | comp f k ih jh =>
    obtain ⟨tf,tk⟩ := tuned_comp.mp h
    obtain ⟨hf,hk⟩ := (ready_comp ..).mp hf
    rw [eval_comp, testMat_comp]
    exact ((ih tf hf).comp (jh tk hk)).relax _

lemma Steady.display {r : WZone I} (h : f.Steady p S.n r g) (hf : f.Ready S) :
    S.Display (f.eval S (r.scuts p)) (f.testMat p S.n g) :=
  (h.tuned (S.restr_self _)).display hf

lemma Single.display_glob (h : f.Single .glob) (hf : f.Ready S) (g : I → GQ) :
    S.Display (f.eval S ps) (f.testMat p S.n g) :=
  h.tuned_glob.display hf

lemma Single.displayX_glob (h : f.Single .glob) (hf : f.Ready S) (g : I → GQ) :
    S.DisplayX (f.evalX S) (f.testMat p S.n g) :=
  Sense.displayX_iff.mpr (h.display_glob hf g)

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
