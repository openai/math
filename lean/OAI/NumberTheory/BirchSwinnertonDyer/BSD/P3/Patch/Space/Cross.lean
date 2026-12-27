module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.WindowAction

/-!
# Cross-window intertwining

A map between completions on one axis respecting window operators on a
possibly different axis. This can be tested over the first completion of
any finite level at the second axis. Thus e.g. one can divide out shifts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {a b : Cut T} {ps qs : List (Cut T)} {m n : ℕ}

/-- Window map. -/
abbrev WMap (X : Space.{u} C T) (Y : Space.{v} C T) (a : Cut T) :=
  Map (X.compAt a) (Y.compAt a)

theorem surjective_compAt_π (X : Space C T) (a ps) :
    Surjective ((X.π ps).compAt a) :=
  Map.surjective_compAt (X.surjective_π ps) a

namespace Map

/-- Restrict to a window map over a slot. -/
def wslot (f : WMap X Y a) (ps) : WMap (X.slot ps) (Y.slot ps) a :=
  ((X.π ps).compAt a).desc (X.surjective_compAt_π a ps)
    (((Y.π ps).compAt a).comp f) (by
      intro x hx
      apply comp_ext
      intro n
      have hs := (((X.isSlot_π ps).map_slot [n • a]).comp (X.isSlot_ev a n))
      have ht := (((Y.isSlot_π ps).map_slot [n • a]).comp (Y.isSlot_ev a n))
      have he := congrArg ((X.slot ps).ev a n) hx
      rw [ev_compAt, map_zero] at he
      rw [comp_apply, ev_compAt, map_zero]
      exact (ht.ker _).mpr (f.rel_mem ((hs.ker _).mp he)))

@[simp] theorem wslot_π (f : WMap X Y a) (ps x) :
    f.wslot ps ((X.π ps).compAt a x) = (Y.π ps).compAt a (f x) := desc_apply ..

theorem Degree.wslot {d} {f : WMap X Y a} (hd : f.Degree d) (ps) :
    (f.wslot ps).Degree d := by
  apply ((X.degree_π ps).compAt a).cancel_surjective_zero (X.surjective_compAt_π a ps)
  rw [show (f.wslot ps).comp ((X.π ps).compAt a) = ((Y.π ps).compAt a).comp f
    from ext (f.wslot_π ps)]
  exact ((Y.degree_π ps).compAt a).zero_comp hd

theorem wslot_comp (g : WMap Y Z a) (f : WMap X Y a) (ps) :
    (g.comp f).wslot ps = (g.wslot ps).comp (f.wslot ps) := by
  ext x; obtain ⟨x, rfl⟩ := X.surjective_compAt_π a ps x; simp

@[simp] theorem wslot_id (X : Space C T) (a ps) :
    (Map.id (X.compAt a)).wslot ps = Map.id _ := by
  ext x; obtain ⟨x, rfl⟩ := X.surjective_compAt_π a ps x; simp

@[simp] theorem wslot_zero (ps) : (0 : WMap X Y a).wslot ps = 0 := by
  ext x; obtain ⟨x, rfl⟩ := X.surjective_compAt_π a ps x; simp

theorem wslot_add (f g : WMap X Y a) (ps) :
    (f + g).wslot ps = f.wslot ps + g.wslot ps := by
  ext x; obtain ⟨x, rfl⟩ := X.surjective_compAt_π a ps x; simp

theorem wslot_eq (f : X.WOp a) (ps) :
    f.wslot ps = (X.isSlot_π ps).restrict a f := rfl

@[simp] theorem wslot_shift (X : Space C T) (a b ps) :
    ((X.compAt a).shift b).wslot ps = ((X.slot ps).compAt a).shift b :=
  (X.isSlot_π ps).restrict_shift a b

theorem wslot_compAt (f : Map X Y) (a ps) :
    (f.compAt a).wslot ps = (f.slot ps).compAt a := by
  ext x
  obtain ⟨x, rfl⟩ := X.surjective_compAt_π a ps x
  have he := ext (f.slot_π ps) (g := (Y.π ps).comp f)
    (f := (f.slot ps).comp (X.π ps))
  rw [wslot_π, ← comp_apply, ← compAt_comp, ← he, compAt_comp, comp_apply]

theorem bijective_wslot {f : WMap X Y a} (hb : Bijective f) (ps) :
    Bijective (f.wslot ps) := by
  constructor
  · have he : (f.inverse hb).comp f = Map.id _ := ext (f.inverse_apply hb)
    have hh := wslot_comp (f.inverse hb) f ps
    rw [he, wslot_id] at hh
    exact (show LeftInverse ((f.inverse hb).wslot ps) (f.wslot ps) from congr_fun hh.symm).injective
  · intro y
    obtain ⟨y, rfl⟩ := Y.surjective_compAt_π a ps y
    obtain ⟨x, rfl⟩ := hb.2 y
    exact ⟨_, wslot_π ..⟩

end Map

/-- Window map intertwines operators on another axis. -/
def WCross (f : WMap X Y a) (g : X.WOp b) (h : Y.WOp b) : Prop :=
  ∀ (m : ℕ) x, f.wslot [m • b] ((X.opEv b m g).compAt a x) =
    (Y.opEv b m h).compAt a (f.wslot [m • b] x)

theorem WComm.cross {f : X.WOp a} {g : X.WOp b} (h : WComm f g) : WCross f g g := by
  intro m x
  apply comp_ext; intro n
  let s := X.isSlot_π [m • b]
  let t := (X.slot [m • b]).isSlot_π [n • a]
  let u := t.comp s
  have ha := u.shift (a := n • a) (by simp)
  have hb := u.shift (a := m • b) (by simp)
  have he : (X.opEv b m g).slot [n • a] = u.eval (complete_of_killed hb) g := by
    ext y
    obtain ⟨z, rfl⟩ := t.surjective y
    rw [Map.slot_π, ← IsSlot.eval_π]
    exact s.eval_factor u _ _ _ (fun _ => rfl) g z
  rw [← opEv_ev, Map.ev_compAt, Map.ev_compAt, ← opEv_ev, he, ← IsSlot.eval_π,
    Map.wslot_eq, IsSlot.eval_restrict]
  exact Map.congr_fun (h.eval u ha hb).eq _

private theorem eval_via {u : Map X Z} (s : IsSlot ps u)
    (ha : Z.Complete a) (hb : Z.shift (m • b) = 0) (g : X.WOp b) :
    ∃ v : Map ((X.slot [m • b]).compAt a) Z,
      (∀ x, v ((X.π [m • b]).compAt a x) = ha.desc u x) ∧
      (∀ x, v ((X.opEv b m g).compAt a x) = s.eval (complete_of_killed hb) g (v x)) := by
  let t := X.isSlot_π [m • b]
  let w := t.desc u (by
    intro c hc x
    rw [u.map_shift, List.mem_singleton.mp hc, hb]; rfl)
  have hw (x) : w (X.π [m • b] x) = u x := IsSlot.desc_apply ..
  refine ⟨ha.desc w, fun x => ?_, fun x => ?_⟩
  · rw [← Map.comp_apply]
    exact Map.congr_fun (ha.separated.hom_ext (fun _ => by simp [hw])) x
  · rw [← Map.comp_apply, ← Map.comp_apply]
    refine Map.congr_fun (ha.separated.hom_ext fun y => ?_) x
    rw [Map.comp_apply, Map.compAt_toComp, Map.comp_apply, Complete.desc_toComp,
      Complete.desc_toComp, ← IsSlot.eval_π]
    exact t.eval_factor s _ _ w hw g y

namespace WCross

variable {f : WMap X Y a} {g : X.WOp b} {h : Y.WOp b}

theorem eval {V : Space C T} {u : Map X Z} {v : Map Y V}
    (hf : WCross f g h) (s : IsSlot ps u) (t : IsSlot qs v)
    (ha : Z.Complete a) (ha' : V.Complete a)
    (hb : Z.shift (m • b) = 0) (hb' : V.shift (m • b) = 0)
    (F : Map Z V) (hF : ∀ x, F (ha.desc u x) = ha'.desc v (f x)) (z) :
    F (s.eval (complete_of_killed hb) g z) = t.eval (complete_of_killed hb') h (F z) := by
  obtain ⟨p, php, phe⟩ := eval_via s ha hb g
  obtain ⟨q, qhp, qhe⟩ := eval_via t ha' hb' h
  have he x : F (p x) = q (f.wslot [m • b] x) := by
    obtain ⟨x, rfl⟩ := X.surjective_compAt_π _ _ x
    rw [php, hF, Map.wslot_π, qhp]
  obtain ⟨x, rfl⟩ := (s.stable_desc ha).surjective z
  rw [← php, ← phe, he, he, hf m, qhe]

theorem comm {f : X.WOp a} (hf : WCross f g g) : WComm f g := by
  intro n m s
  have hb := s.shift (a := m • b) (by simp)
  have ha := s.complete_mem (a := a) n (by simp)
  exact Map.ext (hf.eval s s ha ha hb hb _ (s.eval_desc ha f))

theorem zero (a) (g : X.WOp b) (h : Y.WOp b) : WCross (0 : WMap X Y a) g h := by
  intro n x
  simp

theorem add {f' : WMap X Y a} (hf : WCross f g h) (hf' : WCross f' g h) :
    WCross (f + f') g h := by
  intro n x
  simp [Map.wslot_add, hf n, hf' n]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → WMap X Y a}
    (hf : ∀ i ∈ s, WCross (f i) g h) : WCross (∑ i ∈ s, f i) g h :=
  Finset.sum_induction f (fun z => WCross z g h) (fun _ _ => add) (zero a g h) hf

theorem comp {f' : WMap Y Z a} {k : Z.WOp b}
    (hf' : WCross f' h k) (hf : WCross f g h) : WCross (f'.comp f) g k := by
  intro n x
  rw [Map.wslot_comp, Map.comp_apply, Map.comp_apply, hf n, hf' n]

theorem shift (a c) (g : X.WOp b) : WCross ((X.compAt a).shift c) g g := by
  intro n x
  rw [Map.wslot_shift, Map.map_shift]

theorem of_comp {f' : WMap Y Z a} {k : Z.WOp b}
    (hf' : WCross f' h k) (hi : ∀ m : ℕ, Injective (f'.wslot [m • b]))
    (hc : WCross (f'.comp f) g k) : WCross f g h := by
  intro m x
  apply hi m
  rw [hf' m]
  simpa only [Map.wslot_comp, Map.comp_apply] using hc m x

theorem inverse (hf : WCross f g h) (hb : Bijective f) :
    WCross (f.inverse hb) h g := by
  apply hf.of_comp (fun _ => (Map.bijective_wslot hb _).1)
  rw [show f.comp (f.inverse hb) = Map.id _ from Map.ext (f.apply_inverse hb)]
  intro n x; simp

theorem of_shift {n : ℕ} (hi : ∀ m : ℕ, Injective ((Y.slot [m • b]).shift a))
    (hf : WCross (((Y.compAt a).shift (n • a)).comp f) g h) :
    WCross f g h := by
  apply (shift a (n • a) h).of_comp _ hf
  intro m
  rw [Map.wslot_shift]
  exact injective_shift_nsmul (injective_shift_compAt (hi m)) n

theorem compAt {f : Map X Y} (hf : ∀ x, f.compAt b (g x) = h (f.compAt b x)) (a) :
    WCross (f.compAt a) g h := by
  intro m x
  have he : (f.slot [m • b]).comp (X.opEv b m g) = (Y.opEv b m h).comp (f.slot [m • b]) := by
    ext y
    obtain ⟨y, rfl⟩ := X.surjective_ev b m y
    simp only [Map.comp_apply, opEv_ev, ← Map.ev_compAt, hf]
  rw [Map.wslot_compAt, ← Map.comp_apply, ← Map.compAt_comp, he, Map.compAt_comp]
  rfl

end WCross

theorem wslot_op (g : X.WOp a) (m : ℕ) :
    g.wslot [m • a] = (X.opEv a m g).compAt a := by
  have he : (X.π [m • a]).compAt a = ((X.slot [m • a]).toComp a).comp (X.ev a m) :=
    ((X.slot _).complete_compAt a).separated.hom_ext (fun x => by simp)
  ext x
  obtain ⟨x, rfl⟩ := X.surjective_compAt_π _ _ x
  rw [Map.wslot_π, he, Map.comp_apply, Map.comp_apply, Map.compAt_toComp, opEv_ev]

theorem WCross.same {f : WMap X Y a} {g : X.WOp a} {h : Y.WOp a}
    (hf : ∀ x, f (g x) = h (f x)) : WCross f g h := by
  intro m x
  have he : f.comp g = h.comp f := Map.ext hf
  rw [← wslot_op, ← wslot_op, ← Map.comp_apply, ← Map.wslot_comp, he, Map.wslot_comp]
  rfl

namespace WComm

variable {f f' : X.WOp a} {g : X.WOp b}

theorem mul (hf : WComm f g) (hf' : WComm f' g) : WComm (f * f') g :=
  (hf.cross.comp hf'.cross).comm

theorem inverse (hf : WComm f g) (hb : Bijective f) : WComm (f.inverse hb) g :=
  (hf.cross.inverse hb).comm

theorem shift (a c) (g : X.WOp b) : WComm ((X.compAt a).shift c) g :=
  (WCross.shift a c g).comm

theorem of_shift {n : ℕ} (hi : ∀ m : ℕ, Injective ((X.slot [m • b]).shift a))
    (hf : WComm ((X.compAt a).shift (n • a) * f) g) : WComm f g :=
  (WCross.of_shift hi hf.cross).comm

theorem same (he : Commute f f') : WComm f f' :=
  (WCross.same (f := f) (g := f') (h := f') (Map.congr_fun he.eq)).comm

end WComm

namespace WAct

theorem joint_self {R : Type*} [CommSemiring R] (w : WAct X a R) : w.Joint w :=
  fun r s => .same (by show _ * _ = _ * _; rw [← map_mul, ← map_mul, mul_comm])

variable {R S : Type*} [Semiring R] [Semiring S]
variable {u : WAct X a R} {v : WAct X b S}
variable {u' : WAct Y a R} {v' : WAct Y b S}

theorem Joint.reflect_many {ι : Type*} {f : ι → Map X Y} (h : u'.Joint v')
    (hu : ∀ i, u.Respects u' (f i)) (hv : ∀ i, v.Respects v' (f i))
    (hi : ∀ (n m : ℕ) (x y), (∀ i, (f i).slot [n • a, m • b] x = (f i).slot _ y) → x = y) :
    u.Joint v := by
  intro r s n m p
  let q := Y.isSlot_π [n • a, m • b]
  apply Map.ext; intro x
  rw [Map.mul_apply, Map.mul_apply]
  apply hi; intro i
  have ea := p.eval_nat q (p.complete_mem n (by simp)) (q.complete_mem n (by simp))
    (f i) _ ((f i).slot_π _) _ _ (hu i r)
  have eb := p.eval_nat q (p.complete_mem m (by simp)) (q.complete_mem m (by simp))
    (f i) _ ((f i).slot_π _) _ _ (hv i s)
  rw [ea, eb, eb, ea]
  exact Map.congr_fun (h r s n m).eq _

theorem Joint.reflect {f : Map X Y} (h : u'.Joint v')
    (hu : u.Respects u' f) (hv : v.Respects v' f)
    (hi : ∀ n m : ℕ, Injective (f.slot [n • a, m • b])) :
    u.Joint v :=
  h.reflect_many (f := fun _ : Unit => f) (fun _ => hu) (fun _ => hv)
    (fun _ _ _ _ he => hi _ _ (he ()))

theorem Joint.cross {f : WMap X Y a} (h : u'.Joint v') (hb : Bijective f)
    (hu : ∀ r x, f (u.act r x) = u'.act r (f x))
    (hv : ∀ s, WCross f (v.act s) (v'.act s)) : u.Joint v := by
  intro r s
  apply WCross.comm
  apply (hv s).of_comp (fun _ => (Map.bijective_wslot hb _).1)
  rw [show f.comp (u.act r) = (u'.act r).comp f from Map.ext (hu r)]
  exact (h r s).cross.comp (hv s)

end WAct
end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
