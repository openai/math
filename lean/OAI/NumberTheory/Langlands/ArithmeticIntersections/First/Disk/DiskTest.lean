module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk

/-!
# A PP test

A subobject tagged by U ⊔ project V is the intersection of the U
subobject and the inverse image of the V subobject under the dual
arrow. No rank asymptotics or length calculation needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk
open Meters Digit EN Arrows Arrows.Scene Filter

variable [Fire] {o : OrdFrame} {p : Nat.Primes} (L : Disk o p)
  {a b : ℝ}

lemma mark_range {A : ALab o.kit} (w : o.plan.Wire A)
    {z : Em L.G A} {x : Sb (L.seg a b w.row)}
    (lo : 0 ≤ z) (hi : z ≤ L.mark w x) (hab : a ≤ b) :
    ∃ y, L.mark (a := a) (b := b) w y = z := by
  apply L.onto_mark w hab
  refine ⟨sub_nonneg.mpr hab, ?_, ?_⟩
  · change Em.c _ _ 0 ≤ z
    rwa [Em.c_zero]
  · change z ≤ Em.c ..
    have := hi.trans ((L.mark_le w).mpr le_top)
    rwa [mark, Lens.readWire_top, max_eq_right hab, Em.shift_eq, Em.translate_c,
      ← sub_eq_add_neg] at this

variable (D E : o.replica)
  (f : ∀ i, D.seq i →+ E.seq i) (g : ALab.Approx o.plan.N D.obj E.obj)
  (hr : D.obj.lab.Reps E.obj.lab g.toMap (fun i => f i))
  {U : OShell p (fun i => D.seq i)}
  {V : OShell p (fun i => E.seq i)}

section
variable [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)]
    (m : L.Valid) (hu : o.digitScale.Valid U) (hv : o.digitScale.Valid V)

local notation "T" => U.project f ⊔ V
local notation "R" => fun i => AddEquiv.toAddMonoidHom (addRightEquiv (f i))

omit [Fire] [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] in
private lemma shell :
    (U.direct V).project (R) ⊔ U.direct V = U.direct (T) :=
  funext fun _ => sup_project_shear (fun _ _ => rfl) _ _

include hu hv

private lemma sumvalid : o.digitScale.Valid (T) := by
  have hd := hu.direct hv
  have hp := hd.project (OrdinaryModel.Valid.surj_shear D E (f := f))
  have hs := hp.sup hd
  rw [shell] at hs
  have eq : (U.direct (T)).right = (T) := funext fun _ => direct_right ..
  exact eq ▸ hs.right

include m hr

private lemma meet :
    let x := (m.emulates D).em hu
    let y := (m.emulates E).em hv
    let z := (m.emulates E).em (sumvalid D E f hu hv)
    (x.pair y).act L.hr (approxShear g) ⊓ x.pair y = x.pair z := by
  dsimp only
  rw [← m.em_direct D E hu hv]
  have hd := hu.direct hv
  have hp := hd.project (OrdinaryModel.Valid.surj_shear D E (f := f))
  let r := m.emulates (D.prod E)
  have e : (r.em hd).act L.hr (approxShear g) = r.em hp :=
    Em.ext (m.push_shear D E hr hd).symm
  rw [e, ← r.em_sup hp hd, ← m.em_direct D E hu]
  exact Em.ext (congrArg (L.M.read _) (shell ..))

private lemma universal (y : Em L.G E.obj) :
    y ≤ (m.emulates E).em (sumvalid D E f hu hv) ↔
      y ≤ (m.emulates E).em hv ∧ Emit E.obj g.toMap (L.M.read D U) y.state := by
  constructor
  · intro hy
    exact ⟨hy.trans ((m.emulates E).antitone _ _ le_sup_right),
      (m.emit D E hr hu (sumvalid D E f hu hv)
        (.of_forall fun _ _ _ => le_sup_left)).trans_id hy⟩
  · rintro ⟨hy,e⟩
    let x := (m.emulates D).em hu
    let z := (m.emulates E).em (sumvalid D E f hu hv)
    have eh : (x.pair y).act L.hr (approxShear g) = x.pair y := Em.ext e
    have hl := Em.pair_mono (le_refl x) hy
    have hz : x.pair y ≤ x.pair z := by
      refine le_trans (le_inf ?_ hl) (meet L D E f g hr m hu hv).le
      exact eh.ge.trans ((Em.action L.hr (approxShear g)).monotone hl)
    exact ((x.pair_inr z).trans_id hz).trans (x.pair_snd y)

end

variable {L D E}
  {x : Sb (L.seg a b (o.wire D.obj).row)} {y : Sb (L.seg a b (o.wire E.obj).row)}

local notation "wD" => o.wire D.obj
local notation "wE" => o.wire E.obj

include hr

lemma Tag.test (hx : L.Tag D x U) (hy : L.Tag E y V)
    (hl : ∀ᶠ i in o.U.f, ∀ t ∈ slit p, U.project f i t ≤ V i t) :
    ((L.seg a b).map ((wD).dual wE g)).push y ≤ x := by
  have := hx.power
  have := hy.power
  rw [L.test, hx.state, hy.state]
  exact hx.ready.emit D E hr hx.valid hy.valid hl

lemma Tag.intersect (hx : L.Tag D x U) (hy : L.Tag E y V) (hab : a ≤ b) :
    L.Tag E (y ⊓ ((L.seg a b).map ((wD).dual wE g)).pull x) (V ⊔ U.project f) := by
  have := hx.power
  have := hy.power
  have ht := sumvalid D E f hx.valid hy.valid
  let z := (hx.ready.emulates E).em ht
  have ub := universal L D E f g hr hx.ready hx.valid hy.valid
  let q := y ⊓ ((L.seg a b).map ((wD).dual wE g)).pull x
  have key (t) : L.mark wE t ≤ z ↔ t ≤ q := by
    dsimp only [z,q]
    rw [ub, ← hy.em, L.mark_le, le_inf_iff, ← Mor.push_le_iff, L.test, hx.state]
  have lo : 0 ≤ z := by
    rw [← L.mark_bot wE (a:=a) (b:=b)]
    exact (key _).mpr bot_le
  have hi : z ≤ L.mark wE y := by
    rw [hy.em]
    exact ((ub z).mp le_rfl).1
  obtain ⟨t,et⟩ := L.mark_range wE lo hi hab
  have e : L.mark wE q = z :=
    le_antisymm ((key q).mpr le_rfl)
      (et.ge.trans ((L.mark_le wE).mpr ((key t).mp et.le)))
  rw [sup_comm]
  exact ⟨hx.ready,hy.power,ht, congrArg Em.state e⟩

lemma Tag.ker (hy : L.Tag E y V) (hp : ∀ i, PPower p (D.seq i)) (hab : a ≤ b) :
    L.Tag E (y ⊓ ((L.seg a b).map ((wD).dual wE g)).ker)
      (V ⊔ (o.digit p D).std.project f) := by
  rw [← Mor.pull_bot]
  exact Tag.intersect f g hr (L.tag_bot D hy.ready hp) hy hab

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk
