module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Use
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Offers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Retract criterion for seeds

To give a seed it suffices to give a sensed retraction from the middle
marker to the wire, preserving short readings and commuting with a
designated endomorphism. Only its composite with reading through the long
marker needs to lift.

Alternatively, with zero endomorphism, provide rigged wire with liftable
long reading, split monic at middle marker and split epic at short,
splittings liftable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4

open P2

namespace Rig

variable {A D : Type*} [Category* A] [Category* D] {F : A ⥤ D}
variable {X Y : D} {i : X ⟶ Y} {r : Y ⟶ X}

lemma exists_retract [IsIdempotentComplete A] {u : Rig F Y}
    (inj : Function.Injective (u.ap u)) (eq : i ≫ r = 𝟙 X)
    (hl : u.Lift u (r ≫ i)) :
    ∃ v : Rig F X, v.Lift u i ∧ u.Lift v r ∧ Nonempty (Retract v.rep u.rep) := by
  obtain ⟨e,he⟩ := hl
  have idem : e ≫ e = e := inj (by rw [ap_comp, he, Category.assoc, reassoc_of% eq])

  obtain ⟨Z,a,b,hab,hba⟩ := IsIdempotentComplete.idempotents_split u.rep e idem
  let w := taut F Z
  let f : F.obj Z ⟶ Y := w.ap u a
  let g : Y ⟶ F.obj Z := u.ap w b
  have fg : f ≫ g = 𝟙 _ := by dsimp only [f,g]; erw [← ap_comp, hab, ap_id]
  have gf : g ≫ f = r ≫ i := by dsimp only [f,g]; erw [← ap_comp, hba, he]
  let e : F.obj Z ≅ X := {
    hom := f ≫ r
    inv := i ≫ g
    hom_inv_id := by rw [Category.assoc, ← reassoc_of% gf, fg, Category.comp_id, fg]
    inv_hom_id := by rw [Category.assoc, reassoc_of% gf, eq, Category.comp_id, eq]
  }
  let v := w.trans e
  refine ⟨v, ?_, ?_, ⟨a,b,hab⟩⟩
  · refine ((w.lIso_trans e).inv.comp (w.lift_ap u a)).congr ?_
    change (i ≫ g) ≫ f = i
    rw [Category.assoc, gf, reassoc_of% eq]
  · refine ((u.lift_ap w b).comp (w.lIso_trans e).hom).congr ?_
    change g ≫ f ≫ r = r
    rw [reassoc_of% gf, eq, Category.comp_id]

lemma Represented.retract [Preadditive A] [IsIdempotentComplete A]
    {F : Obj A ⥤ D} [(reps A ⋙ F).Faithful] {u : Rig F Y}
    (hu : u.Represented) (eq : i ≫ r = 𝟙 X)
    (hl : u.Lift u (r ≫ i)) :
    ∃ v : Rig F X, v.Lift u i ∧ u.Lift v r ∧ v.Represented := by
  obtain ⟨v,hi,hr,⟨k⟩⟩ := exists_retract (hu.ap_injective hu) eq hl
  exact ⟨v,hi,hr,ObjectProperty.IsStableUnderRetracts.of_retract (P := (reps A).essImage) k hu⟩

end Rig

namespace Germ

open P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {x y : OTb b Unit} {s m l t : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}

variable {d : Baton w}

lemma of_retract (sm : s ≤ m) (ml : m ≤ l)
    (r : Pin R B w x m ⟶ Wire R B w x)
    (ret : read R B w x m ≫ r = 𝟙 _)
    (short : r ≫ read R B w x s = snip R B w x sm)
    (comm : r ≫ d.onWire R B x = d.onPin R B x m ≫ r)
    (lift : (p.rig x m).Lift (p.rig x l) (r ≫ read R B w x l)) :
    Nonempty (Cert p d x s m l) := by
  have hl := lift.comp (p.lse_snip x ml).lift
  rw [Category.assoc, read_snip] at hl
  obtain ⟨v,hi,hr,hv⟩ := (p.represented x m).retract ret hl
  exact ⟨{
    sm := sm
    ml := ml
    rig := v
    represented := hv
    lift_long := (hi.comp lift).congr ((reassoc_of% ret) _)
    r := r
    lift_r := hr
    ret := ret
    short := short
    comm := comm
  }⟩

lemma of_retract_zero (sm : s ≤ m) (ml : m ≤ l)
    (r : Pin R B w x m ⟶ Wire R B w x)
    (ret : read R B w x m ≫ r = 𝟙 _)
    (short : r ≫ read R B w x s = snip R B w x sm)
    (lift : (p.rig x m).Lift (p.rig x l) (r ≫ read R B w x l)) :
    Nonempty (Cert p 0 x s m l) :=
  of_retract sm ml r ret short
    (by simp [Baton.onWire, Baton.onPin]) lift

lemma of_split (sm : s ≤ m) (ml : m ≤ l)
    {u : Rig (saw R b B) (Wire R B w x)}
    (short : u.LSE (p.rig x s) (read R B w x s))
    (mid : u.LSM (p.rig x m) (read R B w x m))
    (long : u.Lift (p.rig x l) (read R B w x l)) :
    Nonempty (Cert p 0 x s m l) := by
  obtain ⟨t,ht,et⟩ := short.exists_sec
  obtain ⟨r,hr,er⟩ := mid.exists_ret
  refine of_retract_zero sm ml
    (r + (snip R B w x sm - r ≫ read R B w x s) ≫ t) ?_ ?_ ?_
  · simp [Preadditive.comp_add, er, ← Category.assoc,
      Preadditive.comp_sub]
  · simp [Preadditive.add_comp, et]
  · exact (hr.add (((p.lse_snip x sm).lift.sub (hr.comp short.lift)).comp ht)).comp long

/-- Align arch heights; at the same physical left edge of the shorter
marker the taller marker has an additional prefix of duration q. -/
structure Advance (x y : OTb b Unit) (q : Cut (Ctrl b.u ℝ)) : Prop where
  add : x + (iarch () q).val = y

namespace Advance

variable {q : Cut (Ctrl b.u ℝ)} (h : Advance x y q)
include h

section

variable (R B w)

def up : Wire R B w x ⟶ Wire R B w y :=
  (seats R B w).hop (bar_cut h.add).first

instance : Mono (h.up R B w) :=
  (bar_cut h.add).stripe.mono ((safe _).regular R B) w

lemma exact : ExactPair (h.up R B w) (read R B w y q) :=
  (bar_cut h.add).stripe.exact ((safe _).regular R B) w

def tail (s : Cut (Ctrl b.u ℝ)) : Pin R B w x s ⟶ Pin R B w y (s+q) :=
  (seats R B w).hop (bar_tail h.add rfl).first

instance (s : Cut (Ctrl b.u ℝ)) : Mono (h.tail R B w s) :=
  (bar_tail h.add rfl).stripe.mono ((safe _).regular R B) w

lemma exact_tail (s : Cut (Ctrl b.u ℝ)) :
    ExactPair (h.tail R B w s) (snip R B w y (show q ≤ s+q from le_add_self)) :=
  (bar_tail h.add rfl).stripe.exact ((safe _).regular R B) w

@[reassoc]
lemma square (s : Cut (Ctrl b.u ℝ)) :
    read R B w x s ≫ h.tail R B w s = h.up R B w ≫ read R B w y (s+q) := by
  simp [read, tail, up]

@[reassoc]
lemma square_snip (he : s ≤ t) :
    snip R B w x he ≫ h.tail R B w s =
      h.tail R B w t ≫ snip R B w y (add_le_add_left he q) := by
  simp [snip, tail]

end

section
variable (R B) (d : Baton w)

@[reassoc]
lemma comm_up :
    h.up R B w ≫ d.onWire R B y = d.onWire R B x ≫ h.up R B w :=
  d.step (ShelfSpot.step R B (bar_cut h.add).first)

@[reassoc]
lemma comm_tail (s : Cut (Ctrl b.u ℝ)) :
    h.tail R B w s ≫ d.onPin R B y (s+q) =
      d.onPin R B x s ≫ h.tail R B w s :=
  d.step (ShelfSpot.step R B (bar_tail h.add rfl).first)

end

lemma lsm (p : Boot C b B w) (s : Cut (Ctrl b.u ℝ)) :
    (p.rig x s).LSM (p.rig y (s+q)) (h.tail R B w s) :=
  (p.split (bar_tail h.add rfl).stripe).1

lemma trim (a : Cert p d y (s+q) (m+q) (l+q)) :
    Nonempty (Cert p d x s m l) := by
  have he : (h.tail R B w m ≫ a.r) ≫ read R B w y q = 0 := by
    rw [Category.assoc, a.prefix_read le_add_self]
    exact (h.exact_tail R B w m).1
  let r := (h.exact R B w).lift _ he
  have hr : r ≫ h.up R B w = h.tail R B w m ≫ a.r := ExactPair.lift_f ..
  apply of_retract ((add_le_add_iff_right q).mp a.sm)
    ((add_le_add_iff_right q).mp a.ml) r
  · rw [← cancel_mono (h.up R B w)]
    simp [hr, square_assoc, a.ret]
  · rw [← cancel_mono (h.tail R B w s)]
    rw [Category.assoc, square, ← Category.assoc, hr, Category.assoc, a.short, square_snip]
  · rw [← cancel_mono (h.up R B w)]
    rw [Category.assoc, ← comm_up, ← Category.assoc, hr]
    simp [a.comm, hr, comm_tail_assoc]
  · apply (h.lsm p l).lift_of_comp
    rw [Category.assoc, square, ← Category.assoc, hr, Category.assoc]
    exact (h.lsm p m).lift.comp (a.lift_r.comp a.lift_long)

end Advance

variable {lo hi : ℝ} {c : α → ℝ}

/-- To deliver certificates over a range, it suffices to produce
certificates at sufficiently high arch heights. Endpoints are
duration minus height; constants here are in units of the physical
scale exp(c i). -/
lemma Range.of_high {h : Ctrl b.u ℝ} (r : Range lo hi c h s m l)
    (high : ∀ A : ℝ,
      ∃ (x : Ctrl b.u ℝ) (s' m' l' : Cut (Ctrl b.u ℝ)),
        (∀ i, A * Real.exp (c i) ≤ x i) ∧
        (∀ i, x i + lo * Real.exp (c i) ≤ s'.val i) ∧
        (∀ i, m'.val i ≤ x i + hi * Real.exp (c i)) ∧
        (∀ i, x i + A * Real.exp (c i) ≤ l'.val i) ∧
        Nonempty (Cert p d (iheft () x) s' m' l')) :
    Nonempty (Cert p d (iheft () h) s m l) := by
  obtain ⟨J,hJ⟩ := r.bound
  obtain ⟨K,hK⟩ := r.upper
  obtain ⟨x,s',m',l',hx,hs,hm,hl,⟨a⟩⟩ := high (max K (J + lo))
  have hle : h ≤ x := fun i =>
    (hK i).trans ((mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le).trans (hx i))
  let q : Cut (Ctrl b.u ℝ) := ⟨x-h, sub_nonneg.mpr hle⟩

  have adv : Advance (b:=b) (iheft () h) (iheft () x) q :=
    ⟨by rw [iheft_eq, iheft_eq, iarch_eq, val_archMark, ← map_add]
        exact congrArg _ (add_sub_cancel h x)⟩
  apply adv.trim (a.weaken _ _ _ (add_le_add_left r.ml q))
  · intro i
    change s.val i + (x i - h i) ≤ _
    linarith [r.short i,hs i]
  · intro i
    change _ ≤ m.val i + (x i - h i)
    linarith [r.detect i,hm i]
  · intro i
    change l.val i + (x i - h i) ≤ _
    have hmax := mul_le_mul_of_nonneg_right (le_max_right K (J + lo)) (Real.exp_pos (c i)).le
    linarith [r.lower i,hJ i,hl i]

end Germ
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
