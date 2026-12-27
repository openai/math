module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Extract
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelEcho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Bias
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Supplies.Supply

/-!
# Height criteria for seed extraction

Sensor-only reading estimates. Extracting an ordinary certificate
from a projector in Dias. Height trimming criterion for suppliers
with zero differential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Germ
open P2 Log SharedCat Short ShelfSpot

variable {R : Realization} [R.World]
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit} {w : α → Wrd Unit}
variable {x y : OTb b Unit} {s m l t : Cut (Ctrl b.u ℝ)}

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {p : Boot C b B w}

lemma width_iheft {u : α → ℝ} (d : Ctrl u ℝ) : (iheft () d).width () = d := by
  rw [iheft_eq,width_heft_self]

lemma width_sub (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    (x - (iarch () t).val).width () = x.width () - t.val := by
  simp [iarch_eq]

omit [R.World] in
private lemma width_ord (k : Sonde R b B) :
    (SBase.ofOrd k.p (x.eval k.i)).width () = x.width () k.i := by
  rw [← Twist.width_eval]
  simp [Twist.width_def]

abbrev Works (w : α → Wrd Unit) (x : OTb b Unit) :=
  ∀ i, - (w i).margin Letter.lo () ≤ x.width () i

abbrev Holds (w : α → Wrd Unit) (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :=
  ∀ i, x.width () i + (w i).margin Letter.hi () ≤ t.val i

section
variable (R B)

lemma wireLit (h : Works w x) : Lit R B w x .nil := by
  intro k
  let y := SBase.ofOrd k.p (x.eval k.i)
  have hn : y.Null := by rintro ⟨⟩ ⟨⟩; simp
  apply (k.sense.frame (w k.i) 0).toInertia.concentrated (D := y)
  rw [hn.wideWith_iff,WW.bias_zero]
  rintro ⟨⟩
  dsimp [y]
  rw [width_ord k]; exact h k.i

lemma wire_repr (h : Works w x) (k : Sonde R b B) :
    (reps _).essImage (Wire R B w x k) :=
  (k.sense.isPMat _).repr (wireLit R B h k)

lemma pin_repr (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) (w : α → Wrd Unit) (k : Sonde R b B) :
    (reps _).essImage (Pin R B w x t k) :=
  ((k.sense.isPMat _).qslot ((safe t).regular R B k _)).repr (pinLit R B w x t k)

lemma wire_zero (h : ∀ i, x.width () i ≤ - (w i).margin Letter.hi ()) :
    IsZero (Wire R B w x) := by
  exact Pi.isZero_iff.mpr fun k =>
    let hn := (k.sense.frame (w k.i) 0).toInertia.ge_one_of_width
      (D := SBase.ofOrd k.p (x.eval k.i)) (i := ())
      (by rw [WW.bias_zero,width_ord k]; exact h k.i)
    ((CochainComplex.isGE_iff _ _).mp hn 0 (by decide)).isZero_homology.of_iso (Γzero _ _).symm

lemma read_mono (h : Holds w x t) : Mono (read R B w x t) := by
  have z : IsZero (Wire R B w (x - (iarch () t).val)) :=
    wire_zero R B (fun i => by
      rw [width_sub]
      change x.width () i - t.val i ≤ _
      linarith [h i])
  have a : Advance (x - (iarch () t).val) x t := ⟨sub_add_cancel ..⟩
  exact (a.exact R B w).mono_iff.mpr (z.eq_of_src ..)

lemma read_split (hw : Works w x) (h : Holds w x t) :
    IsSplitMono (read R B w x t) := by
  have (k : Sonde R b B) : IsSplitMono (read R B w x t k) := by
    have := (Pi.mono_iff _).mp (read_mono R B h) k
    exact Obj.splitMono (wire_repr R B hw k) (pin_repr R B x t w k) _
  exact IsSplitMono.mk' ⟨fun k => retraction (read R B w x t k),
    funext fun k => IsSplitMono.id (read R B w x t k)⟩

lemma heft_split {h : Ctrl b.u ℝ}
    (hw : ∀ i, - (w i).margin Letter.lo () ≤ h i)
    (ht : ∀ i, h i + (w i).margin Letter.hi () ≤ t.val i) :
    IsSplitMono (read R B w (iheft () h) t) :=
  read_split R B (by rwa [Works,width_iheft]) (by rwa [Holds,width_iheft])

lemma read_epi (h : ∀ i, t.val i ≤ x.width () i + (w i).margin Letter.lo ()) :
    Epi (read R B w x t) :=
  ((bar_cut (sub_add_cancel x _)).stripe.ses ((safe t).regular R B)
    (wireLit R B (fun i => by
      erw [width_sub x t]
      change _ ≤ x.width () i - t.val i
      linarith [h i]))).epi
end

/--
Extract a seed from a retraction in Dias. It suffices that
the composite with long reading lifts. Short compatibility
gives lifted split epimorphic reading at the short endpoint.

We first descend via the long marker and only then descend
splitting at the shorter markers: no split mono outside Dias
is required for the middle marker.
-/
lemma of_retract_mist (sm : s ≤ m) (ml : m ≤ l)
    (mono : IsSplitMono (read R B w x l))
    (r : (mist R b B).obj (Pin R B w x m) ⟶ (mist R b B).obj (Wire R B w x))
    (ret : (mist R b B).map (read R B w x m) ≫ r = 𝟙 _)
    (short : r ≫ (mist R b B).map (read R B w x s) =
      (mist R b B).map (snip R B w x sm))
    (lift : (p.rig x m).misty.Lift (p.rig x l).misty
      (r ≫ (mist R b B).map (read R B w x l))) :
    Nonempty (Cert p 0 x s m l) := by
  obtain ⟨u,hu,long⟩ := Rig.descend_mono (p.represented x l) _ mono
    ((mist R b B).map (snip R B w x ml) ≫ r)
    (by rw [Category.assoc]; exact (p.lse_snip x ml).misty.lift.comp lift)
    (by rw [← Category.assoc, ← Functor.map_comp, read_snip, ret])
  have lift_r := long.misty.lift_of_comp lift
  have readLift {t} (ht : t ≤ l) : u.Lift (p.rig x t) (read R B w x t) :=
    (long.lift.comp (p.lse_snip x ht).lift).congr (read_snip ..)

  refine of_split sm ml (Rig.descend_lse hu (p.represented x s) ?_)
    (Rig.descend_lsm hu (p.represented x m) ⟨(readLift ml).misty, _, lift_r, ret⟩) long.lift
  refine Rig.LSE.of_comp (f := r) ?_ lift_r (readLift (sm.trans ml)).misty
  rw [short]
  exact (p.lse_snip x sm).misty

lemma Cert.transfer {N : ModelPlan} {n' : ℕ∞} {D : Catalog R N n'} (q : Boot D b B w)
    {h : Ctrl b.u ℝ} {d : Baton w} (hw : Fixed w)
    (a : Cert p d (iheft () h) s m l) :
    Nonempty (Cert q d (iheft () h) s m l) :=
  of_retract a.sm a.ml _ a.ret a.short a.comm
    ((a.lift_r.comp a.lift_long).replace
      (Boot.lIso_heft hw p q h m) (Boot.lIso_heft hw p q h l))

/-- One seed at sufficiently high height. -/
def High (p : Boot C b B w) (c : α → ℝ) (lo hi A : ℝ) : Prop :=
  ∃ (h : Ctrl b.u ℝ) (s m l : Cut (Ctrl b.u ℝ)),
    (∀ i, A * Real.exp (c i) ≤ h i) ∧
    (∀ i, h i + lo * Real.exp (c i) ≤ s.val i) ∧
    (∀ i, m.val i ≤ h i + hi * Real.exp (c i)) ∧
    (∀ i, h i + A * Real.exp (c i) ≤ l.val i) ∧
    Nonempty (Cert p 0 (iheft () h) s m l)

lemma High.mono {c : α → ℝ} {lo hi A A' : ℝ}
    (h : High p c lo hi A) (he : A' ≤ A) : High p c lo hi A' :=
  let ⟨_,_,_,_,hw,hs,hm,hl,hc⟩ := h
  ⟨_,_,_,_,fun i => (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans (hw i),
    hs,hm,fun i => le_trans (by gcongr) (hl i),hc⟩

/-- Height criterion: may choose a convenient catalog for each request,
and only need seeds at sufficiently high height. -/
lemma Supplies.of_high {U : AxBlock ℝ Unit → Prop} {w : ℝ → Wrd Unit} {lo hi : ℝ}
    (high : ∀ {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit},
      b.Light → (∀ i, U (B i)) →
      ∀ {c}, Bound.Lin b.u c →
        ∃ (M : ModelPlan) (n : ℕ∞) (C : Catalog R M n) (p : Boot C b B (fun i => w (c i))),
          ∀ A : ℝ, 0 ≤ A → High p c lo hi A) :
    Supplies R U w (fun _ => 0) lo hi := by
  refine Supplies.iff_zero.mpr ?_
  intro α b B hb hB c hc h s m l r hw _ _ _ q
  obtain ⟨_,_,_,p,hp⟩ := high hb hB hc
  have hh : Nonempty (Cert p 0 (iheft () h) s m l) :=
    r.of_high (fun A => (hp (max A 0) (le_max_right ..)).mono (le_max_left ..))
  exact hh.some.transfer q hw

end BSD.P4.Germ

end OAI.NumberTheory.BirchSwinnertonDyer
