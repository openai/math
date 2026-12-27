module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ExcursionTxn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.StripeSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat BSD.P2 BSD.P3.Patch QSlot

namespace BSD.P3.Patch.Excursion

variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {P : Type*} [Category* P] [Preadditive P]
variable {F : T ⥤ C ⥤ Obj P} {a b d e : Cut T}
variable {f : TowerEnd F [a]} {g : TowerEnd F [b]}
variable (p : Excursion f d) (q : Excursion g e)

variable {ps qs : List (Cut T)} (hp : Live F [a] ps) (hq : Live F [b] ps)

lemma out_descend (r : Restr F ps qs) :
    (p.out hp).descend r r = p.out (hp.res r) :=
  (Sat.descend_eq_iff ..).mpr (p.out_res hp r)

/-- The isomorphisms are natural in slots and twists, including movement
via restriction or tail inclusion. -/
lemma out_step (hq' : Live F [a] qs)
    {x y x' y' : T} (h : Step F x ps y qs) (h' : Step F x' ps y' qs) (hx hy) :
    h.hom ≫ (p.out hq').app y y' hy = (p.out hp).app x x' hx ≫ h'.hom := by
  obtain ⟨n, r⟩ := hp.exists_level
  obtain ⟨m, r'⟩ := hq'.exists_level
  have l := Live.level F [a] (n ⊔ m)
  rw [← p.out_descend l ((Restr.level _ _ le_sup_right).trans r'),
    ← p.out_descend l ((Restr.level _ _ le_sup_left).trans r)]
  exact Step.hom_descend ..

lemma out_same (x : T) (h) :
    (p.out hp).app x x h = (TowerEnd.slot ps hp f).app x := by
  rw [← p.exact]; rfl

private theorem out_res_comp (r : Restr F ps qs) (x y : T) (h) :
    (QSlot.res F _ _ r).app x ≫
      ((p.out (hp.res r)).comp (q.out (hq.res r))).app x y h =
    ((p.out hp).comp (q.out hq)).app x y h ≫ (QSlot.res F _ _ r).app y := by
  rw [Sat.comp_app', Sat.comp_app', ← Category.assoc, p.out_res hp,
    Category.assoc, q.out_res hq, Category.assoc]

private lemma live_of_cut {k : Cut T} (hk : k ∈ ps) (dom : ∃ n : ℕ, k ≤ n • a) :
    Live F [a] ps := by
  obtain ⟨n, l⟩ := dom
  apply (Live.level F [a] n).res
  rw [level_singleton]
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact (killed F hk).mono l

open scoped Cut in
/-- Exact translations for two towers forming a regular pair commute,
if their underlying operators commute and their shifts are dominated by
multiples of the tower cuts. -/
theorem out_comm (reg : Regular F [a,b]) (fg : TowerEnd.Comm f g)
    (da : ∃ n : ℕ, d ≤ n • a) (eb : ∃ n : ℕ, e ≤ n • b) :
    (p.out hp).comp (q.out hq) =
      ((q.out hq).comp (p.out hp)).relax (add_comm _ _).le := by
  obtain ⟨n, rn⟩ := hp.exists_level
  obtain ⟨m, rm⟩ := hq.exists_level
  let u := n • a
  let v := m • b
  let big := [u+d,v+e]
  have ru := rn u (by exact List.mem_cons_self)
  have rv := rm v (by exact List.mem_cons_self)
  have both : Restr F [u,v] ps := by
    intro t ht
    simp at ht
    rcases ht with rfl|rfl <;> assumption
  have tie : Restr F big [u,v] := by
    intro t ht
    simp [big] at ht
    rcases ht with rfl|rfl
    · exact (killed F List.mem_cons_self).mono le_self_add
    · exact (killed F (p := v) (by simp)).mono le_self_add
  have ua : ∃ l : ℕ, u + d ≤ l • a := by
    obtain ⟨k,hk⟩ := da; exact ⟨n+k, by rw [add_nsmul]; gcongr⟩
  have vb : ∃ l : ℕ, v + e ≤ l • b := by
    obtain ⟨k,hk⟩ := eb; exact ⟨m+k, by rw [add_nsmul]; gcongr⟩
  have lp : Live F [a] big := live_of_cut List.mem_cons_self ua
  have lq : Live F [b] big := live_of_cut (by simp [big]) vb
  -- Read both compositions on the larger window.
  apply Sat.ext'
  intro x
  let y := x + (-d.val + -e.val)
  rw [Sat.relax_app, ← cancel_epi ((QSlot.res F _ _ (tie.trans both)).app x),
    p.out_res_comp q lp lq, q.out_res_comp p lq lp]
  -- Reduce to equality when followed by restriction to the smaller pair.
  have r₁ : Step F y big y [u,v] := Step.self.mpr tie
  have r₂ : Step F y [u,v] y ps := Step.self.mpr both
  rw [← (r₁.trans r₂).hom_eq_res, ← r₁.hom_trans r₂, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ r₂.hom) ?_
  -- Equivalently when followed by increase (tail after restriction).
  have su : Stripe y (y + d.val) [u,v] [u+d,v] [d,v] := .tail rfl rfl
  have sv : Stripe (y + d.val) x [u+d,v] big [u+d,e] :=
    (Stripe.tail (by dsimp [y]; abel) (rfl : v+e = v+e)).perm (.swap ..) (.swap ..) (.swap ..)
  have := (su.ses (reg.scale (.cons da (.cons ⟨m,le_rfl⟩ .nil)))).mono
  have := (sv.ses (reg.scale (.cons ua (.cons eb .nil)))).mono
  rw [← cancel_mono su.fst.step.hom, ← cancel_mono sv.fst.step.hom]
  simp only [Category.assoc, Step.hom_trans, Step.hom_eq_map, Sat.post]
  -- This amounts to ordinary commutation on the larger window.
  have d0 : x + -d.val ≤ x := add_le_of_nonpos_right (neg_nonpos.mpr d.2)
  have e0 : x + -e.val ≤ x := add_le_of_nonpos_right (neg_nonpos.mpr e.2)
  rw [Sat.comp_app _ _ d0 e0, Sat.comp_app _ _ e0 d0, p.out_same, q.out_same]
  exact congrArg (fun h => NatTrans.app h x) (fg big lp lq).symm.eq

/-- The given endomorphism has image the tail starting at depth `m` and kernel
the terminal strip of duration `m`, for a window of duration `k=m+l`, with
additional cuts `ps`. Stated as the explicit factorization: restriction to
the prefix of duration `l`, then an isomorphism, then inclusion of the tail.
Includes SES identifying the kernel, image, cokernel. -/
@[expose] def Overlap (k m l : Cut T) (ps : List (Cut T)) (x : T)
    (φ : End ((QSlot F (k :: ps)).obj x)) : Prop :=
  ∃ r : Stripe (x - l.val) x (m :: ps) (k :: ps) (l :: ps),
  ∃ t : Stripe (x - m.val) x (l :: ps) (k :: ps) (m :: ps),
    IsSES (r.fst.step (F := F)).hom r.snd.step.hom ∧
    IsSES (t.fst.step (F := F)).hom t.snd.step.hom ∧
    ∃ iso : (QSlot F (l :: ps)).obj x ≅ (QSlot F (l :: ps)).obj (x - m.val),
      φ = r.snd.step.hom ≫ iso.hom ≫ t.fst.step.hom

include p in
/-- The image and kernel can be computed by capping the translation at depth
`m`, provided the excess beyond `m` acts invertibly on the overlap. -/
theorem overlap {k m l : Cut T} (add : m + l = k) (over : m + e = d)
    (live : Live F [a] (k :: ps)) (reg : Regular F (k :: ps))
    (excess : ∀ _ : Regular F (l :: ps), ∀ y, IsIso (inc (QSlot F (l :: ps)) e y)) (x : T) :
    Overlap k m l ps x ((TowerEnd.slot _ live f).app x) := by
  have r : Stripe (x - l.val) x (m :: ps) (k :: ps) (l :: ps) :=
    .tail (sub_add_cancel ..) add
  let y := x - m.val
  have t : Stripe y x (l :: ps) (k :: ps) (m :: ps) :=
    .tail (sub_add_cancel ..) ((add_comm ..).trans add)
  rw [← add] at reg
  obtain ⟨rm,rl⟩ := regular_cons_add.mp reg
  refine ⟨r, t, r.ses rl, t.ses rm, ?_⟩
  -- Excess acts invertibly on the shorter window.
  have s : Restr F (k :: ps) (l :: ps) := Step.self.mp r.snd.step
  have he : x + -d.val = y - e.val := by
    rw [← over]; change x + -(m.val + e.val) = x - m.val - e.val; abel
  have xy := he.le.trans (sub_le_self y e.2)
  have i₁ := (p.inv (live.res s)).app he.le he.ge
  have i₂ := excess rl y
  have i₃ := @IsIso.comp_isIso _ _ _ _ _ _ _ i₁ i₂
  unfold inc at i₃
  rw [Sat.post] at i₃
  refine ⟨asIso ((p.out (live.res s)).app x y xy), ?_⟩
  have st : Step F y (k :: ps) y (l :: ps) := Step.self.mpr s
  rw [asIso_hom, ← Category.assoc,
    p.out_step live _ _ st xy xy,
    Category.assoc, Step.hom_trans, Step.hom_eq_map, Sat.post, p.out_same]

end BSD.P3.Patch.Excursion

namespace BSD.P3.Refinement

open _root_.MeasureTheory MeasureTheory Common.Hodge

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I]
variable (B : AxBlock (Axis z) I)
variable (i : I) (v : SimpleFunc (Phase p) (TiltInt p)) (hv : ∀ᵐ q, v q ≠ 0)

set_option quotPrecheck false in
local notation "X" => (M.fplus n).mat B
variable {ps : List (Cut (Twist I (RefinedPole p) Seam))}

theorem excursion_comm (j : I) (w : SimpleFunc (Phase p) (TiltInt p))
    (hw : ∀ᵐ q, w q ≠ 0) (h : i ≠ j)
    (hi : Live X [expPin p i 1] ps) (hj : Live X [expPin p j 1] ps) :
    ((M.excursion n B i v hv).out hi).comp ((M.excursion n B j w hw).out hj) =
      (((M.excursion n B j w hw).out hj).comp ((M.excursion n B i v hv).out hi)).relax
        (add_comm _ _).le :=
  Excursion.out_comm _ _ _ _
    ((M.phase_measured n B).toPhaseSetting.regular_pair h)
    ((M.phaseActions n B).act_comm _ _ _ _)
    (excursion_dom _ _) (excursion_dom _ _)

omit [LinearOrder I] in
/-- Live on every duration window in its axis (with any additional cuts). -/
theorem live_excursion (k : Cut (Duration p)) :
    Live X [expPin p i 1] (durationPin i k :: ps) :=
  live_expPin X i k (killed _ List.mem_cons_self)

private theorem duration_acyclic {l e : Cut (Duration p)}
    (h : apart l.val e.val) :
    SlotAcyclic (RΓ X) [durationPin i l, durationPin i e] := by
  let pole (u : Cut (Duration p)) : Cut (RefinedPole p) :=
    ⟨RefinedPole.ofDuration u.val, _root_.map_nonneg _ u.2⟩
  have eqn (u : Cut (Duration p)) : durationPin (S := Seam) i u = unaryCut i (pole u) := rfl
  rw [eqn, eqn]
  exact ((M.fplus n).frame B).cr i ((RefinedPole.apart_ofDuration_right ..).mpr h)

include hv in
/-- Image is the tail; kernel is the terminal strip. Limit both descriptions
to the window by capping the shift at the window duration. -/
theorem excursion_overlap (k : Cut (Duration p))
    (reg : Regular X (durationPin i k :: ps)) (x) :
    let d := Duration.valuationCut v
    let m : Cut (Duration p) := ⟨k.val ⊓ d.val, le_inf k.2 d.2⟩
    let l := Cut.ofLE (show m.val ≤ k.val from inf_le_left)
    Excursion.Overlap (F := X) (durationPin i k) (durationPin i m) (durationPin i l) ps x
      ((TowerEnd.slot _ (M.live_excursion n B i k (ps := ps))
        ((M.phaseActions n B).act i (v.map (WInt.teich p n)))).app x) := by
  intro d m l
  let e := Cut.ofLE (show m.val ≤ d.val from inf_le_right)
  have ml : m + l = k := Subtype.ext (add_sub_cancel ..)
  have me : m + e = d := Subtype.ext (add_sub_cancel ..)
  refine (M.excursion n B i v hv).overlap (m := durationPin i m)
    (l := durationPin i l) (e := durationPin i e)
    (by rw [← map_add, ml]) (by rw [← map_add, me])
    (M.live_excursion n B i k) reg ?_ x
  intro rl
  refine rl.iso_of_mem ((M.fplus n).isSheaf B) List.mem_cons_self ?_
  apply duration_acyclic
  rw [Duration.apart_iff_abs, abs_of_nonneg l.2, abs_of_nonneg e.2]
  exact (inf_sub _ _ _).symm.trans (sub_self _)

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
