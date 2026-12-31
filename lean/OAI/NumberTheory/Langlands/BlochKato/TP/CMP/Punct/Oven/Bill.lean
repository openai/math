module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Oven.Heated
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# Warmed slot price and activation

An anchored forest pays every active axis and the cuts are guarded
on each such axis by some pin. Consequently the corresponding slot
stabilizes through heating. We transfer the marked-forest invoice
and vanishing criteria to inclusions of warmed mer spaces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
namespace Oven

open Studio Filter Function

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (F : Oven K)
  {A B : Finset ℕ} {i j : ℕ} {c d e : Paint K} {a b : ℝ}

variable {C : Set (Paint K)} {r : ℝ}

abbrev den (A : Finset ℕ) (d : Paint K) (C : Set (Paint K)) :=
  (F.heat A).Deno F.F C d

/-- Forest paying A. -/
def Paid (A : Finset ℕ) (C : Set (Paint K)) (r : ℝ) : Prop :=
  ∃ l, Route.Legal (shortRoad K) l ∧ l.pay = A ∧ l.used = A ∧
    l.cuts = C ∧ l.fee F.t = r

/-- Locally supported forest. -/
def Anchored (A : Finset ℕ) (C : Set (Paint K)) : Prop :=
  ∀ i ∈ A, ∃ a : ℝ, 0 ≤ a ∧ F.F.Guard C (F.pin i a)

/-- Can buy c as a new payer, using at most one axis of A. -/
def Leaf (A : Finset ℕ) (i : ℕ) (c : Paint K) : Prop :=
  i ∉ A ∧ ∃ j, Job.Legal (shortRoad K) j ∧ j.val = c ∧ j.payer = i ∧ j.used ⊆ insert i A

abbrev price (i : ℕ) (d : Paint K) := F.t.shift d i

@[simp] theorem pin_price (i a) : F.price i (F.pin i a) = a := by
  simp [pin, price]

theorem seam_price (h : i ≠ j) (p : Seam K) :
    F.price i (seam i j p) = p.mass := by
  rw [price, Bed.shift_seam _ h, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
      add_zero, Finsupp.single_eq_same]
  rfl

theorem quiet_insert (h : c.axes ⊆ insert i A) : Quiet A c := by
  intro r hi hj
  refine (Twist.axes_subset.mp h).2 r (fun hr => ?_)
  have u : r.i ∈ insert i A := (Pair.mem_within.mp hr).1
  have v : r.j ∈ insert i A := (Pair.mem_within.mp hr).2
  exact r.ne (((Finset.mem_insert.mp u).resolve_right hi).trans
    ((Finset.mem_insert.mp v).resolve_right hj).symm)

namespace Leaf

theorem axes (h : Leaf A i c) : c.axes ⊆ insert i A := by
  obtain ⟨-,j,-,rfl,-,hu⟩ := h
  exact j.axes_subset.trans hu

theorem quiet (h : Leaf A i c) : Quiet A c := quiet_insert h.axes

theorem nonneg (h : Leaf A i c) : 0 ≤ c := by
  obtain ⟨-,_,hl,rfl,_⟩ := h
  exact hl.nonneg

theorem pin (hi : i ∉ A) (ha : 0 ≤ a) : Leaf A i (F.pin i a) :=
  ⟨hi,.tag i (Pole.pin K (drop F.v a)),
    (Pole.pin_nonneg _).mpr (drop_nonneg _ ha),rfl,rfl,by simp [Job.used]⟩

theorem off (hi : i ∉ A) (ha : 0 ≤ a) : Leaf A i (F.off i a) :=
  ⟨hi,.tag i (Pole.pin K (drop F.v' a)),
    (Pole.pin_nonneg _).mpr (drop_nonneg _ ha),rfl,rfl,by simp [Job.used]⟩

theorem seam (hi : i ∉ A) (hj : j ∈ A) {p : Seam K}
    (hp : 0 ≤ p) (hc : HasCompactSupport p) : Leaf A i (Studio.seam i j p) := by
  refine ⟨hi,.edge i j p,⟨?_,hp,hc⟩,rfl,rfl,?_⟩
  · rintro rfl; contradiction
  · exact Finset.insert_subset_insert i (Finset.singleton_subset_iff.mpr hj)

end Leaf

private theorem job_price {j : Job (Pole K) (Seam K)} (h : j.Legal (shortRoad K)) :
    j.fee F.t = F.price j.payer j.val := by
  cases j with
  | tag => simp [Job.val, price]
  | edge i k p => exact (F.seam_price h.1 p).symm

namespace Paid

variable {F} (h : F.Paid A C r)
include h

theorem forest : Forest (shortRoad K) C := by
  obtain ⟨l,hl,-,-,rfl,-⟩ := h
  exact hl.forest

theorem fin : C.Finite := h.forest.finite

theorem reg : F.F.Reg C := F.loom.reg h.forest

theorem axes (c) (hc : c ∈ C) : c.axes ⊆ A := by
  obtain ⟨l,-,-,rfl,rfl,-⟩ := h
  exact Route.axes_subset hc

theorem add (hc : Leaf A i c) :
    F.Paid (insert i A) (insert c C) (F.price i c * r) := by
  obtain ⟨hi,j,hj,rfl,rfl,hju⟩ := hc
  obtain ⟨l,hl,hp,rfl,rfl,rfl⟩ := h
  refine ⟨.cons j l, ⟨hj,hi,hl⟩, by simp [hp], ?_, by simp, ?_⟩
  · refine Finset.Subset.antisymm ?_ ?_
    · exact Finset.union_subset hju (Finset.subset_insert _ _)
    · exact Finset.insert_subset (Finset.mem_union_left _ j.payer_mem_used)
        Finset.subset_union_right
  · rw [Route.fee, F.job_price hj]

theorem monic (hc : Leaf A i c) : F.F.Monic C c := by
  by_cases z : c = 0
  · subst c
    rw [F.F.monic_iff le_rfl]; simp
  apply (h.add hc).reg.monic
  obtain ⟨hi,j,-,rfl,rfl,-⟩ := hc
  obtain ⟨l,-,-,rfl,rfl,-⟩ := h
  exact Job.notMem_cuts z hi

end Paid

theorem larger_guard (hd : F.F.Guard C d) {D} (le : C ⊆ D) :
    F.F.Guard D d :=
  ⟨hd.nonneg, fun _ => (hd.le _).trans (F.F.den_subset le _)⟩

theorem Anchored.add {F : Oven K} (h : F.Anchored A C)
    (ha : 0 ≤ a) (g : F.F.Guard (insert c C) (F.pin i a)) :
    F.Anchored (insert i A) (insert c C) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact ⟨a,ha,g⟩
  obtain ⟨b,hb,hg⟩ := h _ hj
  exact ⟨b,hb,F.larger_guard hg (Set.subset_insert ..)⟩

theorem crt (i) {p} (hp : F.Abroad p) (ha : 0 ≤ a) :
    F.F.CRT (tack K i p) (F.pin i a) := by
  have disj : p ⊓ drop F.v a = 0 := by
    refine Voice.ext fun x => ?_
    change p x ⊓ drop F.v a x = 0
    rw [drop_apply]
    split
    next e => rw [hp.dry x e, inf_eq_left.mpr ha]
    exact inf_eq_right.mpr (hp.nonneg x)
  apply F.loom.covered
  change Pole.pin K p ⊓ Pole.pin K (drop F.v a) = 0
  rw [← Pole.pin_inf, disj,map_zero]

private theorem by_congr {X Y : Type} {f g : X → Y} (h : Bijective f) (e : ∀ x, f x = g x) :
    Bijective g := by rwa [← funext e]

private def Invariant (C : Set (Paint K)) (d : Paint K) : Prop :=
  ∀ {e f} (p : e ≤ f), f = e+d → Bijective (F.F.up C p).f

private theorem invariant (hf : C.Finite) (hr : F.F.Reg C) (h : F.Anchored A C)
    (hd : F.Away A d) : F.Invariant C d := by
  induction hd with
  | zero =>
    intro e f p he
    rw [add_zero] at he; subst f
    exact by_congr bijective_id (fun x => (F.F.up_self C _ x).symm)
  | tack hi hp =>
    obtain ⟨_,ha,g⟩ := h _ hi
    exact fun p e => (F.crt _ hp ha).bijective_left hf hr g p e
  | @add c d h k ih ik =>
    intro e f p he
    rw [← add_assoc] at he
    subst f
    exact by_congr ((ik (le_add_of_nonneg_right k.nonneg : e+c ≤ _) rfl).comp
      (ih (le_add_of_nonneg_right h.nonneg) rfl)) (F.F.up_up _ _ _)

theorem quiet_pays (h : Quiet A d) :
    F.t.Pays (A : Set ℕ)ᶜ d.2 0 := by
  refine ⟨le_rfl,fun p hp => ?_⟩
  rw [h p (Pair.mem_within.mp hp).1 (Pair.mem_within.mp hp).2]
  exact F.loom.ok.free

private theorem hot (h : Quiet A d) (hw : ∀ i ∉ A, 0 ≤ F.w d i) :
    F.t.Hot (A : Set ℕ)ᶜ d := by
  refine ⟨0,F.quiet_pays h,fun i hi => ?_⟩
  rw [Bed.due_zero]; exact hw _ hi

private theorem cold (hw : F.w d i ≤ 0) :
    F.t.Cold (({i} : Finset ℕ) : Set ℕ) d := by
  refine ⟨0,⟨le_rfl,?_⟩, ?_⟩
  · intro r hr
    have h : r.i = i ∧ r.j = i := by simpa using (Pair.mem_within.mp hr)
    exact False.elim (r.ne (h.1.trans h.2.symm))
  simp only [Finset.coe_singleton, Set.mem_singleton_iff, forall_eq, Bed.due_zero]
  rw [t, Packets.bed_rug, Pi.zero_apply, neg_zero]
  exact hw

namespace Paid

variable {F} (h : F.Paid A C r)
include h

theorem fresh (hv : F.Ready A d) :
    (F.heat A).Fresh F.F C d :=
  F.fresh hv h.fin h.reg h.axes

theorem terminal (hv : F.Ready A d) (ha : F.Anchored A C) :
    (F.heat A).Terminal F.F C d :=
  ⟨h.fresh hv, fun hu => bij_zero (F.loom.pos.slot _ _)
    (F.invariant h.fin h.reg ha hu _ rfl)⟩

theorem reflect (hv : F.Ready A d) (hc : Leaf A i c) :
    F.V A d ⊓ F.den A (d+c) C ≤ F.den A d C :=
  (h.fresh hv).reflect (h.monic hc)

private theorem hot0 (hq : Quiet A d) (hw : ∀ i ∉ A, 0 ≤ F.w d i) :
    (F.F.slot C d).AtMost 0 := by
  obtain ⟨l,hl,hp,hu,rfl,-⟩ := h
  simpa using F.boost.upper (d := d) hl ∅ (by simp [hp,hu])
    (by simpa [hp] using F.hot hq hw)

private theorem cold1 (hi : i ∉ A) (hw : F.w d i ≤ 0) :
    (F.F.slot C d).Van 0 := by
  obtain ⟨l,hl,-,hu,rfl,-⟩ := h
  exact F.boost.lower hl {i} (by simpa [hu]) (F.cold hw) 0 (by simp)

theorem tight (hv : F.Ready A d) (ha : F.Anchored A C)
    (hc : Leaf A i c) (hi : i ∈ F.I) (ha' : F.Anchored (insert i A) (insert c C))
    (hw : F.w d i ≤ F.price i c) :
    F.V A d ⊓ F.den (insert i A) d (insert c C) ≤ F.den A d C := by
  apply (h.terminal hv ha).tight ((h.add hc).terminal (hv.step hi) ha')
    (F.heat_mono (Finset.subset_insert ..)) (h.monic hc) F.loom.pos
  apply h.cold1 hc.1
  rw [w, Bed.w_sub]
  exact sub_nonpos.mpr hw

theorem cover (hv : F.Ready A d) (ha : F.Anchored A C)
    (hc : Leaf A i c) (hi : i ∈ F.I) (ha' : F.Anchored (insert i A) (insert c C))
    (hw : F.price i c ≤ F.w d i) :
    F.V (insert i A) d ≤ F.V A d ⊔ F.den (insert i A) d (insert c C) := by
  apply (h.terminal hv ha).cover ((h.add hc).terminal (hv.step hi) ha')
    (F.heat_mono (Finset.subset_insert ..)) (h.monic hc) F.loom.pos
  refine h.hot0 (hv.quiet.sub hc.quiet) ?_ 1 (by decide)
  intro j hj
  rw [w, Bed.w_sub]
  by_cases he : j = i
  · subst j; exact sub_nonneg.mpr hw
  rw [F.shift_void hc.axes (show j ∉ _ by simp [he,hj]), sub_zero]
  exact (hv.pos _ hj).le

theorem euler (hv : F.Ready A d) :
    (F.F.slot C d).euler = F.k F.I * r * ∏ i ∈ F.I \ A, F.w d i := by
  obtain ⟨l,hl,hp,hu,rfl,rfl⟩ := h
  subst A
  exact F.invoice hl hu.symm hv.sub hv.axes (F.quiet_pays hv.quiet)

end Paid

private theorem cost_surj {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]
    (p q : Submodule E.R X) (f : p →ₗ[E.R] Y) (hs : Surjective f)
    (hk : ∀ x, f x = 0 ↔ x.val ∈ q) :
    E.h (p : Set X) q = E.length Y := by
  rw [← E.length_map_mkQ, ← p.range_subtype, ← LinearMap.range_comp,
    E.length_range]
  have ker : (q.mkQ.comp p.subtype).ker = f.ker := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.ext fun x => (hk x).symm
  rw [ker, ← E.length_range, LinearMap.range_eq_top.mpr hs, E.length_top]

private theorem cycles_cost {E : Point} (X : DC E.R) (hp : X.Nonneg)
    (hu : X.AtMost 0) (hf : X.Polished) :
    E.length (X.cycles 0) = ENNReal.ofReal X.euler := by
  rw [E.length_equiv (LinearEquiv.ofBijective _ hp.bij)]
  have : X.euler = (X.betti 0).toReal := by
    rw [DC.euler_of_single 0 (hp.pure hu)]; simp
  rw [this, ENNReal.ofReal_toReal (hf.finite 0)]
  rfl

theorem Paid.bill {F : Oven K} (h : F.Paid A C r)
    (hv : F.Ready A d) (ha : F.Anchored A C) :
    F.E.h (F.V A d : Set F.F.A) (F.den A d C) =
      ENNReal.ofReal (F.k F.I * r * ∏ i ∈ F.I \ A, F.w d i) := by
  let H := h.terminal hv ha
  rw [← h.euler hv]
  refine (cost_surj _ _ H.read H.surj H.zero).trans ?_
  exact cycles_cost _ (F.loom.pos.slot _ _)
    (h.hot0 hv.quiet (fun i hi => (hv.pos i hi).le)) (F.polished.slot h.fin h.reg _)

end Oven
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
