module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRenew

-- internal

/-!
# Rolling profiles

Algebra and renewal for the spacetime profile class `Roll` of Burst.Pack.
At time t we control a tower of comoving time derivatives as spatial
profiles in `Packed`. Use `curve`, `of_curve` for the equivalent definition
via time derivatives of restrictions.

Key renewal principle `of_slices`: on a thick interval only the zeroth
floor and rough spacetime estimates are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Set Filter Topology

open Ep (K H)

variable [Epoch] [Ladder]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {p : ℋ Parcel} {t c c' A B : ℋ ℝ} {x : ℋ (X 3)}
  {f g : ℋ (X 4 → E)}

open Gauge
open PO -- internal

theorem Packed.local_congr {v w : ℋ (X 3 → E)} (hv : Packed p v A) (hp : Shape p)
    (he : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → Ev (w =ᶠ[𝓝 x] v)) : Packed p w A := /-impl-/
  hv.congr hp (Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => by
    evt [he x hx] with h; exact h.symm)

omit [Ladder] in
theorem Packed.list_sum {I : Type} (l : List I) {v : ℋ (I → X 3 → E)}
    (h : ∀ i ∈ l, Packed p (v i) A) :
    Packed p (fun x => (l.map fun i => v i x).sum) A := /-impl-/ by
  induction l with
  | nil => exact Packed.zero
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

namespace Roll

omit [Ladder] in
theorem slice (hf : Roll p f t c A) :
    Packed p (fun x => f (X.cons t x)) A := /-impl-/ by
  simpa only [List.replicate_zero, pds_nil, pow_zero, mul_one] using hf.tower 0

omit [Ladder] in
theorem mono (hf : Roll p f t c A) (h : K.g.Dom A B) : Roll p f t c B := /-impl-/
  ⟨hf.loc, fun j => (hf.tower j).mono (by dust [h])⟩

omit [Ladder] in
theorem cost (hf : Roll p f t c A) (h : K.g.Dom c c') : Roll p f t c' A := /-impl-/
  ⟨hf.loc, fun j => (hf.tower j).mono (by dust [h])⟩

/-- Ordinary spacetime symbol bounds with spatial cap equal to the carrier tone. -/
theorem sym (hf : Roll p f t c A) (hp : Shape p) (hx : Ev (x ∈ p.box)) :
    K.g.Sym ⊤ f (X.cons t x) (X.cons c fun _ => p.tone) A := /-impl-/
  sym_of_slices (hf.loc _ hx) (fun j => (hf.tower j).sym hp hx)

omit [Ladder] in
theorem time (hf : Roll p f t c A) : Roll p (pd 0 f) t c (A * c) := /-impl-/ by
  refine ⟨fun x hx => (hf.loc _ hx).pd _ le_top, fun j => ?_⟩
  simpa only [List.replicate_succ', pds_append, pds_cons, pds_nil, pow_succ', mul_assoc]
    using hf.tower (j+1)

omit [Ladder] in
theorem zero : Roll p (fun _ => (0 : E)) t c A := /-impl-/ by
  refine ⟨fun _ _ => UCAt.const _, fun j => ?_⟩
  simp only [pds_zero]
  exact Packed.zero

theorem add (hf : Roll p f t c A) (hg : Roll p g t c A) (hp : Shape p) :
    Roll p (fun x => f x + g x) t c A := /-impl-/ by
  refine ⟨fun x hx => (hf.loc x hx).add (hg.loc x hx), fun j =>
    ((hf.tower j).add (hg.tower j)).local_congr hp fun x hx => ?_⟩
  let w := List.replicate j (0 : Fin 4)
  evt [hf.loc x hx w.length le_top, hg.loc x hx w.length le_top] with hf hg
  filter_upwards [(near_space t x).eventually hf.ev_nat, (near_space t x).eventually hg.ev_nat]
    with y hf hg using pds_add w hf hg

theorem congr (hf : Roll p f t c A) (hp : Shape p)
    (he : Ev (∀ y ∈ p.box, f =ᶠ[𝓝 (X.cons t y)] g)) :
    Roll p g t c A := /-impl-/ by
  refine ⟨fun x hx => (hf.loc x hx).congr ?_, fun j =>
    (hf.tower j).local_congr hp fun x hx => ?_⟩
  · evt [he, hx]
    exact (he _ hx).symm
  · evt [he, hx]
    exact (near_space t x).eventually (pds_congr_ev _ (he _ hx).symm)

theorem hsum {ι : Type} {s : ℋ (Finset ι)} {w : ℋ (ι → ℝ)} {f : ℋ (ι → X 4 → E)}
    (hp : Shape p) (h : ∀ i : ℋ ι, Ev (i ∈ s) → Roll p (f i) t c (w i))
    (hw : K.g.Dom (∑ i ∈ s, |w i|) A) :
    Roll p (fun x => ∑ i ∈ s, f i x) t c A := /-impl-/ by
  refine ⟨fun x hx => uc_sum (fun i hi => (h i hi).loc _ hx), fun j => ?_⟩
  refine (Packed.hsum (F := fun i y => pds (List.replicate j 0) (f i) (X.cons t y))
     (fun i hi => (h i hi).tower j) (weight_mul hw)).local_congr hp fun x hx => ?_
  evt [pds_sum_ev (fun i hi => (h i hi).loc _ hx) (List.replicate j 0)] with he
  exact (near_space t x).eventually he

theorem sum {ι : Type} {s : ℋ (Finset ι)} {f : ℋ (ι → X 4 → E)}
    (hp : Shape p) (hs : K.Bd 0 (fun [_] => (s.card : ℝ)))
    (h : ∀ i : ℋ ι, Ev (i ∈ s) → Roll p (f i) t c A) :
    Roll p (fun x => ∑ i ∈ s, f i x) t c A := /-impl-/
  hsum (w := fun _ => A) hp h (weight_const hs)

theorem curve (hf : Roll p f t c A) (hp : Shape p) (j : ℕ) :
    Packed p (fun y => pds (List.replicate j ()) (fun u => f (X.cons u y)) t) (A * c ^ j) := /-impl-/ by
  refine (hf.tower j).local_congr hp fun x hx => ?_
  evt [hf.loc x hx j le_top] with hf
  filter_upwards [(near_space t x).eventually hf.ev_nat] with y hy using Tjet_eq hy

theorem of_curve (hp : Shape p)
    (hu : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → UCAt ⊤ f (X.cons t x))
    (h : ∀ j : ℕ,
      Packed p (fun y => pds (List.replicate j ()) (fun u => f (X.cons u y)) t) (A * c ^ j)) :
    Roll p f t c A := /-impl-/ by
  refine ⟨hu, fun j => (h j).local_congr hp fun x hx => ?_⟩
  evt [hu x hx j le_top] with hf
  filter_upwards [(near_space t x).eventually hf.ev_nat] with y hy using (Tjet_eq hy).symm

end Roll

theorem Packed.roll {w : ℋ (X 3 → E)} (hw : Packed p w A) (hp : Shape p) (t c : ℋ ℝ) :
    Roll p (fun z => w (X.tail z)) t c A := /-impl-/ by
  refine Roll.of_curve hp (fun x hx => ?_) (fun j => ?_)
  · exact (sym_tail (d := 1) (hw.sym hp hx)).uc
  · simp only [X.tail_cons]
    cases j with
    | zero => simpa only [List.replicate_zero, pds_nil, pow_zero, mul_one] using hw
    | succ j =>
      simp only [pds_const_of_ne_nil (List.replicate (j+1) ()) (by simp)]
      exact Packed.zero

namespace Roll
open scoped Est

/-- Apply a spacetime multiplier via mapping properties of its time jet. -/
theorem multiplier (hf : Roll p f t c A) (hp : Shape p)
    {L : ℋ (X 4 → E →L[ℂ] F)}
    (hu : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → UCAt ⊤ L (X.cons t x))
    (h : ∀ j : ℕ, ∀ {D : ℋ ℝ} {u : ℋ (X 3 → E)}, Packed p u D →
      Packed p (fun y => pds (List.replicate j ()) (fun r => L (X.cons r y)) t (u y))
        ((B * c^j) * D)) :
    Roll p (fun x => L x (f x)) t c (B * A) := /-impl-/ by
  let : NormedSpace ℝ (E →L[ℂ] F) := inferInstance -- cache
  refine of_curve hp (fun x hx => (hu x hx).bilinear (hf.loc x hx) appR) (fun j => ?_)
  let v : ℋ (List Unit × List Unit → X 3 → F) := fun a y =>
    pds a.1 (fun r => L (X.cons r y)) t (pds a.2 (fun r => f (X.cons r y)) t)
  let w := List.replicate j ()
  refine (Packed.list_sum (splits w) (v := v) ?_).local_congr hp (fun x hx => ?_)
  · intro a ha
    have hw : j = a.1.length + a.2.length := by
      simpa [w] using (splits_perm ha).length_eq.symm
    have hr (l : List Unit) : List.replicate l.length () = l :=
      List.ext_getElem (by simp) fun _ _ _ => rfl
    have hh := h a.1.length (hf.curve hp a.2.length)
    rw [hr, hr] at hh
    exact hh.mono (by rw [hw]; simp only [pow_add]; dust [])
  · evt [hu x hx w.length le_top, hf.loc x hx w.length le_top] with hl hf
    filter_upwards [(near_space t x).eventually hl.ev_nat,
      (near_space t x).eventually hf.ev_nat] with y hl hf
    exact pds_bilinear (F := E →L[ℂ] F) (G := E) (H := F) appR w
      (CAt.chain (f := fun r => X.cons r y) hl ((axis_time y).cat t))
      (CAt.chain (f := fun r => X.cons r y) hf ((axis_time y).cat t))

theorem clm (hf : Roll p f t c A) (hp : Shape p)
    {L : ℋ (ℝ → E →L[ℂ] F)} (hL : K.g.Sym ⊤ L t (fun _ => c) B) :
    Roll p (fun x => L (x 0) (f x)) t c (B * A) := /-impl-/ by
  refine hf.multiplier hp (L := fun x => L (x 0))
    (fun x _ => (sym_head (c := fun _ => 1) hL).uc) ?_
  intro j D u hu
  simp only [X.cons_zero]
  apply hu.clm
  simpa using hL.bound (List.replicate j ()) le_top

theorem fixed (hf : Roll p f t c A) (hp : Shape p) (L : E →L[ℂ] F) :
    Roll p (fun x => L (f x)) t c A := /-impl-/
  (hf.clm hp (L := fun _ => L) (B := 1) (Sym.const (by dust []))).mono (by dust [])

theorem smul (hf : Roll p f t c A) (hp : Shape p)
    {a : ℋ (ℝ → ℝ)} (ha : K.g.Sym ⊤ a t (fun _ => c) B) :
    Roll p (fun x => a (x 0) • f x) t c (B * A) := /-impl-/
  hf.clm hp (ha.clm (mulR E))

theorem neg (hf : Roll p f t c A) (hp : Shape p) :
    Roll p (fun x => -f x) t c A := /-impl-/
  hf.fixed hp (-ContinuousLinearMap.id _ _)

theorem sub (hf : Roll p f t c A) (hg : Roll p g t c A) (hp : Shape p) :
    Roll p (fun x => f x - g x) t c A := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg hp) hp

theorem space_smul (hf : Roll p f t c A) (hp : Shape p) {a : ℋ (X 3 → ℝ)}
    (hu : ∀ x : ℋ (X 3), Ev (x ∈ p.box) → UCAt ⊤ a x)
    (h : ∀ {D : ℋ ℝ} {u : ℋ (X 3 → E)}, Packed p u D → Packed p (fun y => a y • u y) D) :
    Roll p (fun z => a (X.tail z) • f z) t c A := /-impl-/ by
  refine (hf.multiplier hp (L := fun z => mulR E (a (X.tail z))) (B := 1) ?_ ?_).mono (by dust [])
  · intro x hx
    have h1 : UCAt ⊤ a (X.tail (X.cons t x)) := hu x hx
    exact (h1.comp (f := X.tail) (fun _ _ => Ev.all X.contDiff_tail.contDiffAt)).clm _
  · intro j D u hw
    simp only [X.tail_cons]
    cases j with
    | zero =>
      simp only [List.replicate_zero, pds_nil, pow_zero, one_mul]
      exact h hw
    | succ j =>
      simp only [pds_const_of_ne_nil (List.replicate (j+1) ()) (by simp)]
      exact Packed.zero

theorem «seal» (hf : Roll p f t c A) (hp : Shape p) :
    Roll p (p.seal f) t c A := /-impl-/
  hf.space_smul hp (a := p.cut) (fun _ _ => (hp.cut _).uc) (fun hu => hu.seal hp)

theorem affine {a b : ℋ ℝ} (hf : Roll p f (a*t+b) c A) (hp : Shape p)
    (ha : K.Bd 0 a) :
    Roll p (fun z => f (X.cons (a*z 0 + b) (X.tail z))) t c A := /-impl-/ by
  refine of_curve hp (fun x hx => ?_) (fun j => ?_)
  · refine UCAt.comp (x := X.cons t x) (g := f) (f := fun z => X.cons (a*z 0 + b) (X.tail z))
      (hf.loc x hx) (fun n _ => ?_)
    evt []
    est
  · have e (a b : ℝ) (f : X 4 → E) (x : X 3) :=
      pds_comp_affine (List.replicate j ()) (fun u => f (X.cons u x)) a b
    simp only [smul_eq_mul, List.length_replicate] at e
    simp only [X.cons_zero, X.tail_cons, e]
    exact ((hf.curve hp j).real_smul (Dom.refl (a := a^j))).mono (by dust [ha])

theorem shift {s : ℋ ℝ} (hf : Roll p f (t+s) c A) (hp : Shape p) :
    Roll p (fun x => f (X.cons (x 0 + s) (X.tail x))) t c A := /-impl-/ by
  have hf' : Roll p f (1*t+s) c A := by simpa only [one_mul] using hf
  simpa only [one_mul] using hf'.affine hp (by dust [])

/-! ## Rolling from slices -/

-- begin internal

variable {I : ℋ (Set ℝ)} {s : ℝ}

/-- Finite difference approximation gives the differentiated slices. -/
private theorem pd_slices (hp : Shape p) (hi : Thick I c)
    (h : ∀ u : ℋ ℝ, Ev (u ∈ I) → Packed p (fun x => f (X.cons u x)) A)
    (hr : ∀ u : ℋ ℝ, Ev (u ∈ I) → ∀ x : ℋ (X 3), Ev (x ∈ p.box) →
      K.g.Sym ⊤ f (X.cons u x) (X.cons c fun _ => K.val ^ s) A)
    (ht : Ev (t ∈ I)) :
    Packed p (fun x => pd 0 f (X.cons t x)) (A*c) := by
  have hd (x : ℋ (X 3)) (hx : Ev (x ∈ p.box)) :=
    sym_slice ((hr t ht x hx).pd (l := ⊤) 0 le_top)
  simp only [X.cons_zero] at hd
  refine Packed.of_approx hp (m := 0) (fun x hx => (hd x hx).mono (by dust []))
    (fun x hx => (hd x hx).val) (fun r => ?_)
  obtain ⟨b, hb, hbr⟩ : ∃ b : ℝ, 0 < b ∧ -b ≤ r :=
    ⟨max 1 (-r), zero_lt_one.trans_le (le_max_left ..), neg_le.mp (le_max_right ..)⟩
  obtain ⟨a, ha, he⟩ := hi.step ht hb
  have he1 : Ev (t+a ∈ I) := by simpa only [one_mul] using he 1 (Ev.all (by simp))
  refine ⟨b, _, (((h _ he1).sub (h _ ht)).real_smul (Dom.refl (a := a⁻¹))).mono (by dust [ha]),
    fun x hx => ?_⟩
  have eq [Cur] (z : ℝ) : X.cons t x + z • axis (X 4) 0 = X.cons (t+z) x := by
    ext i
    cases i using Fin.cases <;> simp [axis_apply]
  have hh (r : ℋ ℝ) (hr' : Ev (r ∈ Icc 0 1)) :
      K.g.Sym ⊤ f (X.cons t x + r • a • axis (X 4) 0) (X.cons c fun _ => K.val ^ s) A := by
    simp only [smul_smul, eq]
    exact hr _ (he r hr') _ hx
  have hq := quot_pd (x := X.cons t x) (a := a) 0 (by dust [ha]) hh
  simp only [X.cons_zero, eq] at hq
  exact hq.trans (by dust [ha, hbr])

-- end internal

/-- Upgrade `Packed` on slices to `Roll`: improve amplitude in joint rough bounds
via renewal, then use difference quotients and `Packed.of_approx`. -/
theorem of_slices (hp : Shape p) {I : ℋ (Set ℝ)} (hi : Thick I c) {s m : ℝ}
    (h : ∀ u : ℋ ℝ, Ev (u ∈ I) → Packed p (fun x => f (X.cons u x)) A)
    (hr : ∀ u : ℋ ℝ, Ev (u ∈ I) → ∀ x : ℋ (X 3), Ev (x ∈ p.box) →
      K.g.Sym ⊤ f (X.cons u x) (X.cons c fun _ => K.val ^ s) (A * K.val ^ m))
    (ht : Ev (t ∈ I)) :
    Roll p f t c A := /-impl-/ by
  let d : ℝ := max s 0
  let S : ℋ (Set (X 4)) := {z | z 0 ∈ I ∧ X.tail z ∈ p.box}
  let C : ℋ (X 4) := X.cons c (fun _ => K.val ^ d)
  have hs : Ready S C :=
    (Ready.cube (by evt [hp.wide_pos] with hw; positivity)
      (fun i => by dust +zeta [hp.wide_mag])).cons hi
  have hsym (z : ℋ (X 4)) (hz : Ev (z ∈ S)) : K.g.Sym ⊤ f z C A := by
    refine hs.renew ⟨m, ?_⟩ ?_ hz
    · intro y hy
      obtain ⟨ht, hx⟩ := Ev.and_iff.mp hy
      have hh := hr _ ht _ hx
      simp only [X.cons_tail] at hh
      refine hh.cost fun i => ?_
      unfold C
      cases i using Fin.cases <;> simp only [X.cons_zero, X.cons_succ] <;> dust +zeta []
    · intro y hy
      obtain ⟨ht, hx⟩ := Ev.and_iff.mp hy
      simpa only [X.cons_tail] using (h _ ht).val hx
  refine ⟨fun x hx => (hr t ht x hx).uc, fun j => ?_⟩
  induction j generalizing t with
  | zero =>
    simpa only [List.replicate_zero, pds_nil, pow_zero, mul_one] using h t ht
  | succ j ih =>
    simp only [List.replicate_succ, pds_cons, pow_succ, ← mul_assoc]
    refine pd_slices hp hi (s := d) (fun _ hu => ih hu) (fun u hu x hx => ?_) ht
    simpa only [C, List.map_replicate, List.prod_replicate, X.cons_zero] using
      (hsym (X.cons u x) (hu.and hx)).pds (l := ⊤) (List.replicate j 0) le_top

/-- A moderate amplitude improvement on values improves the whole packet. -/
theorem renew (hp : Shape p) {I : ℋ (Set ℝ)} (hi : Thick I c)
    (hf : ∀ u : ℋ ℝ, Ev (u ∈ I) → Roll p f u c A)
    (h : ∃ m : ℝ, K.g.Dom A (B * K.val ^ m))
    (hv : ∀ u : ℋ ℝ, Ev (u ∈ I) → ∀ x : ℋ (X 3), Ev (x ∈ p.box) →
      K.g.Dom (f (X.cons u x)) B)
    (ht : Ev (t ∈ I)) : Roll p f t c B := /-impl-/ by
  obtain ⟨m, hm⟩ := h
  refine of_slices hp hi (s := 1) (m := m)
    (fun u hu => (hf u hu).slice.renew hp ⟨m, hm⟩ (hv u hu)) (fun u hu x hx => ?_) ht
  refine (((hf u hu).sym hp hx).mono hm).cost fun i => ?_
  cases i using Fin.cases with
  | zero => exact Dom.refl
  | succ i =>
    simp only [X.cons_succ]
    dust [hp.tone_hi]

end Roll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
