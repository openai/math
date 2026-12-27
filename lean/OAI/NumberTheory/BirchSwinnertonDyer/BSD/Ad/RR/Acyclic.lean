module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Spectrum

/-! # Acyclic divisors

We use the lower bound convention throughout. Thus a negative coefficient
permits a pole.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open Set Filter Topology Metric RS
open scoped Classical

variable {X : Type} [MetricSpace X] [Surface X]

/-- Acyclic for meromorphic gluing. -/
public structure Acyclic (D : X → ℤ) : Prop where
  finite : (Function.support D).Finite
  rigid : ∀ f, (∀ x, Depth x (D x) f) → ∀ x, f =ᶠ[𝓝[≠] x] 0
  glue : ∀ m : X → X → ℂ, (∀ x, Mer x (m x)) → {x | ¬Depth x 0 (m x)}.Finite →
    ∃ f, ∀ x, Depth x (D x) (f - m x)

section
variable [CompactSpace X] [ConnectedSpace X]

namespace Spectrum
private def div (d : Finset X) (b : X) (x : X) : ℤ :=
  if x ∈ d then -1 else if x=b then 1 else 0

omit [MetricSpace X] [Surface X] [CompactSpace X] [ConnectedSpace X] in
private lemma support (d : Finset X) (b : X) : Function.support (div d b) ⊆ insert b (d : Set X) := by
  intro x hx
  by_cases hd : x ∈ d
  · exact Or.inr hd
  by_cases hb : x=b
  · exact Or.inl hb
  exact False.elim (hx (by simp [div,hd,hb]))

variable (p : Spectrum X) {d : Finset X} {b : X}

/-- Finite simple-pole correction. -/
private def correction (d : Finset X) (a : X → ℂ) : Model X :=
  fun x => if x ∈ d then a x • p.pole x 0 else 0

private lemma corr_depth (d : Finset X) (a : X → ℂ) (b x : X) :
    Depth x (div d b x) (p.correction d a x) := by
  rw [div,correction]
  split
  · exact (p.sharp x 0).depth.smul _
  · exact depth_zero

private lemma corr_obs (d : Finset X) (a : X → ℂ) :
    p.w.Obs (p.correction d a) (∑ x ∈ d, a x • p.l.node x) := by
  refine Web.Obs.batch (fun x hx => ?_) (fun x hx => ?_)
  · rw [correction,_root_.ite_eq_left hx]; exact (p.block x 0).smul _
  · rw [correction,_root_.ite_eq_right hx]; exact depth_zero

private lemma glue (hb : b ∉ d) (hd : p.l.Pick p.l.node d)
    (m : Model X) (hm : ∀ x, Mer x (m x)) (hfin : {x | ¬Depth x 0 (m x)}.Finite) :
    ∃ f, ∀ x, Depth x (div d b x) (f - m x) := by
  obtain ⟨q,hq,h⟩ := p.obs_exists hm hfin
  obtain ⟨a,rfl⟩ := hd.writes hq
  let u := m - p.correction d a
  have hu : p.w.Obs u 0 := by simpa using h.sub (p.corr_obs d a)
  obtain ⟨f,hf⟩ := hu.solve (fun x => (hm x).sub (p.corr_depth d a b x).mer)
  let g := f - fun _ => fill (f - u b) b
  refine ⟨g, fun x => ?_⟩
  have hg : Depth x (div d b x) (g - u x) := by
    rw [show g - u x = (f-u x) - (fun _ => fill (f-u b) b) by unfold g; abel]
    by_cases hx : x=b
    · subst x
      rw [div, _root_.ite_eq_right hb, _root_.ite_eq_left rfl]
      exact (hf b).sub_fill
    · exact ((hf x).sub (depth_const _)).weaken (by rw [div]; simp [hx]; split <;> simp)
  apply hg.sub_trans
  simpa [u] using (p.corr_depth d a b x).neg

private lemma rigid (hb : b ∉ d) (hd : p.l.Pick p.l.node d)
    (f : X → ℂ) (hf : ∀ x, Depth x (div d b x) f) (x : X) :
    f =ᶠ[𝓝[≠] x] 0 := by
  have hex y (hy : y ∈ d) : ∃ a : ℂ, Depth y 0 (f - a • p.pole y 0) := by
    have h : Depth y (-1) f := by simpa [div,hy] using hf y
    exact h.peel (p.sharp y 0)
  choose! a ha using hex
  have hm (y : X) : Depth y 0 (f - p.correction d a y) := by
    rw [correction]; split
    · exact ha _ ‹_›
    · rename_i hy
      rw [sub_zero]
      exact (hf y).weaken (by rw [div,_root_.ite_eq_right hy]; split <;> decide)
  have h0 := hd.free a ((p.corr_obs d a).unique (Web.Obs.soluble f hm))
  have he y : Depth y 0 f := by
    have : p.correction d a y = 0 := by
      rw [correction]; split
      · rw [h0 y ‹_›, zero_smul]
      · rfl
    simpa [this] using hm y
  have hfill : fill f = 0 := funext fun y =>
    (hol_constant (fun z => (he z).fill_hol) y b).trans
      ((he b).depth_one_iff.mp (by simpa [div,hb] using hf b))
  exact hfill ▸ (he x).mer.fill_eq.symm

include p in
private lemma acyclic {u : Set X} (ho : IsOpen u) (hne : u.Nonempty) :
    ∃ D : X → ℤ, Acyclic D ∧ Function.support D ⊆ u := by
  obtain ⟨b,hb⟩ := hne
  have := nhdsNE_nonempty_rs b
  obtain ⟨d,hd,h⟩ := p.l.pick_open (ho.sdiff (isClosed_singleton (X:=X) (x:=b)))
    (nonempty_of_mem (f:=𝓝[≠] b) (inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb)) self_mem_nhdsWithin))
  have hb' : b ∉ d := fun hb => (hd hb).2 rfl
  exact ⟨div d b,
    ⟨(d.finite_toSet.insert b).subset (support d b), p.rigid hb' h, p.glue hb' h⟩,
    (support d b).trans (insert_subset hb (hd.trans sdiff_subset))⟩

end Spectrum

public section

variable [GoodMetric X]

theorem exists_acyclic {u : Set X} (ho : IsOpen u) (hne : u.Nonempty) :
    ∃ D : X → ℤ, Acyclic D ∧ Function.support D ⊆ u :=
  (spectrum_exists X).elim fun p => p.acyclic ho hne

theorem exists_lone_pole (c : X) :
    ∃ f, (∃ n < 0, Sharp c n f) ∧ ∀ x, x ≠ c → HolAt f x :=
  (spectrum_exists X).elim fun p => p.lone_pole c

theorem exists_simple_pole {c y : X} (hy : y ≠ c) :
    ∃ f, Sharp y (-1) f ∧ Mer c f ∧ ∀ x, x ≠ c → x ≠ y → HolAt f x :=
  (spectrum_exists X).elim fun p => p.simple_pole hy

end
end

namespace Acyclic
variable {D : X → ℤ} (h : Acyclic D)

/-- A linear solver for the rectified values, extended arbitrarily.
The formula is not limited to meromorphic problems:
if there is a raw solution (not necessarily meromorphic), we get its fill.
-/
private lemma projector_exists (h : Acyclic D) :
    ∃ P : (X → X → ℂ) →ₗ[ℂ] (X → ℂ), ∀ m f, (∀ x, Depth x (D x) (f - m x)) → P m = fill f := by
  let R (m : X → X → ℂ) f := ∀ x, Depth x (D x) (f - m x)
  have uni {m f g} (hf : R m f) (hg : R m g) : fill f = fill g := by
    funext x
    have he := h.rigid _ (fun x => (hf x).sub_trans (hg x).sub_symm) x
    exact fill_congr (he.mono fun _ => sub_eq_zero.mp)
  have add {m n f g} (hf : R m f) (hg : R n g) : R (m+n) (f+g) := by
    intro x
    rw [Pi.add_apply, add_sub_add_comm]
    exact (hf x).add (hg x)
  have smul (a : ℂ) {m f} (hf : R m f) : R (a • m) (a • f) :=
    fun x => by rw [Pi.smul_apply, ← smul_sub]; exact (hf x).smul _
  let S : Submodule ℂ (X → X → ℂ) :=
    { carrier := {m | ∃ f, R m f}
      zero_mem' := ⟨0,fun _ => by simp [depth_zero]⟩
      add_mem' := by rintro _ _ ⟨_,hf⟩ ⟨_,hg⟩; exact ⟨_,add hf hg⟩
      smul_mem' := by rintro a _ ⟨_,hf⟩; exact ⟨_,smul a hf⟩ }
  choose f hf using show ∀ m : S, ∃ f, R m f from fun m => m.2
  let p : S →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun m => fill (f m)
      map_add' := fun m n => by rw [← map_add]; exact uni (hf _) (add (hf m) (hf n))
      map_smul' := fun a m => (uni (hf _) (smul _ (hf m))).trans (map_smul ..) }
  obtain ⟨P,e⟩ := p.exists_extend
  refine ⟨P, fun m g hg => ?_⟩
  let v : S := ⟨m,_,hg⟩
  exact (LinearMap.congr_fun e v).trans (uni (hf v) hg)

public section
variable {m n : X → X → ℂ} {f : X → ℂ}

/-- Project any solvable model to a solution's fill; extend linearly. -/
def project (h : Acyclic D) : (X → X → ℂ) →ₗ[ℂ] (X → ℂ) := h.projector_exists.choose

lemma eq_fill (hf : ∀ x, Depth x (D x) (f - m x)) : h.project m = fill f :=
  h.projector_exists.choose_spec m f hf

lemma project_zero (hm : ∀ x, Depth x (D x) (m x)) : h.project m = 0 :=
  (h.eq_fill (f:=0) (fun x => by simpa using (hm x).neg)).trans (map_zero _)

lemma project_eq (hm : ∀ x, Depth x (D x) (m x - n x)) : h.project m = h.project n := by
  rw [← sub_eq_zero, ← map_sub]; exact h.project_zero hm

lemma solves (hm : ∀ x, Mer x (m x)) (hfin : {x | ¬ Depth x 0 (m x)}.Finite) (x : X) :
    Depth x (D x) (h.project m - m x) := by
  obtain ⟨f,hf⟩ := h.glue m hm hfin
  have hg : Mer x f := by simpa using (hf x).mer.add (hm x)
  rw [h.eq_fill hf]
  exact (hf x).congr (hg.fill_eq.symm.sub .rfl)

lemma project_mer (hm : ∀ x, Mer x (m x)) (hfin : {x | ¬ Depth x 0 (m x)}.Finite) (x : X) :
    Mer x (h.project m) := by simpa using (h.solves hm hfin x).mer.add (hm x)

lemma project_filled (hm : ∀ x, Mer x (m x)) (hfin : {x | ¬ Depth x 0 (m x)}.Finite) :
    fill (h.project m) = h.project m :=
  (h.eq_fill (h.solves hm hfin)).symm

end
end Acyclic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
