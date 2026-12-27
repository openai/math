module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dawn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Contact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Coprm

/-!
# Contact links

Interface isolating ramification structure of a cubby. The
separation index (torsion cokernel `total`) splits into local
`Link` contributions; each contribution sees only its own
orbit; on a pair orbit, there is a two-variable speed bound
for shifting age intersections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open P2 P2.H SharedCat
open Classical

variable {k : Knob} {s : Stage k} {K₀ K L : Level}
variable {h : K₀ ≤ K} {h' : K ≤ L}
variable {A : Arith} [Shifts A]

namespace Stage

variable (s : Stage k)

/-- Test duration for a contact. -/
def drag (K : Level) {L : Level} (u : Place L) : ℝ := (4/s.P)*resource K u

lemma drag_nonneg (K : Level) (u : Place L) : 0 ≤ s.drag K u :=
  mul_nonneg (by positivity) (resource_nonneg ..)

def postDepth (A : Arith) [Shifts A] (K L : Level) : Depth A :=
  ∑ u ∈ posts K L, A.shiftAt L u (s.drag K u)

end Stage

lemma post_coprm_shiftP {p : Nat.Primes} (hu : K.Unram p)
    {u : Place L} (hm : u ∈ posts K L) :
    (A.shiftAt L u).Coprm (A.shiftP p) := by
  have he : u.below ℚ ≠ Place.finite (ratPlace p) := fun he =>
    (mem_posts.mp hm).ne' (resource_unram hu (L := L) ⟨u,he⟩)
  intro x y
  exact (A.shiftBase_coprm he x y).of_le_left (A.shiftAt_le_shiftBase ..)

lemma Stage.postDepth_coprm_shiftP (s : Stage k) {p : Nat.Primes} (hu : K.Unram p)
    (d : ℝ) : (s.postDepth A K L).Coprm (A.shiftP p d) :=
  (Depth.coprm_sum_right (fun _ hm => (post_coprm_shiftP hu hm _ _).symm)).symm

namespace Link

variable (l : Link h h') (s : Stage k)

abbrev shift (A : Arith) [Shifts A] := A.shiftAt L l.place

abbrev dur : ℝ := s.drag K l.place

lemma dur_pos : 0 < l.dur s := mul_pos (by positivity) l.pos

abbrev depth (A : Arith) [Shifts A] := l.shift A (l.dur s)

lemma depth_le : l.depth s A ≤ s.postDepth A K L :=
  Finset.single_le_sum (f := fun u => A.shiftAt L u (s.drag K u)) (fun _ _ => Depth.nonneg _)
    l.1.property

lemma depth_coprm_shiftP {p : Nat.Primes} (hu : K.Unram p)
    (d : ℝ) : (l.depth s A).Coprm (A.shiftP p d) :=
  post_coprm_shiftP hu l.1.property _ _

end Link

lemma Link.cost_depth (l : Link h h') :
    (l.depth s A).cost = L.mass l.place * l.dur s := by
  unfold depth shift
  rw [Shift.cost_apply _ (l.dur_pos s).le, Arith.weight_shiftAt]

namespace Cubby

variable (c : Cubby s h) (T : Tape A)

/-- A suffix in an image. -/
def tailIn {σ : Branch h} {Y : A.C} (f : c.branch T σ ⟶ Y) (i : unitInterval) :
    Subobject Y :=
  (sat (c.ageB T σ i)).push f

/-- Speed: at duration `δ * D`, must advance on one of the two
ages by `δ` (capped at one). Here we allow smaller advances. -/
def PairSpeed {σ τ : Branch h} {Y : A.C}
    (v : Shift A) (D : ℝ) (f : c.branch T σ ⟶ Y) (g : c.branch T τ ⟶ Y) : Prop :=
  ∀ (δ i j i' j' : unitInterval), i ≤ i' → j ≤ j' →
    i'.val ≤ i.val + δ.val → j'.val ≤ j.val + δ.val →
    (v (δ.val * D)).onSub (c.tailIn T f i ⊓ c.tailIn T g j) ≤
      (c.tailIn T f i' ⊓ c.tailIn T g j) ⊔ (c.tailIn T f i ⊓ c.tailIn T g j')

structure Links (h' : K ≤ L) where
  obj : Link h h' → A.C
  part : Parts obj (c.total T)
  kill (l : Link h h') : (l.depth s A).Kills (obj l)
  off' (l : Link h h') (σ) : σ ∉ l.cell → (c.part T).ι σ ≫ c.vent T ≫ part.π l = 0
  speed' (l : Link h h') (σ τ) : σ ≠ τ → l.cell = {σ,τ} →
    c.PairSpeed T (l.shift A) (l.dur s)
      ((c.part T).ι σ ≫ c.vent T ≫ part.π l) ((c.part T).ι τ ≫ c.vent T ≫ part.π l)

namespace Links

variable {c T} (q : Links c T h') (l : Link h h') (σ τ : Branch h)

instance : Torsion (q.obj l) := (q.kill l).torsion

def arrow : c.branch T σ ⟶ q.obj l := (c.part T).ι σ ≫ c.vent T ≫ q.part.π l

lemma off (hs : σ ∉ l.cell) : q.arrow l σ = 0 := q.off' l σ hs

lemma speed (hne : σ ≠ τ) (he : l.cell = {σ, τ}) :
    c.PairSpeed T (l.shift A) (l.dur s) (q.arrow l σ) (q.arrow l τ) :=
  q.speed' l σ τ hne he

include q in
lemma kill_total : (s.postDepth A K L).Kills (c.total T) := by
  rw [q.part.kills_iff]
  intro l
  rw [Depth.kills_iff_down, ← le_bot_iff, ← Depth.onSub_top]
  exact (Depth.onSub_anti (l.depth_le s) _).trans
    (by rw [Depth.onSub_top, (Depth.kills_iff_down _).mp (q.kill l)])

lemma epi_point : Epi (c.vent T ≫ q.part.π l) := by
  have : Epi (q.part.ι l ≫ q.part.π l) := by rw [q.part.ι_π]; infer_instance
  have : Epi (q.part.π l) := epi_of_epi (q.part.ι l) _
  infer_instance

lemma all {W : A.C} {f g : q.obj l ⟶ W}
    (he : ∀ i ∈ l.cell, q.arrow l i ≫ f = q.arrow l i ≫ g) : f = g := by
  have := q.epi_point l
  rw [← cancel_epi (c.vent T ≫ q.part.π l)]
  refine (c.part T).ι_ext (fun i => ?_)
  rw [← Category.assoc, ← Category.assoc _ _ g, ← arrow]
  by_cases hi : i ∈ l.cell
  · exact he i hi
  · simp [q.off l i hi]

section omitOne
variable [T.Base]

omit [T.Base] in
lemma sum_proj_arrow :
    ∑ i : Branch h, c.proj T i ≫ q.arrow l i = 0 := by
  simp only [arrow, ← Category.assoc, ← Preadditive.sum_comp]
  have hd : ∑ i : Branch h, c.proj T i ≫ (c.part T).ι i = c.diag T := by
    simp_rw [← diag_π, Category.assoc]
    rw [← Preadditive.comp_sum, (c.part T).total (by simp), Category.comp_id]
  rw [hd, diag_vent, zero_comp]

lemma omit_one {W : A.C} {f g : q.obj l ⟶ W}
    (he : ∀ i ∈ l.cell, i ≠ τ → q.arrow l i ≫ f = q.arrow l i ≫ g) : f = g := by
  refine (q.all l) ?_
  intro i hi
  by_cases hn : i ≠ τ
  · exact he i hi hn
  obtain rfl := not_ne_iff.mp hn
  rw [← cancel_epi (c.proj T i)]
  have hs : ∑ j, c.proj T j ≫ q.arrow l j ≫ f = ∑ j, c.proj T j ≫ q.arrow l j ≫ g := by
    simp only [← Category.assoc, ← Preadditive.sum_comp,q.sum_proj_arrow,zero_comp]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => c.proj T j ≫ q.arrow l j ≫ g) (Finset.mem_univ i)] at hs
  refine add_right_cancel (hs.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)))
  by_cases hj' : j ∈ l.cell
  · rw [he j hj' (Finset.mem_erase.mp hj).1]
  · simp [q.off l j hj']

lemma epi_pair (he : l.cell = {σ, τ}) : Epi (q.arrow l σ) := by
  constructor
  intro W f g hf
  refine q.omit_one l τ ?_
  intro i hi hn
  simp [he,hn] at hi
  exact hi.symm ▸ hf

end omitOne

omit [Shifts A] in
private lemma price {X Y : A.C} [Bundle X] (f : X ⟶ Y) [Epi f]
    (d : Depth A) (hk : d.Kills Y) : deg Y ≤ mass X * d.cost := by
  have hz : d.tr X ≫ f = 0 := by rw [d.naturality,show d.tr Y = 0 from hk,comp_zero]
  have : Epi (d.π X ≫ d.desc f hz) := by rw [d.π_desc]; infer_instance
  have := epi_of_epi (d.π X) (d.desc f hz)
  rw [← d.deg_red X]
  exact deg_le_of_epi (d.desc f hz) ((mass_eq_zero.mpr inferInstance).trans
    (mass_eq_zero.mpr hk.torsion).symm)

variable [T.Base]

lemma deg_le :
    deg (q.obj l) ≤ ∑ _ ∈ l.cell, c.m * (l.depth s A).cost := by
  let X := fun i : l.cell => c.branch T i.val
  let f : (⨁ X) ⟶ q.obj l := biproduct.desc fun i => q.arrow l i.val
  have : Epi f := by
    constructor
    intro W g g' he
    refine q.all l (fun i hi => ?_)
    simpa [f] using congrArg (fun z => biproduct.ι X (⟨i,hi⟩ : l.cell) ≫ z) he
  have h := price f _ (q.kill l)
  rw [mass_biproduct] at h
  simpa [X,mass_branch,mul_assoc] using h

lemma image_deg_le :
    subdeg (imageSubobject (q.arrow l σ)) ≤ c.m * (l.depth s A).cost := by
  rw [← c.mass_branch T σ]
  exact price (factorThruImageSubobject _) _ ((q.kill l).of_mono (imageSubobject _).arrow)

end Links
end Cubby
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
