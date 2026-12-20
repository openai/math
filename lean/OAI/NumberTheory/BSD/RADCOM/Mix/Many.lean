module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Width
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten

/-!
# Multiple-post conventions and tensor value over a family
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {ι : Type*} {a : ℕ}

section
variable {T : Tower} {W : Coh} (M : Mix T W a) [W.Strict] [M.Laws]

lemma obj_sum {s : Finset ι} {f : ι → Frame a} {q : ι → HMat ℕ}
    (h : ∀ i ∈ s, (f i).OK (q i))
    (hd : (s : Set ι).Pairwise fun i j => (f i).Apart (f j)) :
    M.obj (s.sup f) (∑ i ∈ s, q i) = s.ten (fun i => M.obj (f i) (q i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [M.unit]
  | @insert i s hi ih =>
    have hi' := h i (Finset.mem_insert_self ..)
    have k := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have kd := hd.mono (Finset.subset_insert ..)
    have ha := Frame.apart_finset_sup hi'.valid (fun j hj =>
      hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi).symm) kd
    rw [Finset.sup_insert, Finset.sum_insert hi, M.obj_add ha hi' (.sum k kd),
      ih k kd, Finset.ten_insert hi]
    exact fun _ hx _ hy hne => (M.apart (hd hx hy hne) (h _ hx) (h _ hy)).commute

end


variable (p : ι → Post a)

/-- Configuration of posts with disjoint axes and lanes. -/
def Spread : Prop := Pairwise fun i j => (p i).Apart (p j)

variable [Fintype ι] (c : ι → ℚ)

def frames : Frame a := Finset.univ.sup fun i => (p i).fr

def rays (w : ℚ) := ∑ i, w • (p i).ray (c i)

lemma fr_le_frames (i) : (p i).fr ≤ frames p :=
  Finset.le_sup (f := fun j => (p j).fr) (Finset.mem_univ i)

lemma frames_mark : (frames p).mark = Finset.univ.image (fun i => (p i).z) := by
  ext; simp [frames, Frame.mark_finset_sup, eq_comm]

lemma frames_slots : (frames p).slots = Finset.univ.image (fun i => (p i).lane) := by
  ext; simp [frames, Frame.slots_finset_sup, eq_comm]

lemma frames_valid : (frames p).Valid where
  color_mark := by simp [frames_mark]
  disj := by rw [frames_mark]; simp [Finset.disjoint_left, Post.z]

variable {p}

omit [Fintype ι] in
lemma Spread.z_injective (h : Spread p) : Function.Injective (fun i => (p i).z) :=
  fun _ _ e => of_not_not fun hn => (h hn).z e

omit [Fintype ι] in
lemma Spread.lane_injective (h : Spread p) : Function.Injective (fun i => (p i).lane) :=
  fun _ _ e => of_not_not fun hn => (h hn).lane e

lemma Spread.ok (hp : Spread p) {w} (hw : 0 < w) :
    (frames p).OK (rays p c w) :=
  Frame.OK.sum (fun i _ => ((p i).ok_ray _ hw).ok) (fun _ _ _ _ e => hp e)



lemma Spread.sq_sum (hp : Spread p) :
    ∑ i, (p i).sq = HMat.diagId (frames p).mark := by
  rw [frames_mark, HMat.diagId_eq_sum, Finset.sum_image hp.z_injective.injOn]
  simp only [Post.sq_eq, Post.mark, HMat.diagId_eq_sum, Finset.sum_singleton]

lemma Spread.rays_mark (hp : Spread p) (w) :
    (rays p c w).onSet (frames p).mark = w • HMat.diagId (frames p).mark := by
  have k i : (p i).fr.OK ((p i).ray (c i)) := by
    simpa using ((p i).ok_ray (c i) one_pos).ok
  rw [rays, ← Finset.smul_sum, HMat.onSet_rat_smul, frames,
    Frame.OK.mark_finset_sup (fun i _ => k i) (fun _ _ _ _ e => hp e)]
  simp only [Post.mark_ray]
  rw [hp.sq_sum]; rfl

lemma obj_rays {T : Tower} {W : Coh} (M : Mix T W a) [W.Strict] [M.Laws]
    (hp : Spread p) {w} (hw : 0 < w) :
    M.obj (frames p) (rays p c w) =
      Finset.univ.ten fun i => M.obj (p i).fr (w • (p i).ray (c i)) :=
  M.obj_sum (fun i _ => ((p i).ok_ray _ hw).ok) (fun _ _ _ _ e => hp e)

end OAI.NumberTheory.BSD.RADCOM.Mix
