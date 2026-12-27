module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windows.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsToMore
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.SubobjectFill
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Opposite
open BSD SharedCat
namespace BSD.P4.Windows

variable {P : Probe.{0}}
open FM Subobject

variable {p : ℕ} {U D : CochainComplex P.RAb ℤ} {g : U ⟶ D}

variable {S : ∀ i, Subobject (U.X i)}
  {T W : ∀ i, Subobject (D.X i)}

abbrev trim (t : D.IsSub T) (w : D.IsSub W) (e : ∀ i, T i ≤ W i) :=
  t.quot w (𝟙 _) (fun i ↦ MapsTo.of_le (e i))

@[reassoc]
lemma π_trim (t : D.IsSub T) (w : D.IsSub W) (e : ∀ i, T i ≤ W i) :
    t.π ≫ trim t w e = w.π := by simp [trim]

lemma ses (s : U.IsSub S) (t : D.IsSub T) (w : D.IsSub W)
    (h : ∀ i, MapsTo (g.f i) (S i) (T i)) (e : ∀ i, T i ≤ W i)
    (src : ∀ i, S i = (T i).pull (g.f i))
    (tgt : ∀ i, W i = T i ⊔ imageSubobject (g.f i)) :
    IsSES (s.quot t g h) (trim t w e) := by
  refine IsSES.of_f fun i ↦ ⟨?_, (h i).mono_quot_iff.mpr (src i), ?_⟩
  · change ExactPair (quotMap _ (h i)) (quotMap _ (MapsTo.of_le (e i)))
    have eq : imageSubobject (quotMap _ (h i)) = kernelSubobject (quotMap _ (MapsTo.of_le (e i))) := by
      apply pull_injective (T i).proj
      rw [image_quotMap,kernel_quotMap_pull,pull_push,kernel_proj,pull_id,tgt]
    exact ⟨image_le_kernel_iff.mp eq.le, (ShortComplex.exact_iff_image_eq_kernel _).mpr eq⟩
  · infer_instance


def Flows (D : K P) (W T : ∀ i, Subobject (D.X i)) : Prop :=
  ∀ i j k : ℤ, i+1=j → j+1=k →
    ∀ x ∈ W j, ap (D.d j k) x ∈ T k → ∃ y ∈ W i, x - ap (D.d i j) y ∈ T j

lemma Flows.acyclic (h : Flows D (fun _ ↦ ⊤) T) (t : D.IsSub T) : t.quotient.Acyclic := by
  intro j
  refine (exactAt_iff_el _ (j-1) j (j+1) (by simp) (by simp)).mpr ?_
  intro x hx
  obtain ⟨x,rfl⟩ := surjective_ap (t.π.f j) x
  rw [ap_comm] at hx
  obtain ⟨y,_,hy⟩ := h (j-1) _ _ (by omega) rfl x (by simp) (ap_proj_eq_zero.mp hx)
  refine ⟨ap (t.π.f _) y, ?_⟩
  rw [ap_comm,eq_comm, ← sub_eq_zero, ← map_sub]
  exact ap_proj_eq_zero.mpr hy


lemma Flows.quasi (h : Flows D W T)
    (t : D.IsSub T) (w : D.IsSub W) (e : ∀ i, T i ≤ W i) :
    QuasiIso (trim t w e) := by
  let c := trim t w e
  let a := kernel.ι c
  have s : IsSES a c := IsSES.kernel _
  have z (i) (x) : ap (c.f i) (ap (t.π.f i) x) = 0 ↔ x ∈ W i := by
    rw [← ap_comp]
    change ap ((t.π ≫ trim t w e).f i) x = 0 ↔ _
    rw [π_trim]
    exact ap_proj_eq_zero
  apply s.quasiIso_g_iff.mpr
  intro j
  refine (exactAt_iff_el _ (j-1) j (j+1) (by simp) (by simp)).mpr ?_
  intro u hu
  obtain ⟨x,hx⟩ := surjective_ap (t.π.f j) (ap (a.f j) u)
  obtain ⟨y,hy,r⟩ := h (j-1) j (j+1) (by omega) rfl x
    ((z _ _).mp (by rw [hx, ← ap_comp,(s.f j).zero,ap_zero]))
    (ap_proj_eq_zero.mp (by
      change ap (t.π.f _) _ = _
      rw [← ap_comm,hx,ap_comm,hu,map_zero]))
  obtain ⟨v,hv⟩ := (exact_mk_iff ..).mp (s.f _).exact _ ((z ..).mpr hy)
  refine ⟨v, injective_ap (a.f j) ?_⟩
  rw [← ap_comm,hv,ap_comm, ← hx,eq_comm, ← sub_eq_zero, ← map_sub]
  exact ap_proj_eq_zero.mpr r


lemma nat_mem {A : P.RAb} {V : Subobject A} {x : El A} (n : ℕ) (hx : x ∈ V) : n • x ∈ V := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact V.add_mem ih hx

variable (r : ∀ i j, i+1=j → (D.X j ⟶ D.X i))

def err (i j k) (a : i+1=j) (b : j+1=k) : D.X j ⟶ D.X j :=
  𝟙 _ - (r i j a ≫ D.d i j + D.d j k ≫ r j k b)

lemma unwind (t : D.IsSub T) (rt : ∀ i j a, MapsTo (r i j a) (T j) (T i))
    (rw' : ∀ i j a, MapsTo (r i j a) (W j) (W i))
    (low : ∀ i j k a b, ∀ x ∈ W j, ∃ z ∈ W j, ap (err r i j k a b) x - p • z ∈ T j)
    (n : ℕ) (done : ∀ i, ∀ x ∈ W i, p^n • x ∈ T i) :
    Flows D W T := by
  intro i j k a b x hx dx
  suffices ∀ m : ℕ, ∃ y ∈ W i, ∃ z ∈ W j, x - ap (D.d i j) y - p^m • z ∈ T j by
    obtain ⟨y,hy,z,hz,h⟩ := this n
    exact ⟨y,hy, by simpa using (T j).add_mem h (done j z hz)⟩
  intro m
  induction m with
  | zero => exact ⟨0,by simp,x,hx,by simp⟩
  | succ m ih =>
    obtain ⟨y,hy,z,hz,h⟩ := ih
    obtain ⟨u,hu,e⟩ := low i j k a b z hz
    refine ⟨y + p^m • ap (r i j a) z, (W i).add_mem hy
      (nat_mem _ (mapsTo_iff_mem.mp (rw' ..) hz)),u,hu,?_⟩
    have h' := (T k).sub_mem dx (mapsTo_iff_mem.mp (t j k) h)
    rw [map_sub,map_sub,ap_d_d,sub_zero,sub_sub_cancel,map_nsmul] at h'
    have h'' := mapsTo_iff_mem.mp (rt j k b) h'
    rw [map_nsmul] at h''
    rw [map_add,map_nsmul,pow_succ,mul_smul]
    rw [err,ap_sub,ap_id,ap_add,ap_comp,ap_comp] at e
    convert (T j).add_mem ((T j).add_mem h (nat_mem (p^m) e)) h'' using 1
    simp only [smul_sub, smul_add]
    abel

/-- A staircase of finite windows assembles a ladder. -/
structure View (p : ℕ) (D : K P) where
  wall : ∀ (_ : ℕ) i, Subobject (D.X i)
  sub n : D.IsSub (wall n)
  fill i : Fill (fun n ↦ wall n i)
  small n i : elen (wall n i).quot ≠ ⊤
  wrap n i (x : El (D.X i)) : p^n • x ∈ wall n i

namespace View
variable (V : View p D)

def band : ℕᵒᵖ ⥤ K P where
  obj m := (V.sub m.unop).quotient
  map f := trim _ _ (fun i ↦ (V.fill i).anti (leOfHom f.unop))
  map_id i := by rw [← cancel_epi (V.sub _).π, π_trim, Category.comp_id]
  map_comp f g := by rw [← cancel_epi (V.sub _).π, π_trim, π_trim_assoc, π_trim]

def ladder : Ladder p D where
  band := V.band
  π := {
    app := fun m ↦ (V.sub m.unop).π
    naturality := fun _ _ f ↦ (Category.id_comp _).trans
      (π_trim (V.sub _) (V.sub _) (fun i ↦ (V.fill i).anti (leOfHom f.unop))).symm }
  lim := isLimitOfEval _ _ fun i ↦ (V.fill i).isLimit
  small := V.small
  killed := by
    intro n
    change p^n • 𝟙 (V.sub n).quotient = 0
    rw [← cancel_epi (V.sub n).π, Preadditive.comp_nsmul, Category.comp_id, comp_zero]
    ext i : 1
    change p^n • (V.wall n i).proj = 0
    apply FM.ap_ext
    intro x
    rw [Adic.ap_nsmul₀, ap_zero, ← map_nsmul]
    exact ap_proj_eq_zero.mpr (V.wrap ..)

end View
end BSD.P4.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
