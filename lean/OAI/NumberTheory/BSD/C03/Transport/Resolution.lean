module
public import OAI.NumberTheory.BSD.C03.Transport.Control

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Resolution

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC}
variable {X : ∀ i, (A i).C.Obj} (r : Resolution u X)

section pull

variable (T : ∀ i, (A i).Bundle) (f : ∀ i, (T i).obj ⟶ₒ X i)

/-- Pullback in the coherent category, as a subobject of the product. -/
def pullCut (i : ι) : ((T i).obj ×ₒ (r.cover i).obj).Cut :=
  (f i ∘ₒ (T i).obj.fst _ - r.proj i ∘ₒ (T i).obj.snd _).ker

theorem mem_pullCut (i : ι) (p : (T i).obj ×ₒ (r.cover i).obj) :
    p ∈ r.pullCut T f i ↔ f i p.1 = r.proj i p.2 :=
  sub_eq_zero

@[implicit_reducible]
def pull (i : ι) : (A i).Bundle :=
  .mkObj _ (r.pullCut T f i).sub (((T i).free.prod (r.cover i).free).sub _)

def pullFst (i : ι) : r.pull T f i ⟶ᵦ T i :=
  (r.pull T f i).ofObj _ ((T i).obj.fst _ ∘ₒ (r.pullCut T f i).incl)

def pullSnd (i : ι) : r.pull T f i ⟶ᵦ r.cover i :=
  (r.pull T f i).ofObj _ ((T i).obj.snd _ ∘ₒ (r.pullCut T f i).incl)

theorem pull_comm (i : ι) :
    f i ∘ₒ (r.pullFst T f i).obj = r.proj i ∘ₒ (r.pullSnd T f i).obj :=
  Hom.ext fun x => (r.mem_pullCut T f _ _).mp x.2

def liftPull (i : ι) {V : (A i).Bundle} (a : V ⟶ᵦ T i) (b : V ⟶ᵦ r.cover i)
    (h : f i ∘ₒ a.obj = r.proj i ∘ₒ b.obj) : V ⟶ᵦ r.pull T f i :=
  V.ofObj _ <| (a.obj.prod b.obj).restrict (r.pullCut T f i) <| by
    intro p hp
    obtain ⟨x,rfl⟩ := Hom.mem_range.mp hp
    exact (r.mem_pullCut T f _ _).mpr (DFunLike.congr_fun h x)

section

variable (i : ι) {V : (A i).Bundle} (a : V ⟶ᵦ T i) (b : V ⟶ᵦ r.cover i)
    (h : f i ∘ₒ a.obj = r.proj i ∘ₒ b.obj)

theorem fst_liftPull :
    r.pullFst T f i ∘ᵦ r.liftPull T f i a b h = a :=
  Bundle.Hom.ext rfl

theorem snd_liftPull :
    r.pullSnd T f i ∘ᵦ r.liftPull T f i a b h = b :=
  Bundle.Hom.ext rfl

end

def pullInc (i : ι) : r.kernel i ⟶ᵦ r.pull T f i :=
  r.liftPull T f i 0 (r.inc i) (by simp [proj_inc])

theorem pullSnd_inc (i : ι) :
    r.pullSnd T f i ∘ᵦ r.pullInc T f i = r.inc i :=
  Bundle.Hom.ext rfl

theorem pull_short (i : ι) :
    (r.pullInc T f i).obj.Short (r.pullFst T f i).obj := by
  refine ⟨fun _ _ e => r.injective_inc i (congrArg (r.pullSnd T f i).obj e),
    Hom.exact_iff.mpr ?_, ?_⟩
  · rintro ⟨⟨x,y⟩,hp⟩
    constructor
    · rintro ⟨z,hz⟩
      rw [← hz]
      rfl
    · intro hx
      change x = 0 at hx
      obtain ⟨z, hz⟩ := (r.short i).exact.exists_eq
        (((r.mem_pullCut T f _ _).mp hp).symm.trans (by rw [hx]; exact map_zero _))
      exact ⟨z, Subtype.ext (Prod.ext hx.symm hz)⟩
  · intro x
    obtain ⟨y, hy⟩ := r.surjective_proj i (f i x)
    exact ⟨⟨(x,y), (r.mem_pullCut T f _ _).mpr hy.symm⟩, rfl⟩

theorem range_pullSnd (i : ι) :
    (r.pullSnd T f i).obj.range = (r.proj i).comap (f i).range := by
  apply Cut.ext
  intro x
  rw [Hom.mem_range, Hom.mem_comap, Hom.mem_range]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_, DFunLike.congr_fun (r.pull_comm T f i) p⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨(y,x), (r.mem_pullCut T f _ _).mpr hy⟩, rfl⟩

theorem ui_pull [∀ i, (A i).Tensor] (S : UIStable u A) (h : UI u T) :
    UI u (r.pull T f) :=
  S.extn r.ui_kernel h (fun i => (r.pullInc T f i).obj) (fun i => (r.pullFst T f i).obj)
    (r.pull_short T f)

end pull

section mid

variable (U : ∀ i, (X i).Cut)

/-- The preimage in the cover, an intermediate bundle between kernel and cover. -/
@[implicit_reducible]
def mid (i : ι) : (A i).Bundle :=
  .mkObj _ ((r.proj i).comap (U i)).sub ((r.cover i).free.sub _)

def midIncl (i : ι) : r.mid U i ⟶ᵦ r.cover i :=
  (r.mid U i).ofObj _ ((r.proj i).comap (U i)).incl

def midInc (i : ι) : r.kernel i ⟶ᵦ r.mid U i :=
  (r.kernel i).ofObj _ ((r.inc i).obj.restrict ((r.proj i).comap (U i)) (by
    rw [← ker_proj]; exact Hom.ker_le_comap _ _))

def midProj (i : ι) : (r.mid U i).obj ⟶ₒ (U i).sub :=
  (r.proj i).subMap ((r.proj i).comap (U i)) (U i) ((r.proj i).gc.l_u_le _)

theorem midIncl_inc (i : ι) :
    r.midIncl U i ∘ᵦ r.midInc U i = r.inc i :=
  Bundle.Hom.ext rfl

theorem incl_midProj (i : ι) :
    (U i).incl ∘ₒ r.midProj U i = r.proj i ∘ₒ (r.midIncl U i).obj :=
  rfl

theorem injective_midIncl (i : ι) : Injective (r.midIncl U i).obj :=
  ((r.proj i).comap (U i)).incl_injective

theorem mid_short (i : ι) :
    (r.midInc U i).obj.Short (r.midProj U i) := by
  refine ⟨fun _ _ e => r.injective_inc i (congrArg (r.midIncl U i).obj e),
    Hom.exact_iff.mpr (fun x => ?_), ?_⟩
  · constructor
    · rintro ⟨y,rfl⟩
      exact Subtype.ext ((r.short i).exact.apply_eq_zero y)
    · intro hx
      obtain ⟨y, hy⟩ := (r.short i).exact.exists_eq (y := x.1) (congrArg (U i).incl hx)
      exact ⟨y, Subtype.ext hy⟩
  · intro x
    obtain ⟨y, hy⟩ := r.surjective_proj i x.1
    exact ⟨⟨y, Hom.mem_comap.mpr (hy.symm ▸ x.2)⟩, Subtype.ext hy⟩

theorem mid_short_quot (i : ι) :
    (r.midIncl U i).obj.Short ((U i).proj ∘ₒ r.proj i) :=
  ⟨r.injective_midIncl U i, by
    rw [Hom.Exact, Hom.ker_comp, Cut.ker_proj]
    exact ((r.proj i).comap (U i)).range_incl,
    (U i).proj_surjective.comp (r.surjective_proj i)⟩

def sub (h : UI u (r.mid U)) : Resolution u (fun i => (U i).sub) where
  kernel := r.kernel
  cover := r.mid U
  ui_kernel := r.ui_kernel
  ui_cover := h
  inc := r.midInc U
  proj := r.midProj U
  short := r.mid_short U

def quot (h : UI u (r.mid U)) : Resolution u (fun i => (U i).quot) where
  kernel := r.mid U
  cover := r.cover
  ui_kernel := h
  ui_cover := r.ui_cover
  inc := r.midIncl U
  proj i := (U i).proj ∘ₒ r.proj i
  short := r.mid_short_quot U

variable [∀ i, (A i).Tensor]

theorem ui_mid_of_torsion (S : UIStable u A) (h : ∀ i, len (U i) = 0) :
    UI u (r.mid U) := by
  refine S.sandwich r.ui_kernel r.ui_cover (r.midInc U) (r.midIncl U) ?_
    (fun i => (r.midIncl U i).injective_iff.mpr (r.injective_midIncl U i))
  intro i
  rw [← Hom.rk_eq_tgt, Bundle.Hom.rk_fiber,
    Hom.rk_of_injective (r.mid_short U i).injective]
  change _ = (r.mid U i).rank
  rw [← Bundle.vol_obj, (r.mid_short U i).vol, Cut.vol_sub, h, add_zero]

theorem ui_mid_of_range (S : UIStable u A) {T : ∀ i, (A i).Bundle} (h : UI u T)
    (f : ∀ i, (T i).obj ⟶ₒ X i) (hf : ∀ i, (f i).range = U i) :
    UI u (r.mid U) := by
  have he (i : ι) :
      (r.pullSnd T f i).obj.range = (r.proj i).comap (U i) := by
    rw [r.range_pullSnd, hf]
  refine S.sandwich_obj (r.ui_pull T f S h) r.ui_cover
    (fun i => (r.pullSnd T f i).obj.restrict _ (he i).le)
    (fun i => (r.midIncl U i).obj) ?_ (r.injective_midIncl U)
  intro i x
  have hx : x.1 ∈ (r.pullSnd T f i).obj.range := by rw [he]; exact x.2
  obtain ⟨y, hy⟩ := Hom.mem_range.mp hx
  exact ⟨y, Subtype.ext hy⟩

theorem ui_mid (S : UIStable u A) (h : Controlled u (fun i => (U i).sub)) :
    UI u (r.mid U) := by
  obtain ⟨s⟩ := h
  apply r.ui_mid_of_range U S s.ui_cover (fun i => (U i).incl ∘ₒ s.proj i)
  intro i
  rw [Hom.range_comp, Hom.range_eq_top.mpr (s.surjective_proj i),
    Hom.map_top, Cut.range_incl]

end mid

end Resolution

namespace Controlled

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} [∀ i, (A i).Tensor]
variable {X Y Z : ∀ i, (A i).C.Obj}

theorem torsion_sub (S : UIStable u A) (h : Controlled u X) (U : ∀ i, (X i).Cut)
    (ht : ∀ i, len (U i) = 0) :
    Controlled u (fun i => (U i).sub) := by
  obtain ⟨r⟩ := h
  exact (r.sub U (r.ui_mid_of_torsion U S ht)).controlled

theorem quot (S : UIStable u A) (h : Controlled u X) (U : ∀ i, (X i).Cut)
    (hu : Controlled u (fun i => (U i).sub)) :
    Controlled u (fun i => (U i).quot) := by
  obtain ⟨r⟩ := h
  exact (r.quot U (r.ui_mid U S hu)).controlled

theorem range (S : UIStable u A) (hx : Controlled u X) (hy : Controlled u Y)
    (f : ∀ i, X i ⟶ₒ Y i) :
    Controlled u (fun i => (f i).range.sub) := by
  obtain ⟨r⟩ := hx
  obtain ⟨s⟩ := hy
  refine (s.sub (fun i => (f i).range) ?_).controlled
  refine s.ui_mid_of_range _ S r.ui_cover (fun i => f i ∘ₒ r.proj i) ?_
  intro i
  rw [Hom.range_comp, Hom.range_eq_top.mpr (r.surjective_proj i), Hom.map_top]

theorem cokernel (S : UIStable u A) (hx : Controlled u X) (hy : Controlled u Y)
    (f : ∀ i, X i ⟶ₒ Y i) :
    Controlled u (fun i => (f i).range.quot) :=
  hy.quot S _ (hx.range S hy f)

theorem of_rexact (S : UIStable u A) (hx : Controlled u X) (hy : Controlled u Y)
    (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (h : ∀ i, (f i).RExact (g i)) : Controlled u Z :=
  (hx.cokernel S hy f).iso fun i =>
    (g i).quotIso (h i).surjective (h i).exact.range.symm

end Controlled
end OAI.NumberTheory.BSD.AC
